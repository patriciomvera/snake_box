import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1717934 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087719478) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 1679437) (lf 17114579134)) (node (node (lf 112711552868493) (lf 15435874404) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 14899789974) (lf 3375413)) (node (lf 12282175639) (lf 35737953558581) (lf 1013431976714698912) (lf 3457383)) (node (lf 35736342749209) (lf 1581121) (lf 69826438324327) (lf 13087473688))) (node (node (node (lf 872488965) (lf 12483067962) (lf 872488965) (lf 872488965)) (lf 8486322024707295297670) (lf 14832738445) (lf 3350935)) (node (lf 5436219409) (lf 35737416605713) (lf 6376087579) (lf 3350935)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 13134568224772871192612) (lf 3219847)) (node (lf 123705863954589) (lf 106115489988768) (lf 1071986469257216176) (lf 13892812828))) (node (node (node (lf 73735) (lf 1695811) (lf 73735) (lf 73735)) (lf 1044928033423917192) (lf 15101206733) (lf 3260687)) (node (lf 3422773267) (lf 12953460905) (lf 123709890977949) (lf 3244363)) (node (lf 10478164982626875768844) (lf 35738356211743) (lf 57731273498697) (lf 10470088732)) (node (lf 1335331) (lf 112163408068740) (lf 8523800631) (lf 123156577386536))) (node (node (node (lf 84122371432581) (lf 13422788680) (lf 84122371432581) (lf 84122371432581)) (lf 130304812884133) (lf 6241853509) (lf 3326235)) (node (lf 3557007381) (lf 1387137825643986964) (lf 9371954918371161129118) (lf 3342687)) (node (lf 4228112407) (lf 106115691372703) (lf 7449960491) (lf 819207)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 1711438235534573676) (lf 12214255668)))) (node (node (node (node (lf 9518817198302440767492) (lf 123157516910646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 6241755205) (lf 70927023841345)) (node (node (lf 253969) (lf 139653412798566) (lf 253969) (lf 253969)) (lf 11745452199) (lf 5973286937) (lf 3506485)) (node (lf 1253401) (lf 35737953558553) (lf 7181475939) (lf 3178861)) (node (lf 53328528777241) (lf 70922862583841) (lf 17114718443) (lf 123155503644696))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (lf 26940786647049) (lf 647239) (lf 3514795)) (node (lf 10805715081) (lf 97318524526761) (lf 14967070875) (lf 3506497)) (node (lf 972865490711117960) (lf 103916399599773) (lf 108203214782563847118798918) (lf 3441021)) (node (lf 88521223381137) (lf 811075) (lf 1007735) (lf 10469998620))) (node (node (node (lf 1122439) (lf 1597540) (lf 1122439) (lf 1122439)) (lf 32438747488291) (lf 123709085524113) (lf 3277077)) (node (lf 29138736029715) (lf 3959857203) (lf 1826911) (lf 3178833)) (node (lf 6936696433977169445004) (lf 69823216705591) (lf 1621353597059760200) (lf 1105972)) (node (lf 87650737709102135901454371) (lf 15503794375) (lf 1900760) (lf 139649252048936))) (node (node (node (lf 92919001391241) (lf 819279) (lf 92919001391241) (lf 92919001391241)) (lf 8707655931444491223180) (lf 1531274456747098132) (lf 3457315)) (node (lf 86321931657349) (lf 93694038668630720082395158) (lf 53332690018337) (lf 3490145)) (node (lf 10805829783) (lf 105015911309487) (lf 130857723322538) (lf 1015815)) (node (lf 29140078338053) (lf 8560262142083443753096) (lf 2089087) (lf 1597492)))) (node (node (node (node (lf 1597573) (lf 139650191573046) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 7315496973) (lf 3187075)) (node (lf 1433745) (lf 16040452263) (lf 1777865) (lf 3424567)) (node (lf 84628054144109948558278664) (lf 31339638497305) (lf 59930162520101) (lf 3482023)) (node (lf 53328528744465) (lf 11806492703664705503264) (lf 140203773485231) (lf 139648178307096))) (node (node (node (lf 9463472261) (lf 13893107776) (lf 9463472261) (lf 9463472261)) (lf 89464347826474012186542088) (lf 1695943) (lf 3227913)) (node (lf 14027071633) (lf 11879702697) (lf 8389369947) (lf 3227975)) (node (lf 10404368998033204142098) (lf 103916332482716) (lf 131407277777095) (lf 3359103)) (node (lf 123705863938193) (lf 5167980613) (lf 1007715) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 1597564) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 745555) (lf 3326231)) (node (lf 3556941843) (lf 3691405347) (lf 12913288357382577569822) (lf 3424597)) (node (lf 8117414155484147122316) (lf 69823216672799) (lf 15638257865) (lf 12483354682)) (node (lf 93469629776035) (lf 57729259986953) (lf 8389615675) (lf 105564659515436))) (node (node (node (lf 6198790635083801870468) (lf 1015887) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719403) (lf 14967054535) (lf 3424553)) (node (lf 30238650343447) (lf 93696104730989123407757334) (lf 106390194929471084095537184) (lf 3391845)) (node (lf 12819095707) (lf 140200551866527) (lf 68726792429645) (lf 85772107743256)) (node (lf 95119098552483) (lf 1679555) (lf 115457138711704186634747998) (lf 15033172020)))) (node (node (node (node (lf 1597587) (lf 109963645616186) (lf 1597587) (lf 1597587)) (lf 127005875298467) (lf 14027432077) (lf 3260675)) (node (lf 2214731789) (lf 35737416622125) (lf 15101272217) (lf 3359035)) (node (lf 84628054252200188107194376) (lf 105015911211163) (lf 59930162274341) (lf 3228023)) (node (lf 87046200935750735069642768) (lf 106115624304816) (lf 16040730801) (lf 102265050841116))) (node (node (node (lf 10000375941) (lf 12885917760) (lf 10000375941) (lf 10000375941)) (lf 128104447402121) (lf 53331750395977) (lf 3326221)) (node (lf 1543675923) (lf 106114751766673) (lf 68725987057741) (lf 3457353)) (node (lf 981871590655615122) (lf 35738356244527) (lf 130857454854310) (lf 3506559)) (node (lf 123708011454617) (lf 6778560517) (lf 811059) (lf 13087604776))) (node (node (node (lf 40133852274697) (lf 13893173320) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 5973368853) (lf 3490073)) (node (lf 1677893637) (lf 31339638464533) (lf 15101321375) (lf 3359067)) (node (lf 4228128799) (lf 106115691405487) (lf 15638012073) (lf 13422878792)) (node (lf 29140078338083) (lf 99135754527527676485861384) (lf 70926889607277) (lf 11543543852))) (node (node (node (lf 9887797112474236461060) (lf 15033204832) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228243499) (lf 14899937478) (lf 3309867)) (node (lf 100615582834835) (lf 12752183462) (lf 123710025113761) (lf 3539301)) (node (lf 14966841503) (lf 9371810785588751548590) (lf 15906726061) (lf 100065759117336)) (node (lf 1368103) (lf 1925327) (lf 115457138711701987074490430) (lf 17046683700))))) (node (node (node (node (node (lf 548869) (lf 109963377180726) (lf 548869) (lf 548869)) (lf 56628540153895) (lf 5436448837) (lf 140203706269886)) (node (node (lf 95118293049477) (lf 1015908) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 1777753) (lf 3391797)) (node (lf 12282159251) (lf 31339772813353) (lf 1013431976446263456) (lf 3539303)) (node (lf 53330676293663) (lf 35738356228129) (lf 69826438291503) (lf 109961363914776))) (node (node (node (lf 1409359877) (lf 126456320278586) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 8707854109071898083468) (lf 3416479)) (node (lf 9731940489) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3375425)) (node (lf 972865490711134356) (lf 104466155389082) (lf 13134568226422339960868) (lf 3375485)) (node (lf 106113677910169) (lf 565315) (lf 130857723101360) (lf 123155772080156))) (node (node (node (lf 188423) (lf 15033172035) (lf 188423) (lf 188423)) (lf 1044931881915957384) (lf 123709085556881) (lf 3293455)) (node (lf 10134659219) (lf 11879653521) (lf 123709890863261) (lf 3260747)) (node (lf 88521223397517) (lf 69823350956087) (lf 57731273498665) (lf 11274616839)) (node (lf 2617548835) (lf 1630279) (lf 7986798647) (lf 11275108392))) (node (node (node (lf 92918464454789) (lf 139651399532616) (lf 92918464454789) (lf 92918464454789)) (lf 130303739076749) (lf 6241853461) (lf 3391773)) (node (lf 3556941829) (lf 1387139475112755220) (lf 1843297) (lf 3375457)) (node (lf 6375596055) (lf 140200686117047) (lf 109412288176133265261609002) (lf 1106020)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 1711438235534573660) (lf 12482723892)))) (node (node (node (node (lf 1106053) (lf 12214632502) (lf 1106053) (lf 1106053)) (lf 88858040197222780681601030) (lf 7315497029) (lf 70927023611969)) (node (node (lf 385055) (lf 17046683772) (lf 385055) (lf 385055)) (lf 12819226795) (lf 53332287234073) (lf 3522869)) (node (lf 31338296188949) (lf 31339772715033) (lf 6778806307) (lf 3309933)) (node (lf 35736342732817) (lf 11806208975238511067168) (lf 17114718439) (lf 10201366552))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (lf 31338833158153) (lf 778319) (lf 3547567)) (node (lf 11879456905) (lf 106114751783085) (lf 1810525) (lf 3522881)) (node (lf 1269787) (lf 106115557073053) (lf 108203214782563847118798886) (lf 3473789)) (node (lf 106113677893785) (lf 1614019) (lf 974947) (lf 139648446742556))) (node (node (node (lf 1237127) (lf 15435874371) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 14027399313) (lf 3211543)) (node (lf 1677893651) (lf 3557187619) (lf 69825498701915) (lf 3342673)) (node (lf 8117288054694580748428) (lf 69823216705583) (lf 1908967) (lf 12214255623)) (node (lf 11208532131) (lf 8486430125394151096454) (lf 8523849851) (lf 11543150636))) (node (node (node (lf 110511187435657) (lf 1695844) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 1531272257321074708) (lf 3178789)) (node (lf 85771907383428) (lf 93696104730989123407855654) (lf 53332689952801) (lf 3514795)) (node (lf 12819112095) (lf 105015911309471) (lf 1941613) (lf 1106044)) (node (lf 55528894341157) (lf 630851) (lf 69827243663455) (lf 13422362676)))) (node (node (node (node (lf 1204359) (lf 105565599039546) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 14027432133) (lf 3195139)) (node (lf 1433759) (lf 16040583343) (lf 14564270233) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 35737953443865) (lf 59930430971973) (lf 3359091)) (node (lf 53330676293657) (lf 96718788228421268019740704) (lf 9372022478413690945710) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 89464347826477860678582280) (lf 1827023) (lf 3178765)) (node (lf 14027202705) (lf 12953460911) (lf 6510321741) (lf 3342663)) (node (lf 102815008792731) (lf 105565801250972) (lf 131407277777063) (lf 3383707)) (node (lf 123708011454621) (lf 6778593349) (lf 1007699) (lf 102265856147496))) (node (node (node (lf 22541666164741) (lf 17046683715) (lf 22541666164741) (lf 22541666164741)) (lf 129205167038635) (lf 679955) (lf 3375385)) (node (lf 29139004497941) (lf 3691405331) (lf 15101321435) (lf 3473749)) (node (lf 8117414157133615890572) (lf 96111964126363120197550110) (lf 15638257833) (lf 12885426183)) (node (lf 1351717) (lf 99135754527527676485877828) (lf 8523833451) (lf 109962706092076))) (node (node (node (lf 7379382255801213173892) (lf 1695868) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 14967054487) (lf 3457321)) (node (lf 10256524826167014998022) (lf 93696104730988573316399126) (lf 106390194929471083827036192) (lf 3424613)) (node (lf 14966579355) (lf 140200551833775) (lf 68726792429613) (lf 92369177608216)) (node (lf 95119098552453) (lf 1794253) (lf 115457138711704186634747966) (lf 819252)))) (node (node (node (node (lf 1597603) (lf 12482895930) (lf 1597603) (lf 1597603)) (lf 127005875364007) (lf 14832738501) (lf 3285391)) (node (lf 3288473609) (lf 35737416622121) (lf 14564270233) (lf 3391803)) (node (lf 84122774184073) (lf 104466222637226) (lf 13134568226422340206660) (lf 3252619)) (node (lf 87046201075363972919820304) (lf 106115624304800) (lf 15638077617) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 53331750363153) (lf 3162383)) (node (lf 1812111379) (lf 12953460909) (lf 68725987057693) (lf 3490121)) (node (lf 981886983952621714) (lf 35738356244511) (lf 1071984270166769830) (lf 3539327)) (node (lf 123708011454609) (lf 97926681079912863791333380) (lf 679987) (lf 109962437656616))) (node (node (node (lf 40134926016521) (lf 123158724870216) (lf 40134926016521) (lf 40134926016521)) (lf 11068262641749675245580) (lf 6241804357) (lf 3522841)) (node (lf 3556974613) (lf 1387139475112869924) (lf 140202833862815) (lf 3244383)) (node (lf 6375612447) (lf 106115691405471) (lf 15638012073) (lf 1695751)) (node (lf 55528357404707) (lf 128107132035271) (lf 70926889607261) (lf 126455380754476))) (node (node (node (lf 9887797121270329483268) (lf 126458870415456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468971) (lf 122060287819926) (lf 3457325)) (node (lf 10268893331) (lf 12752183446) (lf 123709622460577) (lf 3359079)) (node (lf 1318945) (lf 9371810785588751548574) (lf 15906480301) (lf 102264782405656)) (node (lf 30239321546787) (lf 1794243) (lf 140203773386943) (lf 102266795671606))))) (node (node (node (node (node (lf 286739) (lf 12214460470) (lf 286739) (lf 286739)) (lf 30239724199971) (lf 6241787981) (lf 140203706269886)) (node (node (lf 112711552966797) (lf 17046683748) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 6510288969) (lf 3424565)) (node (lf 12282224791) (lf 31339772813337) (lf 1013430876934635680) (lf 3228009)) (node (lf 18143888220177) (lf 35738356162593) (lf 13503516619794991923246) (lf 10201194520))) (node (node (node (lf 2483101701) (lf 12483264570) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 1695823) (lf 3449251)) (node (lf 10805715085) (lf 11215841098488869093392) (lf 14967087323) (lf 3408193)) (node (lf 972861642219094152) (lf 106115557187757) (lf 1892455) (lf 3391869)) (node (lf 123705863954585) (lf 581699) (lf 130857454665904) (lf 10469802012))) (node (node (node (lf 319495) (lf 15033983072) (lf 319495) (lf 319495)) (lf 1044931881915941000) (lf 14027432081) (lf 3326223)) (node (lf 84672462880915) (lf 12953460881) (lf 123160135155916) (lf 3293515)) (node (lf 121506572230805) (lf 69823350956079) (lf 57731273269289) (lf 11275395112)) (node (lf 2885984291) (lf 12027628456416746422278) (lf 1684415537855905846) (lf 126455112319016))) (node (node (node (lf 92919001325701) (lf 15033172047) (lf 92919001325701) (lf 92919001325701)) (lf 6936768500368374268044) (lf 5973254165) (lf 3490077)) (node (lf 83417800140907063963435012) (lf 1499191) (lf 53332690051153) (lf 3408225)) (node (lf 6375858207) (lf 140200686117039) (lf 16040960235) (lf 15435874311)) (node (lf 55528894308389) (lf 8560262138234951729288) (lf 1711436586065690716) (lf 12885426228)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 100616656707747) (lf 5167947789) (lf 70926889394241)) (node (lf 9961593105864873607174) (lf 16040452267) (lf 1843417) (lf 3359031)) (node (lf 31338296188937) (lf 35737953542185) (lf 7181492323) (lf 3211631)) (node (lf 53330676293661) (lf 11806492703664705568816) (lf 16040911023) (lf 126454038577176))) (node (node (node (lf 4630683653) (lf 109964048269376) (lf 4630683653) (lf 4630683653)) (lf 57727649128457) (lf 909391) (lf 3383707)) (node (lf 14026940553) (lf 11879702701) (lf 6510321755) (lf 3547567)) (node (lf 32437673631771) (lf 105565801365676) (lf 108203214755541699262988326) (lf 3506557)) (node (lf 123705863938201) (lf 1630403) (lf 974931) (lf 94569274638376))) (node (node (node (lf 1368199) (lf 15436636262) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 15101206673) (lf 3227927)) (node (lf 29139004465171) (lf 3557187603) (lf 69825498701855) (lf 3375445)) (node (lf 8117414157133615939732) (lf 69823216705567) (lf 15638257865) (lf 12214919222)) (node (lf 11476967587) (lf 1646665) (lf 8389615723) (lf 100067101294636))) (node (node (node (lf 110512261177481) (lf 15435874383) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 1531274456344330260) (lf 3227943)) (node (lf 1237015) (lf 93696104730989123407855638) (lf 53332555735073) (lf 3539297)) (node (lf 14966595743) (lf 140200551866551) (lf 68726792478821) (lf 17046683655)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 69826975096895) (lf 647220)))) (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 14832771277) (lf 3227907)) (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 1777817) (lf 3506487)) (node (lf 84628054252196339615170568) (lf 11585104751532957909034) (lf 59930430971941) (lf 3391859)) (node (lf 53330676293649) (lf 11806492703664302850080) (lf 16040960233) (lf 10469408796))) (node (node (node (lf 11074084997) (lf 12885721152) (lf 11074084997) (lf 11074084997)) (lf 89464347826477860678565896) (lf 1958095) (lf 3195149)) (node (lf 7674638256168252833928) (lf 106114751766697) (lf 8389402717) (lf 3375433)) (node (lf 102814874558611) (lf 1564735) (lf 128108608413863) (lf 3408255)) (node (lf 106113677861009) (lf 4899512325) (lf 1007667) (lf 105564391079976))) (node (node (node (lf 40133852209157) (lf 17047249022) (lf 40133852209157) (lf 40133852209157)) (lf 1053937981860438178) (lf 6241853523) (lf 3408153)) (node (lf 1946361877) (lf 3959840787) (lf 140202833862875) (lf 3490133)) (node (lf 2214846491) (lf 96114251522628260181950494) (lf 1908937) (lf 12886007872)) (node (lf 29139809902627) (lf 99135754527523827993837576) (lf 8523833435) (lf 13892943916))) (node (node (node (lf 7379454313395251101828) (lf 17046683727) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 14564253847) (lf 3522857)) (node (lf 10256632915856606773254) (lf 105015642742935) (lf 106390194929469984315408416) (lf 3457381)) (node (lf 12819095703) (lf 140200551833759) (lf 68726792233005) (lf 94568200896536)) (node (lf 92370051022980) (lf 1925325) (lf 115457138711704186634616894) (lf 15435874356)))) (node (node (node (node (lf 873787397950718084) (lf 13893058618) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 15906480325) (lf 3293443)) (node (lf 3288604689) (lf 35737416605737) (lf 1794139) (lf 3522875)) (node (lf 119307817394327) (lf 104466222637210) (lf 13134568226422340206628) (lf 3449251)) (node (lf 88521357631641) (lf 869299194305052832) (lf 130857723298000) (lf 13087506460))) (node (node (node (lf 13221798021) (lf 13422362691) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957412) (lf 12396576851988690042896) (lf 3211535)) (node (lf 3422724115) (lf 11879686289) (lf 8389369933) (lf 3162443)) (node (lf 1286173) (lf 69823350956091) (lf 127558852591782) (lf 10200743943)) (node (lf 8264866511433774596240) (lf 112163609419970) (lf 13651140118577370775602) (lf 11274936360))) (node (node (node (lf 40134926082057) (lf 13422592072) (lf 40134926082057) (lf 40134926082057)) (lf 11068532859376786292772) (lf 6241804309) (lf 3195163)) (node (lf 29139004465157) (lf 1387139475112869908) (lf 17114587355) (lf 3277151)) (node (lf 2080595991) (lf 140200686117051) (lf 7449976939) (lf 15033171975)) (node (lf 55528894275619) (lf 128106595147913) (lf 70926889492573) (lf 11543740460))) (node (node (node (lf 86321394720901) (lf 15033401440) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 14899937430) (lf 3178801)) (node (lf 100615985504407) (lf 12282282134) (lf 1013431976714764496) (lf 3408231)) (node (lf 18144022470681) (lf 9371810785588483047582) (lf 130307833036972) (lf 105563317338136)) (node (lf 56627600613411) (lf 1925339) (lf 17114710238) (lf 105565330604086))))) (node (node (node (node (node (lf 548899) (lf 13893025846) (lf 548899) (lf 548899)) (lf 56628540137507) (lf 7315529805) (lf 70927023841377)) (node (node (lf 918828891648401540) (lf 15436054630) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 6510288921) (lf 3473717)) (node (lf 6715326495144419672198) (lf 35737953558569) (lf 6913040483) (lf 3359083)) (node (lf 35736342732825) (lf 70922862583857) (lf 16040943847) (lf 13892780056))) (node (node (node (lf 4630585349) (lf 139650460008506) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 663631) (lf 3482023)) (node (lf 14026940557) (lf 11215908654132681342992) (lf 14832853147) (lf 3440961)) (node (lf 972865490711134344) (lf 106115557187741) (lf 61029808365607) (lf 3416479)) (node (lf 123708011454623) (lf 680003) (lf 129757943038128) (lf 126454307012636))) (node (node (node (lf 581639) (lf 819267) (lf 581639) (lf 581639)) (lf 1400875) (lf 15101206729) (lf 3195157)) (node (lf 1220629) (lf 3691421747) (lf 121510666272924) (lf 3342667)) (node (lf 121506840682645) (lf 69823350956063) (lf 57731139051561) (lf 425991)) (node (lf 2886000675) (lf 12027736546106338197510) (lf 1908953) (lf 11275305000))) (node (node (node (lf 110511187370117) (lf 15034081376) (lf 110511187370117) (lf 110511187370117)) (lf 8707709976289488486564) (lf 1531274456747098180) (lf 3178785)) (node (lf 86321931657363) (lf 34638307581975) (lf 53332690051105) (lf 3440993)) (node (lf 10805829787) (lf 140200686117023) (lf 16040943787) (lf 15436144742)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 1711438235534458972) (lf 548916)))) (node (node (node (node (lf 1335429) (lf 12214829110) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 7315628109) (lf 3162371)) (node (lf 1302673) (lf 12819226791) (lf 15101272217) (lf 3408183)) (node (lf 84626873552489231146975240) (lf 35737953542169) (lf 6913024035) (lf 3285391)) (node (lf 35736342700049) (lf 11806492703664705568800) (lf 17114718383) (lf 10201563160))) (node (node (node (lf 4630814725) (lf 12885549120) (lf 4630814725) (lf 4630814725)) (lf 89464347826477860678582308) (lf 1712335) (lf 3211529)) (node (lf 11879587985) (lf 106114751783081) (lf 68725987057755) (lf 3178821)) (node (lf 10404224882845128286226) (lf 105565801365660) (lf 108203214782563297027211302) (lf 3539325)) (node (lf 106113677893777) (lf 1613893) (lf 974899) (lf 11274715176))) (node (node (node (lf 1630343) (lf 1015875) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 8265082710607389065360) (lf 3277079)) (node (lf 1946329107) (lf 3959873587) (lf 12913153249393756454942) (lf 3391829)) (node (lf 8117414157133615939724) (lf 69823216672815) (lf 15638257833) (lf 12482723847)) (node (lf 11476983971) (lf 40136939708425) (lf 8389615707) (lf 102266124582956))) (node (node (node (lf 110512261243017) (lf 15436734566) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 1531274456746983444) (lf 3408169)) (node (lf 30238247673875) (lf 93696104703966975552176150) (lf 106390194929471084095537232) (lf 3375461)) (node (lf 10671579287) (lf 140200551866543) (lf 68726792478765) (lf 17046757502)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 69826438225983) (lf 1695796)))) (node (node (node (node (lf 1335443) (lf 13087752250) (lf 1335443) (lf 1335443)) (lf 100617059360931) (lf 15906513101) (lf 3252619)) (node (lf 1187857) (lf 1450033) (lf 15101272265) (lf 3522871)) (node (lf 84628054252200188107210760) (lf 11585104751532957909018) (lf 57731139018789) (lf 3539315)) (node (lf 87045020344130017658339344) (lf 869299194305052832) (lf 16040927409) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 1712209) (lf 3244301)) (node (lf 1204243) (lf 11879686313) (lf 6510321693) (lf 3408201)) (node (lf 120409073885339) (lf 35738356244535) (lf 130857454854342) (lf 3441023)) (node (lf 123705863905425) (lf 6778626117) (lf 811091) (lf 11274838056))) (node (node (node (lf 22541666230281) (lf 13422420040) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064422562) (lf 5973368901) (lf 3424537)) (node (lf 29138736029701) (lf 31339638579221) (lf 17114603743) (lf 3539285)) (node (lf 2214846487) (lf 106115691405495) (lf 1908905) (lf 13422362631)) (node (lf 55528088969251) (lf 99135754527527676485877768) (lf 8523833403) (lf 123156845821996))) (node (node (node (lf 1155085) (lf 17047347326) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 14966907031) (lf 3195179)) (node (lf 87421443301523) (lf 104465886920854) (lf 123710025179297) (lf 3506533)) (node (lf 14966579351) (lf 7084410014100092207262) (lf 13429720636300764741676) (lf 10200973336)) (node (lf 94569074278532) (lf 1794255) (lf 115457138711704186097745982) (lf 1015860)))) (node (node (node (node (lf 1089541) (lf 123157785346106) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 15906611405) (lf 3326211)) (node (lf 5436088337) (lf 26941055115281) (lf 6376104027) (lf 3277119)) (node (lf 720660063086346376) (lf 855787295844155546) (lf 13134550210374361710628) (lf 3187075)) (node (lf 106113677910173) (lf 106115624206496) (lf 130857723297968) (lf 109961632350236))) (node (node (node (lf 7231862348606289805445) (lf 13423370312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 14027432137) (lf 3244303)) (node (lf 1812127763) (lf 106114751733905) (lf 8389369885) (lf 3195211)) (node (lf 10478164982626875818004) (lf 35738356211759) (lf 1908841) (lf 10201653272)) (node (lf 8265006124671624773776) (lf 109964384813188) (lf 8523800679) (lf 13892911144))) (node (node (node (lf 79791760533807327459983364) (lf 126457259802696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11068532859376786243596) (lf 5570600981) (lf 3277083)) (node (lf 1946329093) (lf 11363446580124630417428) (lf 17114587295) (lf 3318163)) (node (lf 4228112411) (lf 106115691372719) (lf 7315742763) (lf 15033491552)) (node (lf 29140078370853) (lf 119311039013001) (lf 14020102025499227553884) (lf 139649520484396))) (node (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 14497136790) (lf 3309873)) (node (lf 10671562903) (lf 104465886920854) (lf 1013431976714764448) (lf 3424615)) (node (lf 35736342749213) (lf 9371806279240076607646) (lf 1957999) (lf 10201096216)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 17114710206) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p1717934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178a363c6c707d927062b585a6937f121c06d89b8937b141c2a18971132a14724ddc555124526e608c868305b926de21d83d692030bf417d828f120126d64d689439286178a4d9c5b50b72179432d851c9363126c2ad83e580de0f924d7c50d0a1e226a4d6c4b508d126ae2aa89a9892e17224d3c5b308d1269616382da934703c40778616934307944cfc2c705bd1b3e36783d50e4e1ada4cec30f05c5264e1d9899292230b7c47dc5bb08d119ce47d86728e3b179437ac94308d10aae15c82ab0129196e48886f48caf1c7432b462b8c56196a4cdc30f107518f631e808c93331a0c08c413b82e604ea313c6270ce519c638e8670930303544c048a5914a19c24cbc10305f91b0636083ec8a2f145c36749958de219ba4c9c5070a352646080847e931f014411a498d890e064c089498b81c2262625b8984930f147c2db846a930b12141d9846e930306244c049838912260602e811892ff036c235497d8ab2169a361c20d05f1186e1f6861b0d8525ee042826c8cb31bac32c46258d0a1a1c31286270e521bd42f285b10a3925e608082fc92ef170c10182ea91630cac1cc83a106ce22c24bac043008a0bba497c5f5125e178a4b9c51d0b6217824b8c543040608ba4b7c2030a8a08c24b6c39f09b6257a4b5c0db05c525a60da82bf073d0d5604683550d3f1904387869e92cf02bc04a496589a611e24b1c34307190ac6158809492c3085429e495f858a0acc04a495d889a140a35ec0af050e0252308c6110d7a0fb24adc1011231256616482da92af1c8430949558b9617824a9c71d0e5117e606d848905ba16ec23545f78bf216a42fb49518bae0c524a7c5af0b6a17d24a6c07f1279252e2d885b51293147c4a3c8a305b5251614882870485250e39486d18e3a1b424a0c5c106920bb249fc5b50bc524f63328095127704cc1b5831c8ccb093c33249398d7e0fb2332c369063518a63148664926f0dbc1b88094926b135c300462d8c5a1a6418b493384a20c82483c359120d24c61b682fa84bf156c491424d84b6097c2af824c925f1cc4391492d86ca0d9c04a492b8486072c122492986ae0bea493c2110129249646d846a9247126c2e446638e4e198a490c395123f23b4171491d856e091248dc58b0bfd24661e4847e922f172c2b985e0922b17442f14913915a147a47cc25f11f21782488c7110e55243e10682fc921b0d8c2ff490b87560eb41f249099146147a483c35b0129241637a87110da523fe10888fe92070a14480c16b012923fe1af82f691fb0abc108824291f7189c34348f98e5619ee388867a91ef0abc04a46f18e4e1bc247ac2450486072c0fb441387ce0f9420983c091e712fc2f248f18c961976390865c91df0adc16087d091db224c35246778e4219da379c71d0de5205e40b8751003923ae39886e291d305cc09c468d869217d2329c68d0e66194a473c08d07da18f439086be91cb05dc30048e3916a0e52470c6a90dd31bac37448df89e21c9639287270dc91bfe38e86fe8d2f18ac34b48dd896e063427847318e661cc2389c7370d231c74348468b8c561a2a341c6830a2f1c9c32a41cd839a14fc46245158b7a178c38987330e45144e28987290c4a1a1436882db0a2e119a289c5e30bce16d428a851305b6119c46dc6d50d11236625f85e291af074c122442186c6108246ac7130b79234e099831c91a301fc13646458d66188604686210c89233e0ef82da919b01fc05a48cb83d60b6a458c1af0129225e0d381bb012910861b382c1112e02520e6c1cd100617f42c5885f0eb2216441f83cb0b1e15fc3008335084220b41b3835d012a206416282cf0fd622c43dd855711960c143c1889780d2225a465c2cf10be170c3ac8859107e0f2c466868d0c5a1a0416e88c501b61e0a458c5c3060622c2210c42106021faa210c3350b8610843c187eb058e232c316868d119b0bb4076848091971a0445ec0db05b9108621088c49163080c175868d0c5a1a0416d81e510b9188e28c85e688430cd42e1855710ba1eec28382030a561c04313869305d60b1c3f541cd90c217f43ac88590b12163c300833506c60db41ba882d103202542e888b1039a216c30685e30e4a1ca431186250d4a1a142108783118a155c42e87bb117a1fac464c2c9118f079416d48c5892a172245ec5570f760c343f54421832622ec1c741cd889a073424684fc839b1134197878310b220fc21083ff098222f40e648c38592179416e88c1912a1ca20e6c79f105a061c45d81cd0b2a22fe24685c88dab18a436a48bd814a12342814421905a22ec20f842109861e7c0c381cc91770c3c3f5432f836e126428141cd8f3e206406a81cd0c461a0c3f5825785920b720e6c44d105a1a941c582970b4e155c3dd829d0fa60cbc136826b039a095a45bc193116d22e645a838e916f0e3c2f188b58d4a22ce3938724916312ac3ac8859096a12fc42d879f0362113428048af8152225a456c6ef0df71ccc37d48ab8e661a32454c245114f02b42d348a58e3a1a9a30bc009011a184c390863c8c2b002430b861491471a1c450c7110de9227e16382dc8d5718ac355489d8e4e1b3a44dc00907da185438d86c091330ff42634897848609140e58220912b189434248938e4e1a0a448c329063209aa0d8c1b103420252447c5fb0b4522362a7821504850c2618083090eed) (ReplayFast.packedGroup 6 0x10ac2f84a6b874e0ea4386434d8bae13341a64a6983ae142c4ff870c94cf1efc5334a5581b62952533c011003600643504a5b81b6079452d4a658aa21722531c451095a11a21a6c34d0be9298628f86f90dee1a2c36a82df0b7625fa52fc3a107360d841554a5d88ea0bf252dc489127129662aa88188d0725ac341898294ab095c19e8a548dbf004436f4a1383be284a52bc0430082045252ac8ed071d294e334868694a3077c4904a4f868a0d1c30e4a4b8a0e150c28e46c9887a1844364494d81aa12dc525894c949b228428f4a4b8caa22744c2484d8fde2132524c1e10a39291e0768114948b064c0c387a29487201c00d801100321c1a520c28f043d28fe06880e3113528f61d9851e946312b425986c693df10ec21c885493bb080c283852c93b715441e484910a7a11fc0fc80ed05d124f62bf85389273151c1d9898691e3079444148178022205a468c73305bd215626584cd11cd21462298468909b006c00c80110e01212638985f28cf31a9444988ce8497151c51840098ac2002433c824a908b152c29c483f826223c4079482b853a0e3240bc01b0032205a36fc01b00321b7a3f4c1ff0fd1200626486008fd307ec4d146458aaa17221e3c4290c8a0f1a3dcc5c105d51e763de87b70c2d1e06194807f04c91d8e42188650eba185a3acc44d0a091d560fc82ef01da048a3a2c32911a11d06163866b05ba1cce449868e8e4f0db4191472185960b3430a471f82660dac18f471b8a121c3238cc79303ca1e92335c2c705d9183e16382ea83df183c30a866b0d8215c40f7471784d609942bc801b002207d2210c36508411c56194893c803b1d7c00e47118ed61c52387c73f0e211c1e3a6870e8e0b1d5438347018e921c12375c7670e011b7e3a086ea8db31d8c36f46c58ede1b62350c7450d890ffe3ac86a0875b013c1d643cb88620f2a1e3c429078d0f1621483c4878f0e941e343c5874a0f1200dc01b07fd004600883fe803300641ff401d908a007238ac85100391c463c0801c8e1f200400e470790560072382c7e900391c06426801c8dd71e7400e46df9092007236cc85500391b163dc801c8d4320fc00e43fb87f600721d6c3ad00390fc61f8801c8c3f1a8430f46618d421982328c6a10ca118e6350863887db1b7c1f6408d8dbe0232004c6df0011186638786188b8b1c6c2e246bb8e361c12336c71b0cd9193638d864c8d631c6c35846ad8e4224e2309c7210c25191e39086468c6b1c8431a463b8e3e18ea33ac6ad0ce918fe393863e8d371c9c34d46b98dd61aea0e4c711039119a638887008c871c4435c45638e66158a251c7330945171638c85c48b7b1c5c2de463f8e2a16f22b1c7070ac5128e36c84a287db1b141f641c98cd20722046c643011918ee31d808c8c3b18fc04640098c3a002230cc6190011187e30f8008935f27a44f749a38086268a2c2c42d0b0926061d489ae929b12144c0490b86522532209c90b082503de0ce80f6928315644ed46bd892224622a7c2cf1281082e022820a887b109c21e43bb87460eea268c42b09a1133e21584ce80bf010402f43c7808e0f1a1e2c047078903d602180f481e7010c07942138a9e084a302c36d0c09138621a86bc80eb012403a4071809201c2039c04900e5113e217844e820f012c083421f809a087a10ec04d043908860268220877b10cc27043ab87560ef21dfc3ab077d164e21a859287970eb41e5428d851a277251dc5070a5528e64d385e2946f0d8c1cf4a3589ae13fa519c3c90a6d0f961e483e493c3193c320c6410119255e00489570c951a7e25f89e086a71a7c1a946138c260022518c3b307a928be1018230920703b423f42958afe0a5234ec6ad0d391a66399869891ab02bc48148cd82060bea2ccc5990c051c3639988d4855b0af415680948d7f094418d437b80d623321bcc37b01260de22c2c3ed0b0a1afc390870c945b1ca42f14a2b820a0bea47dc8fb05b91bd637a85e29453012c02682f6944f0ca4129831a944b16242ff4a238ee607943c54a21882a107c2d14a09812e239a469c32711a6282250fc9ff08cd234e1ae832711a6257a50ec58b0b3d199e333808c832f02340cb86678c761c7c3334a1b8122023c1bf49e181c2278250cc0ff09b211ea50bc5cb0bc528561f783f7098d1a7e34f808c8c831c3c3204a1383ca1f62508c2c712ed233622588cc941f01fc0a44a0d8af6168a4fcc5cb0be927be4f789f887830eac1e04a0b864a28261ae839c940f15342c585a4940b16242bc85a281ef039c07b812294070b7c339c673045d28062d985de93ff16dc22f851e93fb03ec23e492785f60be407e892693f7084417c46858b961a124fcc5a50b4e107c2b283fe93ef05d404a49f586c20d7c04a49f383d6077c3e149f1858e233a4f7c3ab075a0f824f6c0e10ee127ae1b98375012922661fa889893d310d421785a493cf178c4f2c5b308cd278e2d785ad138d278634282dc92a703b423e46858d0a254c2f149df81da132423e42d78b760b5c23549dd8ace0952107c1f1041e09440e842138426163429c49db858601b412149d985920b824ebc54d0a71275639485de93a7172c30385f493a301fc0d481528c1f1c7c3078008939f05ec27a46318e3618c24e6c49b0ab601bc1f449cb8b1614da4e4c8890b8620424e3c2dd138b236c23449c38976)) (q (ReplayFast.packedGroup 6 0x25b63bd896d0f662c562ab88c496231254587c5530b912c0e2ab85c895ef178c2f0840f095e1b02112c2eb044a0b6a561c5c3040625bc1e7852c92db25b43bd4a598a8e07941d9894b14d127161c6839515e60cfc0ca88e692db12542e4853f0fc620840f283b312da1be457b496d85061fec3f183030d16231a40dc54b0b912056151819507290a0e14187e28a670d8c486853305f11f3e31e861d0c261c8406482dc8f33165c486475182d20bea3a7c1af033e27d458144f78aa62582141cb11050612543bd42839622120c4128b1509ee204c18784fb0506208227dc0db09f61cbc394868b0da223ea27dc0db127e178c45e85b313890a0e1878a5901b620943a78815103612c425e828310320ecc4b686d70da21a2c394899d05ba07b42da87210bc215b436044f7962a2c44412881d0ea2208427d87cf0ae607ac3cc85e712aa12d441384f7103d1e6652c80db09061cbc394868b0da20b844b685bb076611a4141881889f7208458a8a5901b604245888825103a1d4415d84fb161e0d8c41385cb1586297c1958799097e178c39486d1163225b2561c8250b9606ec058881f0b4e15ac5618b1989220ecc40c4b0f8576036c1cf8399037602a4058881f0b4e12d42b582610bce091439787b30d160c4458744fb857627d417d839f05f20e640b4832b012a06f414884fb0b4925b6241882508de12d44b64b178766057a52cc5570f6620841888a58962b2c444128b15102618344b64b159622209458a896d891a207a27bc3630c0213dc4b64b158c0e209c589c36309c3180423982fa8507209425584b5097e207c3cc84e1050529660f2896b0d121a1c36a88a114b62962588c5c90a9620842e4853f0aae1ecc2aa875110320f2c1d989910ef612240af4ad5861a0794291894b15a92c3e0f282e2924b24941714b0d868a0d1c47349b5896a26d246fc8df0bc505f60be83d896032c0437247258bbe1c942774afb80ba0b1c2e1820312de194c0f181d513450f761ee81b5024d0a0e2558497088e2b3427e816d09920a0c25f8798850720743a881b30362204c58685a505620ab446a82830f661f3c29c88230a862c3c2e58afa961f141c56b860915f52c362bf858d0b1e208c41385cb0c1216fc2f8873511662552270c7510ad6111c2aa8acd0b3a169c0d084e08a3316f4386868b0d9a1c8c170846d0a321792560cac106c6067c581c2ab07312a2e5818a8a91c323842794b0b89220f2a584c63b0c6601e2582c5d316092c1e1e985290df61ad2582c5d511cd292e2db85208d07036c34142878b4e16741438592947f079452544ad895a12cc51f4b0391da0b72463c2c7118d2c0644e8468957f236c4c248f7857e2afc4fa819f11ee0e6215fc1af057e0e82329c2ef0ca6045257fc0db0e812bf6482846695f717fc413415f81b6057a57cc70d0d012bde28f85070a96208a57ac7fb0ba2203a09cc32306360c9c09c4af386822bc60c1838e95db121c5764aef824e04940d480ea95db0b1c06d830515d726b4574c8db05b926fe0c9830f137d2b9e14782910bfd04fe1d98547130a2414291402581ae009408c86551126227416f802f12fd009e0f682de804b0094013813e95cb04d418e42b185860ac2545c60b15152b8e163834305d92b8624684d708f12986449889d0bf1057e18881e514c216e42db813f924a0b7a03dc13f0282057c03d86350c792b7e28f8add914625aa358c3c50d621b02530c1e514c12b6e16882d30c25283615e8445141916462c885fe95b30aec195839c95af29242b98ad591421cac2f04ab791820b6a1d8c48508de298c1d888e694d3121425a85e30e521bcc36887230766151c4c28ad1156a119c2b8856d0b7616b422989ff0d8e29a40f3861e9557035425f8ab715552af655e88c1122929262b98a4895a714f429b829104392b461d98547159f146c2db8466959b111c24b850495970c5c05f8661862a0c5c2af81310cc21b1a564c31301aa061c4c14ab588a212c455a85e2946b123451a4ac78fae0cac3d14ac58f2a0cac3e54ac3890e12d455b85de8d9f12241d283a707461f9c367897e82fb190c369412d825a05f409f4ac186c60e6a55fc9f507352af618886ae9577121c4d648b7896a22da55cc8b30bc52ade39486d108dd2ad639486d108cd2a664328a9895670f2442d4ab188a611aa557c15702c613c20aac33b02aa0e3a16ac2d508a618fa556c27f04ee08ba555c5d111b105560aa8316955309dc2c24aa78b1217f2552c6c10a161852551c29b068a0e324c3c6f1113a0ee40f3898695430754309470b869217ca153c08d0cfe0a9a1f6c57707da1c2a54fc65d02612a76228846695371db442988e695331d7442188e6952f0a8c0c78394952b0d8c17d415d82ba0c5a549c3a70746119a4bac9750e95295e52b8a7511cd1fa617587e905d92a460c7861c951f032c2354a8d90e6006c00880190e212a2e0c9838e853f0a7c11a4a8988821402543c0ed05f52a161a8834f0c792a0e39086c095030b2c16681e30c2a293a53fc057031e046253ec22f004a08ca53dc33d105529e625684f094ef109c21584f294eb0e9c1d1846a94e7060419d838e94e30a6c19c838c92af06040b181128d5f036c12b440992ae03d21ddc63b0c7a1abc309845308d211ac20483ba94df05640ad85f48337199c0cd4a6d885a) (q (ReplayFast.packedGroup 6 0x22fc33684b50906146c37b86f305ae1b5439487e508ce1834500410796fa155c1608b830b922e445b9816d11522e941e58b6b0b4e16945898107044208f41218261006a07da083c08f002e24ac08380a9090217ec1cf4b6b858202b40588243125628dc1104acf86da17fa51ac3a107320d94598489784d20cc2196c5e50e521b443798ace86131e5c19587cc85af01f406d8305061e2dcc5be86f90dee1a2c36a82d708de12ac25a84bf065a0c24160839907420d8c1b28b930e9a225a184c3090a6307ac170432d96e601f44198b6916ea1e6c5cf81b114690c26563848d15c2135c2e4804f079614c42fe407d96fa1e3c3bb807d0ef20c245b5832d0aa62e262e488a99396162c23885fc865b1e2c3c183b30f0e1cfc3c685410a0e155c1608b8302da0cb44c9851f0ad6074c454432d85822e0c2ab85c90f161e0c37b86f30daa1ca42468789096a262c5c48770841b0c9c141407d80fa2df45cf87870e7e155c1618b9d041a2ea41b1836d05ea0cb411e824304c2229a106c73f0f0e2e7c2ab8b9d05860bf417d821506c60db41e5832d175e09141308bad0b3d01f63c58b7d0f060ecc3bb878f0f0e1cfc2ab8ba50efa0c243bc8b9f05862e9c5ce8bab05fa0bec10a820d066a0db43c683cb0506150428385d105922ebc12281d30a3e1bbc37c86990d160c5c4ec812b018e038406287710e1e01f40a44baf815a16945d6c5fb09012eae39f87870aae2e7c5ce8ba50efa1ddc1618ba70b921e2c1d98ba9066a0db417a828314ba08f412185d1059213dc0e980a3015a1e342d385410a0e15ac28f86ef0df21bcc34c868b0e520c5c4ec85e502560384255814f0ee12ea62e484730c012e9e3c587870e7e2e9c480816901292e9e2ab85c9016202a42d285a7048622342bf856b03f21e342a0850713261bbc37986fb0e5214ac2d485e1091a18343c44ba58aae0b045a58b83074205b405880a90b4a090c495858b04412e8e25a8ba31325279e44e88b313cd2e8e32d85e696eb004c005801516e92e86025804d05f92e7e108837305f122ee45d882c8cdb1fc418788328ac71fd4187883684171fcc1878834838f141c2df86fb0b96239c30e856d0b02158c336852f038e082a472c5bf068a160c2f942c385860ac44f588e4973b27ac04a88e591ca0bea580c18d096e2c024d4c55b13512e6e1c188de973310741e04b9794720b825cac7f9060a20425c9c7f1060a20225c8c049009a090a5c7c21516152e3622585a697170d5c1cc4b898f0e1cfc0b688b1057e1dd41938573170f0a0c2e885e4970b0d8c17c839f04222cc25c1c3651703163c2ff4a858b822a1431e84cd0be9117e2ef87290de6148422f851496032c0427849ed93da0b825bfc3090ef12df62ad8b7b892217224cdc99b0ff12de63fb830f10712dde3f7830f10612da65b48b6b0ff92da61878b6896eb1c04187870496e710d421985fc82db0254496839f02da18025b8c5a70b4a0a445b7c5650b252db6167834905e52dae3f283050ef92da618487e096cf156c0378244969f0e9c1d1846c870b01b41224271832a0e1418a81c504e2185a06bc19306262d3a02ac0d700aa046210cc21905f92d9603a812696c7048c019812696c312d42f14b5f96be1ed4187877296bf0c34188877c96bb2d6c3da83010f612d6e18683030ff92d663dd830d105928e634488950daa1ca451c4b178912151c58b4b57801a005c0fa4b558aa6258610a896114ba17225a9c4bb11bd2d462e589c292cf0c3c1c747a1912622cc16d85b50bc91b7e3d086de82cf059c4b34b4f80ba122c08c41d185160a3c0e84b4d934e177a5a5c363073103260f282cd01920b7a5a4c5cd0ada17825a3c46b0b6e146a552c50915492d16094816902492d0e13a84f509e202840b2861c96830cfc30e4b3f84ee09cc29540cd819a0b7259ec2db0b72147a59dc1dd0c292ce60f28522966306bc5984b378b0e28ca59ac5870a712cce15b897a9663067c04a4b2f83560e82596c4d70bf9258e2c585fd02f217fa3d9c977040616e4295477b89561792141c2830ff61dec3d983050fc5246614b8242904b17342b785e09043064c3068394903318244b147b392321ecc3bd82830ff62094596881f0aae17243f18821058e036c25a88bd0d12124436a898510312cb648c87b3117f155c45f4b2b82f60e7a594c4b509f52c760ee82da94b712bc25c86ac83f707fc0fd861692332c74411877b05061fec185822302121f8c41080db13421a2434386d51142296c40c855109220f2448c8ad308f2005c593c177020d2c7658e8491164e150c4104b278fc60a0c3fd82c70406170c3bd830b1042141c06d89a10d0222ac37d82ef0a5a2c9607683c308fd2c7658e88189647113c2d34b2193f20f9e264847880e3064c24384b509e100de24b844707c20f9c01b8071015202ac5668503094a26ba475c5f511d613c258ec54516392c7e2b681d711352c763bd87e31042122458b4b1b86820cfc18586970cea08c411981e703ae0a8c4d1863d15b60bba4b6c2250e5e178a24fc203068618242e085cb060e0b1c30782250d1e1cbc39d88930bc2178c2f989f9118e233c2078581093e0fb2112c2c7060e1aac3458697044a0e32424c5c10a7a14dc0fc857f1092183a491c3c90aa2272a3bdc96d103215543bd896d1246206258cc4991605) (ReplayFast.packedGroup 6 0x4ac316481d97721ec43a688070a7e1554401880b07662c5c3bc83a10736257c15d8ba706b61f342418af50ae60cb2055c415101e2ee43d88145100e0fd41fe84c5103a1554401880b162e1de424c8123015604a240ec3f507fa13145dc87b1169a1de427b8bb3092e111c40589af03ca0aec4b5881d0f992ece5a6877917721ec44018b1710152d3624c85c8930715cc1d9832c882b203c3a688071662067c4af81b310122ecc0d5877902f612ac24380db082a15ac5a686550dca13d421b8983176e16924c1c0db0aaa155c40187b109ee260a5a6c89d11662d3220ac1b30e9a201c598819f12be06bc20a8bb70b46167c2aa844e882b1d344038b31033e257c20a85a3176f0a4c1cc4bb38c0e2e0c4084bab97661fea40ec687114220720a3c4c10986290a0a2c7e117561f340a38145018e2edc4074bb985820e825dbc4ab0e9a201c4058bb10ff60c741ad8bb592be0e825d9c80b176315cc0f58bae903b202c2b98b17147e200c40e880c975f17444ec88c10bc92eb615d83a097570aec0a383a09753093c13249f7826e0c72055c04907420e6c14280ab13ed2e9e0948123009205d44af4ba58aaa0fa25d1c6410c9e03d25cfc8850686202a5cac5070f621f342a18ad6897312e42f3466783c6075430a41998cce0662381c3350c011bfe28385c10406150c29687030dfe1a5c39b894f929e25da5c9cb930fed2c6e10185c300ba2c6c5ca4b938b92220c2a588870aae1f1c2aa88610a7e2e4c0768ac3101e040458b878e95870c0c0f28507058e170c10182ef0d1e1a4c37886270cd22b0c28f498f8a86141c0f28627114228fc28f856b075e169c1f48297131d2e761e48ad294a7150c5294ae38b822b8a5c9c6451725294e28385c304062684529852c97272e4c23f4b958406170c02e86970cea25dc178896f04660b440f382a30536268a5c9c81b079524f60fc893c969f15ec2bc8a8c968701a408f4aff860a2bfa358c3a50d61231e18188c694eb0c3c35743bb94ea0eea57dc30b15f50ec65a783b08fd30c2c3f4416d96e605b253bca7716852a2e1878a8a9587151456149ef885627ba5c8c54117451d3e195874e83f701140fd47b38b861eca45bc60d116d2156215885491a30c1446846b188561ac2341c3110d052b061958ac0953721d454d4a55861e29523cec7430f3924065d0890096db124c4ad40c986220322038c60d00e10dd61ba8750966715ec59940378aaa00da4d0c30313412ad62e78ab4952f0c4c54b4a7f862629fa4c9c54113252cde2e08b6c878f011c1e3481d8a9a2cda40bc81d102d2c2e0278b0a8797013c1e54b8f871a0e5419c81950c392bde43b801115ed073e0e7821e91a30b1c06d88d105dd2dfe34b85bc96f303b402880c702492dde38686ee96eb094c1904b718e52245232dc65b0bc92dae08687c896d323042f34af790ee006c00c86c494bb121c3068b288a3b183444543238a0e150428e416f864605bc09c4a0186ae0be2358c4cb0d6104460768110855f23f410882af140200d411e4a01812201cc47e48bb93ea28ac04a473f84220da417c417d82fa119a385c7bb06221faa336c0630489158e1cc839b055e2cc229ec4f70fc20c2c3d744f7860a0c443d844758f861fcc181880a88e303544c4443b8a82141c51e43838876065427a42c396922bda086c107041604342ab85c9020e2df410682c307062dd439f438387960ac40828a2b02f21202161cb770f0d04362ab85c9020e0434105820d89ee085452e420b96d22dfc3be410d8aae172424685570b92120c083807d16fa08342cf85a70afe10dc161899b16f222ec105866d0ac6181c1d984b50a82279c35b86e507b2043427a42c38f061e443c7878b0f121e343be85cb0c0e0ecc25a85bf13ce1b9439a84f5070617ca106cb7d0aae172403e8483020e15ac16187830f221e3c3c58789041a1e32161c99b16f222ec105866d0ac608362e583b3096a1504196410b8b96181c2f841078aae172424182c1172201f45be8107091a08345ca82c31726181c2e584b508e21fac3f987e10766170423a85e313ce1ca437287350da2261408580d509ea1e5421b83270b4a0a0c2bf870a88eb1fac4f483a1073211cc19a82930afe2cc42f987950e6a035444e898888e312d418280db1006202c4a18984841b155c2e4848d16fa01f4083848305821e0c3c8878f0eee1e2c3bc87890b82181c2e582c7096a11c4239857f0bc6170439187290e621b442f9898b066a0d243b8820d073111ce2cf85a5082e02c42274471896a0ecc2e58607073e0cd42f189e70e521cd436885f3130a119c2bf82d90b6e167c2b5845e85871fdc182880e820f155c2e4848d0aae0b045c889e90b92041c161847508e2041427b839f05f22dc410880b1012911c61608b9113d20d7c4fa82f5048614f405685a705af2dbc2d242c385fa2e3c24041078aae0b045c889e90b9211cc23888ff05f60bf427b836113ea2dc41de80ad088a02c41fe82450742164c2cf82610af901f603e81070aae17243fb8b79060a2c4c407410780fa041c10588bf16fa155c2e48b7716d222ec5ba866d090622a45cf8b9d0586158c25a83b30a82141c16b856b0b3e169c2bf80ad048a090c0e981f90a3e1bbc37b86fb0daa14ac2d6846685af01f4083820b16fa155c2e488a90ac6141c45d85410766)))) (q (q (ReplayFast.packedGroup 6 0x10c25c2c7c9162e22125b9c5ad0b5e1fbc2188878969f123443f4b318b86217a593c4dd09012c7643d85c310112bd634588ce9583221c2e1880e886312242184abb8b861ec252fc555079528d644085c31015285650987bb0a821f12509c5470a86217a470c19311c20e3a4fac9f314261eb24e1cb2708f10fbe2d4860d13850afe1f782be84d70fbc13541d187de074238bc3ef0e2d27ae1f78a3482570fbc095417187de05c20b3c3ef02cd158e1f7856291770fbc45d48f787de23da4f4c3ef17091d3e1f7874e93c70fbc56049df87de2cc24dec3ef14bd0ac61f782b080230fbc008401987de0062155c3ef0555006e1f7801a936b0fbc4fa48d587de23524afc3ef13d524de1f78936925b0fbc49648d387de234a493c3ef124d0ab61f782ac92030fbc480491987de257a485c3ef121522c61f788b08e2b0fbc38a490787de241a210c3ef084102561f7809483630fbc0d848778ffa170c41b487382f205d423e486f89222e4a3dfc4890f7e22f2435c1dd03dd219e06d830f13191efe46d8430841b1704106880f0b82083443380db091a202424187be841b219c24185bf041a123443d80db110e1efe2d685a910d50836433848d10ce083443384830f7e16b42d487c10f8e181c06d89b490d7181c4da40778ffa01dc3cb48678b7e1efc40d8b030f892166243848910b5210605680b3048520c62d786858d0a0b6a403cb1710691fbe46d88bc8f7f16fc3df8881162e217c3eac4910c891efe18881090a9617242418491091a1d6c441871f10f21e1e25a89e28eb7079418885ad0b5e036c58b82df10c2216c34486d5157514062808b928c0b265428f4501891a21f2202c4f1080a13ca21ac33d071d10ce31586ab05fa0be40768335022e0e4c028891888630ecc4bf442f8386185a212c40511cd037606e82e287ef199c39080d105b90fbe1f78867086210cc246847887df21cc21a842f07de1094418859d0aae1efc43585a305761f540f0854b10de0a5c2b983f7100e14043f743f790d610d421783ef084a20c42ce854b10de141c2d182bb0faa155c3df853f07ee181456b860710ed10961f7842f086a10942ab859c884b21cc3ad87bf084a219c3c387ee884b201c30687ef086a10bc1f7859d0a9621bc2d1829710d621042128433093e207438188768eb71efc43583ef10821d6c212842f086a18143f7859d0aaa21643c388670c1a29a23c3c435085e0fbc2ce855510b221ac2198b170f0e126428184fd035a2852318c05f0c62187240bcb1d0c29180e1a384ce8a6f0654310441f840609421fcc2cf083d0fde21984350c050fbe43583f907de0fdc2be4501860626f21fbc81708620fdc21a8b4f0a0214dc43745018ad6140236fc1e5060608c2280c7ef13be10bc21a8a3f0de61ca41788831057616942aa8859147e1bcc39485cb0a02178430388668d070c0c50845018b9610bc2198a3f03ca1bcc39485e10bca182425588310a0205ec36f86830f0d205e3df8af5056e155c4f4460587ee0fe421983ef086a17442e588170c0a21da301c3630c052d6e15088e68f730c0416383430f712bd61fc83ef0af9290e3568299054218f24f8c30313e1277e5b988768a6f152c29b46df87ee0fe41f781b90356219c25d86de936f1a6c347494783ca251c51f42bf864e0afc4838562930f0b1c18082da916b0e3445a891692e70584089471f81b61e2a20bc8ed113d09ae156857b04d50bc6304895485d322040f287f484a30bc42d782e8841f1a1c44a88a10e5225ca0e8c329002a094438f82ad04a20ca4107841703a21c5a499c7350be51e065ad87e5060e1f822b4c5b90b560baa1bec8ab0e622b8c190c9df0be9098e255815283a30ca40e886be82e30944194831b064205c40e88015082e0ab43c0871683a3094400a84170652021403f801b120e24dc19081710e2a0df40e8829304c615a23c0c251002a0ca40f88781064207440b880948e2f09ac2bd871691231fcc43488471016220424f8834903b0c1c1c688ed118d18b602d89b6883f0d243dc4419912622cc49f82dc81bb03743904417865204dc499439781b2261a1acc0cb10a1067e1ae831a820f0d6418f40778fc2201c03b81af0e9a0e5c48387fb125a20442eb8b3105260a3c14581b3101206ac3bc819f12be211440684170ad6203c30385e10e5e1a2c35781070a79105e2eb88090b46167c40785550aae181c405844f172a021413544158b4a105c2cf439780ee1d34403819f12be0e6203bcbad00ee0b141d0414f83d21c82055c4b51761021e25a846e80ef1d3440380770ff6241c1cb831c80ef0e84403874d082a20442eb841f0f9a02ac14b82c112be1ec41cd817102f2053c03b8039010e1064280880f1012181c405857303c223e21cbc9070266257c1cb441f8e9a201c5da80ab029a05c41cd40ab81561f8220aca350256067c4af41478bea0a042f8414580ae045a095c3a107360b1449640ab882a203c0a284ab0e9a201c5dc80ab103a23143bc80db09ee051c404848702561f3427d86071022234c5d5412b8156051c404880f082a12ac0a2881d118a1de45dc87b105762b6420f87fb157a04ac3038810883f1d34403890700fe052444884a7083e290a095c335082a203c5dc84ab028a2074462877909ee036c3a6880711a624b43fd8af500fe0b2412b81490d02) (ReplayFast.packedGroup 6 0x1db4429887510fe20ec3e48863061a222c3068a59110916162c28aa3114a2ab248dc1470b0a17c2471c73b0e6a1a2c3788b3c91ab039c074871089ef077c2a3830d15ae15cc2dc84f690ef0a7452846f581c2172c34f85bb0de917160ef85c48f33172c30584b50bc61cbc34587230e620b6c17180bd0596038c30986150c7a293c26689d28bdb034413845c5861a25644768a7a82bb057456545a1832618342d48487096a22dc2f688de818b04d406243db87b618022cbc0e1160114ce3ee832b0f510dce1b9871485ef085417b441b878e0f5a1eec44b140d0f6e26f809486f7106c262420d836a068c04a400f801e083429983dd0b2e0dec24c8b4d0372135c570850307b60f2a1bdc00f0b2e12541bd411d823a03f448c839e86f7165c106853307ba17242d08a35163a2b0425a855506f62e9c369855711422aec0f28a3c8b430d8c5d082fb121a0be407e8291012a06d43cc839e8b2f083429983dd11c60d8c49a820d0a66238c1ee8789162608342e4878f096a1e2c2aa8783174e1b4c2ab88a10b2d0f765b988d5092a04042e48ba105f626444da83dd079514ce2e285328aa310dc1ec45338b4208343c58b890aa615443b98a230f0628f437c868b0a66231c3bc45a1841a206c246849509221e242d0878b0f061e3c25a8ba70da6152c45089610b2f1dcc5118a3c8a6b13742fe421d81f60492007c00f0a6a083410e859710ee238c51a825f15820f2c1bd8ae112862c72471c7790b861e322cbc21d041a154c2cb88c50ef9165e10e85530a6a2314491820d0f161e0c3c789430b2e1e222d7c123025203fc1f7c069012908760078b5d1682087455d837b146a28541f7437b9662200a10ecb41001e2d7410e87b5105a0dec41a43ef83ca272210ecb410a6a003c10e87c70f76162c3e18b2d12861f0210ecb5d043a162c596887910b60dee1d9854703ca252210ec37b092a08743068b92843b2d741bd84950b5e2e4c10e829705460a6c1f7872f0d561a2c16d81e5101621a43b0884715e62a8431e43ef8b5217842b5858b0a96167a10ecb5d0b5e0fbc471889505b627d438c858b0a9614e42ff896315ce08740b8837691c71a9c1c6833512350fbe0c688e307dd2d86008801900361b625a0c00f13760dea516c5a90c1a2d824bcc551118916763338b4086f708343bc85c30f1a08343be878b0a9625e21b9c2bd03520dea059c59d0166167a007c535001e28b424a837317821722516c20d0efa1e2c4bc855b17821e0c570878912861e3a4bcc20d0b921e3c24684910f121e0c4a1c5a90c1a12d44a18ba6801f14d400782c38b2e2b844d583ca801f14d410682c312f2003c3be4979945a003e1b9800f07950dce24a8990801f040424a897917420bec1b9895f001e087a516c20d0b5216bc5af87890f1e288c30682db112a12d451642c3841a0b0c3be85c5892a206a161c54b05ca14d42f485250b8a231410685a90b5e1e143bf8b5f0f121e3c3c58a230c1a0b6c46082c2954316bc16e82db0056034455049c9876625262d585af129109c60c1827080d701ac04a45358a6a27225d3c5ad0766121423349c9841a168424a881b11ab27242df85c1101916863c885c10ef114d62d08534807701945b1812511aa00ec11d45a18b422c645d345a1974e1254108c10108fe013c5e0897905f611f4108821502f20f2c1de809505620ff42258b670b26273401e8b990b412f062a9855b07952e9e1068b5516e528f62d58547147914d629a8ba70932172424c89ab176f152c5dac3cb13212e9e1068b73149b123440d48318d0e0ecc5264535906214d4577c49515dd14d624a810112f2172429a847e906308343c487910efa182c4184aef820211fc02783cb12f20bec23e828f02f2087c04a800f802e003c0358aee906308343c4879116be20c25b9c7910b7e1e32418c78f096a288c4184af595ea1cba5a7c5730c492c3e0c087ce94cb004c00580150ed6297438247bf8032004400d801c8f0f10dc2d1475b8032006c00886ea8b2f162c59644f7841e0b6a106c1090eb604341068a650eb60c4458785ad0b5213dc3e487c70f862e845898363121a036c2e489350c020be43e084dd15ce087c0e78487096a22ec0e5871d0ad615cc2c485970f5a299c04082688eb729943df87d507962b8458787bf14ca2d3c3ad848316261e1a3adc75b0b912d3e3ea8b728eb7155c3df8a650faa0f2c57087d5169e1d6a55dcabb0f891d6e43c875b0f812d3e43785ad0b5e036c2438aea8f7f08342d685af110a2d3c5be87bf10c52d3e10687d517092c3e1068109169e2c3c5af4b4f94ca2f0c1e58bb709062ed45a78bc115c22e9c4194bc1891a2f025a7cbb5176e083441d8a5d169d2ed65da8bc389222ede5818a65176e1f541e58ae10faa21bc5e087b50eb620d25e0ca5d16e52efe025804f08fd2ef64af86010bfe137c5ddc58f012921be4378bac976f299410685af111622243e4888510762e1452e88bd0922155443f8687088e263a587c07d133529965328553041a16b4587848d12c22edc454887f15da20425dbc8a911152c3e5878a6496e72dcc42d4bb58b5a16bc44187bf10c12ece58985c894cb2ec41068b85092229925d8c54b17112eb63e38bab10c12e165c2886297572c5c44147878f0e2b025d3c8390f0f036c3c34b958e9e26f2482c993120a)) (q (ReplayFast.packedGroup 6 0x19a42ef89dd0ada15c4358437b8a4a13241e5847886e7086c3b4884f099212541b9888711060dec43083c1879211e21bdc4cd08560c1c1a1860b090a0ecc2a384ad0d4a1a3c35b86e50e6a2b8c30781ff08350dce18383430b2e220a10dc3430c160f0207bc14701ee0c1c1a1860b092a042410d87f7096a27e439d87350d2e0f1c3f387f50fe6075c4bc87ea83af12142a381d684370c1c1a1860b0fee1fcc4fc86ff0e760f0c34b8903083d03de30585d5060e0d0c16382f70fba21c43b4884f09e60a0c0b8803b110603dc443854b04362e74430421b81ee0c1c1a1860b090a0ecc2a3821b095a0f0c352868f0d6e1b9439a8ae30c1e07fc1bd837281ef079418383430c1628442a184050d1e12b407b45d58686089439d89f8895b1214256459783ca0b1c1018a110a86141c347869311261bc433489a10bd627fc31f441b88360dca2c1c4850fd514ee09a8b750031051e01d87970f0212540a384c9007627f426687e1101e12d42e588050ffe1d2c30585e30e5e1aac2f68aa305061a743e681710e0e007c40a83f78c16172c25a85e30e5e1aac551868b0c3a0fdc3cc414780761e040a345378b96182c5cd85cb0c1624ba0a3c03b0fc2203c25a85cb100a1ffc3a5860b0bc61c8c39787310d56051c40581e5102a1e6228ec453138d13ce30585d70bea17b439d44e7840628ea272caaf013d11ee050808d811a19fc152441781c2105c1c744658a0e150c1018977083e0b4c07680f308f6192c1e18adb0a5a22b4108c1e70421106e27384e507260a8c113841a880b150c50885070d1e224c37889a108ca147a07bc3430406150c50885070d1e1a4c34a88ab0d22227437886690dd21a8c39b8a3f0a3e14b429580f70aba0edc35840c581ce031207bc5f50bee16cc2e985d50b0610140c180f689db038444f44eb830614da253c8b9142d0f564f285f2878f010c0228250813f13c404f84ee818b03ec06243c18b9612d44b6437b87aa0f4c11384ed07250dce1c18aaf078e0f541e9822708720e4c58284eb0be90bde33c882a83af0ecc44e8943130a119c0eb81e708a6058e30c864901c903de0ca8621160a28c4277840308cd01ae37d88ab0686080c4bb80f7083e1ecc16882d302c6160c079864b0c9e01ac309421b8a8e12b434787350c1e17dc2bf81f90a7508461dc851e82cb020c0a98149007e129c1bd41258fb20ecc3e940f791561cc44a740af86860cf43fd406b8c820a8c53e406794b618f201dc49500ce00ec17b8495015e019e24a821115de0f0409287c910fe20ec28e88750eda0b943fc81650f560dcc033821b00d603f407b82190d89049624a821115de0f043e4887f1076147443a876d05ca1fe409281650f550f0643f848512b6218a092caef092a049210dc21b0b1a275a1b9c2111149049627981010d9203a40924165896e03840c6830d11f61a943728395071e2374151829b02ca18841aa86e10592271c22884d0837f06fc09340af807602ba108c49504220dca1d6c557123900ee5d0803a85ef01bc5da40af820226440938bc10796240423e808f015e02c41de8245139a0fcc01e83c0807708540808991132e0bdc487803b075913ce07c80e702490dce2cb883310fa18243e0875d1086219424a87f110f22bf457381e5061a18243af875d10ca042409e80990fae0dcc40f819992b21a0444a86990d4e13ca04cc5cb0c120a7448b857311f222d43978347068a1aac1ca809903312bf63f887c110f2079443e8833061a172c304885b0a8e0ecc471810108fa0bec26483350be92b9e3d180cd897e03343978a16819b0c3406645978b2e1ed4577883515ce2db44164ae79072172c3038753105220bc5344597892a2bbc3058101132208641e48ac105f611f419a84c90b2e1f1c3e187bb096a27e41d9848513ce1cd22cbc0c70c16165c3f987eb0fee12d44fc89850daa1ce22cbc0c7061a2b9c43088d5090a165c3d44ae78c1612d44fc84190e69297e52f899095c31b5c4c54ad7861a182c5a8872f019b1aac34580cc8bdb0c3430585ec923f0c340ef891f10551b26080847f04320eb22f6c33d0bd9062e04b871481bb04cc36440cd82fe037416680cc82ff2a8c0bf838f03160e52565c5070a862922560c101024a048c054890093a7002c38a469d8b96182c25a85e30e5e1aac0ef89d3032a1e622f6c2c90d561a2c34e85ed071d2aee274838e94f3132c53c4aad81ce1baa550c5570562090a53dc38f071a027414c819891d703a4073801c833b019407488eb023e067404a48eb80d206a408f45eb8b6217ac2954597896e063430588eb0b66165a528c50707662bf428f49338a1a160431f89328deb12fc37a4a4185fa290417d48fb9126227447d428986360be40e7c289039d065e0a384f109de29bc04fc09f032d28d61c6838f05460662364c19d029113ce2eb82c9086a29c40aa8199067a02741c644058726101427982a30d9101ae024806a941f004c09a8a0f0129287e17f831b0512087a503c18d16a5274e14e8394939303a4380418b8546293a0bfc17f0316187206ec66701b925861a38af081bb037416d49498c3a293c14d83928bdb256412b838d03c617b2256c3b30de222740f284ac927309c41c644ad8a3e250c49c85090a1612b24a1c3b30de2227450f8984924b060c278492383ca0ecc49248a58ff2) (q (ReplayFast.packedGroup 6 0x1c12072c8390fa207ac2b9891701770de4394402d813e12540e3802d090a00fc12f87ea807f12141a1860b013e0c0401f84b5142e0286391872f0e621aac55d89f8807f182c1a181650f522184037855b110600fc1d681f303e2235410e8710807f21c43b4884f06020d0c30587dd054e07ac45589870f7222540fc86a704860a5c1c6402d813e12540e383430c16088c01f87f70b9612d4016818d140e2d4421584cd0e461cbc394872d0e621aac37485f3072213d414b80a104ee10dc3a385570176096423d40bb817601bc5b383e9007a23d205dc4b50da22a4c2e587470f961fac3f98a8513120ecc2b980cf01be0de40ed8612805b027c01f8795092a0394016806f0ab60adc1d6892b03e60e4c380402d807e027c24a879501ca1fcc3f687f7096a172c0e383430c1604240b187eb05060ecc1678a17005a279c55a87230e5214dc37287350d321b4426685f312a20c5c13d85610c161d1c3f5838307622a1405d8a9e82c703140b8870100cb01940f983ac81cb027c3fb84b5038e0d0c3058109142e00b439187290a6e22ac36884c901ca2a4c03787490e8e1fcc23e80ed01fe2a840fc82f305a60b42072c7cb0fee12d43058109142e1ca425a86d115261d1c3f587f3076626142b9846706f2114c01581db02c500b630584b5142e1cb437483730e521b4454983430b961c8c39885f3069e1cbc35588ab078e206410d827701ca18f42dd8adb135a00b4233403f892a071c1a1860b0602059401f85cb096a285c07b872282cb063414a403f813e12540e3825f11061ea43b588710ed2213c18082c70c16042443083b301e600fc14180bf0d021a8c3668987004e0b74579843501160774063817b032a184c2d7826f0c7900fe3b580c502e223543888065010607cc0b28b45007e06a404a83ab055210744bd40f390e21da442783010686182c3ee82a703d622ac4c380f315c5071e305809f0076203c25a87e1142e1ca436881c70f2e202c4c58252838f00ec04f87e1038e1214129c25f1005071e01d809f101e12d43058a170e461ca439686e9038e1f341be806f075a094c1c9c0e704390df601d809f0c1612d450b87230e521cb437481c70f9a1b440a3872f0d161cc440588050ffe1d2c40183b3130a0e0c23380e30b760df426489f90a6e205c527437d8e9a27f423e847904a603fc1e5821307de0eb20e3c60b096a0dcc398880b0b9620143ff874b044607ac2b98379075e0edc1d988030ab627344d883e5086e0f0c406872509ea23942658195038d0de637986d11496119a044c0e3011108e618082c70686182c08483790506175c11c42958602105a11cc0bf0d021a8c12b8435071a031c0bd82970252048c024823901da16bc335868f0d221a6c39b83150be6091c14a40f38d12225436a86a7011603ca072c2eb01ca0bb2168c5bb05a211a423383b902c502fe2eb82c7068622ac34c873115c60c5c1a685f5017e128441f42a78d021a8c44f8af301a20a9a1bdc5b303f50dce266892486a3175c21a893912b109fe07183b9004e236c23740f3871a2bcc150829913c203ca102c0d10a39022604480f3040a278210dc1950726028427a402781c6009a072c34f01ca11a42d9821b0be6193c13f864081cb0d3c05c80f30c96193c323864101ca09fc01683d48117034455840898c3e1864309864f01e6022c0448aaf150a174c518434f885a10ac2fb42a786021a04351889f130e0e3407181d905420a6430b425383e607c4383425185522ea204fc09f00761fc443e85cb106618243e08809060e0d0c4218865044a127c163872f0e760bdc1788a170be6157420784b10c221c242bb8aa9103907fe33a806a83f722ac39883210cd5075e1298010827f213c2e58a6a81ef0d0c1be409f81ee027c3038838813f03dc3f280f700761ff416388390b962d7434f879b03ae0d2440987b5096a09440b88259069e0d443a98829105e125408480c50e0a007c41a81e503fe20dc2a58b9d105a12142a383b3095a027c33786b709920a9c23c83c307a618b44f781fb0ada034409f42a7845e08c402d82a6813f121425686e5013d07fe16382030a8607fc34786fd05de2c944ee41ff8a86141c0f282c711261bc40ff863e84a320e43e88af50bc507fe4ff89a083af03dc24a803b0fca20e425a85cb0c0e1ed43fe8753105220bc08482c716ba075c26484cb03fe20d40f2825111261bc445989a10bbe03440718571154a18fc4ff84790a8e0f2441642518d1e254c33541ff906e165c41a41d78c0e172c163869f096a1d4c41789f90e761ce434b86e90cd6284430780ed106e07fc35e882d090a139207bc03b01ee04243e387af096a172c3d883430c162d742f187230e5e1ca445587310d561b4457187b913f217cc1c7896104fe065427481d68437114c07941d78e861ef430e864d01e6051e068885081ef03dc0a383070686063430584b7082e129c3fb414781ee00ec40287ff0e96203c56b87e081ef03dc0a3879504361ea207bc14701ee12541b9837b0fee132408487470fce1fd43f981d707821faa0ebc4b50b960c1c1a1860b090a075c34786e5070609442ef87290da21bcc5684251899a132c215856d0ae2215436381ff0ca20bac12882d301e50dee26684c9060e0d0c30581090fee172c25a87470fce0dec1e687f30a86119434786931166) (ReplayFast.packedGroup 6 0xbc19a8343101e00143e385570e7e1b0c17d80ed10ce195432b88930d4e25ac1ca8a2b0206074c14b80950cda1c42002c34706860c3c52e88710ed2121c30580db000a1ea425b88fb0d4a19540bf803b10cd00161878a5d01b6182c0c988770fba0d141a3834314aa0a0c4388769109e121c19480890546293c310864d00c626fc16e805300ba08a411686810d12225432c86d50dd21a9c433800502be01bc1db845b14622c1438d4005890e0eec00280f481130c3c52e88f1061e29741a1880f0c16064c52a828303160c3c52e8343101e0d141a383350c16064c52a828302e221c43b4884f090e036c527864d0d76018c16f88ed0111018e3b4884f00c6220a044c6210446036c18782df0d021a2434386590dd2189c43380d701da0bfc0fc822f032a01bc2598a31160a142404480f4832b03b42a48525143d04c602981188113114c386406381b616ec39080530772046428b897e807f00b43c4878f007e0cd41a18347068a1de40448557021a2e84031833d0505018e361873d0efe1e1439f82fb1456040c04a82b10e1e025c03188d70f31022630584b5142e1cbc355873d0efe1e143b98b5f102a04c201fc60b096a285c39686e90e521b4439786ab0e461cc42e5873d0efe1e144fc85f3099a0654111810d007e0e340a3821b04ee1e6431e863b0cfa022415241958c1612d450b87230e6227e4266872d0dd21cbc355873d0efe1e143b98b5f154600fc10d8130829f224c20c82dd09622a0a098c79903c60fda04ec8bd029e25aa01dc64d096e04c2017c193090e036c187860b12ce2a2c35186a50d4e16d42dd82c705960b343988893113a195c2fa897f12d6027401d898d099a00bc2044165876e11ba0b1c553042a08f209fc10d16bd04c607a80c9859a081205fc957099d02761d383a312fe1dfa037c48701b6064c30583731292193403786d706b2244407a86890cb2219a037c68b0c56032407a88668077010c433873c805b00b43fc802d111621fc25a883b0c1a00ec408887510a61db4163830100de1a9444988b30832261c2f185e701c603442e685cf110a03cc463886a80df00b443f809d090a218c241803b102220ec180888b0ede21d4429876d017e1cbc3458987113e074c06380d1027e1f245b3806f168a0ac205fc87f102220ec180860d15e612d443a88530eda24542f185e7104e17342e781310fbe22142b889c5052e02fc2aa87c916ce01bc0f981f104862c443628221018a03ec0488093037d0276016888b10fe12d441d860d007620440b1809d0d4a224c45989e70c46261a04ec301058e12d413f82050c1a21d4429876d15e60594391872f0e5a22ac34586e9130e227c0ee809d0c2a0cfc30e819514ee0e520b2c3010c1a2bcc16384b504fe081443a88530eda2d242f185e70b66173c2b889c70a261b1c4e280c70c3e07744c3894b0d120ebc1d986e910c6126c05f87c9139a01bc21b89cf025102fe15180be82c700b4442413f8602183457988150b3a0892098c60d15e612d42f388250aea290c4e240f3919615cc5b4409d805619ac05c809c817f0a6c54d408b81a22ba4045409f9212261a04ec301071a0e3c307809d04e610ba016c02d0fe2027c016803b101220cc43e85cb0c120d0c3ae884310ca088c0848301092a03cc05f887b0aa621e44248301058e172c304875d1086219407b8ab30d021b3439180e50766009e4c388cb004e0bc45a4808b156a21aa079c301058e172c30483430eba210c432822308a2114c0fd88790d021c8c48b8b49004e261c43582f0817f0c0430485cb058e1a7c1a1893301e61a043518723130e227c05f82f1142e00ac06884b1097a07bc4c081c30b7a1a5c3dc40f3858e0d0c45587310e1a1ee429385f281cb1a04391889f08c6285a05fc343071e29ec0ab8a6f0e262b8a050c8cb1182245a044c1e903b2184a01fc60b014100b6016803f0fca125404f803b0ffa042412f8839106a181c25a8a170e5a1ba439486d10e461cc445585cb0ea620bc41684850766262c072879b032e0ca4264847d08f2204c0768bc107960d2459b8065927a17ca01fc03f04be027a01fc60b00ca0d0c01f809f092a1fdc2e584b5142e1c8c39488ab0e621b444fc85f3099215fc2ab858308fa11e43f587f301da0f2c1d9853908ce07e42dd82f2807f00b40328301058e0d0c305803b0212125401f80bf0b9612d450b82050e461cbc39688ab0e6204fc1bd86ab0dd21ee4571897514da271c579821b011102fe24a809f00ca00fc305834302ca0c04163803b0212213c3b4887110c21ea444183b301e60ca41418239017e1a0435186cd056e261c44f8027086a022c0e980c702f60d4411e89b70ea9019601d880f1006121424a837d0fc100b601687e5005a027c032848504be20b2032c09f005a00ec3fe82c7107212d4303883500ca038451c8b51172e14c439481d30fa21b444c5882d00de0eb2032c02d013e00ec3fe8495106a0b1c41c84b50b96181c3cd8065105a01bc2ad8b11106e141c09882b7075a24ac0f983930e0904c641c87d103d615cc22f8b9680cb00b43cd809f00761ff424a8835058e20e425a85cb0c0e20a441783b301ca01940b18813069224544f38ab50e461ca439a86990da21bcc2f9834d12a20c5c0a38467130a158409885b706f60b6432f85210ae2186a0b1c0c502e2))))) (q (q (q (ReplayFast.packedGroup 6 0x186c2f986dd0c05062e2a585250b961824021813109c62d3439e877f0f0a288c3c580cd033202642a383b30ee20a0c3ba8ad511c606c40e883290ae215b425885850be60cd45868ae5012e274c38740af8052172c304813100860e041e5818b093207ec44881e5142a0ecc27b88e314da02bc23c41fb808600a40c584991769062e3c68545031502be26485d513f21ffc05741b18b961a142f185b90e521bcc28f40af83ca18241a180af101a1d2c3e68507019a147c3cb86f3035a031419481710e521c1c50b808301d2098a0c5c5cb0c1204c43c68a230f16141c1d9851f0df21bcc345872905b60b8c50b85bb08c61e143bf873d14461e2c2a383b312462b5455a80e301a215c42b68aa50d82147c3908b7680531ebc014806b949a010a014c043135600a2019c38f006605ec2608acc8067111c24b8555071a0e3c14b817b135e2b32014c3cb00d61824021813100521fd43f387470fda1fcc3f587e10a862c6c1a1873b13f212341f34029879601ac01487eb0c121fcc3fa81c70f9604c402987950fda1d1c3a487e7008612344b281fb05060ca40b8818b14820da41b5810303620254156890b0e02113401941fb8c1212241d98ab50a8604c40fd805d0c121a8c35a8723152e29cc55183d9142e2d2421241fb8c121cc45904033816a00cc38b8319029100a61e5860900860cd419e82830fea1d1c3f687f30fd6071c3e5848d12ca062c014879483171d245138329109a1104261808509fa141426c81b1049e09aa014c4890c1200a2035c04303e207ec0c587f50fce1d1c3f687e10fe604c4304854300d6172c02184e3071e2a8c0ff88d902b628d44fc81570e761a5c20f41ff8e4607fc39741fb8686010c3f0818b03e31ddc0f4c4991035062e02189ab00860f2c0c5877683c706045484029830e12fc0148ac883b7175440241bf826a06fc0a641d580ba08ca0a7c8c105c50306060802f123e22f44b582cb03c606544b38aa3152e2c3a060c5cb0262010c2718345068e04bc25e84b101820a8c5278b0d0c42160428686e103aa036c2e581da818304c409784b1097a0d1c1a285cb0182053c0c78a4f161a188428686e103d207560f181d50cce1c843e7845315f107a606d85cb0262010c27181db85c61a0439884cf0be1053e098812f09620d1c06d85cb0086138c1ca89210d461a940f18731112617c445e87210db6133a060c12f097a16042f780c0825f036c2e585e308321cbc352868b152e22f4540896a81830d1c1a2833d01b603342e5814f031e2c3431e84b108a219742f187230e5e128c345812f018222f20a7c39512421a940f1814e837f1304261853a82b72a8c1c7815b146901ae35186a70ce201aa029c18700a5065e2ac82b1070a0252098c13101130c4c1878109011104c60df81970261071e48b85730e521bcc4c941bf821a04c60988381027f2d743c087ae826304fc09881979632010a09fc1310086126440d813e8283039c4e4413f8086065c1c08141027d065e09883cd0796010c0c5c4991321058e1d283a90a5104c61c0813082bf12c42f1414193562d6209fc9ab0fd504c609f8776808717a41c0800500861fc2032c8ab0e6201941fc406f89222e92021c3810bd200143fb83810bd200b400287770b9602ec45b83810bd200b400280bb0eee01bc0e98335067a0d0c3f187e105f6010c3d7873f0d86155c3a48a2b02060ac404a866d0e01010e1a18347068a1fb402140bb81761dda021c487032612d43058a170e5e1ca4355862b0da22a5c41083590452010c08b406f8bd20e04002806e8087010c5d140d981b204c2037c02d0eee01bc05dc313011304343d7406f81120cf414183430fc20d141a383350fee12d42e5802d0eee182c05d873f0282064c24387ed0fce1d1c3a4860b1456025404b806e81771fdc25a85cb0c1602ec0a0cab90dc902ee3d787f7096a182c50b872f01761aac54b40bb890e064c3058345068e1fb43f3874700dd022601687f70b9622dc3bb406f8fe6188436584b50b9629e427a806f11ce10f42b6807b876602ec2ef406f8ae22754201840706f100a606a83130caa195c331889d0d4e05042378395071e2a8c54b8029081a0a7403d406380b608d2002c02d000a1df44198487027e20e43038b28807f09f4295403b904a2d6a002c03f000a21f4304803b066a0d0c19e88090506018c0e9806f0f8202240bf87d681130bec07680db061e0eb402880890f46291425f810f08321952044c329144e2ccc4fb87be80c70d0c40483350c12036c187896b0d121964031818f1242026c543810e80c7182444a8729142e12c4178840f068a0d1c54c8b4910f100ee2e586090ebe1d74421886501b60c3c03180890f82057c53a896b113e0a0c0e9880903161f5c15b816310f606544b3838d031e060404688e50e6a22cc178856b007506562e586090d461a9439888b3083217cc17884b1097a16041f681ed029d062e187815f12d605fe0f5887882bf172c304830f0d02225439886a70e5217cc4b3838d05e2285c13b818f0302103c2ae84b115310226187875d10862194017896b00df079443c40638c121e8c5228053897e129a01dc715057a1d12017c5cb0c120c3c34088950e621a9c39485f312ce2a8c54b82f1142e060431e840f0aba12c43564005807e0c3c016860b14ba064c5328a550506) (ReplayFast.packedGroup 6 0xcd42ff858b0b1218045de887b09ba1efc11387c104de036410d81df12d61a1c4508273959621e206cc445057a0362137c55504bf07ec42d42278aae13842e4420b821206fc11987f1096a121c30681930e92009419a86010bfe2ef426484dd09be1624426820b0ba2237a105c445066a00942ff858b0fea025c2bf8601099208cc3f882e500e21b9445986ed0c561aac37186fb096a121c30681930e8e1fb43a480271042237c51685e7052e09d42d8856b06aa094c2d381610f5e14fc08b82270a5505660ac8972837f01f40df40258466098c1a0833f070204241058335004a16cc2e685cf04be18342ed86010bfe1fc43af858f01b600a434486d509be11b443c8095076e09ba12fc5cf0b9a18042ff85890b1e097c05f875f09ba137c3df8095080209be04b8a9884bf13243a487ed0e8e1f9c3f88487096a01c437288b313ce137c2f3809508162822012c23304c60d0419f83810212082c19a825f0c1a0e2430085ff0fe21d7c2bf858f0b1621ec26f8095012e009424184890c8a216a012c75d10ca188435980290d12196434086fb058e036c00789b902260b9c077826b0b6e143c012876284d714bc29583d10789098e3f080bf1011097e1198335067e0d0413187f1090e097a131c1090702082c05f802910ca1d7c421875d112a1ca430085ff0b1e137c04a8097043221e212fc7f1032612d440088de84a70ac411cc5570b4d08ce19a8934845b18042ff84db1775081e1588206845312a4474422589221554209421d897a15d42f3421b926a1f5a10cc15f1692239c25e85710bcd083e459815f113a178c2f389e715261734205861a82bf173c0af41998332147a103c06d016905060a081990a3e2c7c28d420585922be412b41ff82e21baa0ecc6150e42076416d414189622a7205dc2eb05da082410389a2813b259c1c68181031e0a6401d861d0e5e1a2c04e40278176009a044c1e51339009e0a08027001e0222060c7db02e20304375414f81ee034c0a7408981121fc43fb85a1004d02ee4d580ba83f721e458b87f083e3266417141ef895e076e2ba856f0d8d01962e08064800b003c00240d98af6169a06bca6b0d01032e39888ab0bae0c842a740bb83b6050408481ef01961fcc3fb87eb0fe2009c3048489076612d40c980bb0b5a16fc2e084670aae1fd43f086d7042a10ca065c1ef0282009c2d585ad037e1d1c3f387ed0fe61fdc3f587af0fe2182402e84890766151c25a8193174e05f436b86d30da210e431588a10dce035c06c8a3d0a3629e40658b1e83df009c2df8a4d0fe9018e151806283d3231c0f1c7330d0505060a081db801e009a023c50716fe25da022c047008a14b20a0c0270b8216fc2d687770fc21fd43fb8101092a07c4304821913221fc41e48ac108fa1fac063814109921214580879483a315c428d41c78e6626820dfc313061e1eba01dc299007506c62a08a50821f170c08741a1801e14620cec30d05ed06661d48aa4832b0ca4507418b801e1d02098c329037d022e166808a825f002c0ce410f8a86139a07bc60716a103d62a28ac281cb003c46840cd801e2bfa060c3290a7502fe1878a5c815f06d45a14099801e183a035c48f1431014e2db846c8097012c08280948087061c06a811280670b241414027808622fc0134029858e22f2013c043135600cc0138029175a1e3a019c0270fed00be27185008053009c02184991725009e0218029005e009c084806b006e0f2402186090b96026403587c3088e155406d87bd0f6e1d0c09887c5015e014c3c980330d4a224c459896b122e0652057c2e50b9618242f48335067a0d141a38283015e1cbc46c8955122e1e4c2b587ad144e0a1a057c0db0f7a1edc3a186ab0d1618ac45e896b05960b340f687210c261e740f1864b072a03d404d810e8133036c09880430f62227c340848d01ed01ae09886090f76122427d84b1097a036c3de87b70e86172c02184e30f860ecc53086550e6a01ac29280990bf222543948b490c36246c36e80be8133182436b86d10d161ca445e896b12aa245c5a482cb059a07b40f7406b8f7604c43e183b314c21cd43528609091213ec25586f50f261ef43a185cb00861f141e581c711ca1eb4246896500d6259c1c68181031e0232035c335067a0a0c1948a2714ce15ec2208085084614141df81a1001600f4156897a804f00bc014804313561f0c3dd80430ee612643de87b70e86172c3048131076601ac3d882c701ee1a04366872301ca009a035c0430ee612645db8b4c805f010c4d58029013201ac3048131015e215c41e875710be21740f28a150a0e03044b58687005e228409784610a3d0306098860909f612c425e80db03ca28544b58689005e083c32c86d5068a0d1c2b68a7f14ad02be0608b1710d202ba060c05d1096151436740af81b6182409888810ec2030204cc0290c12010c09884e3015e1e0c42b883d0eae217406681e50f3e02640cc87d3050607a40b88329035a20f442b885f093e200c49d8665174229041568095121603e422683ff02b7018405a40af8052172c3048131008602bc292818b091a06c40ad87ff108e03dc34088c68363182421581da82b7172c30481310086138c2f481b110161d845cf85d501ee0334351815a8363172c30481310086138c0f2854707662b5447181b10ae215b425885851236)) (q (ReplayFast.packedGroup 6 0x90c16c89b505ea02bc0978aac85b30b4408e883685a70b4441b876700d226d408e42d1803e1e341688b150f890b4600f878d1376217c443860d0fea21b44258765061a296444040c18c1a12d427789e70dc902163ed83290ece020c03f8085018224dc4fb415b857a056a0c2c5d70d19024e0488093037905160c281448597135c16542cd894a131a165c503089a24b42cc839e85870acc1cc42a98af215ec3ad82a789ba1802152c02711110a6e30684b501e509fe0e987c504fe1fd44408b6703d60adc3ed427f803e1e320f7c5e303de178210ec94508e5057e412821d02be1b0209dc4a9027509ee00782c90bae1c3207dc0fb08fd070e0e18aca84df0e841cc81b5120d07de5b18b64823b28a42e4811d05f5027604e81c38ae6196a066c30303ed02e620a84730b4a0e7c50d844e80570e641d0820d052611ca004c0cd00560d242a783f912a217cc05c81c3001109060808930847f141c1d985470c0a25ba105c58b159d082630380a0800b08242ab85c909061f5424a848d105a1df4419883510721f9406d83b3096a00144c288a90da620dc32188a10a82141c4c9851f0ad615cc12788ef00a2082a104c23f041220dc4168241106908fe11f87b484131ed42a582088483141c1d987b50a8e1f940078b1703ca1df428f8193092a1be43fe813f04060902131c07d16bd093e0e981eb11de0912120c2c70d161a5c33a899f05de2de4118423f8aaa082610487e483ab15140ea420f8ba2260a105c5510b4d08262e48b7b105a1254403877c840f0ca40b981a913a2036403f84c5026e05220b9c937004a18040b9831c840b1b5c345889e813307e42ff8335013107de4d086871142189c2a381e50a0e294c4b783cf0a3d06fe48482e0800b001441d4193892a17242a58a5e831b112c2d241878482090c15b81f68303077c1638303040619cc16d407b8ae601ea083c32913be093c0834151831a0e520a6c4871651044e013801f0f2103361a5831504f617ca05fc3f307fa15f204ec547149102363038a68811306dc106802c80e3079411a406f8af20042036c9151182095a02cc57303d60c8a021c1ed167500ee0a880a5029900de3ea8860805f15fc087401f804e042400f8059003e009c017887f004e222c05f87f8805f007c01380370ff1007e0df801e804b025449b8b80803f007c012802f0fee2e4c06d887d1106120c2e38491032621844548bab0766221c3e38a610a0e150435286550716046414b8051048a074c56f401f804a0b0c1658bb1003e180401d860d0fe2210c432887b001e036c283805501da062c404836d00da0a0c2b885d914ea0b2410286810d12114422986990cb2081c0128043041e044a02ac47d1616120201dc01f0c022ec4165802500760a9c038809d06da210c432887b001e036c4b382830a0e01b40c381810ba229d416482050ae21a0422884530d32198200fcbb10596137c02a860d0fe21d7c43d801f10122ef4036856b0ae61f5c156806f0f8209dc1378b8c80df155c11385fb0b3d01b606d806d0f8228fc451808880db155c11385c906da1244141829b10b5007e1658bb100aa183443d85070fe2003c3af875d10ca210c26f802500520b1c0f48681112a1f0445587290aae0ac40468859019a063c04a809708960a5403680bb00de007c5cc418f8b1e17fc2cf836f0ad62e1a066c5db08aa1c32046c0290d0e228434088ab058e141c0078025011a063c05d81ed077209fc2ee8520811b009401486811156026410481f9112a1a9c34388a103d2033407882c70a0e036c00789b90716014404d823f017602340e983b90ae6148202ac4dd09be0b2c01d82a700e21d7c43d8bbd013a015427d82078906191442c409d8d4a224c3788a750552082a02ac4bf0f4612f425880970eba2194421802512ce0e3404e817b03020a5c3eb807f00aa081c2aa844b01b228143df42078a0e003c3ae886504ee216c11183b3011a298437e8b3e80ab1d7c2a0854310b61f04225820680770094152826300aa02fc0f48029108621943ae8681112a22ac35387290132082401d42cb90f202fc3f942a986da0a0a153c0bf00e1015643d880d00aa221a152c7e10fe201543fb429b9326228c53a4295889625f213bc87910b62c5c3e0416589660592135c2c705921fea119c06d07c508162e8820480e300943f881930c1a22dc1c785d10d520a0c374836d100201c2077c0ef154e1d6a02ac60d090e009402a84270856238201dc025071e0e340c0818f00760232107c1810cc10156012802700a903be2618a8880ab064c25a88b7071e16d42d485cf0d461a9435488ab041e1ba417686dd00e203c4268403b843a057c01d4025804e009402a888a80b30c4c5b54055866a009402a880f09c22e4a02ac025066a09dc2438233061e00a43448659066a009413b886705ce03bc16389bf03261b5434086fb06820cfc438876901b6003c5318b930e0617fc24884dd0afe16242c58861151a221c02a80590802260431086b304d50a1e228846884ef24d443e42338fee009601380250ff202fc43f8381133600de24680db004e04244428b030f922e140448447006e15541e48687131e222210dc3b3149610c20dfc109037d082e05f875f0bfe162c2c48601177a089c43d84dd0f821efc13780d904e6086a012c233004a082c05f875f061e) (q (ReplayFast.packedGroup 6 0x13400a8013001601243878495177d012600a801300161a8402780490e021b6458b822507fd06be29281ae8143149405040af8a4a02ba031c20b00c50156292805480cb019403142af9036018a144c52505110aa62928a14854b0f7403141cf8a4a073a146c84500c50a1e454806284ff2d5403142618a4a2c2a12aca3300c5094659a8062848f258c031422d95a6018a113cab300c5088650e8062843f276c03142138426018a10ac9cb00c507fe35e806283eb0f2403141f38b1a018a0ebc58700c506b610a80628333149421041878aa6018a0aac54d00c5054e292821e829f149411041318a72018a097c58b00c5048e292859281df14941e54089911a018a042c54b00c501360268049002a002c2ab8186810312c4143406b80ba28ba031c12f011221ec24788810fea01ac07087a7018e018c41b81b9001e1d9c09182cb1606047c0c980ed11121f14411880d04d60d2418188c70e660bb2035c12f00c620dc044887b09321fd40dc8767160626ec3e283cb032601ac406891908fe0c0c1cf80ed066a062a031c8810fea04bc044887b010a04bc044887b02622c6442f80ef110e020441185d10fea0b24436884b0eca1f1450a88c905d21a0434388950d32189c353872902aa29c403182188263022443d812f110e1fd4077808110461744164869f0f4e06b40a78959159a22542558b7081df02044118887025e022443d87f50c12222458c87c511921a2434386d5114226ac3e282e90fea04bc044887b10da1d9442f8a150766147c59c85b70bba15c423680e301a203840cc87a7093a06b426b80ee810b0c3458c87c481030a94097808910f62c64044887b025e02040d687f5110e1d9c3e2830d11020ba424c89bb142a021404684ab0eb224dc116408d8ae618944d988ce810b022443d812f035a1d9c3ed8085065202340b8814901ba04c40a98137055a1bac26181d70e2d02060f9838101020ccc097808910f61d9c013849911120dc449b808910f604bc0db8767055a11340ff8759140a17ec26a8a210eb507ce044887b004e24d444440818fea04bc0138889110e1e9c25f80810fb6022443d81f306da203418084ed16321f1444082e91376284c5a741f38bfe18040f9828d063507ce00b8229063902060f98081025e022443d8767004e222449b8499036e110c28185fb14190206097808910f61d9c01388890d7e2c642bd8441045a0af40db8081016a09b403081f483ff06dc4ae41f3804e2224044887b025e12643b38173036e11343ac82cd065d06be1498592825f04bc3e28089117e21ea097c12f011226ac43d419f890a0cb20c7ca39113d059e25a8914829f0ba413f40f783e60942033c33b0672019c48a40b980861b02055c3a107360ae4483408d81ce03a40ff4089910e02343d380ab10461fd444080890f8a079407b80b910be03844c588db13b103de05588230ba202343d384bb0fea0b2444080890f8a079416888370ece0b6c34488950daa1ca407b85e5111215ac2b987db0576262c42f85550b4e063c2258092811b221c3fa80ab10460b2444080890f8a079416888370ece174425a808d05b6225439489150bca181c2b988890fb60aec19589ea811b12d405588230ba21fd404487c511020b4441b886d10961d9c3b283030172203442f8a15090a02344c1888913c61f6a055c2d1106e1d9c08f80aa825f217c44087f5162e1e3208fc327023e06bc4ef89070585047e1cd83a1058a241a055c2d1106e1e9c0558325110e047c3ed40b981721fd208fc8810ae612ec3fa80890f8a07943ea8a151366189407082e081730c444dd878c81571e9c05587f505a220dc15d87db0ece24641ad82b3052e220404487c503ca0e6c0b3820d02d20c7c3c682fb048e034c40689a10d0e19ec12e8573110d02ae3d387f5110202243e281e505a220dc3b380ab11122e2c137880d0f1a0c0c0a7888681570224168883706ba0e743b38173033e0c745c185ff0c0202942b38229002e2d5c12a82a904d9028616085570b922ee41cc80a102d624b44838095051e0a4c55085a507be02e2044c557118a155c2e48491021a1e343fa8089101a0b1c440885f110e12d406d87ef1309028604888ae812724b41ed40898aae0b4441b82c101260e7c1af8a3709c6028416b84e305a2220404488370582024c51b839f074202843fa835710461d9c4da878d015a091413087db110e036c05540a1906e0d841af8767136a0b042d3859f1082164c17a83fd077a0152049c08901420b4441b82c109c61d9c08f80930aae11cc097809506ea164c1fa8565164504be41b82c108e6047c04980b10b4e159408e8592823f1d9c4ef8557055d028616888370142222408ec363044d02861688837058217a408e811f0142221a08fc2d1073e20da050c0890bd2047c08e84e301421d440de40a18c0e0b4441b80890fea22043b382bf0e9e208c3ed82c9021a028208fc2d1106e0b04057c44b01221564057411d8ab20b4441b82c10ece26d41af844b015f16945b7829481130b4441b87f5001e1d9c08e8363136a0d7c0448069015e217c4a082f50926049a057c557015e1e9c3fa82d1106e04741ab882305921d9c4da8069001e0d8c1af808905822204127824305ea047c06382e10d121b544c5411d85a220dc2ab811c815f155c168883705821d9c16988fd1256) (ReplayFast.packedGroup 6 0x7d6223801c838f136400e41b589b600720d9c4d50039061e26b801c82ff110400e415589860072085c4990039041e0d9801c81570acc5c182d680e70554248810680cb042c3c280730f7a21a403285c910e22c5c05588570287125c00e406580ca0212085c06501ef021446240d38d0222ac04cc085025e0264098407390e201940c380730f0a21a42e480ab0173123400e40ab81b61724032842b085a003c25a8b7b10ae261436682870e62042c43a407380e601960558065162a1ef2032c0b910ae151400788690a0e01940f283b3122502e64dd80ab817200743c28429084e003c05587bd0faa215c245854500ba0f5c35a86fb00ca21a2055c55701562dec42b40ab803a122c00780ab10d102e63c2800f10d202e43de89a910ae122405540b9962e26ac42b40ab885a10a421385070a820ecc58340658a0e1504214842d0a51018e1a48064805b02e41f6402b864a02aa00ec0f701a61e8c00e817f0fe2003c0a1802d0056207c19481b500c60db414441b590f2034c3d180f702fe00ac40f817111d61fc40078143005a20cc084801d0f8221943ae880901360214103409b918e1a1c31386811156079428380a10a86026c04f40a18a0e07942a283b3013d00ae01587f1014200743e089bb10b621e42a2850703ca20c446441438f4605fc12c82bb158e2cba015c17f04b202140a182bb158e26ec01541438fe2003c0168135810a0a1c2e440f781a61e8c00e8789003e20cc07b8085026a1fc416b827703e6095209ac0f702fe09640698789003e20cc56382bb014200743e082d30fe20e7440480db066a21e40e3821e81ef05fc12c80d30f12007c4198ac70f461fc417980db043a202407b811f103d03de3f8801d0f82080c0bf82bb0142095c34088ab0d060fe419a887f15b2086c16b40d38fe2034c3c4821d01ed041e0fa8017845a005c00a40f781a61e2400e8b7b04ed034e0c9880901c200743e084951376172442d8085019a21e2050c01d0f821fc418183111012064c3c44073830e231200ecb15021a00742418b02803b2df442d88790fe201cc40f801d0f4621f425f80e1076611bc46d825680ff2e0c04940738fe201cc0da883302fe0c9415a8b8a80e701cc00e87a3001e06d4419817f064a0ad440482c700fe1e24069889f0d0222ac050808f01520e6419a82eb03f20bc2050c1b5106605fc19282b503320e6203fc1b5106605fc19282b504dd01ce0da883302fe0c945dc401d82fe06d441982b5065601cc40f83a102fe05c419582d7020e04d40a180f7003901ce0bf81b510660cac17381b5106605fc19582df10120b3c15a83350fe2003c03981d312b21a0445582eb03f20e8416b829301420a32039c1ff036a20cc0bf832b03f60ad4132808300fe0e8416b828f047a08ec2ad807283ff06d4419817f06560ad414582d7074107ee0bf81b510660cac15a8b2e80130b242e8800f122a01b4342872311561a643988008836b007c58a878882ff05fc3f8412b82560e640da82b882ff05fc0fd8193101105fe0fd87d710121e240ff849110fa21e42b9817f0f12216c12f87c1021a09fc56e8322843b155c2aa827683ff17242ab855504be1f020fdc7d703fe21f410e87c113e21a1c45081fb04e602120fdc8c503f5089e07084bf138d087658a81fb90f20b1c3c4830510fa232c34388a1066a15cc0f5821d0f822b2c44a872905ca07ec00f827710661244142887f0692172c40f88f30f460c9c1138ae500290876182887d003e155c41982c10b920e7c241817b01b6004c0f887a30922014410e82d683ff07fc182878906062c543e0421b8b1e14d42c8858f082a1efa0ffc7d7058e0b0c1558687114221f443c857303d60bbc0ff832316fa216a0ffc87903d621f42b982c7001e0bb4155868711421a2436a80ed030e23143c481ff0436216a10fc2c7043e1e22177c7d7058621e416382ab0d0e228443e87c11596021417788c50f110bbe3e082c7043f087c12f42c3858e1f5c34788930557232c43c4285825e17fa13ac11f0505075e25f81c283ab12fc4c141ad825e17f20c8c1d70b3d05e61068126816717fc2fe859f016605e415e828505860dda044c1ad01120bf40288a4681370ee404d405f80be01e431a862e82c30ae430040f18a8a080c02e82c70622003c02689b90d021a1c0c886fb0c4e2bec59f81d48137080c18182c7001e0bbc341816112e21b7c13a809b0c610396101850706060b1c00780db01ca267c5298a0301e21a0434383c50df6189c3598b3f0dbe015c31040ab801609bc0d182aa8017002c05542f380162e5208fc00b023d028600580a08127002c0494173801605ca083c00b020d081e005820684df002c137402b801600aa012c00b0049094e0058252832f002c0cb42f180162a82106c00b04190afe00582be85d3002c4f5412b801604aa173c00b0ac50b8600588ba82db002c0b642df801623da16cc00b13d10b5e00589de85a7002c4de42b180160ac2155c00b05550b4600583fa859b002c1f842cb801626d2161c00b12bd0af600589368573002c49642b38016234a156c00b124d08ce00582ac844b002c48c420b801622c20ccc00b120d02560058198809f002c04a404d8606227a024c559089608ca00ac9c308fd004e25f80e100260b8434488950daa1ca44d385e4802716d42dd871c8017)))) (q (q (ReplayFast.packedGroup 6 0x6b4077847880df1fdc30687e70e8e1f8c2e882c3162a1eba035c7f7004e1fe40358437090a12d430683b313ce1b9446e84f10f2a05ec03781250ae62e4407b406f82e20ca4073870102e6020c0ad406b890a0ecc0604065811e068c0bb81f680c7036409240558c8a1faa029c25f02c1005e00f87e50fe61fdc1e68489007e03bc136847908fe1fe40e3821b0206172c1128017073e0be415181ff039e0a4410b81390b461c040fd857b00dd005e1d9835f059606ec103821d0956018c19682f30ad622640324015866a1ddc02e84890fe6151c1d983cd0fee1f9c3a382e50616170400b850701de08fc0f38047002a11fc05b80ed083e1a3c44e86f103a1005e3bb87f30fee1f9c3a38085008e005c149828f0261011e01f80b8802f0b9419a805d0912151c11183b3002e0f0c1258047012e21cc02740478d6a1adc455889d0de20e5c15682b508d616e405e81d0807f1fdc02387af1606155c01f80d5050e01ac58987e0808f014c023877700aa01f43ca40538fe61fdc3f38747019d014630385cb090a12d40f0807a808f03543d787f70fe6121425a8b8301ee083402382bb024a07840e185b30361011e3f985470fee121425a83b30fce1d1c51b813d073e1f843ca833506ba01443f185d1059e011c4bb868f113a1bc402982ac81ab0b045818557007e0a1c5c1809512d205b203ec7f7021201f43d782c11606155c01f82d9050e01ac3f0407d8fee1fcc08f87e30ba2121425a854700fa04f415d8225024a070c123407d8fe61fdc2e887e70e8e01f43fc40558fe601444a6403f8fee1fe430385cb0fe6121425a83b307021d1c1608b1500aa1ddc08682e504fe0b8428385410b7e025c03182f30f2a062406a847115561b3436b80df0df618ac01f815905dd018e4c1812480ab1fdc3f98b15021a1ddc3fc86070b96155c24284b507661f8450b89e70e461ca434787350da211c43ca811f0fc60614031854f099203b402a40df8c0e172c36686d10e621ca437385f30bbe13d42bf856b0f0d01463fb87f30fce1d1c02880cf8ff2172c03ec6070585014611187f300fa1ddc24a83cd0fee1fcc111807d0eee03dc0778507170608342a38485096a0ecc3f387470456031c06f80cf0252014408886d303a2119c37b85b30d7207540cf83d9024a15b42b880fb08f2024c21b82bb050213740308a0503820b344264111879a03bc28385470766190c45083d91326292421b856b024a0aec088422b8fe62e0c58187af00fa1ddc1068485096a0f3407783b30a82141c23786d30c8622844c9843b149215ac115812507b20aec21b8111873e223c23c407d890a01744a6818901aa11c429e86d7152a18ac088406b8fe61ddc24180b9092212d43f585411706024c162806b00fa04f43ca818901aa11c436b86d30c56228408c843b041f014446b413d8fe604f408f82e90fc6083c562406b85ca1ebc29e806b129a04941058794861f0b04174428188ce087e229845105e900fe140803e836b1eec4a3885c82bb0d240ae854e832b06ec10f821d036a0652156c5b708a607460e8814084e7041c1d042658816101c1ec4205808609ca092c7dd061e0ab408482650f960c4c3d6810d160604943e6814d0c0e2c4c3ef4125855a042418987ad160604343e580db061e121c3ee8491024a081404343138f960ab43ec8b170faa1f4a187c0b90b9202e458187ad0aaa1f4c3ec82ad162e1f2a156c775092a1dd458a87ad0f9627d4157877503261f342e487cb06061f642aa87d3019a03d45bc823e854706ec1cf423783a608dc4e08012854307ac0df42998ada15c401641fb873e0e640838330832f1a2434386d511422d1a01ec049007a065a0e6c22d0b4505e62fd81cc82030b2c103821c80d301a4080849511fe05e2034c06905960ab20dbc98b0f5106960db81a5009d06460c882ea832b07ec027419185420a6413740e78652039c57282bd06de0dc40d4819480e306e41cf405b80b60a8c038417f843e087410d81c702fe08cc0c8406b86160784565899500d506460c88af680a7037c1dc805304210c160f287f885c30b2c4fd82e083eb07d44d7415f83b2057a136c187017211e2133c1db0971069e0d381c7003905ae19d8af0824709b413380a502d6048a17fc2330b4506ee0d381bb009d0bf6103801c85e70cac17942f78ba2230a091c28b009d002e192800b073206ec0cc40658246168a016c0650059026e032809a81e3019407840e580ca03920f7c06503dd019e032806682bf01940af414180ca05020edc06503b50bd6032889a8433019410c40bb80ca02ea178c06509d50bbe032835285d701945c7427180ca09c2173c06516110b4e03289c482bb01940ae42c380ca29a20cdc06503350ad603287e8856701941f642ab80ca295a146c0650c210a26032862084ef019431e427380ca1b02137c0650c39072e032835482a7072c0a942658eea007c3e8425f83f606ec00e406580ca1fb212ac06514b103962a180e48177170c05d40cb8b82032a023c5c3008d02360ef808c80d7151403541858b82061211ec30d119100a61828028837b138c0de423b89c61312116c4e3089d0076281801c843f13fc00e421d8a0a00720dbc1b7003906ee0dd801c834b069400e41a7834e007210dc4d3003906e60dc801c840f113400e41ff89f200720fdc4490039) (ReplayFast.packedGroup 6 0x1e2c188800f007a28941538b610112080c04a8555087e26bc20a85a70afe163c2b58119083a06544f983e1096a1e8457683c30dfa16dc297409580ee1f0c01e8a2500d21e2c04382a716c2022410182c70e3e0c44007885d01de017424489030ca5021e043807e811304bc0428414810f0244034871f090601dc3e1803d0f16211c1c085e901aa0a8c00d8aed0b6e1244078885c80ef00f45818557073e2e0c0b688830906033c16b80a901621e941228237048500f6034878b108e0cd41ae82b906c60d94141809710160b3c03b87c316060434441848301aa0984067803d0e3e1abc42e86810d1222ac36a80b901760ed4043407786ba0a0c15c8069044601dc0978085044210542d285350ad6081c5b08127110612d4067871f13e62eba03bc36310160d7414182cf066a1e2c18589770d1e224c067871f04ad01a607b804d066a01a41b187c310160124067406981ee155c04a404983c60122026cb8300cd01261818223058e27c402688c705b602f438f812b09da044438c401b800a006c024806917660214025ca95176604141128a37169624342c7859500960b5c0528363119a180411482f9039e054c393889680e70d8c270864480d31f2444287d510c62c5c0c987908093001400d806905822c0c0868483096a04743c8876d10a6221406d88fb0caa02242838049015e218c4c286d70da61a2c450896b00b2035c0b087aa809301a416582fb01f60e7c0b481bc80370014408880b00360b04581855701aa2e0c130816d007a200c24a8779021a01ca01ec08f052a012401e8b9880e7036c25a89850dae1b4c34588a112d6095c02c824f050602a40ac401b9016204400287b103ca12d40398779137603dc4018543087612140d886f70b661b544c1898b003501ce3d881e502120c4458b896b10061a1c2aa849100e6263c225807e80370c2403b4011803600420beca6b0d9a2a4a017c7fd003e1de200cc55508960a9401785a480230064008801f0e1d000e001883482ef050c322417384b207ea092c2ff0249039e07381248017002c092417182fe04920b0c2f30249048e0918124805700ac09240bf84b202fa0adc17102490566505812482a308cc092414f93a204920a0c20b0249020e0418124827b09a4092413984b20cc2093c579024904662bd8124822f0adc092411186560492087c3290249015e02b829e8207141c1d98485096a0c0416380c917222ad404f829b0531030e2e884bf08de1b5c368868b0e522764061851111e5035e0f5812501860a0c1928b8a81871b4439486cd03ba07b400785d1059223cc386856d0ae2087a03cc127018604a2033c20d073d017e2db845708a6114410281be80a718340b3404185920a82011c885004e20d2010c5cb0ae61792003c1b300a5000e00f878a80031834186881503be0a740038023000219ec4ac85c51182000a003c29d061a18344108815071a05440ef827d04f2001c395868705b612d449f40078082077c313867b045e096c12e805f0a8a0084208856f00f218dc319863900ce1c8455b800680cf03dc3bf4007851a173c0f7400180820a74186860d072a060c40a838d02a2077c011827704de19ec33b8001000e1c8416d88950e52009c00140238c1a0c3440a829d072a060c02081df071a1a1c4d28959004e072a001c60d071a0e540c1804104ee19dc00082f102a2209400181cb000e07bc2e7826705a5001e13b8677000e0fac173824c8007183400789590ba20b2406b80668003010430680030002008c01082e30d0e225433d8729049a2094033405f84b60974010841100bd03ee1cf89fb05ad03ce345862b133e083c08c40b7896a218202ac5a5082a011e1168841012202b401fc92b029d00263038381096a04345818483002a1e2c37a80090ee20cac193812505060b240794009807e00243b8403f896a172c07085e30e521b443c589850faa1e0a004c77d05be1e2c18787910c0e12d43bc82c70efe1cf4086811f01e60a0c092800906560c3c3c84017859a0b4411d4015802a1fac2488054802b033c3fc80270fca00543d780471605005606787f9004e1f9402380b70eee01743f985470446033c3fc80270fca00fc24487f70fce1d1c2e48103021e03ec21b86550d6e092c1e181a708fe03b41128085002e1f8429e80151656045a07dc54709120ecc44e86f1072e03ea087c05d0a8e12241d9817d07b21adc44e86f1072e0ab2081c05d0a8e12241d987e70e8e12ac25e84bf0f2a041c10e843707b21adc44e86f1072e0ab4547814081f70ab4233403f819e1fe4013803f0fc902de06787f9004e1f9407d803f016d03ee3f5849b00a9037e0bb8a94819f033c037877700aa0f342e48085003e03bc3f2803f04d9033e24887eb019e011c3f240d997060a8a06ac085050d033e24a801f0eed02f615d8124816f042c037c06f00aa0f3415780ef132101be3f9806b80d61f9402a803f0b921fdc58180850f5e02dc037802b023e1fe409287950b96075a05bc7e10b92021458187af0406170c2838055079a03bc29f83b30fce1d1c3f185d1059e09b423f87f901da0d2459b868f0d261a6c378863f05aa19a44a8851b08760844228810f0ac207142b882f480d701541e680270ff201ac03ec13501de09b2037c1870c020dbc15e81a505f901ae02a80270ff20f34037806b0992)) (q (ReplayFast.packedGroup 6 0x214077853f00060b940cc804f03ee0a2c0768007002e11e409d821b001a00543e184750d06062c34780e111261e944f88110801b0a0c2e88007059e07dc172850700d607a43dd83b3001a04a406381bf0082074c08880eb0072003a006c7bb00ea046c0188035001a003e09e81270232299a006c059027215cc379814b0e521dea003c00d00ea01e2001c003021626ec00781b91606172429f8085000e004403883a10042007c00a40218006042c4dd800f03722c0c2e4801100e20064003808500020244103821d0956064c407880b10061ec41bf85cb0a0e0274015401f8596066440588030f620a0c135850703ca0ecc21d81bf0dde1bcc070827b0e520c24407845d00410066047817503ed00460dc82250b36019400e400f800a009c003400381ee00640038027000a000c141802b1376088c00783570021003e007880a802300ac4dd8a011252073c07e80f9044a019c048829102de0fcc05f81cc801f200c028880e800700540018016800f00040c988108007000c24282c9001e12d42e8817d000e1834303801a800f064c405874b0585000e4dd8193100500060678001000604243ea8007000a0044141801f004a1d5c3dd8b590482079440189870136034a012c03d090a000c00b8007000a183425a80010766279c37e801f00220a0c00787d501ee03bc28382a9172201142b58573092a090409f847f08f203fc26480c1086e04942bf8163020609543d8401f962a000a008c007000a0004001803d002e014c397868b002208f4001801983262c543d84011807a001c00280530e4622ac25a85d10c1a0b24000800f060201b400884590132141c28a4017892a2e4a008c30105ca0b2400785d1096a014c0be8723002222ac4ba40018006000400c88c48003000c00082c7003d0006017802d0faa2174001803d000e0014441830d0c1a1a7c00087a501ce043c0ad86d901d2020c00b80dd029e0092017c007000a0c3401e87d510ba12142da85b3005e2bac441402f8b6a00b43ea885d000600f40038005018e03843d280c5005e220c00bc001021e056c00b808301ba00940a881a900c2052405a8137088a08ea017c02d000612543ea885d007a001c0028883005e04cc0128001021e053a000c60d061a00040ce8545066a0a12017c60d061a00bc26f8025035200ec0a5810f01460004090853f0a8a11dc10a402f8c021c0c15e819d009100b60038005050600f43ea885d090a211c3b080031106004400fc1931015004625a80530e521b440a3872f0d161aac39186990ba218341648301066e261c0c7838d071e038c1384003800e001401f8011003e1dcc3bf873d0faa00f4306802d019e098c12a800280231f5409a80ef000e001401e803f0c1a00b4086801f019e1cf43bf8485096a03240268aa70086180419a8371057a0db4158802f031e031c07080e30ee20044025823880230b1c00784450162029c0088137164e0524076810f05da1a3c44988b302bd010e0678007000a007c08687d5005a00f4242803f096a03243bf873d026a183414185d10592014c03687230e5e1cb407186990d561a2c374816b12b2011c08b804b047210dc27a827105d6010c00140478c1a05ac023404d800e001401f803d096a1f5401684850c1a132426f804d05620a0c029872d0dd213bc21b805504710136026858900aa001c00284dd09be0044012844504a501560038005026a00f401f860d0faa012c016404d800e001401f803d0faa00b42ab81350c1a02cc025c56b1722000a000c1df053a0b6c34388950c4e1a9c00082348093043c01d404783b2064201fc01f0f1d00f60bb807c805b007c3c140198aae1f0a003c007058a01fa003c047000e1f543dd8b030172011c3ea804b0f06001c3dd80cf01b621845c1816d021a155c024812f023a02dc01f80ad0152169c1cf856b06ba0bdc1414007805a033c5c1800700e61554024812f070217a40b6803d0896169c2b58a3f0dde1bec00c801b101d001e2aa8143032a001c0fa402d844600b2025c049008e05e4026402d809204bc023802d0096200a024c047121a17fc19a836705720894031880300aa081c2d28557010a011c3dd8049019d01562ff82b906ce0894031890d008e01bc3dd855700aa04d2037c047121a17fc15c8367044a018c40182230059018e2aa818c80931a0c3478893118e00f2023c0cf008e04d401e8297058a089405e82c105721f0c2a2860101be06044054047879a04d4077804707022e0c04982c5005a012c2f4880f003609b2023c2c11606155c09a8b830126120c24a80b917661504047810d0766011c06d803f015a02a4129839f0ad60d740cb826b117900fe01f8242808f0434581848305821de40238283057e1dc44c588db09d9011e3c784b50766023c2a08557079a17444c1832d00c615ac0238252805b00f401689bb01ee013424a80ef05520cd41ae836500de0a0c1368b930092174425a87430f6e1eec1d98485130605043c9806981c2030a016c2e5007a033c03481350a0e1f5415480770a7a00b43ab87bb03ca0392016c0db058e2c5c24483b30e861edc045889f037e1a240cb89f30daa15b42b88081005901de3b98a230f060c0c066843b01c21be43b8868b0156256414140698f1e21bc067403d819e220c01e83810bd201a400d80d880d301a403b87c3010e) (q (ReplayFast.packedGroup 5 0x5400d80db157e00a2008c55700221f2200ec7d50002218c006801d0c0e000c3c18015029a000c3c1810d0e150076006800110c6172c41e875700061e0c003800501722c0c2e4885d0f7614fc04280ef0a0e11fc23c80150e1603b40e380db03ca089400e879f097e023417186250016005c34486870ada15c414181bf0342196431486d500be0ee42298451028a04b417a82ab03fa09240e4401d800e001405c8b030b920214001878310ba0054385800d023e00641418573059206d200cc007000a02f40888272802f001c00280bd001600cc00a400d8a02220c00c8017001a001c00280030f8e155c08682c10faa21843fb80db003a007c407827f05c2008437c86f70d161b5416e85bb086100864c9843b0ad6229c127401f8766298434780db109e121c16380290d021a2434386990daa2284218847114c605942d985b70f5214cc15f81eb05060574290401d8032001c00280170f8e155c3fb80db0faa21841608003021a121c5dc839902f6007c00e827f0426203c16b80f315c21ea200fc0db090e1be437b80f30daa203c23882df0f5100764c9843b0ad6074c0f581228033000c3c7401780061e3c01b8011962e0052006c0011115001e00180010225000e58a89bb00060004003800d00220a0c00f8021002e000400a8019017a0e840d5801c8043221444184b50c0e175c1a482e50041007e0088283000e000c1728001003e221444183490bae181c25a80218bc61c8c24a84750195007e00a80110506003400380030002005c00c8111003b00743b6885310c61eac1d9848500d1007630381670e5e1ca434586d1118e1eec4c58792803307ac16785730ba200643038209060612d43dd848500f5006600088630f920ecc2428547096a0cb2008c00d000e000c000811f0056004400a888510c61f24445830500321eaa008c2e5002a0b1c4f98011110611d430384b50d09004600887bb0f8e1e4c00cc4850ae6004a008c2c70606231c34486d5041206dc430400f84ea1e92006c007000600040028023004e1f240008005004e218c0028001004e222c3068307002a222c429876d04a9001e00180010216001c0028023004e1db442988630f92151c183801503ca0034042888b118e1a043448687112a0ecc45586d50c4e2284394809f0a46016c2db85090a1615ac2b98571001e07e4128813103e606940b884ab08da034407180e105ea1eac24e815515ed003e1838569045e0d0419f8387043100360028001004e028443140078216000c172800103721724042801100e2001c1038a1b003a087408f84a51132131c0d78a20800f042c2e4801100e20cd40dc83a10032) (ReplayFast.packedGroup 4 0x18007000a003400e83cd0002172c005878b001202e458185c90ee60214077850708fe11e400a80ed038e079407a822508761de43798729001e15cc04e88f309561dc408f8107020205ca007c01d0016000c3c58009017217240428b030ee600540f2843b0df21a2c00b801913d900260058003000e00143c5877f0e7a003400085cb003a181c00482c30ee5002e006800f0002002c303801d002a036c25a89850da21ca450b400f800200340058607003a122c0038005002a12d40078abd06220a0c37a811f0f49003e000800d0016181c00e848b000e001400187c3096a043400a80db0dea01b4007400b803e0074244800d000e14fc2ab808500221f0c3b0884700ba002c00a80db062227cc0f8896b0d121a1c32c86d50c4e0454040823100ae055c10082890336076c009400b803a155c00887c300ba211c29f8489001a00040038005017a005c00c801500161e9406d8311050612fc11388fb117a26e417b84510d6e1a040bd826505661a641cf855f066a2542008c0850aae14fc00e8489001a001c00283b3002a2c5c06d87b70e86004405e801900161e4c06182828023036c28383b303d615cc0df85bb1209000600e800300021e4444280110036007e05c85c880370004003888500061e4400e800d096a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717934 : (runProg 6 (evenMask 217) (s1717934,get4 s1717934 0) p1717934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h30 h42 h92 h107 h120 h122 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717934 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4037,(R u1 Z6 1),(R u1 Z6 1)⟩,Z924,Z1905,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z289,(R Z4153 u114 114),Z289,Z289⟩,(R u7 Z1149 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3563⟩,⟨(R u107 Z529 107),Z1395,(R Z2485 u128 128),Z3789⟩,⟨Z764,Z1606,Z2817,Z3947⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4059 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,Z969,(R u101 Z1940 101),Z3328⟩,⟨(R u7 Z344 7),Z1196,(R u37 Z2291 37),Z3613⟩,⟨Z594,(R (R Z1498 u89 89) u125 125),(R Z2566 u58 58),Z3868⟩,⟨Z788,(R (R Z1658 u92 92) u128 128),(R u120 Z2908 120),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1020 u92 92),(R u120 Z2051 120),Z3386⟩,⟨(R u1 Z404 1),(R u120 Z1226 120),Z2359,Z3665⟩,⟨(R Z678 u30 30),Z1559,Z2650,Z3898⟩,⟨Z811,(R (R Z1763 u106 106) u114 114),(R u57 Z3012 57),Z3992⟩⟩,⟨⟨⟨Z178,(R Z4112 u126 126),Z178,Z178⟩,Z1120,(R u42 Z2128 42),Z3449⟩,⟨(R u42 Z459 42),(R (R Z1313 u30 30) u58 58),Z2432,Z3757⟩,⟨(R u7 Z722 7),Z1585,(R u37 Z2716 37),(R Z3927 u114 114)⟩,⟨Z877,Z1865,(R (R Z3180 u30 30) u58 58),(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,(R u37 Z1910 37),Z3268⟩,⟨⟨(R u7 Z304 7),Z4161,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1167 71),(R u42 Z2238 42),Z3569⟩,⟨Z546,Z1400,(R u57 Z2493 57),Z3810⟩,⟨Z771,Z1616,(R u120 Z2834 120),Z3953⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4065,(R u1 Z42 1),(R u1 Z42 1)⟩,Z982,(R u37 (R u7 Z1971 7) 37),Z3337⟩,⟨(R u71 Z365 71),Z1209,(R u101 Z2317 101),Z3618⟩,⟨(R Z598 u92 92),Z1534,Z2615,Z3876⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57),(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4092 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,Z2055,Z3417⟩,⟨Z443,(R u57 Z1242 57),Z2382,Z3689⟩,⟨Z699,Z1566,(R (R Z2668 u56 56) u60 60),(R Z3904 u90 90)⟩,⟨Z833,(R u107 Z1799 107),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),Z3998⟩⟩,⟨⟨⟨Z184,(R Z4120 u114 114),Z184,Z184⟩,Z1125,(R (R u42 Z2140 42) u58 58),Z3483⟩,⟨Z477,Z1362,Z2442,Z3762⟩,⟨(R u71 Z736 71),Z1590,(R (R Z2748 u113 113) u125 125),(R Z3935 u126 126)⟩,⟨Z881,Z1870,Z3211,(R Z4021 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4049,(R u65 Z23 65),(R u65 Z23 65)⟩,Z948,(R u37 Z1915 37),Z3318⟩,⟨(R u71 Z321 71),(R u71 Z1174 71),(R u124 (R u107 Z2257 107) 124),Z3575⟩,⟨Z568,Z1408,Z2548,Z3830⟩,⟨Z776,(R Z1630 u30 30),Z2847,Z3959⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4069,(R u65 Z62 65),(R u65 Z62 65)⟩,Z994,(R u101 (R u71 Z1997 71) 101),Z3353⟩,⟨(R u71 Z369 71),(R u120 Z1215 120),(R u42 Z2335 42),Z3645⟩,⟨(R Z621 u5 5),(R (R Z1551 u90 90) u126 126),Z2626,Z3880⟩,⟨Z799,(R u42 Z1723 42),(R u57 Z2923 57),Z3982⟩⟩,⟨⟨⟨Z141,(R Z4100 u126 126),Z141,Z141⟩,Z1054,(R u57 (R u42 Z2070 42) 57),Z3430⟩,⟨(R u42 Z450 42),(R u57 Z1250 57),(R Z2408 u43 43),Z3710⟩,⟨Z703,Z1572,(R u124 Z2681 124),Z3908⟩,⟨(R (R Z859 u89 89) u113 113),Z1828,(R u57 Z3112 57),Z4002⟩⟩,⟨⟨⟨Z188,(R Z4128 u126 126),Z188,Z188⟩,(R u7 Z1132 7),(R u107 Z2201 107),Z3510⟩,⟨Z499,Z1366,Z2458,Z3776⟩,⟨(R u71 Z745 71),Z1595,Z2770,Z3939⟩,⟨Z891,(R u101 Z1890 101),Z3232,(R Z4027 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4053,(R u65 Z32 65),(R u65 Z32 65)⟩,Z958,(R u101 Z1935 101),Z3323⟩,⟨(R u7 Z336 7),Z1184,(R u124 Z2268 124),Z3589⟩,⟨Z572,Z1487,Z2560,Z3853⟩,⟨Z780,(R (R Z1654 u92 92) u128 128),(R u120 Z2895 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4077 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1006,Z2022,Z3380⟩,⟨(R u1 Z389 1),Z1222,Z2343,Z3656⟩,⟨(R Z647 u69 69),Z1555,(R (R Z2642 u113 113) u123 123),Z3885⟩,⟨Z803,(R u42 Z1732 42),(R u57 Z2927 57),Z3986⟩⟩,⟨⟨⟨Z159,Z4104,Z159,Z159⟩,Z1076,(R u42 Z2121 42),Z3437⟩,⟨(R u42 Z455 42),Z1302,(R u107 Z2415 107),Z3733⟩,⟨(R u7 Z713 7),Z1581,(R u120 Z2692 120),Z3916⟩,⟨Z869,Z1844,Z3160,(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4147 u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1143 7),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3524⟩,⟨Z522,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2470,Z3783⟩,⟨(R u71 Z751 71),Z1601,(R u120 Z2783 120),Z3943⟩,⟨Z917,(R u101 Z1896 101),Z3236,(R Z4033 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4038,(R u1 Z7 1),(R u1 Z7 1)⟩,Z926,(R u37 Z1906 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z290,(R (R Z4156 u114 114) u126 126),Z290,Z290⟩,(R u71 Z1161 71),Z2223,Z3564⟩,⟨(R u107 Z535 107),Z1396,(R Z2486 u128 128),Z3792⟩,⟨Z768,Z1612,Z2824,Z3948⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,Z1957,Z3331⟩,⟨(R u71 Z361 71),Z1199,Z2299,Z3614⟩,⟨(R Z595 u92 92),(R (R Z1499 u89 89) u125 125),(R Z2567 u58 58),Z3873⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),(R (R u120 Z2909 120) u128 128),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4089,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1021 u92 92),Z2052,Z3388⟩,⟨(R u65 Z415 65),(R u120 Z1227 120),Z2370,Z3666⟩,⟨Z680,Z1560,Z2651,Z3899⟩,⟨(R u1 Z814 1),Z1765,(R u57 Z3014 57),(R Z3993 u114 114)⟩⟩,⟨⟨⟨Z179,Z4113,Z179,Z179⟩,Z1121,(R u42 Z2130 42),Z3452⟩,⟨(R u42 Z460 42),(R (R Z1314 u30 30) u58 58),Z2435,Z3758⟩,⟨(R u7 Z723 7),Z1586,Z2722,(R Z3928 u114 114)⟩,⟨Z878,Z1867,(R (R Z3181 u30 30) u58 58),(R Z4018 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4044 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,Z938,(R u37 Z1911 37),Z3274⟩,⟨⟨(R u7 Z314 7),(R Z4167 u126 126),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1169 71),Z2241,Z3570⟩,⟨Z558,Z1402,(R u57 Z2497 57),Z3816⟩,⟨Z772,(R Z1627 u30 30),(R u120 Z2837 120),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,Z984,(R u37 (R u7 Z1973 7) 37),Z3339⟩,⟨(R u71 Z366 71),Z1210,Z2329,Z3619⟩,⟨Z599,Z1540,Z2616,Z3877⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u57 Z2920 57),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4093,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),(R u120 Z2056 120),Z3424⟩,⟨(R u42 Z444 42),(R u57 Z1244 57),Z2385,Z3696⟩,⟨Z700,Z1568,(R u124 (R u120 Z2678 120) 124),Z3905⟩,⟨(R u65 Z840 65),Z1814,(R u57 Z3106 57),(R Z3999 u90 90)⟩⟩,⟨⟨⟨Z185,(R Z4121 u114 114),Z185,Z185⟩,Z1126,(R (R u42 Z2141 42) u58 58),Z3488⟩,⟨(R (R Z491 u90 90) u106 106),Z1363,Z2444,Z3763⟩,⟨(R u71 Z739 71),Z1591,Z2753,(R Z3936 u126 126)⟩,⟨Z882,(R u37 Z1874 37),Z3225,(R Z4022 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R u101 Z1932 101),Z3319⟩,⟨(R u71 Z330 71),(R u71 Z1175 71),(R u107 Z2258 107),Z3577⟩,⟨Z569,Z1411,Z2553,Z3833⟩,⟨Z777,Z1631,Z2858,Z3960⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,Z995,(R u101 (R u71 Z1999 71) 101),Z3372⟩,⟨(R u71 Z370 71),(R u120 Z1217 120),(R u42 Z2340 42),Z3651⟩,⟨Z628,(R (R Z1552 u90 90) u126 126),Z2627,Z3881⟩,⟨Z800,(R u42 Z1726 42),(R u57 Z2924 57),Z3983⟩⟩,⟨⟨⟨Z155,Z4101,Z155,Z155⟩,Z1058,(R u57 (R u42 Z2074 42) 57),Z3432⟩,⟨Z452,(R u57 Z1251 57),(R u107 Z2409 107),Z3712⟩,⟨Z704,Z1574,(R u124 Z2682 124),Z3909⟩,⟨Z864,Z1839,(R u57 Z3116 57),Z4005⟩⟩,⟨⟨⟨Z189,(R Z4129 u126 126),Z189,Z189⟩,(R u7 Z1135 7),(R u107 Z2203 107),Z3512⟩,⟨(R Z515 u43 43),Z1367,Z2460,Z3778⟩,⟨(R u71 Z746 71),Z1597,Z2771,Z3940⟩,⟨Z902,(R u101 Z1891 101),Z3233,(R (R Z4028 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4054,(R u65 Z33 65),(R u65 Z33 65)⟩,Z961,(R u101 Z1936 101),Z3324⟩,⟨(R u7 Z340 7),Z1187,(R u124 Z2269 124),Z3591⟩,⟨Z574,(R (R Z1495 u89 89) u125 125),(R Z2562 u58 58),Z3854⟩,⟨Z782,(R (R Z1655 u92 92) u128 128),(R u120 Z2904 120),Z3965⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1017 u92 92),Z2029,Z3382⟩,⟨(R u1 Z392 1),(R u120 Z1223 120),Z2345,Z3658⟩,⟨(R Z651 u69 69),Z1556,(R Z2643 u113 113),Z3886⟩,⟨Z804,Z1735,(R u57 Z2928 57),Z3987⟩⟩,⟨⟨⟨Z160,Z4107,Z160,Z160⟩,(R Z1097 u30 30),(R u42 Z2122 42),Z3439⟩,⟨(R u42 Z456 42),(R (R Z1310 u30 30) u58 58),Z2418,Z3753⟩,⟨(R u7 Z714 7),Z1582,(R u124 Z2693 124),Z3918⟩,⟨Z871,Z1850,Z3161,Z4012⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4148,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1145 7),(R u107 (R Z2218 u105 105) 107),Z3531⟩,⟨(R u107 Z523 107),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2479,Z3784⟩,⟨Z758,Z1602,(R u120 Z2795 120),Z3944⟩,⟨Z919,(R u101 Z1898 101),Z3257,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4039,(R u1 Z15 1),(R u1 Z15 1)⟩,Z928,(R u37 Z1907 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z293,(R Z4157 u114 114),Z293,Z293⟩,(R u71 Z1163 71),(R u42 Z2234 42),Z3566⟩,⟨(R u107 Z538 107),Z1397,(R Z2487 u128 128),Z3795⟩,⟨Z769,Z1614,(R Z2829 u56 56),Z3949⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4063 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,Z1958,Z3333⟩,⟨(R u71 Z362 71),(R Z1205 u56 56),(R u101 Z2304 101),Z3615⟩,⟨(R Z596 u92 92),Z1528,Z2594,Z3874⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2910 120) u128 128),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4090,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1022 u92 92),(R u120 Z2053 120),Z3390⟩,⟨(R (R Z436 u89 89) u105 105),(R u120 Z1228 120),(R (R Z2376 u106 106) u126 126),Z3668⟩,⟨Z685,Z1562,Z2657,Z3900⟩,⟨(R u1 Z817 1),(R Z1787 u43 43),(R (R Z3024 u43 43) u60 60),Z3994⟩⟩,⟨⟨⟨Z181,Z4118,Z181,Z181⟩,Z1123,(R u42 Z2132 42),Z3456⟩,⟨Z461,Z1341,Z2437,Z3759⟩,⟨(R u7 Z725 7),Z1588,(R u101 Z2729 101),Z3929⟩,⟨Z879,Z1868,(R (R Z3183 u30 30) u58 58),(R Z4019 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u37 Z1912 37),Z3280⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1171 71),(R u124 (R u107 Z2255 107) 124),Z3572⟩,⟨Z563,Z1405,(R u57 Z2499 57),Z3820⟩,⟨Z774,(R Z1628 u30 30),(R u120 Z2839 120),Z3955⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,(R u37 (R u7 Z1974 7) 37),Z3341⟩,⟨(R u71 Z367 71),(R u120 Z1212 120),(R u42 Z2330 42),Z3620⟩,⟨Z602,(R (R Z1548 u90 90) u126 126),Z2618,Z3878⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R u57 Z2921 57),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),(R u120 Z2057 120),Z3425⟩,⟨Z446,(R u57 Z1245 57),Z2392,Z3707⟩,⟨Z701,Z1569,(R u120 Z2679 120),Z3906⟩,⟨(R u65 Z843 65),Z1818,(R u57 Z3110 57),Z4000⟩⟩,⟨⟨⟨Z186,Z4122,Z186,Z186⟩,Z1128,(R (R u42 Z2142 42) u58 58),Z3501⟩,⟨Z493,Z1364,Z2450,Z3764⟩,⟨(R u71 Z740 71),Z1592,Z2758,Z3937⟩,⟨Z884,(R u37 (R Z1888 u5 5) 37),Z3230,(R Z4023 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R u101 Z1933 101),Z3321⟩,⟨(R u71 (R Z333 u69 69) 71),Z1177,(R u124 (R u107 Z2259 107) 124),Z3578⟩,⟨Z570,(R Z1469 u30 30),Z2554,Z3835⟩,⟨Z778,(R Z1632 u30 30),(R u120 Z2886 120),(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4073 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,Z996,(R u101 (R u71 Z2000 71) 101),Z3373⟩,⟨Z386,Z1219,(R u42 Z2341 42),Z3652⟩,⟨Z631,Z1553,Z2630,Z3882⟩,⟨Z801,(R u42 Z1727 42),(R u57 Z2925 57),Z3984⟩⟩,⟨⟨⟨Z156,Z4102,Z156,Z156⟩,(R Z1072 u69 69),(R u42 Z2118 42),Z3433⟩,⟨(R u42 Z453 42),(R u57 Z1254 57),Z2411,Z3713⟩,⟨(R u7 Z707 7),Z1579,(R u124 (R u120 Z2690 120) 124),Z3910⟩,⟨Z866,Z1842,(R u57 Z3117 57),Z4007⟩⟩,⟨⟨⟨Z190,Z4130,Z190,Z190⟩,(R u7 Z1137 7),(R u107 Z2205 107),Z3515⟩,⟨(R Z519 u43 43),Z1384,Z2461,Z3780⟩,⟨(R u71 Z748 71),Z1598,Z2773,Z3941⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 Z1892 101),Z3234,(R Z4029 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z964,(R u101 Z1937 101),Z3325⟩,⟨(R u7 Z342 7),Z1193,Z2276,Z3596⟩,⟨Z579,(R (R Z1496 u89 89) u125 125),(R Z2563 u58 58),Z3861⟩,⟨Z785,(R Z1656 u128 128),(R (R u120 Z2906 120) u128 128),Z3967⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1018 u92 92),(R Z2034 u56 56),Z3384⟩,⟨(R u1 Z395 1),(R u120 Z1224 120),(R u42 Z2346 42),Z3661⟩,⟨Z652,Z1557,(R (R Z2644 u113 113) u123 123),Z3895⟩,⟨Z806,(R (R Z1759 u106 106) u114 114),(R (R u57 Z2929 57) u58 58),Z3988⟩⟩,⟨⟨⟨Z161,(R Z4108 u114 114),Z161,Z161⟩,(R Z1098 u30 30),(R u42 Z2124 42),Z3443⟩,⟨Z457,(R (R Z1311 u30 30) u58 58),(R u107 Z2420 107),Z3754⟩,⟨(R u7 Z716 7),Z1583,(R u37 Z2703 37),Z3925⟩,⟨Z873,Z1854,Z3172,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z284,(R Z4151 u126 126),Z284,Z284⟩,(R u7 Z1146 7),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3545⟩,⟨Z525,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2482 u128 128),Z3786⟩,⟨Z759,Z1604,(R (R Z2804 u114 114) u126 126),Z3945⟩,⟨Z921,(R u101 Z1901 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4040,(R u1 Z17 1),(R u1 Z17 1)⟩,Z932,(R u37 Z1908 37),Z3267⟩,⟨⟨(R Z296 u69 69),(R Z4160 u126 126),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),(R u42 Z2236 42),Z3568⟩,⟨Z540,Z1399,(R u57 Z2490 57),Z3801⟩,⟨Z770,Z1615,(R u120 Z2833 120),Z3950⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,Z976,(R u37 (R u7 Z1962 7) 37),Z3335⟩,⟨(R u71 Z364 71),(R Z1206 u56 56),(R u101 Z2311 101),Z3616⟩,⟨(R Z597 u92 92),Z1529,Z2607,Z3875⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R (R u120 Z2911 120) u128 128),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4091 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R u120 Z2054 120),Z3413⟩,⟨Z440,(R u57 Z1239 57),(R (R Z2380 u106 106) u126 126),Z3670⟩,⟨Z691,Z1563,Z2663,(R Z3903 u90 90)⟩,⟨(R u1 Z823 1),(R Z1791 u43 43),(R u124 (R u122 Z3092 122) 124),(R Z3997 u126 126)⟩⟩,⟨⟨⟨Z182,Z4119,Z182,Z182⟩,Z1124,(R (R u42 Z2138 42) u58 58),Z3469⟩,⟨Z467,Z1358,Z2439,Z3760⟩,⟨(R u71 Z733 71),Z1589,(R u101 Z2742 101),Z3930⟩,⟨Z880,Z1869,(R (R Z3184 u30 30) u58 58),(R Z4020 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,(R u37 Z1913 37),Z3317⟩,⟨(R u71 Z320 71),(R u71 Z1172 71),(R u107 Z2256 107),Z3574⟩,⟨Z567,Z1406,(R u57 Z2503 57),Z3823⟩,⟨Z775,(R Z1629 u30 30),(R u120 Z2841 120),(R Z3958 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,(R u101 (R u71 Z1988 71) 101),Z3352⟩,⟨(R u71 Z368 71),Z1213,Z2332,Z3632⟩,⟨(R Z620 u5 5),(R (R Z1549 u90 90) u126 126),Z2620,Z3879⟩,⟨Z798,Z1712,(R u57 Z2922 57),(R Z3981 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4099 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z2059,Z3427⟩,⟨(R u42 Z447 42),(R u57 Z1248 57),(R Z2404 u43 43),Z3708⟩,⟨Z702,Z1571,(R u120 Z2680 120),Z3907⟩,⟨(R u65 Z849 65),Z1822,(R u57 Z3111 57),Z4001⟩⟩,⟨⟨⟨Z187,Z4123,Z187,Z187⟩,Z1129,(R (R u42 Z2143 42) u58 58),Z3509⟩,⟨Z496,Z1365,Z2456,Z3775⟩,⟨(R u71 Z742 71),Z1594,Z2762,Z3938⟩,⟨Z887,(R u101 Z1889 101),Z3231,(R Z4024 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,(R u101 Z1934 101),Z3322⟩,⟨Z334,Z1182,(R u124 Z2266 124),Z3579⟩,⟨Z571,(R Z1470 u30 30),Z2557,Z3841⟩,⟨Z779,(R Z1653 u92 92),(R u120 Z2892 120),Z3963⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1000,Z2011,Z3375⟩,⟨Z387,(R u120 Z1221 120),(R u42 Z2342 42),Z3653⟩,⟨Z635,Z1554,(R (R Z2641 u113 113) u123 123),Z3883⟩,⟨Z802,(R u42 Z1729 42),(R u57 Z2926 57),Z3985⟩⟩,⟨⟨⟨Z158,Z4103,Z158,Z158⟩,(R Z1075 u69 69),(R u42 Z2119 42),Z3434⟩,⟨Z454,Z1291,(R u107 Z2414 107),Z3715⟩,⟨(R u7 Z710 7),Z1580,(R u124 (R u120 Z2691 120) 124),Z3915⟩,⟨Z868,Z1843,(R u57 Z3118 57),Z4010⟩⟩,⟨⟨⟨Z247,Z4131,Z247,Z247⟩,(R u7 Z1139 7),(R u107 Z2214 107),Z3519⟩,⟨Z520,(R (R Z1388 u89 89) u92 92),Z2468,Z3782⟩,⟨(R u71 Z749 71),Z1600,(R Z2776 u56 56),(R Z3942 u90 90)⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1895 101),Z3235,(R (R Z4032 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,Z966,(R u101 Z1939 101),Z3327⟩,⟨(R u7 Z343 7),Z1194,(R u37 Z2278 37),Z3610⟩,⟨(R Z593 u92 92),(R Z1497 u125 125),(R Z2565 u58 58),Z3866⟩,⟨Z787,(R (R Z1657 u92 92) u128 128),(R (R u120 Z2907 120) u128 128),Z3968⟩⟩,⟨⟨⟨Z87,Z4080,Z87,Z87⟩,Z1019,(R u120 Z2049 120),Z3385⟩,⟨(R u1 Z398 1),Z1225,(R u42 Z2348 42),Z3663⟩,⟨(R Z675 u30 30),Z1558,Z2647,Z3896⟩,⟨Z808,(R (R Z1762 u106 106) u114 114),(R u57 Z3010 57),Z3989⟩⟩,⟨⟨⟨Z163,Z4109,Z163,Z163⟩,(R Z1102 u30 30),(R u42 Z2126 42),Z3446⟩,⟨(R u42 Z458 42),(R Z1312 u58 58),(R u107 Z2427 107),Z3756⟩,⟨(R u7 Z719 7),Z1584,(R u37 Z2710 37),Z3926⟩,⟨Z875,Z1862,(R Z3179 u58 58),Z4016⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,(R u7 Z1148 7),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3550⟩,⟨(R u107 Z526 107),(R (R Z1393 u89 89) u123 123),(R Z2484 u128 128),Z3787⟩,⟨Z761,Z1605,Z2806,Z3946⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4036⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717934 ok1717934)
