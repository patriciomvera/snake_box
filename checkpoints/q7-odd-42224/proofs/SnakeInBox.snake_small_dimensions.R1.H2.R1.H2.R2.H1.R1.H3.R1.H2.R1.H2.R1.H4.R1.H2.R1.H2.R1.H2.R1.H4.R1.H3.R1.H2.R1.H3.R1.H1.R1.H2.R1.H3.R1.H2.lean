import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2234949 : Store4 := (node (node (node (node (node (lf 73735) (lf 1711436586065756268) (lf 73735) (lf 73735)) (node (lf 17114341567) (lf 3473785) (lf 17114341567) (lf 17114341567)) (node (lf 68725718605853) (lf 138551351017536) (lf 68725718605853) (lf 68725718605853)) (lf 139104396091627)) (node (node (lf 1279072873654468620) (lf 141304359002353) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4899512329) (lf 102265050841116) (lf 4899512329) (lf 4899512329)) (node (lf 139652943790286) (lf 17046683727) (lf 139652943790286) (lf 139652943790286)) (lf 1974385)) (node (node (lf 12483674283) (lf 3408169) (lf 12483674283) (lf 12483674283)) (node (lf 15906611405) (lf 819240) (lf 15906611405) (lf 15906611405)) (node (lf 108203214782563847118798918) (lf 126458870415456) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 2023651)) (node (node (lf 16510337190) (lf 3490145) (lf 16510337190) (lf 16510337190)) (node (lf 1745106) (lf 16107044908) (lf 1745106) (lf 1745106)) (lf 16108036326) (lf 2023655))) (node (node (node (lf 647185) (lf 1711436585663037532) (lf 647185) (lf 647185)) (node (lf 1581121) (lf 3416479) (lf 1581121) (lf 1581121)) (node (lf 139103322218715) (lf 13422420040) (lf 139103322218715) (lf 139103322218715)) (lf 138554573168844)) (node (node (lf 1581201) (lf 141304358772929) (lf 1581201) (lf 1581201)) (node (lf 15570960585) (lf 10469802012) (lf 15570960585) (lf 15570960585)) (node (lf 15101321437) (lf 14227898452) (lf 15101321437) (lf 15101321437)) (lf 141303419363565)) (node (node (lf 11879702695) (lf 3457325) (lf 11879702695) (lf 11879702695)) (node (lf 909391) (lf 17046683688) (lf 909391) (lf 909391)) (node (lf 1908841) (lf 16107044964) (lf 1908841) (lf 1908841)) (lf 1024117)) (node (node (lf 1581243) (lf 3457381) (lf 1581243) (lf 1581243)) (node (lf 712777) (lf 12482953274) (lf 712777) (lf 712777)) (lf 16040943787) (lf 8389615723))) (node (node (node (lf 1433745) (lf 14093884496544902529118) (lf 1433745) (lf 1433745)) (node (lf 175926222979120) (lf 3359103) (lf 175926222979120) (lf 175926222979120)) (node (lf 139103322218709) (lf 14227767375) (lf 139103322218709) (lf 139103322218709)) (lf 132507192090855)) (node (node (lf 1368103) (lf 1157563658807279808) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063703106) (lf 360488) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 7181475939) (lf 139652204838996) (lf 7181475939) (lf 7181475939)) (lf 9445818463007429755056)) (node (node (lf 12819226791) (lf 3506497) (lf 12819226791) (lf 12819226791)) (node (lf 1958095) (lf 13422362668) (lf 1958095) (lf 1958095)) (node (lf 7047274537) (lf 138554572243056) (lf 7047274537) (lf 7047274537)) (lf 8389566549)) (node (node (lf 2072769) (lf 3441009) (lf 2072769) (lf 2072769)) (node (lf 6241869851) (lf 12885549120) (lf 6241869851) (lf 6241869851)) (lf 59930565189677) (lf 17114833147))) (node (node (node (lf 5435957257) (lf 9445881521099733975230) (lf 5435957257) (lf 5435957257)) (node (lf 15436726471) (lf 704519) (lf 15436726471) (lf 15436726471)) (node (lf 9298154428528259072156) (lf 819279) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140203907735727)) (node (node (lf 10920940896786848227366) (lf 3227913) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128657491869900) (lf 1695784) (lf 128657491869900) (lf 128657491869900)) (node (lf 13134568226422340206660) (lf 16107044950) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 1007735)) (node (node (lf 62125695672361) (lf 3227973) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 704556) (lf 14698586323) (lf 14698586323)) (lf 7047258153) (lf 974935)) (node (node (lf 69823350956091) (lf 3375481) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070931) (lf 123158187999296) (lf 14967070931) (lf 14967070931)) (lf 68727060930605) (lf 17114816731)))) (node (node (node (node (lf 319495) (lf 1711436586065756252) (lf 319495) (lf 319495)) (node (lf 12819325103) (lf 3539321) (lf 12819325103) (lf 12819325103)) (node (lf 68725987057693) (lf 139650862661696) (lf 68725987057693) (lf 68725987057693)) (lf 139104396091597)) (node (node (lf 1810589) (lf 141304359002337) (lf 1810589) (lf 1810589)) (node (lf 13960290502) (lf 105563585773596) (lf 13960290502) (lf 13960290502)) (node (lf 1843297) (lf 17047347326) (lf 1843297) (lf 1843297)) (lf 13577312605488510992464)) (node (node (lf 15704899755) (lf 3424553) (lf 15704899755) (lf 15704899755)) (node (lf 663631) (lf 15435874344) (lf 663631) (lf 663631)) (node (lf 131407277777095) (lf 138553498501216) (lf 131407277777095) (lf 131407277777095)) (lf 2056419)) (node (node (lf 4362543145) (lf 3514795) (lf 4362543145) (lf 4362543145)) (node (lf 1802453) (lf 16912449580) (lf 1802453) (lf 1802453)) (lf 15638249672) (lf 1693418338862825528))) (node (node (node (lf 647199) (lf 17249050845) (lf 647199) (lf 647199)) (node (lf 1441187619047669808) (lf 3441021) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709890977949) (lf 13893173320) (lf 123709890977949) (lf 123709890977949)) (lf 1957999)) (node (node (lf 1843345) (lf 141304224686305) (lf 1843345) (lf 1843345)) (node (lf 647245) (lf 131951865233436) (lf 647245) (lf 647245)) (node (lf 1153045214564942032) (lf 126458065109076) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445818464107210014928)) (node (node (lf 12819243183) (lf 3375425) (lf 12819243183) (lf 12819243183)) (node (lf 1712335) (lf 12482723884) (lf 1712335) (lf 1712335)) (node (lf 62129454243941) (lf 16912449636) (lf 62129454243941) (lf 62129454243941)) (lf 958565)) (node (node (lf 1532061) (lf 3359079) (lf 1532061) (lf 1532061)) (node (lf 794709) (lf 123157785346106) (lf 794709) (lf 794709)) (lf 9224444023324234498218) (lf 8389615707))) (node (node (node (lf 13825851536) (lf 14093884496544902398014) (lf 13825851536) (lf 13825851536)) (node (lf 565315) (lf 3383707) (lf 565315) (lf 565315)) (node (lf 123709890928797) (lf 704591) (lf 123709890928797) (lf 123709890928797)) (lf 140203907735787)) (node (node (lf 10847144907794593103878) (lf 3482023) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1794253) (lf 12885426216) (lf 1794253) (lf 1794253)) (node (lf 6778806307) (lf 15033172054) (lf 6778806307) (lf 6778806307)) (lf 974965)) (node (node (lf 16040452263) (lf 3522881) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 647212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161893) (lf 139654889193596) (lf 7584161893) (lf 7584161893)) (lf 7852564565)) (node (node (lf 2072733) (lf 3457393) (lf 2072733) (lf 2072733)) (node (lf 6376087579) (lf 13893107776) (lf 6376087579) (lf 6376087579)) (lf 68726792478765) (lf 16980599019))) (node (node (node (lf 1712273) (lf 9445881521099197104318) (lf 1712273) (lf 1712273)) (node (lf 1646665) (lf 819207) (lf 1646665) (lf 1646665)) (node (lf 69825498701911) (lf 1695844) (lf 69825498701911) (lf 69825498701911)) (lf 140203773485287)) (node (node (lf 10920940892388331929608) (lf 3211535) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436448837) (lf 14227767336) (lf 5436448837) (lf 5436448837)) (node (lf 13134604255219359170628) (lf 16912449622) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 974947)) (node (node (lf 62126769446957) (lf 3195211) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 15033172012) (lf 1744981) (lf 1744981)) (lf 7584161833) (lf 8523800663)) (node (node (lf 69823350956079) (lf 3408249) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967070875) (lf 12885721152) (lf 14967070875) (lf 14967070875)) (lf 68726792429645) (lf 17114816699)))) (node (node (node (node (lf 1188989885118226438) (lf 1711436586065690716) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 17114325179) (lf 3219847) (lf 17114325179) (lf 17114325179)) (node (lf 68725718556701) (lf 704579) (lf 68725718556701) (lf 68725718556701)) (lf 138554573168874)) (node (node (lf 1286289) (lf 141304358904033) (lf 1286289) (lf 1286289)) (node (lf 15570903238) (lf 116558702215196) (lf 15570903238) (lf 15570903238)) (node (lf 1585320401457348688) (lf 14227783764) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 13577312605488510992432)) (node (node (lf 1351139265060642828) (lf 3522857) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 647239) (lf 16107044904) (lf 647239) (lf 647239)) (node (lf 9076870068535266394278) (lf 139653010145376) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 2056403)) (node (node (lf 1531963) (lf 3391845) (lf 1531963) (lf 1531963)) (node (lf 712789) (lf 17046683692) (lf 712789) (lf 712789)) (lf 16040960235) (lf 2056315))) (node (node (node (lf 647215) (lf 1153060609606910172) (lf 647215) (lf 647215)) (node (lf 175926223028280) (lf 3473789) (lf 175926223028280) (lf 175926223028280)) (node (lf 139103053766869) (lf 13422477384) (lf 139103053766869) (lf 139103053766869)) (lf 69826572574823)) (node (node (lf 1843393) (lf 141303419248833) (lf 1843393) (lf 1843393)) (node (lf 745551) (lf 138548935098396) (lf 745551) (lf 745551)) (node (lf 1859683) (lf 131955623329876) (lf 1859683) (lf 1859683)) (lf 9445818464107209818288)) (node (node (lf 16040468655) (lf 3408193) (lf 16040468655) (lf 16040468655)) (node (lf 1695943) (lf 12885426220) (lf 1695943) (lf 1695943)) (node (lf 7047274597) (lf 17046683748) (lf 7047274597) (lf 7047274597)) (lf 958549)) (node (node (lf 2072763) (lf 3375473) (lf 2072763) (lf 2072763)) (node (lf 696393) (lf 12483067962) (lf 696393) (lf 696393)) (lf 1941613) (lf 8389615675))) (node (node (node (lf 5435957261) (lf 9445881521099734106334) (lf 5435957261) (lf 5435957261)) (node (lf 11953868503918762827842) (lf 3441023) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 139103322218701) (lf 1695830) (lf 139103322218701) (lf 139103322218701)) (lf 140203907735783)) (node (node (lf 15503581351) (lf 3547567) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 13422362664) (lf 1925325) (lf 1925325)) (node (lf 15772475619) (lf 819286) (lf 15772475619) (lf 15772475619)) (lf 1007733)) (node (node (lf 1450033) (lf 3547567) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1695788) (lf 132506252353741) (lf 132506252353741)) (lf 62129454227497) (lf 1040503)) (node (node (lf 138551351525532) (lf 3482023) (lf 138551351525532) (lf 138551351525532)) (node (lf 14967087323) (lf 116561118134336) (lf 14967087323) (lf 14967087323)) (lf 68727060930661) (lf 16980599003))) (node (node (node (lf 14631010459) (lf 9445881518900173848766) (lf 14631010459) (lf 14631010459)) (node (lf 5436416069) (lf 10469310492) (lf 5436416069) (lf 5436416069)) (node (lf 140202833862875) (lf 16107044943) (lf 140202833862875) (lf 140202833862875)) (lf 140203773485231)) (node (node (lf 10920940896786378440712) (lf 3391773) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436448781) (lf 704552) (lf 5436448781) (lf 5436448781)) (node (lf 13134604257418583777348) (lf 17046683734) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 1007715)) (node (node (lf 35737416572945) (lf 3244363) (lf 35737416572945) (lf 35737416572945)) (node (lf 14765695186) (lf 819244) (lf 14765695186) (lf 14765695186)) (lf 7047028777) (lf 17114783975)) (node (node (lf 69823350956063) (lf 3424633) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 126456722931776) (lf 1810525) (lf 1810525)) (lf 68726792429613) (lf 2072701)))) (node (node (node (node (lf 24740957921293) (lf 14020088513050675347548) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325167) (lf 3391869) (lf 17114325167) (lf 17114325167)) (node (lf 123709890978005) (lf 819267) (lf 123709890978005) (lf 123709890978005)) (lf 138554371817676)) (node (node (lf 1843357) (lf 141304358904001) (lf 1843357) (lf 1843357)) (node (lf 127557309112518) (lf 10469687324) (lf 127557309112518) (lf 127557309112518)) (node (lf 123710025212113) (lf 123159530176596) (lf 123710025212113) (lf 123710025212113)) (lf 13577312604388730732592)) (node (node (lf 11879702699) (lf 3391789) (lf 11879702699) (lf 11879702699)) (node (lf 778319) (lf 16912449576) (lf 778319) (lf 778319)) (node (lf 9076870067985174806694) (lf 15435874404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1859795)) (node (node (lf 1126004372998013082) (lf 3424613) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794711) (lf 116560715481146) (lf 794711) (lf 794711)) (lf 16846266603) (lf 8523849851))) (node (node (node (lf 9961593105864873607174) (lf 2089087) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1441187619047669808) (lf 3539325) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709890928845) (lf 13422592072) (lf 123709890928845) (lf 123709890928845)) (lf 69826572574767)) (node (node (lf 123158188490896) (lf 1157564759124345056) (lf 123158188490896) (lf 123158188490896)) (node (lf 876623) (lf 139648446742556) (lf 876623) (lf 876623)) (node (lf 6913040483) (lf 138552693194836) (lf 6913040483) (lf 6913040483)) (lf 9445818464106941382832)) (node (node (lf 11745452199) (lf 3440961) (lf 11745452199) (lf 11745452199)) (node (lf 1827023) (lf 548908) (lf 1827023) (lf 1827023)) (node (lf 57731273498665) (lf 138553901154406) (lf 57731273498665) (lf 57731273498665)) (lf 8389566565)) (node (node (lf 1581213) (lf 3408241) (lf 1581213) (lf 1581213)) (node (lf 794697) (lf 109964048269376) (lf 794697) (lf 794697)) (lf 68726792478821) (lf 8523833403))) (node (node (node (lf 3288473609) (lf 9445881521099734106302) (lf 3288473609) (lf 3288473609)) (node (lf 13826064583) (lf 360455) (lf 13826064583) (lf 13826064583)) (node (lf 139103053717709) (lf 15034081376) (lf 139103053717709) (lf 139103053717709)) (lf 132507192058031)) (node (node (lf 15436464295) (lf 3211529) (lf 15436464295) (lf 15436464295)) (node (lf 1925339) (lf 647208) (lf 1925339) (lf 1925339)) (node (lf 13134604257418583777378) (lf 15435874390) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 958563)) (node (node (lf 35737416605737) (lf 3195205) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 14227767340) (lf 132506252353737) (lf 132506252353737)) (lf 7047258185) (lf 974951)) (node (node (lf 1564735) (lf 3252619) (lf 1564735) (lf 1564735)) (node (lf 16846135515) (lf 12885606464) (lf 16846135515) (lf 16846135515)) (lf 62129722662957) (lf 17114816747))) (node (node (node (lf 1286173) (lf 9408965512754617893054) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 10469343260) (lf 44535120437257) (lf 44535120437257)) (node (lf 123160269373646) (lf 16912449615) (lf 123160269373646) (lf 123160269373646)) (lf 9372022478413690945710)) (node (node (lf 10920940896786848227336) (lf 3227943) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 5167947789) (lf 15033172008) (lf 5167947789) (lf 5167947789)) (node (lf 1892455) (lf 15033204832) (lf 1892455) (lf 1892455)) (lf 2056439)) (node (node (lf 62126769446953) (lf 3244369) (lf 62126769446953) (lf 62126769446953)) (node (lf 14765695186) (lf 15435874348) (lf 14765695186) (lf 14765695186)) (lf 132506789404873) (lf 2089207)) (node (node (lf 12953575599) (lf 3449251) (lf 12953575599) (lf 12953575599)) (node (lf 53332555816989) (lf 131954281152576) (lf 53332555816989) (lf 53332555816989)) (lf 59930162339885) (lf 14020088513050675347548)))))
set_option maxRecDepth 524288 in
private def p2234949 : Prog := (q (q (ReplayFast.packedGroup 6 0xc1414c800e82d305a402141d184ce079c18f41cd862e01b4150415b81ca03b4186413d827a056c15d408f839607540a9805b011d056e09e83290396056c0ea806302b2078c141835d050a0b5a09ec21d03aa09b40ad813d05060d74136808c827b07340f181590279056e03c815b0616056c03c806d051d056e0e8832902b60b020e8c2e903ce0c540ea81d1040e0d5c0be82d685d30cbc0ad82c683a3039403c82e90676074415e431580c609b415d429f8222038a035c06b053d01ee0bd807a8203073c0be810082b709d413681cd03a208740ea815903c609ec143836902b60b2a0e8c21d03a201ac0e681d504da05640f1827b050e0da414f41d183ce075413681d10516039413e835f0525056e03c8314829701640a5414f82ea056a0a5c14f02950d5e0e4835682b707240ad42d5839e0dda12bc1e104ad08260eb8208840b073c10242938392078a147c0e505d108de072833883eb07cc0fa80b88383016c11b416b838205aa0e8c1d106cd09d6072833a829705dc0a5426d80c604f2019c17d006506de097814f026d04f607282bc8077000401d41398306060405c4121827206dc09e411782b2078a086c10d022d014e13a8053057e0be40318121051e0d0c0e4826d039209ec143838b01fa038a147c2bf00c60a4c127827d06b60afc031826d8336078a029c30f05aa0a3c136806306d6072c0298079011a092c14880f381e60cd21b5c06301ce078c1afc159066909b6147827905060a441ae82f304d90a3e036828e86b7072c19f431b83c60c56141835d01190c3e07382f683d704bc0a781ea85ab039c15e428f80d6039c16c82d5051e0d7417942d586760b54153430b80da0b9a149c06d05260b6a179c06300ae024216ac103057307241c54293862e0baa146c1c903960d2a136c2d901e60b2a12ec0290025095e10d8061006a004a12ac11f043d09260eb81d9066d045e08b80b882bb05740ac830e836706540af81aa828b0a2c0dc81b306b5029e0ca814480ff029c03f40b9814e02e210dc0a70435004e0538012837706ec0d9817702aa04da092c36b024908060bc8200803b007c00e40a7814e072c18d40a784920c5407480a68493092412a82b90292095c02b82d484af018c1b2424984920bca12ac1d90629092601682568413072c0a682330065029e053830a831b0e3c162414b831a052a103c2bb02b20ca2102c1750279076e0d981b90401056e0ad825b04fa04dc0dd8124831b06340ed4189839e05f41244185830a02d40c44203839e0a320f5c1cf06d905be0e7816e826b07dc09a40cb8196081a0f4c1fb070506d606581b1841206d4102414b825e052c09b417383ce0dfa0b7c1e902de0802080c37d06d101f6080807c80ff078403f4017802e00640d340d183d205cc100407d83d6080a02ec05d012101ee03d807d001d01360d881ab009a034211bc177034905c612e809080a7072c176405180a2014c10b4043809e010a03fc07f00c200d4009413182e204c2050c0a101d600040028255046d098e13182088423084413681a2833b067410b411b82360a4c0d2428d86da05f41af828d04010db60be813684d305e402c8268860f0d2419f822506990a6e18c83070536003a193c1bb03c50c5e03c828484cf03240638210826304c409b412d826e00e40968031028907be17980b881e707bc03c80f283b7099c0d24037827e00da079c1db01e50a1602b808a84ef01640d3419b867e056415f4135833604d40b5425784ae0c5a13ac34504e7039c19e425781ce0c52066c08506d902660668098812f033404b423f84ee08fa12ac28504ad091612a8244833f09d4139412583920e1204ac22106e900ce0a681248007000c019400581260252000c0010009034e06180d282430e2419340cf819e048208fc0cf023d0346068819e871f05640ad8348871b0a4413c438b83ce080a1c4c0eb01ca0cca1c3c15f032a06ba08cc01f023101fe03f8012843b039419a421b810e004a0dfc21d037e086a1c2c15b03c5096613b8258847309dc11c4383810a085a1c0c1bf030608321bfc10304050df6065813684d3080414981a68197032c134437b839e0d6e0ba8200864707c419181f306f60cc41ad81c501b90dee0f8827e86f305641a64361807201dc018806084ff039419e425d84ba00fa121c27f048509761b082428163097405841bd840e06f409b432b8656039419b4377826e06f41004369839e0da21b8c10d04a5084e10981cb0551084e1b8821286eb064c1b9c18103550dc6154815905390a2607382a68427078c0ec82a6824b072c09781368237079c10040f38236084a078c0f301e2049211ec28904790dbe0f8820c846709a40f1823305010db60fd806686d70d8c048436983ce05f41004365846a0242124c04504920802065c2750519029e06580cd014d092614682750491099e137826585120992129c0d901bd023e0f18363011d08d6129823503c5091e144824684b709fc133423b856600b415f400f801e02c411d828504b5098e1b2809084c3098c1304293850e09ba136c26d05230a4c148427d84fe09f21b3c105040508d611a828286cb0934143c289050d09ae149826a86c709f41b0c27f049d0d7e13a826886bb08d4129435b821a045c05c435983be08521abc20103c60d56143828904f50c9e19280e7064d) (ReplayFast.packedGroup 6 0xc401c8159055100e61098283048a00e202fc0e5054d01760be80f880a3073c02f821c807708dc1964003800600ea01ec155038100de06080b8801b040c131400983ea023a000c00105b2039c016400180020b4407482d880030b3403282d701360b6415881d900a201e417181c9006e0b2c03581c90562002c13d828700fa018c141835d00ba099412282cf052e0b7406882d502f6003411c800905ca061c0188001007900260318009011901e6158806d0596031c01b406581ca0b6201bc06505b201ec172807900a200da03dc0890036099c0fe807480a3056416e403783b2018c18d401b814e006c0ef80c905c607c411081b900a20dc401b811f00f5032606380c8814f006c0ef8061018e029c064c38f00c60b8416c805f03b20d92053c0c9014e071c07040c980c605440eb80770636031e0e582dc814f029c0ca809782be025c0a3401b8036015c1338063011201d40c380310696056401c82430123093c048401b837203bc0dc81f104ce077c04480e706e20c3408f802f0036038c05480a3041602640a1821481570b2413f8331067a0de405581bb06a502ae17280ab04f6081c1a640c38146035c0b040bf8056004a05bc21b043102c606b81aa813f05f40d8408f82220832034c1d50255014e11a82f2809700fc029832905ae00b417a813d066200ac0098199057609b4197832303be086c10b40478096011c0b580be80a7014c173832905ae01b4034832f05ea09b415d4053865a0ca40a981cb05ae05dc15d805900a60bd40318209011e05540f08331049e0a2c13882850402069403b832f03160c8c10b405380b2054c0e5817700de01c4152832f03da08040c482690516001c12d8121013a014c01fc0e70649005e0a981cb03c60554141827b04e20914132817700b200fc09081a7002e027c029408f80f2023a057c0e7005502b60be82088013072c031816f001102ae1a6815904e60cf40ec800b005a0c0a03dc1dd04ad001600282590019003e127827d049a09940e5832702750026004807a801b0024058400b80c60a4a004c0b7015e02b4055800d00160024073800e816f06f418f80c70192030c05b812d019a0504190831d03ce0754111821102f20b4a096c0af015a02ac006800b001208a405b812d0642064418e822305e207140de831f0392078c05b812d0642064418e80af015a02ac006800b00120a040cf829b037a0c7c06480c302ea054c0d1412d85e204b405780ad015600340058009056e056414d412d837a07540e8829504fa0c7c0e481e4816f0c6405b8159056d02de18981f3044a0c7411681bd063e0c640e780d7005a0bc40e28293045e09e4141827b064209ac1228265016e057c147813f03ba065402a816d025a0ada05bc12f016d089611681bd063e0c640e780c9018605d4112422f837a0c7c0e8838d03b508b605780ad015600340058009045108ae08380b8845307640074225834609c413e81e3038a00b4178422382a60c6210fc01b0085037606e80bb030208320cdc115033507ce074830883cb078c0e2c063056d06f60de8311015e02b4055800d00160024072800e837b0c4c0ddc0e703730444071419b821202e2095c1e7046503e60e781bc8023004407c4123824608ba017c123005d047e091811e808704ac021402b8056010a085c10b008504260848042820f041c021402d805a010a06bc0d7008504a60948042824f049c021411d823a010a06ac0d50085043e0878042822b04540214191844a010a089c1130085009e0138042828308b402141118222010a086c22b008503ee1118042819b08a402140c583220dca05dc1c503e6037205bc0c501920502029c0bb000a06ec0694043857e066c16d810d008605f419f404385320be40318043021a0d5c0ec833280870a6408681fd037207940f6805305d6077c04281870086033407d8219043e08c40cc80370329010e0218169016e095214cc10d053207b403482ea85330b6c086833f033601fe101812f005300a403f410d8532043417c429985b60cfc14c81df057e05640e5833303b2015c03181e305060d74122836105090a66044834503aa014a12bc19504290436038834281bb043406e41e983be07a20edc1d50525029e05381da826b04d40ed41b384ae076a09fc1b303b5013609f804c80ff01fc0ed412d825a076a147c38703b500d601a81da832f065c0ed41918322076a0a1c14303b507760ee81da82c704fc0b141e183c2076a0afc15f03b5051e0a381da832b06540ed4099827e02620b0c13f02c108060f6820084ef08841b7424982f209da0edc33703b6039c0168340846705f41ab41db86560bf411981db069d08ce119829f068108ce073833683b70b0c031834702b2072c12482df02fa076c11982d48493018c1a3815903960a2c13e824903c509b60ac82f3049a081e132828704d906f61328287037906761aa81b082ff040c10340cb839e07ac0be80ca817f07dc0ce404582fe011405f8120840f05e40d841bb84b2097a0c3c1df040d029e0ee80a682ab055412d827d0376078a059c0b3016e061a03dc15903aa078c13d828705060d740f3805d00fa01ec1ab426d82fa0b52133c02301c503460b780d105b903e6015825d00a5033e07c80ce843b05d41314135830204d2103c08500c1070613881c081f703ec08f400f8626)) (q (ReplayFast.packedGroup 6 0x1c4002801b0565003e008800f003a002c17f800503ce01fc0044011800e00b4004800f000e017c005801105de03a417b4011800e02a40078005005e0022007c007000a006c01680a680170014004801100d1001e003800d001600240e5800502e60a2c12d80330051002e00481cb000a05cc145827d03aa002a006c00d00e20092006c00500360c3a003c06f000e00140ea800906d20a2c13e800b80460c3c0ac800a800f01bc002801b009a0c02002c001000e00a40024007800a004c004800702ee072c01181b704b6039c145807100de05fc19d4007800a004c004800d004601c4003835102fa040c0da81ea800f02440428081000e026c04c808d023d00360378004800f025c12e40058046004c004801f0002015c00680110396056407780eb05e605c41268251001e08f4123826504c2011409880a1000a001c00c80ff01e20082006c04d0046004c006802581ce0cea006c01f002600240e780110002015c0be80ad001a009200fc30f0025007600481530319004e0168012802f01740714013804600ac00980270012005c008801f0372010c1a880470039007e0d081b901b600dc00040178056004c01380090022056400f8047002e0ce417081d9040e09ec149401781b600040a78145002d007e02181fd003b007c00e80308057004c031807b0026009c01a806b008e002401d802b04e900d603d8013006a00f40398274807b00240ac81d3000205dc01e807d0412062c127808f050a01dc04d80e506460cea01ac00900f6074c0098027020a0564015803b02b600d40eb80af02fa000201ac0d70126057c05281af02da0154131402b820a0142009c027010a0bdc01a806b01ca01ec021801d0056007c00980830092019c0278060806b009c0588043003a00c40dc801e806302140418035009200c40334039860201e40dc807a806f0d4419d81d9002d00d60418074801300d4004802d05f5002619a800901ca00fa004c0e301fa00d4088834b051a004400481d505720a2c13e81e302920b041c7804102b9002601a81110696000419a81d90012016c1604009866a076401a810f0112041c05c8111069600241a48307012a021404f809b024e01dc0d681ab00aa052404582c106c6002a01ac0e7066900c60b48060804b009400980870069002600481848037004400d81d5000200c4036802305e6092c127829104fa00dc07982ec806f072c08b4031837204f200dc1d506960a34163801100720b8a004c0090062006c01b8001051a0d2c0168301058e075401cc15900a500de00d803102da03f40e481e703fe0a2c13e81db00ca00c400d80fd039205b40f381ff051609f401c81da8037006c0558036815f06740f14037806e059c09480ae815703d407b80ae80eb021403a401b82ca03040d4801b0456012a00dc0c102ca006c06d80c1001202aa00dc01b017102be0238085013d00c60168030815702bc08c403180020024008830101fa0acc01880ab03ce0bec06582f701d202a417740ab818200240238085015e07bc0b38165015500c601880b180f201ea057c009016502ae04d8049003d02a606b815f0151022604680890171029e17f8009060102960af80b080eb012404d405d81fa017200fc01f00e9006e085801a804b009400d406f80de006a051c20f0245027e10a80aa8137085c0554099837e02aa043c0870155020604080aa812f06640554095832602aa049c1950155024611380aa811f0774055408d83f202aa044c1f7015502160ef80aa810707ec055407d8396055201ac1e100690016049800480bf056402f401180c6004203dc03f05e901ce004803a80d703ec055405b80ae049201fc13d0156016c01f803a80b70aec000832900b6072c031815501210136039801a807f012c01f8190809302140554047832202aa021c0d9020e037a020c0d70151002603880090212094c03d403580c200d40094009821a04e40268009021a010405c80d5008606b40cb80be8087010405c819b021a08340e1838101aa002405f81970092025c0d54041808202ac086804b027a01c4004804700d50026020810d0012035c03e811101ba033c021407d80e201ee02080ab021a012c09e807981ca0bda026c0bb011d002608680710082002405c818301aa058c0264009821a02d40c0800900960104055810d030202d4004813d00d703b4177406582ba0ad40ab82c0808f043406b815f018901060238041022a09da023c183008301040f8810d01720474084821f03be02da020c1f1021a064c1ac8065012a010409a80990146058a020c10d0326060403281ad03e2011c0f4804080cb06040938276805f0534097810080470af400880e70475004615e80230022026415e80e701860292011c0e9056900460f08089057a076403280ab002204f400980e3006a008c030802f010606e403a4065857a02bc0d9405f82a60b140ab82b50073035c0a480a8804f009c00d40318226006e144802d05520a8c000803900360abc035827b050e0da4156828306ba073414e401b85460aa4000803100d609ec143809f00be0a9400d829c806303f403282a9039600c4097814d00d609ec132813680cb0004154817700ca0aaa035c2a30072084a032c001055205b40be8277055900e6031829c8063000414e82a300ae018c109828306ba0a1403b81e100c2) (q (ReplayFast.packedGroup 2 0x2e002800f03420034008802d0015000e00481cb001e0014011814b00b200340f381a1003a05dc103818904d2080c08d8241017a0054099818f01a6097c11c823f0005002e00781a1003a003400580b0802307f407580a30095003600680090396003c0028011029600a2006c0050036003401c4011858e) (ReplayFast.packedGroup 1 0x4004800f000a003401180070016079c0d0801d002e09bc124800306f60a2c04e825b0409))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2234949 : (runProg 5 (evenMask 217) (s2234949,get4 s2234949 0) p2234949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h66 h76 h90 h91 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u90 (R u76 (R u66 Z480 66) 76) 90)
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u76 Z1423 76) 90) 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u94 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u92 92) u122 122)
  have u82 := (R (R (R u90 (R (R Z1338 u74 74) u89 89) 90) u92 92) u122 122)
  have u30 := (R u94 Z1500 94)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u75 := (R (R (R u76 (R (R Z596 u68 68) u74 74) 76) u92 92) u108 108)
  have u80 := (R (R (R u76 (R (R Z598 u68 68) u74 74) 76) u92 92) u108 108)
  have u79 := (R u80 (R u75 (R u71 Z736 71) 75) 80)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u82 (R u66 Z904 66) 82) 90)
  have u86 := (R u90 (R u82 (R u66 Z907 66) 82) 90)
  have u114 := (R u90 (R u82 (R u66 Z910 66) 82) 90)
  have u107 := (R u91 (R u76 (R u75 Z529 75) 76) 91)
  have good : Claims4 f s2234949 := ⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3180 u30 30) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z1586 91),Z3862,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2339,Z4077,Z2339,Z2339⟩,Z2781⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z3292,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u44 Z1833 44),Z3964,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2434 u79 79) u107 107),Z4130,(R (R Z2434 u79 79) u107 107),(R (R Z2434 u79 79) u107 107)⟩,Z2859⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z3509,(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨(R u101 Z1939 101),(R (R Z3993 u84 84) u114 114),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2615,Z4148,Z2615,Z2615⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),Z3762,(R (R u91 (R Z1389 u89 89) 91) u92 92),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩,⟨(R (R (R (R Z2167 u74 74) u98 98) u108 108) u122 122),(R Z4013 u86 86),(R (R (R (R Z2167 u74 74) u98 98) u108 108) u122 122),(R (R (R (R Z2167 u74 74) u98 98) u108 108) u122 122)⟩,(R (R (R Z2695 u84 84) u114 114) u124 124),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z3184 u30 30) u64 64),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1606,Z3875,Z1606,Z1606⟩,⟨Z2358,Z4103,Z2358,Z2358⟩,(R (R Z2805 u86 86) u114 114)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z3300,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z3974 u114 114),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u80 Z2465 80),(R Z4134 u114 114),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z2887⟩,⟨⟨(R u71 Z1161 71),Z3531,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z3998 u84 84),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2647,(R Z4154 u114 114),Z2647,Z2647⟩,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u94 (R u90 Z1527 90) 94),Z3780,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u60 (R u44 Z2231 44) 60),(R Z4057 u107 107),(R u60 (R u44 Z2231 44) 60),(R u60 (R u44 Z2231 44) 60)⟩,(R u101 Z2742 101),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3232 u64 64),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z3880,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨Z2367,Z4114,Z2367,Z2367⟩,Z2833⟩,⟨⟨Z917,(R Z3316 u124 124),Z917,Z917⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z3980 u84 84) u86 86),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u57 Z2493 57),Z4139,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z2911⟩,⟨⟨(R u71 Z1172 71),Z3618,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4005 u86 86),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u60 Z2656 60),Z4163,(R u60 Z2656 60),(R u60 Z2656 60)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u94 (R u90 Z1539 90) 94),Z3828,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u37 Z2285 37),Z4068,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z2760,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3260,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),(R Z3923 u107 107),(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z1817 u67 67) u97 97) u107 107)⟩,⟨Z2380,(R Z4120 u114 114),Z2380,Z2380⟩,Z2841⟩,⟨⟨(R Z992 u18 18),Z3353,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3989 u84 84),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R Z2564 u18 18),(R Z4143 u107 107),(R Z2564 u18 18),(R Z2564 u18 18)⟩,(R u57 Z2919 57)⟩,⟨⟨Z1195,Z3635,Z1195,Z1195⟩,⟨(R u121 Z2096 121),(R (R Z4009 u86 86) u107 107),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u60 Z2662 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z1557,Z3858,Z1557,Z1557⟩,⟨(R u101 Z2313 101),Z4072,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z2768,(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3181 u30 30) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1590 91),Z3864,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2345,Z4078,Z2345,Z2345⟩,Z2793⟩,⟨⟨(R u94 (R u80 Z694 80) 94),Z3293,(R u94 (R u80 Z694 80) 94),(R u94 (R u80 Z694 80) 94)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),Z3965,(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨Z2435,Z4131,Z2435,Z2435⟩,(R Z2880 u64 64)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z3510,(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z3994 u84 84),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2626,Z4151,Z2626,Z2626⟩,(R u121 Z2939 121)⟩,⟨⟨(R u60 Z1412 60),Z3763,(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R (R (R (R Z2169 u74 74) u98 98) u108 108) u122 122),(R Z4015 u86 86),(R (R (R (R Z2169 u74 74) u98 98) u108 108) u122 122),(R (R (R (R Z2169 u74 74) u98 98) u108 108) u122 122)⟩,(R (R (R Z2697 u84 84) u114 114) u124 124),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R u94 Z3200 94),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1628 u30 30) u64 64),Z3876,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2359,Z4104,Z2359,Z2359⟩,Z2806⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z3304,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u37 Z1873 37),Z3976,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2482 u108 108),Z4135,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z2906⟩,⟨⟨(R u71 Z1163 71),Z3614,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z4001 u86 86),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨Z2648,(R Z4156 u114 114),Z2648,Z2648⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u94 (R u90 Z1532 90) 94),Z3784,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u60 (R u44 Z2235 44) 60),Z4058,(R u60 (R u44 Z2235 44) 60),(R u60 (R u44 Z2235 44) 60)⟩,Z2748,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z3234 u64 64),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3881,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2368,(R Z4116 u107 107),Z2368,Z2368⟩,Z2834⟩,⟨⟨(R Z943 u27 27),Z3335,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u101 Z1891 101),(R Z3984 u84 84),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2497 57),(R Z4140 u107 107),(R u57 Z2497 57),(R u57 Z2497 57)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u71 Z1174 71),Z3619,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2033,(R Z4006 u86 86),Z2033,Z2033⟩,⟨(R u60 Z2658 60),Z4167,(R u60 Z2658 60),(R u60 Z2658 60)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u94 (R u90 Z1545 90) 94),Z3829,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u37 Z2291 37),Z4069,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2762,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u80 (R u71 Z369 71) 80),Z3261,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1818,(R Z3927 u114 114),Z1818,Z1818⟩,⟨Z2388,(R Z4121 u114 114),Z2388,Z2388⟩,Z2843⟩,⟨⟨(R Z993 u18 18),Z3384,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨(R u37 Z1906 37),(R Z3990 u84 84),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R Z2565 u18 18),(R Z4145 u107 107),(R Z2565 u18 18),(R Z2565 u18 18)⟩,(R u57 Z2920 57)⟩,⟨⟨Z1197,Z3663,Z1197,Z1197⟩,⟨Z2117,(R Z4010 u86 86),Z2117,Z2117⟩,(R u60 Z2665 60),(R u57 Z3011 57)⟩,⟨⟨Z1562,Z3859,Z1562,Z1562⟩,⟨(R u101 Z2317 101),(R Z4073 u114 114),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z2770,(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u12 12),(R (R Z3182 u30 30) u64 64),(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨(R u91 Z1592 91),Z3868,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2348,(R Z4087 u107 107),Z2348,Z2348⟩,(R (R Z2801 u86 86) u114 114)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z3298,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z3971,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z4132 u107 107),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z2881 u64 64)⟩,⟨⟨(R (R Z1102 u18 18) u30 30),Z3515,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z3995 u84 84),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2642,Z4152,Z2642,Z2642⟩,(R u121 Z2940 121)⟩,⟨⟨Z1447,Z3776,Z1447,Z1447⟩,⟨(R u60 (R u44 Z2226 44) 60),(R Z4016 u86 86),(R u60 (R u44 Z2226 44) 60),(R u60 (R u44 Z2226 44) 60)⟩,(R u101 Z2729 101),Z3105⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3205 u122 122),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z3877,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2361,(R Z4106 u107 107),Z2361,Z2361⟩,Z2811⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z3310,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u37 Z1879 37),Z3978,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2488,Z4136,Z2488,Z2488⟩,Z2909⟩,⟨⟨(R u71 Z1165 71),Z3615,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4002 u86 86),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u60 Z2649 60),(R Z4157 u114 114),(R u60 Z2649 60),(R u60 Z2649 60)⟩,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u94 (R u90 Z1533 90) 94),Z3826,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u60 (R u44 Z2237 44) 60),(R Z4059 u114 114),(R u60 (R u44 Z2237 44) 60),(R u60 (R u44 Z2237 44) 60)⟩,Z2753,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3258,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1734 u2 2),Z3883,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2369,(R Z4117 u107 107),Z2369,Z2369⟩,Z2837⟩,⟨⟨(R u91 Z961 91),Z3339,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u101 Z1892 101),(R Z3987 u84 84),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2525 121),(R (R Z4141 u107 107) u114 114),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u57 Z2915 57)⟩,⟨⟨Z1182,Z3620,Z1182,Z1182⟩,⟨Z2051,(R Z4007 u86 86),Z2051,Z2051⟩,Z2660,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u94 (R Z1550 u86 86) 94),Z3830,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u101 Z2304 101),Z4070,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2764,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z3262,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R u44 Z1829 44),(R Z3960 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2411,Z4124,Z2411,Z2411⟩,Z2847⟩,⟨⟨(R Z994 u18 18),Z3452,(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R u37 Z1909 37),(R (R Z3991 u84 84) u107 107),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2567 u18 18),(R Z4146 u107 107),(R Z2567 u18 18),(R Z2567 u18 18)⟩,(R u57 Z2923 57)⟩,⟨⟨Z1199,Z3665,Z1199,Z1199⟩,⟨(R (R (R Z2164 u98 98) u108 108) u122 122),(R (R Z4011 u86 86) u114 114),(R (R (R Z2164 u98 98) u108 108) u122 122),(R (R (R Z2164 u98 98) u108 108) u122 122)⟩,(R u60 Z2667 60),(R u121 Z3036 121)⟩,⟨⟨Z1563,Z3860,Z1563,Z1563⟩,⟨Z2329,Z4074,Z2329,Z2329⟩,Z2771,Z3158⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z3183 u30 30),Z261,Z261⟩,⟨(R u91 Z1597 91),Z3874,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2356,(R Z4091 u114 114),Z2356,Z2356⟩,(R (R Z2804 u86 86) u114 114)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z3299,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z3972 u107 107),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2463,Z4133,Z2463,Z2463⟩,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z1158 71),Z3528,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z3997 u84 84),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2646,(R Z4153 u114 114),Z2646,Z2646⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z1499 u89 89),Z3778,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u60 (R u44 Z2229 44) 60),Z4056,(R u60 (R u44 Z2229 44) 60),(R u60 (R u44 Z2229 44) 60)⟩,(R u101 Z2734 101),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3211,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z1631 u16 16) u64 64),Z3879,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2366,(R Z4108 u114 114),Z2366,Z2366⟩,Z2815⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z3311 u124 124),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u37 Z1880 37),Z3979,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2490 57),Z4138,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z2910⟩,⟨⟨(R u71 Z1167 71),Z3616,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z4003 u86 86),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2651,Z4160,Z2651,Z2651⟩,(R u57 Z2951 57)⟩,⟨⟨(R u94 (R u90 Z1538 90) 94),Z3827,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u60 (R u44 Z2240 44) 60),Z4067,(R u60 (R u44 Z2240 44) 60),(R u60 (R u44 Z2240 44) 60)⟩,Z2758,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3259,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),(R Z3901 u86 86),(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩,⟨Z2372,Z4119,Z2372,Z2372⟩,Z2839⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z3352,(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u101 Z1901 101),(R Z3988 u84 84),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2563 u18 18),(R Z4142 u107 107),(R Z2563 u18 18),(R Z2563 u18 18)⟩,(R u57 Z2916 57)⟩,⟨⟨Z1193,Z3633,Z1193,Z1193⟩,⟨Z2054,(R Z4008 u86 86),Z2054,Z2054⟩,(R u60 Z2661 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z1553,Z3854,Z1553,Z1553⟩,⟨(R u101 Z2310 101),(R Z4071 u107 107),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z2766,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z652,Z3263,Z652,Z652⟩,⟨Z1831,(R Z3961 u86 86),Z1831,Z1831⟩,⟨(R (R Z2430 u79 79) u107 107),Z4128,(R (R Z2430 u79 79) u107 107),(R (R Z2430 u79 79) u107 107)⟩,Z2858⟩,⟨⟨(R Z996 u18 18),Z3501,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u37 Z1912 37),(R Z3992 u84 84),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2594,(R Z4147 u114 114),Z2594,Z2594⟩,(R u121 Z2935 121)⟩,⟨⟨Z1200,Z3691,Z1200,Z1200⟩,⟨(R (R (R Z2166 u74 74) u108 108) u122 122),(R Z4012 u86 86),(R (R (R Z2166 u74 74) u108 108) u122 122),(R (R (R Z2166 u74 74) u108 108) u122 122)⟩,Z2679,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z1584 91),Z3861,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2333,Z4075,Z2333,Z2333⟩,Z2772,(R Z3179 u64 64)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2234949 ok2234949)
