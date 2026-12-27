import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1724139 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6936768500368374268044) (lf 59930430971941) (lf 14362787894)) (node (lf 5436219409) (lf 12416639145) (lf 1859763) (lf 5436219409)) (node (lf 119307280507017) (lf 12027628456416746422278) (lf 3309867) (lf 119307280507017)) (node (lf 29140078338083) (lf 12544200349672429617172) (lf 3449251) (lf 29140078338083))) (node (node (lf 10000343173) (lf 35737416622125) (lf 131407143526599) (lf 1597536)) (node (lf 46731190509587) (lf 103916399599773) (lf 1040475) (lf 46731190509587)) (node (lf 121508719763613) (lf 8560262138234951729288) (lf 3277119) (lf 121508719763613)) (node (lf 95119098552453) (lf 53332287234073) (lf 11543085063) (lf 95119098552453))) (node (node (lf 1630343) (lf 12282388643) (lf 15638241481) (lf 1753214)) (node (lf 99516339658901) (lf 105015844126878) (lf 3178761) (lf 99516339658901)) (node (lf 10671579287) (lf 7315497029) (lf 3244363) (lf 10671579287)) (node (lf 100616656707747) (lf 53332555767885) (lf 10201333784) (lf 100616656707747))) (node (node (lf 9887797121270329483268) (lf 846776247694688404) (lf 15906726061) (lf 9887797121270329483268)) (node (lf 118207768879251) (lf 55531042086981) (lf 3490073) (lf 118207768879251)) (node (lf 53328528744465) (lf 53331750363153) (lf 3490145) (lf 53328528744465)) (node (lf 8560081976655523119240) (lf 53332690051153) (lf 98967589650476) (lf 8560081976655523119240)))) (node (node (node (lf 1597573) (lf 8707709976289488437388) (lf 1603340847951945764) (lf 12483264570)) (node (lf 11879587985) (lf 12416622745) (lf 2023639) (lf 11879587985)) (node (lf 1269787) (lf 8486430125394151096454) (lf 3424565) (lf 1269787)) (node (lf 29139809902597) (lf 990909030104334484) (lf 3391869) (lf 29139809902597))) (node (node (lf 11074183301) (lf 35737416572945) (lf 9076843046387410583718) (lf 1032259)) (node (lf 46731190542357) (lf 1564735) (lf 1720444884026638398) (lf 46731190542357)) (node (lf 8117414155484147122316) (lf 745539) (lf 3440961) (lf 8117414155484147122316)) (node (lf 125905424130181) (lf 14564384921) (lf 1105984) (lf 125905424130181))) (node (node (lf 40134926082057) (lf 1482805) (lf 15638012073) (lf 15301853284)) (node (lf 99516339626117) (lf 175926223028256) (lf 3162383) (lf 99516339626117)) (node (lf 14966579351) (lf 14832738501) (lf 3178833) (lf 14966579351)) (node (lf 6715398561535624495238) (lf 68725987057693) (lf 98966515908636) (lf 6715398561535624495238))) (node (node (lf 139271) (lf 170428463505446) (lf 130307497500845) (lf 139271)) (node (lf 118209782210711) (lf 117111747322053) (lf 3375389) (lf 118209782210711)) (node (lf 88521290514584) (lf 14430150867) (lf 3424613) (lf 88521290514584)) (node (lf 1400875) (lf 12986944728738600517664) (lf 14362705964) (lf 1400875)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 1062977070778040516) (lf 14227767360)) (node (lf 10134659219) (lf 105015911211163) (lf 16577650871) (lf 10134659219)) (node (lf 120409073885339) (lf 57729796874309) (lf 3359031) (lf 120409073885339)) (node (lf 55528894275589) (lf 8191327264458147414166) (lf 3506557) (lf 55528894275589))) (node (node (lf 1105927) (lf 11879686313) (lf 57731139051561) (lf 1015887)) (node (lf 46732801122309) (lf 35738356211743) (lf 3227907) (lf 46732801122309)) (node (lf 4228112411) (lf 1794243) (lf 3178821) (lf 4228112411)) (node (lf 125906229436549) (lf 977398781112287384) (lf 1695879) (lf 125906229436549))) (node (node (lf 110511187370117) (lf 169328347742228) (lf 68726792478821) (lf 110511187370117)) (node (lf 6641530511650192507012) (lf 581699) (lf 3293455) (lf 6641530511650192507012)) (node (lf 35736342749209) (lf 778319) (lf 3490133) (lf 35736342749209)) (node (lf 22542605918217) (lf 121510330736797) (lf 10469769244) (lf 22542605918217))) (node (node (lf 9961593105864873607174) (lf 101717107859607) (lf 13503584176538449985582) (lf 9961593105864873607174)) (node (lf 1253401) (lf 125908377247941) (lf 3522845) (lf 1253401)) (node (lf 1306066984232058915) (lf 14430134419) (lf 3457383) (lf 1306066984232058915)) (node (lf 129205167038635) (lf 15504023779) (lf 100067638165556) (lf 129205167038635)))) (node (node (node (lf 4630585349) (lf 12819226791) (lf 1892455) (lf 1032256)) (node (lf 1220629) (lf 846779546229620890) (lf 1024107) (lf 1220629)) (node (lf 10478164982626875818004) (lf 99135754527523827993837576) (lf 3506487) (lf 10478164982626875818004)) (node (lf 99517413499043) (lf 1777753) (lf 3408255) (lf 99517413499043))) (node (node (lf 581639) (lf 12550840499) (lf 15638257865) (lf 14228095060)) (node (lf 99516339626131) (lf 69823216705591) (lf 3350935) (lf 99516339626131)) (node (lf 6375858207) (lf 5436448837) (lf 3408201) (lf 6375858207)) (node (lf 30239724216359) (lf 1810525) (lf 1032199) (lf 30239724216359))) (node (node (lf 7379382255801213173892) (lf 103915996881045) (lf 68726792233005) (lf 7379382255801213173892)) (node (lf 30238650343447) (lf 1859779) (lf 3227927) (lf 30238650343447)) (node (lf 35736342732817) (lf 1958095) (lf 3342687) (lf 35736342732817)) (node (lf 10920688686960707141640) (lf 69825498701915) (lf 13087604776) (lf 10920688686960707141640))) (node (node (lf 3288473613) (lf 9076653868811560468630) (lf 2023651) (lf 3288473613)) (node (lf 10330573015638421454868) (lf 7822338331541218279556) (lf 3178789) (lf 10330573015638421454868)) (node (lf 1351717) (lf 1531274456747122756) (lf 3211631) (lf 1351717)) (node (lf 59926672416805) (lf 15504007331) (lf 12080611380) (lf 59926672416805))))) (node (node (node (node (lf 1106053) (lf 8707709976289488486564) (lf 57731139018789) (lf 12214599734)) (node (lf 82209907429036952849055752) (lf 12416639129) (lf 1728691) (lf 82209907429036952849055752)) (node (lf 119307280490633) (lf 12027736546106338197510) (lf 3178801) (lf 119307280490633)) (node (lf 55528894275619) (lf 990910679573217476) (lf 3187075) (lf 55528894275619))) (node (node (lf 11074084997) (lf 35737416622121) (lf 9076870068535266394310) (lf 15435874371)) (node (lf 46732801122323) (lf 103915996946589) (lf 1040443) (lf 46732801122323)) (node (lf 121508719730837) (lf 8560262142083443769480) (lf 3350935) (lf 121508719730837)) (node (lf 125905692598437) (lf 119311441764553) (lf 11543830572) (lf 125905692598437))) (node (node (lf 1122313) (lf 12282388627) (lf 15638241449) (lf 1015904)) (node (lf 117108525703317) (lf 105015575691422) (lf 3227913) (lf 117108525703317)) (node (lf 12819095707) (lf 5167947789) (lf 3260747) (lf 12819095707)) (node (lf 100617059377319) (lf 68725987057749) (lf 10201563160) (lf 100617059377319))) (node (node (lf 95118293082253) (lf 846777897163456660) (lf 15906676941) (lf 95118293082253)) (node (lf 118208171548823) (lf 55531042021381) (lf 3522841) (lf 118208171548823)) (node (lf 53330676293657) (lf 12396576851988690042896) (lf 3514795) (lf 53330676293657)) (node (lf 8560118005452542083208) (lf 53332690051105) (lf 11543273516) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 1603338648727093284) (lf 12483280954)) (node (lf 7674638256168252833928) (lf 12416524441) (lf 2023607) (lf 7674638256168252833928)) (node (lf 10404369013426501148690) (lf 8486466157489704943750) (lf 3473717) (lf 10404369013426501148690)) (node (lf 55528894308389) (lf 990910679573102740) (lf 3416479) (lf 55528894308389))) (node (node (lf 13221666949) (lf 11215841098488869093392) (lf 9076870068535266164902) (lf 1597566)) (node (lf 46730922074117) (lf 35738356244535) (lf 3162371) (lf 46730922074117)) (node (lf 8117414157133615890572) (lf 12175328519692063703106) (lf 3506497) (lf 8117414157133615890572)) (node (lf 99517413499013) (lf 14564368585) (lf 1597447) (lf 99517413499013))) (node (node (lf 79791760605864921497911300) (lf 20669964324) (lf 7449976939) (lf 15436054630)) (node (lf 117108525670533) (lf 1441187619047604256) (lf 3211535) (lf 117108525670533)) (node (lf 14966841503) (lf 8707854109071898083468) (lf 3211601) (lf 14966841503)) (node (lf 8486285992611741450374) (lf 68725718556749) (lf 100066027552796) (lf 8486285992611741450374))) (node (node (lf 253969) (lf 170428463505430) (lf 1957999) (lf 253969)) (node (lf 6715326495144419672198) (lf 125908377215173) (lf 3391773) (lf 6715326495144419672198)) (node (lf 88521290481808) (lf 14698586323) (lf 3457381) (lf 88521290481808)) (node (lf 10994736881380318609451) (lf 12986944728738600452128) (lf 126455380754476) (lf 10994736881380318609451)))) (node (node (node (lf 1597603) (lf 12819243183) (lf 1062977070778040484) (lf 786496)) (node (lf 10403094675) (lf 855787295844221098) (lf 1908953) (lf 10403094675)) (node (lf 120409073868947) (lf 44535120437257) (lf 3408183) (lf 120409073868947)) (node (lf 88255274378863047984037892) (lf 9076798002144061571222) (lf 3539325) (lf 88255274378863047984037892))) (node (node (lf 73735) (lf 11879686289) (lf 15638257893) (lf 1695868)) (node (lf 86321931657363) (lf 69823350956087) (lf 3252619) (lf 86321931657363)) (node (lf 6375596059) (lf 1925339) (lf 3227973) (lf 6375596059)) (node (lf 8412526037914533249156) (lf 14967087323) (lf 1106016) (lf 8412526037914533249156))) (node (node (lf 110511187435657) (lf 103916265447589) (lf 68726792478765) (lf 110511187435657)) (node (lf 7822122132367603810436) (lf 1614019) (lf 3326223) (lf 7822122132367603810436)) (node (lf 53330676293663) (lf 909391) (lf 3539285) (lf 53330676293663)) (node (lf 26940786663433) (lf 121510666338508) (lf 10469998620) (lf 26940786663433))) (node (node (lf 1302673) (lf 9076653869361651925158) (lf 16040943847) (lf 1302673)) (node (lf 48929945346069) (lf 117111747289221) (lf 3359011) (lf 48929945346069)) (node (lf 11208532131) (lf 1744981) (lf 3539303) (lf 11208532131)) (node (lf 26941055131661) (lf 15772459235) (lf 12080119860) (lf 26941055131661)))) (node (node (node (lf 4630618117) (lf 16040452263) (lf 1612349146718330950) (lf 13422362691)) (node (lf 29138736029715) (lf 855786745484361882) (lf 1024091) (lf 29138736029715)) (node (lf 10478164982626875817996) (lf 99135754527527676485877768) (lf 3522871) (lf 10478164982626875817996)) (node (lf 125905692565667) (lf 53332287332425) (lf 3441023) (lf 125905692565667))) (node (node (lf 1122439) (lf 12148170915) (lf 15638257833) (lf 14228111444)) (node (lf 117108525670547) (lf 96114251522628260181950494) (lf 3449251) (lf 117108525670547)) (node (lf 10805829783) (lf 6241787981) (lf 3424585) (lf 10805829783)) (node (lf 56628003282983) (lf 53332555817045) (lf 1106046) (lf 56628003282983))) (node (node (lf 1155085) (lf 846777897163571364) (lf 13429720636300764741676) (lf 1155085)) (node (lf 10256632915856606773254) (lf 1613893) (lf 3408153) (lf 10256632915856606773254)) (node (lf 53328528777233) (lf 1712209) (lf 3375457) (lf 53328528777233)) (node (lf 10920940888539839889416) (lf 69825498701855) (lf 11275075624) (lf 10920940888539839889416))) (node (node (lf 3288473609) (lf 101717107974313) (lf 2023635) (lf 3288473609)) (node (lf 10330573015638421454856) (lf 8412634141899923931268) (lf 3326247) (lf 10330573015638421454856)) (node (lf 24741763391523) (lf 1531274456747122708) (lf 3285391) (lf 24741763391523)) (node (lf 59926672416781) (lf 15772442787) (lf 12080627764) (lf 59926672416781))))) (node (node (node (node (lf 1204357) (lf 8707709976289488486540) (lf 59930162274341) (lf 12214829110)) (node (lf 10805715085) (lf 101716973658265) (lf 135255098540210) (lf 10805715085)) (node (lf 7969822186296669536392) (lf 127008023060679) (lf 3309873) (lf 7969822186296669536392)) (node (lf 29140078370853) (lf 990910679573217428) (lf 3219847) (lf 29140078370853))) (node (node (lf 13221568645) (lf 35737416605737) (lf 9076870068535266394278) (lf 1015875)) (node (lf 15944596496389) (lf 103916332548252) (lf 208915598770268) (lf 15944596496389)) (node (lf 6936696433977169445004) (lf 8560262142083443753096) (lf 3375425) (lf 6936696433977169445004)) (node (lf 99517145063557) (lf 14564384981) (lf 12214255623) (lf 99517145063557))) (node (node (lf 22541666164741) (lf 12550824099) (lf 1908937) (lf 1032288)) (node (lf 99516071190661) (lf 1441187619047604256) (lf 3326217) (lf 99516071190661)) (node (lf 14966579355) (lf 7315496973) (lf 3293515) (lf 14966579355)) (node (lf 127005875314855) (lf 53332555767837) (lf 10201579544) (lf 127005875314855))) (node (node (lf 95118293049477) (lf 1499191) (lf 15906676909) (lf 95118293049477)) (node (lf 118209782161559) (lf 97926090784102505085681668) (lf 3244315) (lf 118209782161559)) (node (lf 53330676293649) (lf 14027432081) (lf 3539297) (lf 53330676293649)) (node (lf 8560118009301034123400) (lf 53332555735073) (lf 13087637548) (lf 8560118009301034123400)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 1603340847750348836) (lf 1597504)) (node (lf 1543675923) (lf 833265998702641304) (lf 16577781975) (lf 1543675923)) (node (lf 102815008792731) (lf 1646665) (lf 3506485) (lf 102815008792731)) (node (lf 29140078338053) (lf 119311441649815) (lf 3441021) (lf 29140078338053))) (node (node (lf 13221798021) (lf 11879702701) (lf 57731273498697) (lf 13422788680)) (node (lf 46732801155093) (lf 69823350956091) (lf 3187075) (lf 46732801155093)) (node (lf 2214846487) (lf 1679555) (lf 3522881) (lf 2214846487)) (node (lf 125906229502117) (lf 14564368537) (lf 1105987) (lf 125906229502117))) (node (node (lf 92918464454789) (lf 20669964308) (lf 1071986469458690218) (lf 15436071014)) (node (lf 117110136348821) (lf 175926222913568) (lf 3244303) (lf 117110136348821)) (node (lf 1318945) (lf 663631) (lf 3391829) (lf 1318945)) (node (lf 1384489) (lf 68725718556701) (lf 10469531676) (lf 1384489))) (node (node (lf 253959) (lf 170427993604118) (lf 69826438324327) (lf 253959)) (node (lf 7895918115861830975622) (lf 117111478853765) (lf 3440925) (lf 7895918115861830975622)) (node (lf 88521156264080) (lf 14295916691) (lf 3539301) (lf 88521156264080)) (node (lf 102816082665643) (lf 12986944728738332016672) (lf 11543740460) (lf 102816082665643)))) (node (node (node (lf 873787397950718084) (lf 11745452199) (lf 1044961022799544484) (lf 15435874368)) (node (lf 10403111059) (lf 855787295844221082) (lf 135255501242552) (lf 10403111059)) (node (lf 981871590655615122) (lf 57729259970569) (lf 3424567) (lf 981871590655615122)) (node (lf 95119098552483) (lf 9076770979996205891734) (lf 3359103) (lf 95119098552483))) (node (node (lf 188423) (lf 11879653521) (lf 1908967) (lf 1032271)) (node (lf 99516071190675) (lf 69823350956079) (lf 3285391) (lf 99516071190675)) (node (lf 4228112407) (lf 1053962173398220994) (lf 3227975) (lf 4228112407)) (node (lf 1368103) (lf 14832853203) (lf 1015815) (lf 1368103))) (node (node (lf 110512261177481) (lf 103916265447573) (lf 68726792429645) (lf 110512261177481)) (node (lf 1237015) (lf 1630403) (lf 3490065) (lf 1237015)) (node (lf 35736342732825) (lf 1695943) (lf 3277151) (lf 35736342732825)) (node (lf 26940786647049) (lf 121510666272924) (lf 10470015004) (lf 26940786647049))) (node (node (lf 927837191354318982) (lf 9076653869361651925142) (lf 1958125) (lf 927837191354318982)) (node (lf 10330320810210796666888) (lf 125907840311429) (lf 3506467) (lf 10330320810210796666888)) (node (lf 11476983971) (lf 51133264076821) (lf 3195245) (lf 11476983971)) (node (lf 59926672416811) (lf 15369789603) (lf 14362771508) (lf 59926672416811)))) (node (node (node (lf 2483200005) (lf 16040583343) (lf 1612349146718330918) (lf 1753155)) (node (lf 46730922074131) (lf 103916399665325) (lf 1024059) (lf 46730922074131)) (node (lf 10478164982626875768844) (lf 110514274869385) (lf 3211583) (lf 10478164982626875768844)) (node (lf 125906229436579) (lf 53332287332377) (lf 10469212167) (lf 125906229436579))) (node (node (lf 1237127) (lf 12148170899) (lf 1908965) (lf 15436791910)) (node (lf 117110136283283) (lf 105015911309487) (lf 3514795) (lf 117110136283283)) (node (lf 12819112095) (lf 7315529805) (lf 3162443) (lf 12819112095)) (node (lf 56628540153895) (lf 68725987057755) (lf 10201071640) (lf 56628540153895))) (node (node (lf 24740957921293) (lf 846777897163571348) (lf 13429788191944845393964) (lf 24740957921293)) (node (lf 87421443301523) (lf 55530505183301) (lf 3424537) (lf 87421443301523)) (node (lf 53330676293661) (lf 53331750395977) (lf 3408225) (lf 53330676293661)) (node (lf 10920940892388331913224) (lf 12913288357382577569822) (lf 11275305000) (lf 10920940892388331913224))) (node (node (lf 5435957257) (lf 12416639157) (lf 2023603) (lf 5435957257)) (node (lf 10330573015638421438472) (lf 8412670172895966150788) (lf 3424553) (lf 10330573015638421438472)) (node (lf 29139809902627) (lf 1531272257522401300) (lf 3482023) (lf 29139809902627)) (node (lf 103915460059301) (lf 8634112179769926238370) (lf 12214362166) (lf 103915460059301))))) (node (node (node (node (lf 1335429) (lf 8707709974640019669132) (lf 1603340847951945796) (lf 12214845494)) (node (lf 11879456905) (lf 12416622761) (lf 2023655) (lf 11879456905)) (node (lf 7969822190145161560200) (lf 7896134315035445444742) (lf 3391797) (lf 7969822190145161560200)) (node (lf 55528357437477) (lf 972894631594852500) (lf 3375485) (lf 55528357437477))) (node (node (lf 10000375941) (lf 35737416605713) (lf 8781695141208057757862) (lf 1597564)) (node (lf 29139004497941) (lf 103915929829532) (lf 8523735135) (lf 29139004497941)) (node (lf 8117414157133615939732) (lf 630851) (lf 3408193) (lf 8117414157133615939732)) (node (lf 125906229469349) (lf 14564384969) (lf 12214919222) (lf 125906229469349))) (node (node (lf 22541666230281) (lf 12550824083) (lf 1908905) (lf 15301836900)) (node (lf 117110136316053) (lf 175926223028272) (lf 3195149) (lf 117110136316053)) (node (lf 12819095703) (lf 14027432133) (lf 3342667) (lf 12819095703)) (node (lf 127005338427555) (lf 68725987057741) (lf 94568469331996) (lf 127005338427555))) (node (node (lf 112711552966797) (lf 34638307581975) (lf 15906480301) (lf 112711552966797)) (node (lf 118209782145171) (lf 97926681079912863791333380) (lf 3277083) (lf 118209782145171)) (node (lf 88521223381137) (lf 14027399313) (lf 3391845) (lf 88521223381137)) (node (lf 8560118009301034107016) (lf 12986944728738600517712) (lf 109962706092076) (lf 8560118009301034107016)))) (node (node (node (lf 1335443) (lf 4228243499) (lf 128108474179749) (lf 647232)) (node (lf 1234000593027235859) (lf 1531963) (lf 16577781943) (lf 1234000593027235859)) (node (lf 102814874558611) (lf 40136939708425) (lf 3522869) (lf 102814874558611)) (node (lf 55528894341157) (lf 9076798002144061571270) (lf 3473789) (lf 55528894341157))) (node (node (lf 7231862348606289805445) (lf 11879702697) (lf 57731273498665) (lf 13422805064)) (node (lf 46732801187861) (lf 35738356211759) (lf 3195139) (lf 46732801187861)) (node (lf 4228128799) (lf 1794253) (lf 3547567) (lf 4228128799)) (node (lf 125905692565637) (lf 14564270233) (lf 1597575) (lf 125905692565637))) (node (node (lf 92919001325701) (lf 169328347742228) (lf 1941613) (lf 1032316)) (node (lf 117110136283269) (lf 565315) (lf 3260687) (lf 117110136283269)) (node (lf 35736342749213) (lf 647239) (lf 3424597) (lf 35736342749213)) (node (lf 26940786663461) (lf 121510733455517) (lf 14362574876) (lf 26940786663461))) (node (node (lf 385031) (lf 105015777091735) (lf 69826438291503) (lf 385031)) (node (lf 7896026205551489900678) (lf 125907571875973) (lf 3490077) (lf 7896026205551489900678)) (node (lf 2617548835) (lf 14698602707) (lf 3359079) (lf 2617548835)) (node (lf 102815948431523) (lf 12986944727638820388896) (lf 11543756844) (lf 102815948431523)))) (node (node (node (lf 872488965) (lf 12819226795) (lf 1062977070777794724) (lf 1015872)) (node (lf 7748434236364146507923) (lf 855787295844155546) (lf 1040509) (lf 7748434236364146507923)) (node (lf 1286173) (lf 99135754527527676485877828) (lf 3473719) (lf 1286173)) (node (lf 99517145063587) (lf 9076798002144061472918) (lf 3383707) (lf 99517145063587))) (node (node (lf 319495) (lf 12282405043) (lf 15638257833) (lf 1695870)) (node (lf 117108257235091) (lf 69823350956063) (lf 3326211) (lf 117108257235091)) (node (lf 6375596055) (lf 1679437) (lf 3342663) (lf 6375596055)) (node (lf 30239321546787) (lf 14832853147) (lf 1106044) (lf 30239321546787))) (node (node (lf 110512261243017) (lf 101716973625493) (lf 68726792429613) (lf 110512261243017)) (node (lf 30238247673875) (lf 1728707) (lf 3358995) (lf 30238247673875)) (node (lf 53328528777241) (lf 1827023) (lf 3318163) (lf 53328528777241)) (node (lf 57727649128457) (lf 1826911) (lf 94569274638376) (lf 57727649128457))) (node (node (lf 1187857) (lf 9076626847213796245654) (lf 1958065) (lf 1187857)) (node (lf 84628054144109948558278664) (lf 125908377182341) (lf 3522851) (lf 84628054144109948558278664)) (node (lf 8338730055520019054755) (lf 48933972254741) (lf 3309933) (lf 8338730055520019054755)) (node (lf 26941055082509) (lf 15772475619) (lf 12080382004) (lf 26941055082509)))) (node (node (node (lf 4630683653) (lf 1450033) (lf 1612345848116068390) (lf 786499)) (node (lf 29139004465171) (lf 103916399665309) (lf 1040491) (lf 29139004465171)) (node (lf 121506840682651) (lf 119310502125705) (lf 3244351) (lf 121506840682651)) (node (lf 99517413531813) (lf 48933972287513) (lf 11275395112) (lf 99517413531813))) (node (node (lf 1368199) (lf 12550856883) (lf 15638241449) (lf 1753212)) (node (lf 86321931657349) (lf 105015911309471) (lf 3547567) (lf 86321931657349)) (node (lf 14966595743) (lf 6241755205) (lf 3195211) (lf 14966595743)) (node (lf 88859811120685952419553286) (lf 68725718605909) (lf 14362542104) (lf 88859811120685952419553286))) (node (node (lf 24740957888517) (lf 828761849185206420) (lf 15906726117) (lf 24740957888517)) (node (lf 100615582834835) (lf 55531042054213) (lf 3473689) (lf 100615582834835)) (node (lf 35736342700049) (lf 53331750395921) (lf 3440993) (lf 35736342700049)) (node (lf 8560118009301034123428) (lf 122610177917086) (lf 11275321384) (lf 8560118009301034123428))) (node (node (lf 3288604689) (lf 101717107875993) (lf 1859795) (lf 3288604689)) (node (lf 101715631349911) (lf 1630279) (lf 3457321) (lf 101715631349911)) (node (lf 55528088969251) (lf 1531274456545656852) (lf 3252619) (lf 55528088969251)) (node (lf 130303739076749) (lf 59930430971973) (lf 13087719478) (lf 130303739076749))))))
set_option maxRecDepth 524288 in
private def p1724139 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23a2d1c5270caa19d22cfc0ad0499165e21883188b1708ec0cc825a8b0b00542c1c23d017209722c0c225058d15fe0dc81b70cf5076e0db817b03b50d3e0de826c86070d3c26983028107121c244863c80bb01741b0808283bb061c0ee457d8792057408c45758542018c1004537854214da2b8c247021e0a522b1c247048a0cc2045c04d011513e623e82948957091c3464113876e044c23cc2450531044e1988113048e0a62213c42708f210aa089c1130661064e25584b109f2150422a81928aaf0814100846108ca004c00481b28a8b0a842c544cf8542133a00ac5b3002914fe2db85568a77169c2a245358b5214fa297c5bb0a75148e2cf853486ab168c29743358b620cd2018c0310a450b5602082d485f30d5417c430786aa0c1a184c35506110c0e1a7830286030d3c180430385a20c0a180c2d106010cd62d783348027004c19a400980120cd2008c0110669005631080148aaf189c00a45458bfe005229fc60d002914ee31580148a6b176400a452f8bca0052291c5ab00290cc6198801485ab0b5400a42d785ae0052196c32d00290b4e169801485b30b6400a40018a46000227dc52309f5131629184c48657155c19540718aae01c226cc57f09b113de2bf853489eb161429f42138b0a084a279c5850ae9131e2c284c68993160c26441718a5e05c226bc5810a75020e2b1808289ab15f42b844cd8b2e1332047c597011d0cae2a2832a82e313dc0b844d189ea05c2266c4f302e1023e26b808e81071354041407189a201c2264c4c900e112de2668070800312dc000458b8662162a33dc0350d99133e11f86aa85fb1a6417e4169874e05a2238c43f0d4906fe01b81be87bf0d4c2384363869a0d8a173c2cf05cd0f761a883dc85cb0b3c172404b8066012a181c03906050c0601c830081b700d406d430b891619ea17cc2d50615072e16982f880b300ec02c40eb807a03aa077c03d01dd00fe01f81ca839300fc0e4435786ae0f7a17dc2d305f50ff616c83fc860f0b54183430985aa0c220a0c03d028112be2678070842712bc00040898112084a116c233045a01d21b3c1ef0525014e02983668ddf12440748274872f08fc150839688f708fc1cbc1f105250e461c8847b072d15ee2468305072d12b6256832a899f15ec267458b876e19cc09280650b1519ce1db829486cf0d9c33946ed81c20e4a1acc35906aa10aa375c3b507660e3a34bc03f008210aa2a8c5510d2e1292374c19503de0802255c58309560002299c57f0a651b9e0a683ee898715fc2614325875e112402b832486df0e541cb836f07bd1b9621a84948dc70a1c13146e1849a1b7e33c837a8a8f151c19546dd84720a7413046db8542182a36cc465082d19ee13e867a8daf03ec35c82cc8dab111424a440381fa100c12646d3870e120c13046d184be120c1c346cf87860dea366c0d901ae12ca2c7c18b049d15ae1e18644880f0b7c20344e38b1e15aa26ec58109b912fe25f84e28997132c03846cb880603f2364c0cd04b9198633081dc89fb160427e46c7835a0982219c43308251b160ee82cb0cc3198427e454d81ce09da2a0c541065513fe0aa82c889bf13fc2be84de880310042a646c3873a058c07c46c1888e177a35fc39f009203f22a1c1c104e512d619584b50a851af6033820889c3158c27046bb81f20b1616286b98cc213720b4c487087205a235bc1bd04d11ad605682508d6701c415d84cf0af614820d4c1a905ee105229ec14d059108be1178074897b12f412644ad85ce14f42c1853082db12b429e832a82d30c1434d847f085101ce0b4807302d9197e205865f0495153e2c0854e897b143425e855106fd1aae35580750d63043415f82948d5707b435546af85d6104229fc53f06551ab614e82948d570af414944ef897a13ba15cc2b90c311aa60f782988d4f122c24a420383de080a352c2310346079a2c5c247048a0052275c58b09d51a8e16686a18d1e094234fc23103cd1a760e281e28d370c14246839485370aa414d430b890e1224185458f8afa163a34cc2d305aa0c8234bc5630b21084e109813d00e9159e2a9811d09e312fc27843478b16159a191c19704b50bf61918321068e0bf234ac3c902391a4e05e868c8d2308f405a825c8d1f1954293468d86da025a2b4c5810ad11a2e1fa84148d1301c419584cb0b0a14fa076c27304ee051c076468785b60e1a332c66505991a161f485618a56124e2b18560881f124c20783868d070a24340c3ad092919fe1b483948cfb08f405e825c8a3712fc28d45958b2e165233dc23704e905060a0809501d514562c085148a1f0dac242450986d20e941c74507897e143a25dc369071d100e28384018b16136a1ffc3ff0b1a12ec284854f0496100c1bc43ff894a10041ff824b06f219e6333850c816f02dc1b683848cef0334130453780c60822269c537097301c425c84d28ceb0614125467380c6022a338c18f049519be21e8465082519b604c825c8cd7062c12546698cae1632333c4bd0aa1199629385898b1616222b7c5970add198e13485250a23165c28846618b0214a2259c00100e212bc2c284ca8963000425984b08cbf142c32ec57d0ad514b625f852c8cb7162c2a6465980020cac258857f0a81195e25d85088cab162c283429185420a441024437886e07140f24653850e1252328c2eb0705) (q (ReplayFast.packedGroup 6 0x124416042f980820be2184c04106111a5e150812b024e0194087852e89c718dc00484e28bef122432045cf82c6191226fc0fb09be0762200c3cd0801170617e85bf818a069412f459f81321a1a2a8c1f1053115360cc852e8a8719a425244e38c6e004c008852e86030e7432781e38786167a02cc3d90601015602a805903c5070e11f81c3057a09ca0f3c383070a00ac04882d8809b01340f3432f865e0ecc3b18715070512ae2448764890310b4399427f891609fc24a436186c205941f74477853e0c1a203c3c309c6101a21bc36d0856120c12f442b832e069416b44218cb60de2191c10f095506a60d482f706460fcc1d8c3d1079e002217dc387070a0d2417d43598482150a191c1a9019611fc1c44307893a1ce210cc197034a14ba10bc23b0645055e064815683cb0a7c12e41df81520f342a8837a82af06943714101870a0e0c05e82d281ef0a8c13140df8892015c0f3408782c6085a02ac1df010e078a011c02300aa10ec24a80df038a03b4214804104320792076c1c50876108408081e481bf071421d842b084a1a5c1838481075e03b202ac1c5048609cc154827701be051c06a800b0046015421d849507320d6411784370086173c07b85c10c2617dc0ef81790d9503de2fa85bf02ae029c07b84dd0a52055c164838d8c320c7e24b86168047071401182c184861532011c43b092a09fc0e2802303cb11dc0f2427f838a10ec2158425071a120413b4023887612540e28101071a09dc2408241084a0b54011847703bd040601d81c508760d64215842909020fe413b82730d9a051c10e804d00e9015621d8495038a0d6411b827704e600f40a3805502020e342158429043a0fe403a86cd045e013421b4101838a08dc13b803d08761254076810104fe06940cb86cc80ab071411b827304ee051c01e843b092a0d64073873b03ca086421580550581086618f830680ab10ec0e2823704ee00f41ac80df01ce09cc0488707033e1cec0f281a702f2051c24a8399057a01d402a83b104321dc42e286450c9217bc327862f02ae0f2422b87330ede12923b8c4970c7d1dbe2c685910ad2124c206831107dd1cee11b81c504e61cec13b46ad84721ab23b6c4870876125210cc4470502122c24a83a50b9d085e02483a101f905de10b821902ed19de15186768d3b062c04d824e84ff09fc34e476b820e04ec0824627870a0e0c04c82db0c4d020610683ef07d2020409c84b68ed30abc25b4767813e0932239c18309610fde23983f708491af611886bc8c1b18341264765874a12523b1c369074a0e12281c2af056212e428183bd078e12642a345038992140c252849909361a2422c822a8ec3058c166475f8aaa0f723aec3c3073a167a2bbc65b0aed1d6e22384948eb306e40db84b28eaf052407545d98bb209823aac1630ea70e741e183e88ea30da41d284890a1219fc3978149070a1d3e1d98356842702740558212839f14b4283851b039e0b1a39bc4890e6d1d3622184948e970ef42a041cf84d2073c1254749887a12523a3c2c7059a1c6c15781650d111d1624386e48e8708a40b282cc8d97029c0aa86cb04a11b7e04d824c8b3f02b436f859e8e83062c32f473f88921cf61d584948043008401481e2885710ec21542c1843a0b0239dc147045d1ce630484970c151cde1d3844909291cd624586e48e671c1c0bc840909c7138c252468b887a1a2a398c17904c11cbe1ca838f0292024407547278e4e1be22b0c56107d9052e1c8839506de120c0a586ee8e5b0e342144729893e1ca2395c36907051ca625086888bcb062c2f247278d1e0932392c65b06f51c8e0b182ca8e43199c28c440182aa0dec20080f88e3b0bdc01484168da3097c368823d04761c72330c66105991c7e29686f88e3b0bdc169471b8562054c16446538892194a331c66305911426244850889ef0a1c27b47198322093a1b3c5710a7e08d61228366845f08d41174717856609aa27bc19f04720a7412d44d3823204740988061098e132a180c30109ee15020ddc41d083606ec26983008e2b00ac17d40a5808a029407e47138482090c169441585d61054388c47f070d199633284a48e1f08dc13e80fb01fa035404c82770e0e06d42ecc17903b1108e22b85d88437121c214842304360722386c25d04c608f411d81ad03620d52346c4890d191c2e2e3858306a914ee2e580c90a7516c624585b08e130a8c05c82608e0f09f411b825e8aef0e74367412d825a04dc1f4445b84460ad4163432b88b60cac2bb47058b7218a4344415f8452057c16645d18ba202e406480148e070b3c1bc470184d215fc13546ff87ea0b6237ec065005d05460a882c88df718cc0098009002214fa37cc16305911bde023815f01f91bd60ae82c88de70ab42c043bb87760fa2019c035006603ea378c33b06720e02366c2d705b21212355c34d06a20fb21bec2cf06f90cfe264853106f60df419f82e68d4b06ac1314621815a188234cc25d02e600a405c853e8d1b11041d384948c570eec1bd4627881615b4283824e8c430934156860d8d1e0b22074c0e9072906160c286a28bff0ad415b84b68bcb10bc204454986c605b42a445d9830e10222d9c16302aa1742074c0e906ae0e3a219c3f1086516c613e84948b5f09f411b825a8b570b6c20545a987760f042a34161808e058407e40d781ae) (ReplayFast.packedGroup 6 0x1224059853f00ca0d8432380590c9610d401c862d060a014409f8279005e03fc372403980b20acc1cd82df086204943ba82ff0a4e144c29c855d0e2e09a40dc812d007101660c582b30d6e10bc08285130eea01621b0c5ed08ca0d840d784330c950d8621e84890832125c2db85ed0d4e128c39c80b30542001c29f8065035e03842098175061211fc0718394845b06f435b842f0a2e1354116412b825600e218dc247021e154400841118222002218bc0e505f9079606082890472079217ec4970c0908ae03885050455080e0cc820285c302bc306427985fa00b4190415381aa09aa095c3e307c20b2c11481d30635041621786b70a2619541a3858f06ee102a02cc2b3037a10bc35b85130a2e146428885150cb60d1c26a84930a4a166c2f2840b083e1074095844b05c20162070c051020901f603e83ee816702cc070412b8952127c250846f04f2054c09540e1848e0384215412d86320c5c0e983e5059500e61b0812d00720c5c1ae87288673168c2c0413d827a0b0a095c16509721ca42d483e706720de2092c4310eea144c2cc8269095211ac0da8426805f01940958125005e0edc32845638a221ada215c3710df90a0e17d802d070d0396396828309161b9439685ff01ca19020b5c6d50c5d041617781af02d500ee02b804f0076031c12f8197034e158c17d403d818e041412f85bf007a065c21582d3070d1a06223869e88e3111c34041cb834610fc23886bd0db2013c0e546f3892e191a2ffc72d05061cd4396877101cb122c14180e48a9314b428385488bd3125c3254549829e116e3b38778829f116c0a782c90bfe0b32253c6f30bd1108e217842288f3125c2f643d9845212da01fc23f007d0eee1ec83ba87db155c23c433b89461ce2116c4a7083908261d4864082eb11941168208807f05d401f427985960cec1f682290a9105d613c8175052500fe13c8293042a00fa3bec22505991dee14e82c7059208940ae85c68bff08a42ff414f829e056425b477982fa092a3bbc4b70bfe088c165477585be0d1c0c5840a8ee70b7c21043e982a60fa23b7c3a90ee11da63228757892e190a397c49d0c9d1cb61d487710c8102fe05980bf0a7d061611281848e1306640d5852e8583097c0d282fa828b10d42d8413f85820e440a2813f02491b3605e80cf0d991bf608780968dd30ee41f4431b80720c6a328c34907a510ee1b480c3020e0e1c01282fa866b0d0c00d84d282d702fc37e416782fa1da2029c23302ce014a0a5c43b08920c22072c0e502961b54184413b82721aca093c75d0b6d02160938129027602140b542e986d20e8c17442f185ee0bc419a801100260b4a2b0c3f5090909de1e88276848b09141254041807a01041ca44cf826a03ea234c75d0c890e2e223836f8956190217ac1630ac20b22002c369000a0e52179c757071d05de1b48650800f05dc00341dd82ee0772102c177040908760bb821c83ff05dc0ff41a982ee06a20a5c177029508be0bb822e801305dc004401182ee0042009c177002502260bb8088845b05dc11642c182ee0dba13fc177099d01d60bb807484e311a4138427781960bcc1c5427185ea105a0c9c1830325071605686c280570e0c015838481db071414082c104fe10ec11f80ed04ed079e0f3830504e119461d1865084e319fc138842884ef1cb413b4575813202b42ba46d1866618ca353c4650bd91976232843286770fa419d83ec8c6f136406d46338c72174c1e883cf0df515d631f87630c7114f611f827683cf0fe423f830507461a6c25d80e9007a0ecc0f344b385021a9a20ac3ab0829103e154853c82df05bc25941b1818e0a241d686830da2103c0cec19d0362158e1b682d6839305d40e445578d1e092a285c2250ec106860d0872e804f009c1044479855a0b22226c179049510263848592832b13d41108227099505de31984970c6d04361438216800f001c15081ef02ee06542338206800f0a8400681ef02ee11e4086876f001a001c2b1846100250916285865d081108760bb81ef001a001c2b182a10e0a081c0cac199032905de15081770469065612281ef05420a4c14c814302ee00340038563045a06520ffc2a1046a00340ff821d028608b210ec1ef054211e20ffc177048a19dc0f7800d000e158c1508195832a08120bbc1ef001a001c2b182a1048a019c031801307f611e40a184cf058605dc10e81ff089906560f7800d000e158c1508245032a1ba42ba806700260fec23c8177028601d2102c20508ce155a33bc1990ced1dbe116820485d30ba41e883828ecb0bb406583868eb3029c0aa86a28e77195412646a9847209722b1c2a10222158c3544733813a0dea397c06504111c5622f8412840307b4100470f82220a52376c3710dd91c26283824a8e0f11541e384a48313111439e417d831205f4258451b8b06085c0ab853e876306f4217841f0ae6146c35b41dd870a0ec417d40eb88620772002c36909761cbc0a482fb000a03aa382c46708c21bea200c71108210b46054840080b30b4402c427f887609fa06bc09d01ad008e2478022885b122c38740818d560202203c42d080d00de01b875880b30d4402c41e788fe079a1b3c2a106cd056e31a870481d31244074405d82b6017213fc28104fd1af623386bc80470a0401140df8516037a181c23d0e1100e601c83028583))) (q (ReplayFast.packedGroup 6 0x23632786070c32191431a86290b721274252860b0932126c04684550142177c33586570a521c6c051c16f0e8d02862fb8097851611c2046c5ef0c6a18a4324801d065501fe0be808d069d007615081ff089e030c1d685bb066e10f420082f70a5e091c05b80970635000601785f70c8a18ec00e85fb051200041cc839b02d5000601786450c320394303864f0c7600742fd80010b2614b4144807f0bde127430581e50baa057416682250bbe04b4320407f80fe175437a82ab0c1608e414e869104ba096c062854c80ff0a8c03f86910e1101fe06080f680030a2424e860b03ca17540ae83c3093a182c11c849b0932129431a86290b7201fc29385290a56196c21084fd09261b3c00f834107de0264050816d0a8e097412f853100020a742f784570c920b9c0d383110626076c2ef407f878612743058239094a113c24d86350c5216e40d882cd0bde087c14e82030d22037412e401d805e193c31d8645078616ec31a86290b7200741cd86410c5e037c29386550b121cec125849d094a02bc05880a302f2182c24c849b089e175405980e10c9201fc335819281c3110420b841305de1bfa06fc02f0c76191400e839b0c5e19041cc80e50c0e186432785bb0c6a18a42dc80e10b26141c125824d02f2026405181670bbe0a2c06f80570ed608ba070c6450c0e186438d83c30c6a18a42dc84a50932126c07084550e8e05bc0a185de81c316e431486350786126c0d885ef0932127430584a50c920cac1a080e10baa02bc25e40e1800e02cc070852e803b00bc327863b0c8a0f0c30c80e50c0e053400e85270caa1624210824b080a129200ec3c3020a048431a86290b721c6c0ce85870b26164428885070926092c1268183003a12c415784b702ca0204166419d8e360f0c08281210c6a18a42dc8499094a126c22a86e107fe151c3a380990002060c125865f0a1a0b6c16f84930c5e0ebc0b785df05160c9402b835b0dce041a0b7c22902dd0536072802f0c0e1864327863b0c8a0f0c31a86290b7219240ce85ef038e149c289871b029a06e42c985070496093400e80af05561b6c2ea41c7824218d431485b90caa1624210824b094a0b6c1a081790932126c2278541082e05f436041b9805e191430c80e50c0e193c31d8649033a17bc1e181210bee18d431485b9029a164c283824b049a02bc2ea81670bbe0a2c3a683af0395059e38d874302cd0536322864f0e3617bc31d83c30b7618d431485b9093a1294305849909361b8404c80af0baa001c195833706820cf421083790a2615742a983ef0a0e05341258697003a0f4c154854482cf059c0e7419d8bee18d431485b9033a177c14582090e9906c638d83c3094a126422c8195832a1d1a0cec3c30cea089432b85290b1a129424c849b033901fe33884570a85007600e826b011a01fa0cec4590e8d05be111815a82270bac369819d070d0376062852e812f0edc1da81130ce6025c0f680dd058501fe16382c904d201fc105816e82eb14b428382cd08b60f6205ac23d016a097a0a9c4470d0500f622384aa8077031c01d803d06da097c0d382c082870a2c39b402f892e18fc017812d89120ea4145875a82570f6c1f4410581620b8c08286790701048605186e0820b02c438c40ff86a60d44254402f8eae00bc18f40398512031c090803880b312243b1838705d60c24284839502921d3a01cc36909121d8c1c386e50daa0d24184805907a900be017803880b30ecc284402f805e1dbc02c80ff01ca0bf4159812b0a4a158c082412b82561bd42e480c705120c1c3bd86a882571bd42e940ff80b200bc3b780e5025a0acc0a180ff0a4a14442fa82890d6e18f404186e481ff1dbc02c80e5005e04b415981430186160407f8739025617d414482a30d921c34131847d09061b54141412b856604ac2f085eb05121d120a1c76f005e01641b4848900820484028412d8b4e17c430081218512030c1b484890ec61b540d8828308760484131405981ca0bf415980e5025a0bf402c85250a4e144432a866b0d6e19d412586f308f205e432e85e880b31bd402c413f83fe0a84241836b06da0b5c149827703e20022096c77101ca04b415982fc825b00bc0618763079e0f443b78489025a0cec0618369070e010405982a103fe0b4c0328009005a07c42308206825b04b42938655092e19d42f6412d8b0211e2095c6b70a22149425341158526045414c412588821aba05fc1530d3500be18f802f0073125c2ee402f8ede00bc18b8053056605741e282e1092e17e405f82890c7e122436a80390c5a191c1cd82df0d6e1c841bc411582860452071c0c50d4900be0178059892e174a017c02f00a7125c31c402f862e00bc02c84970c7e0acc19c84970bda16dc2da862507ae1dbc07284890dda04943258435025a191c095862d060a014c2bd838f01c611fc03a821b038e10a2095c3db06a20acc1cd82df08621dd429385130a72157438b8269037204aa096c3f10d4e104c20881af03360b4a092c3d709121bb415983390bda10641168647067616dc00382a10a7e01940d780e102ea0c240718390820b125c05fc64b090e02fa07fc1e50be900be18b802f00b102fe2fc864b05121b9202cc4a30e720794028c4970bf100e62fc82890e9100be24b863f092e0acc19c85ed0c6216d431284a30e72001c05f82a10ede) (q (ReplayFast.packedGroup 6 0x5611b8014816f08fc35840ad85420c6a04fc491016d02361b986d0811708ec33b4061842a072200dc01b00c102160ac82cc80fb10bc29285270ade0d1c20f81d1081501ce0d586dc80b71c3c37d40558b960c0c29d86dc8043008402a40578892194c02b847d05f21702014c029033e065c0d283548053175c0d581990a45007600e8756802b09f42d7848b061601341398029012205cc00a401d86e600740288497010a0a1c2ee806500e6125c02d807d0675016e19d8497010a0194039827d0c0a058c1ce86250c62016c0bc823904c20264056809f0df1021619d8073092e016c0bc80010472096c2e1807d853e01f42e94073892e016c00082b3055a0aa439c807304fa1812039c23902f2097c12d8099053a0a7c2e186050bda16cc2e9830b078a035436184db09ba13ac294811d03ee0b3202dc373003a014424b805b050e09f404282b30c09016e1b9801d00a2016c11c833a80b70cec1b98497011a1774000801d00a2170c03985d300fa0f1402d4073853e146a02dc49706e602342ee801d00a200042e1839d02c616dc15482b30c0a122c0e1827504e60d6406a80c500e6174c05486c309b6137427585290abe18fc08e82cd07de1bbc073805b043e0d6c03a808b0a7d023619d8373003a014424b80010b86030c1ce81630c62189411c808d078a174c14f80c50b06096c12e8029013214fc056821d0bda089439186bb013e0354302848b0a7902361b9801d00a2125c00085c30186023438f8564811b0dcc00e80510472125c00085c301860e740b183bb07de18fc059862d018217b403e82250ba61c8c14f866d0119030611c839d01820a74323825d0ee6026426d86be81870aa415682b30c12181411c848b04e603142e983c50185031611c829f0d32096a061c2ad0c1208e415482b30c0a122c13981b504ea03541ce81630c7e02cc316804901f6137c26d82250ee617b432380c1853a06b412d40b389120e9c36a4085803a014413e80650c4a177430280b3010a18fa059c163073a156c2b285110b2a14b425f872300fe02ca042c5dd00ca021419d409f873a149429480c309ba01fa042c39d02c60eec00e805104fa181431885b50c4a000437c85250a5214442ca84dd00fe02cc06083b9078a0f042e980c3053e02b404f8099010902ce11480b2810b001c11c86dd035614fc08780850855027e31885b50c4a058c1ce85ed044a0b2c29285290b2a137427e807f018602b4023809e80ff02ac03f40c38a221c02060c39d02c60fbc1dd82cb0a4a14a4288859509fa023405580b3008e0d7c04f408d8a521374293865b0a4a16540b1839d015a023205bc37101ce0e4a050c10d050e055c2c2407d878a02a40b1839d0dea01f4295849302c60282059c0ff0e0102c630e861b02d2188a056c16302c208a4162407d8a5214ac26e849300fa03f2018c0c90061028e08682870dc609740d2819f047a0d52050c39d07de0eec29285270a52165432d84dd0119027e04e80ab01fe07640db84b1093e1502046c39d01fe03f41c086f1059e023204bc23704f60972046c31306c6152c24f84f481130894075404d846e09f412e401d800200742de86130c220e740f18616803b014c00e8756805f1194012c27f046614da00ec0650eba058c09386210e7200bc15482b30c0a122c11f801d0bba111c14081c306b209d406a81c509b6137432a85290c7e1ad416686ef01ce05e410f8075009a14fa00ec2b705661d7431885b5073a02b400e85d30e76149c26d814f004a071200ec75d015a058c0c285ed0c421ce415082a902c6188439c875d0566181423d823f003a05e40c58647087a0d9c14a8271022100763ae82b30c0a058c3108739003a01dc13f401d8eba0acc15a82b70c6216d431280ad049e1a3c0b1839d015a093c28684e10cce124c04380fd008a0cfc00e83c10e5101fe02280fc80cb000424b85c280731124259402589b20f14012402f815a1c9a012c12101b500761ce80ad02c604ac3bb84d9003a154c399824f01b6143427081c4803b141c25f869d01b60712000c02f0b7600041d6801d0bf600e4320401d81ca00bc30386190bee000404b85df075a191431a86290b7200742c9852d0a0e073c38d824d00ca0aa415782ab013217bc30580250baa05740ba40658bee02c2012c3ad0b7604fc0ff82a1070e0e141a483cf0ae2138c29781f105ee009414b8649023e19ac083828b0bbd007601780010c9e039430386190c8a022400e83c900ca175200ec6190c0e02242f786350c5216e424e84a50c16126424d844f0142177c03f833d068a00742ea815d011a149c29584eb0caa1cec249811b08b6027c1f5813309ca042a046c15d0e361bd416682af045212bc25b84e708b61434277811d0236027c085407f8c6a18a42dc8541011a149429385110caa1cec125866b02f201fc32484330c99007622a801d0c91023638d86350c5216e40514089875a17dc31a86290b72126404483c7077a02342938655016319c433a86490bbe02be145874c811b1c6c0ca4089893218d431485b9094a126c22c80a10bbe19d411286570a521d1a032c02f0bde193c072861900020eb4061808d077202dc1c280af0a4e19541258179016216ec0ff82a1027e1a5c297813d0112019410040af81860eb41c280af0163127430540af8b7607fc09f840f0d2d) (ReplayFast.packedGroup 6 0x1c2c0ab85c6806f1bdc35c815e8057036c11c82a90036026404e80ab0056177c01b806d056204d409c80390ea6159429682cd073a1d4c2ae85890786129432d8565097e156c24c8421052603ec38181e903aa074c1a080478936133432c403981b6013430140378036026406d828f00720144023837500a6164c31485b9013200ac2ef80ab013a00dc06d807109960164109405381b6126c2528499007e056a028c6b3009a1692023c0390036026401585df0156027406d80470b26163425f854f006601c4265850100a20c9c01b8053042501460288703097e00cc26582130156027401b807100b31404029c099051e00940bf8171093207aa028c3bf0081011e00d809901b6011c1e5803f0949011e01c849b0036010624c815a807302ac04e809901b608e414782a9003603c403480770056177c0af85250a4e14442c4849b00720e7c0798375094a126414a8293007e010415d851d09ea16b42e685e304fe17f2020c26504da050403081b7037a02c432c403f88aa009201cc01b013200ac2ef815f0a5213f41148047013a036c11c828f0dae00e415d86370a3d00f62c4849b0cb61294210870309320d0425a403984ce1762015c0db0145009611c85ef0d8e192200ec4b10302092a00dc0250ee2014c1b483a700ca006c17583870132007401584970c860acc393401b80561dc400e802500ca03c400d83a700a6125c323864302c60acc22480390ea20da403187270cc605e40c78099036a17b41c38231063a0782015c02500361dc41d384890ca6014200ec02500361dc41d3803905f9006e24b80250ee201042fc801d0c7202cc03280f1051a037c325864302c60da42ee85b7074e122401e801b022e1d940158647085e062c31383ed0c66023439c823f090a02dc1fd8357013e0b6200dc497004a1dc402085f9003a18e4059806501e20a3406f864b0c86058c1b485dd0b6a189431883a7091200f42e980a7030a17b400d864708820bac0bb80590db200fc0bc80f68037029c0c2842f0316163c2a486270eb203dc286856d0772088c11482b709de179420584cb023a0d04263801a8083019424b85dd004a1dc41d380f100821814159801d0c721d4417f8305017e192c1d8864680570da41d3876505d205dc0158059079e02ec16a83f50026117c092403f80ca03c415482ad0e7208fc33983d508c61c7414a803f012a034205fc30506d202cc1d382eb00b2033c05e82570d160b5203ec0dd0de9010622285b0807b0094032803d0892125c321804102c60eac259860505661be431f85250a4e14ac24483690a22195424986530bf21c5c06a824d072615d4079804387ae1ba201ec02500ca03c401e8441092e01041d582eb0c7e1a340bb8369070e095409185f9051a0a9415385d3047e119436c871d02f207f406880f701260a6a01ec025061a019402983ab017e125c31886250b6a190c32385dd02c6062c222806307da181439c848b031218fc1b480c10c9610bc01e85ed0542174c07b85490eb20adc15a856d0ae608a426585e5081606ec279834108da117201ec42f030a1df4021803d01320bfc1c382db00f9010e0c5877d007a149c02183470b560c8206fc439018102fe032802500a60eac22284970bf2190c2ee85b10c0a0acc37c85250a2218fc1b48563017e192a06ec5630a49036e14f829d0b8d024622c84530a8d01d60c78408807b061c075402580ca009424b8075007a0cea020c01d0c7100f6221864302c603c431f84890082181400e82b30c7200f43a88287061217e41f88663059206d429384250caa11d422684328083122422184b301da010203ac497004a01943b8833b091203c403a801d0c720e941b4875106120fc43a2828d0472121203ac489047e01041f8801d0c720da42424041803a18e41d280748057122c1b480410cfe142407480e707661cac01582d30e26158203ac48b06d2010411f830900b219fc28480e901220ecc395802b090a0fd4169405b834619ba016c24b0dbe05f2012c06500a6036c24b80250bba190c0b180f100b61814159802d0ba618fc1d2836909120374184814b0cc61c9c0da809907ee0772031c2b30aae1be202dc281007a18fa012c0db092e191c31680650492014c07881cd03160124321816307420fb4365873900b6009414687450612037431f40258ba6191c3168431031607342db8249004a0aa415f82bd0d8a01d410f82250bda001c150806301be019c1b6836b0a7e1c1406582910251037e2e982a106e6023431981f10409019e06f8384804b191c316843103160924012405b874a18fa012c23f0ba607342db83730cc208942f6800705420e5c387863300b61c140338024805b0554053860c804b00940d9802d06960d9413f402588ce009207bc155014e1a8416440db80a6019407884970bf21dc41d280db01ba0c2407b85dd050e1db207bc06501e2014c3b884970bf2036c06e82ff0c0a0acc1d283690c5a191c218864302c603dc29482c881ef0e8402484dd09ae021c2cf831881d7089433040e58056040206fc383005602ec16940db874a036c0a2830881bb0e94244800481b70e941b48509065e03a2064c43105ba1d02029c01d00a503161f98714810b08a404240c3805a0b4a056c3d1079e02b2060c48f0181015e142805681830e8c0f34057875e015a01dc2850075)))) (q (q (ReplayFast.packedGroup 6 0x31c142825f08fa054a01cc0390c81028e12082430a5d013602980590dd500ee31785f70c921da4397864f0c16115c11c81e50baa028c1e4863b094a1a0c1d6803b0b1a01342ef85690845028e2fb87690c9e115c203804d04121252046c08d045502860468502813f0234380409d811a1a2204bc08d0afd025604685408127023425b4091811a19ea047c6b3011b18d400d860e81031aac04083c70e95020e36f801680ef006c3274067800e01dc0334073819e01ca03fc23704f6097a001c2890d22031c1d6825d04c6120c11d8003070d015604180550a1e003e00781ef000e0452001c0030185019e001806680f7000c072402f800600ba03bc003027d01c600180e080df000c089406d800610da035c0030d9901a600182d880cb000c198406380060b5a030c0030659012e17983948047008c025405f8d36012a02cc305009501561fc804a80a71234025405188320ff2026c4350095003600a838c8017006c2974003801a000c00585bb003614d2025c61500361932023c23d0d25011606782628083110420a4017802e092a01fc3f50cdd00f600d863b002a171201cc3a9091202ba01bc0bd0db900d61d6873f05f500ce15586b68063061c22b850b0a4e0d1c206402b825e133a014c2b102a1007600e818d049500161d282870ca612ac3a6814b0009009e053824c804b0f24240401d849a026c00e4017832211ca00ac0150036190200ac01b0c8a00942ef8015060217ea00ac01b0c8a0e740b18017002a09f4164864f016614a429583c30c5e137427e8493004e0fbc24c849b009210b407d835d026e05ba012c01b0c8a058c00b80150592193c293875d0aee17ec24e80990152009430540178036181c32280170c9d009e34282c8802f0e7400a8017069a0d4417a4017802a006c0b183c30592126c29285270a56144401e849304d615543aa80d907b9005600d864f0036005423485fa802b0c1c00d8635002a006c2e74015802e0f340548015051e006c014839d0aee01441688527027200d41668227041a089425c8559004e0f74194802a8053005c1e680a9002a00c416680290cca149c22b845309d6196c08e849b00be0dec30f837f073e12b2018c015044a08341138017079a02a4147801b0b72187c015849b094a009c0fd8091026a047426282d109da0e7c26e854f01ea00c41bf402b841a0f3405485870b2612fc2788119023a04c40f981fb03ee017c26486b30982077c1cf804b01ea099c266867a80530f2c22c8664802f005c1668527093614ac249801b00520e741e18753007a04e43af40298036191200bc017002a08941068227051e006c2b58645073a00a424d8499094a009c22c81f900da04d409c875500a2156c2b2855d013a02ac2b784bf0cb6108407d8703012213d426284fb0af2012c1ef8315061e106c0fa81bf008d00a61ce85930b2212fc249803302761d4a00bc015044a0834113801b056200a40138591092616342a78593097e005c11c8645073a00cc3a984b90ab20f74315809904ba0a1c2ef40278936009c22c84a480530054112801b0786005c2ea80a10bb5009e1138040804b175414f8096802f0a7c2ea4015855200540128527002e083416640258152006c0154017851e00541e680a90552006c2dc802b0a4e0b3401280170b2613c408c811d026201e4359401780360aa400a80a9051e005c0158527059a009410f84db0b720e7c1cc83cd0472129424c802704521acc31485ef026204d414e811901ea0a4c27484ed03aa074c02281e9011e153c023834106fd009e1e684a5089e126c0548117051e0aa41b980f10052009c14e86ad007e042408c84ed0a9e0dfc16784b50a82148426182bb00d604d407a80318032012a015c3cd09d6046408486ad0bdd0096158801b002a16e41e680a9004a08a4314802b0b261634278854f023a0cd41bf402b879a126c252803709320cac1a083450ace0dfa012c015002e0e7c1cc83cd01520aa400d8029053a00942c984f10232042427c85df0ca618ba012c01b002a005c1cc839f0052087c1e6811705520dcc07884a5004a113c01340298bae179c2fb8652804f0a74356809301a600a40134025802a1264158801b079a129415485b9015208e4314822b0bde01ec03c829d0d5a047401f8293004a042427484ed03d2035c26e854f01ea0dfc133840505c6011a00bc3cd0152005c16687250a4d005e1688035079a02a401585930b1a12fc278854f01fa04741c0807b002e0d0c269402b85a200d41e680a9094a0dec2a984bf09e203f408e807b002e0d14269401581b60aa400d802b00de0844106820f055e0b3429285270a5214ac26e8493009a177c01880990aee005430140318b12196c06d823900720e741e183ef00fe1ccc2528703067a12643988046805700ac01882b10272014401c801b01b617bc02981990ba1014e2d78055000e172a028c5770aba1d4a01bc49b09321a241e58455094900c600d8031073a1912018c01b009a177c01580db051e00dc02980510d6616842ce8007017200c2029c01b0b7200ac00d804d0bbe00dc24d8053059a016429340538936014c03080f880a7126c02685df051e099c029806189b6016632d837d09321a241e5837a80a7126c038850101fa01fc0ea86290cf612640f5868907960dec33384d0809b036c27b8287021a) (q (ReplayFast.packedGroup 5 0x91428687610df2057c22884e1044600ac24d809c802b004c028801b0bee000401e81890c5e171431485b90a4e14a432a84fd002a177c0248089000600b401c40158026014400d80010b8a18a42dc8005010600e2009c001003610f41b7803c8023013401f400f814e1cea004c0130011003621f80c48007000c00780608007000c00680f100cd003e00d8003007a0a240104003871a006c327800300e20c1a001c01b00060e943204003803600cc3038011000a177c00187690c9e17dc00a800f011617541838055014a0aa403e400f8ed2006c2fb8003002200cc00a800f00f60f3c242806b0e220984054828305da011a00ac01b0c0e00142ef85c5047608f411c852f0e72033c025805f070e18bc32086f905b60bdc1d08049002a14a402882ff09ae165a007c01b0066181c00f873900e6014c01b800f0a5d014e03980330022006c00185f700a601bc005807b017a02b4023403384fa16bc057867d00da002a00fc01b002200142ef80030b8a1da402f86410df21494294851109ba00cc00f862f010e026413080a90505004600d83690c81002600880090015019e01e86108077019c01d407380e600ea02ac0550075003e007803a815f162c01d403f807e00ea01bc037007502b6056803a8157068401d405b80b600ea017c02f0075001e003803a81531b1c01d408b811600ea052c235007502561cb803a80ff118401d4071853a00ea037c199007501b60d5803a80cb06bc01d4063854200ea02fc2ab0571014e0d6803a80a31bcc324404d833600ea020c041017a01c2023c05306da0e1c17d834907aa0ccc1db8485008e014402680ef028e19cc02f873880c300042de405f893a18fa029c06100ca0f5201cc0390be5012e17680cf070d007e029804a80330b9400f801901f9016624c849b0129012e1b483a30095015e0aa80a48097016402f804b0975013e22083ab008201bc129873c809705241ab40458176032c030403b88f217ba010c64f0bde008414e83068073006c2fd403586da018a012c2270442024a011c3d1079e138a010c69101c6162c2974015890608f402540058c9e001413d80350b8a186400a863b007611dc30c800504f600d42e280150c7600842fb873f0ed218bc0d38649033e17bc22b803b04b2175401280228043001430c80350b8a005431d807f019e02f400581c104f617dc39f84470041001601a80390c7619042fb8004807719f410b8219008a14ba01cc0350b8a005430c4035850a17dc01c80b5006a17bc3408447009e125429781030476097a01cc19f0bde00d601a803900ae0a1401d403580720a14063806d015206942fb80348153) (ReplayFast.packedGroup 4 0x8c03282f1008a00d41c4401580261da41c6801b0002171432786f90552058c166800700a210f431485b9007a177c14081a90c0e00a41558739002a016c00880630ae201a200ac227004a0284334801c800f1da41c6801b0c9e00042e28163007a18a42dc80130c820e9400c85df050e0a0401c8607002a149c37c82cd05520aac10f80170e72089c03180070076008c2b8807f0156002a00ac6550dbe005200cc03d003619041d283690c9e171400c801f0072000c06686870061007e32786290b72008200cc1cd007a006c32083a506d2193c2e2852709b615742858003051a099437c82a900320e8431782e90eca028c1838009812a018c38780088033006c2dc8629000600e40c5801f02c60dcc015804903ae091422a8451010214cc00c865e8057058c20180fb005a00ac04d86368043195434e8014803f058c3b086a30a4e026c00a401785620abc04680750141005632a8589002e0082009c38d0002006c01e85f70b8a0624317801300a21da41d08015003e0124327802d803618a42dc80210b2614b425f87610df2057c01582230125007e00d8001003e00f2010c70700b1005600d8001007a005400fc38b0bbd005600a801b0bee000401e81890c5e17143b483a10026014431485b9009210c403b850b000600e40c5802d0192))) (q (q (ReplayFast.packedGroup 3 0x8940b183a10092017402b86d7013e025c15781d902f60242002c769071a000400d85c502c617dc01e800700a200240028003019a177c112804f0a1618bc29583a10092124c36b80d50c820da41d2876300860e4a004c00700a20e3400d8001007a00e400a85270caa00242ef824b049a05e404c800d00461d8c3204009802a149c32a80390cea004c1c6801b0c9e00e400a85270caa127439c8001039a0a340038051007a0044017800902f201941378251001602641914015871a006c32780390ed200042e280130df20aa400a81cd0a160a341838009800e01440088001071a00f400d823f012a00bc031870f0012) (ReplayFast.packedGroup 2 0x142ea85c50072029c3b481630b72193c007852709b6127404284ff059a08340478135026203d42be81d509da195c1284003871a006c00285d50ed200042e2803d0026193c00d827d0c0e000c31485f70792142c2938589094a113c22b8051000e18bc02782570081001e285852909fa137429285110a56)) (q (ReplayFast.packedGroup 1 0x17140b180050baa000c2ef8287050200e430380a7004e143432b84ef0a52163432782cd05921a5403c80a0800700040e6801300060a34132838d0036) (ReplayFast.packedGroup 0 0x80130ed20e3400d85b90c52)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724139 : (runProg 5 (evenMask 217) (s1724139,get4 s1724139 0) p1724139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h43 h58 h61 h120 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724139 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1123,Z2554,(R Z4042 u43 43)⟩,⟨(R u7 Z344 7),(R u124 Z1429 124),(R u121 Z2943 121),(R u7 Z344 7)⟩,⟨Z581,(R Z1787 u43 43),Z3524,Z581⟩,⟨Z869,(R Z2143 u58 58),Z3861,Z869⟩⟩,⟨⟨(R u65 Z63 65),Z1184,Z2632,(R Z4090 u112 112)⟩,⟨Z447,Z1534,(R u61 (R u57 Z3117 57) 61),Z447⟩,⟨Z694,Z1868,Z3610,Z694⟩,⟨Z902,Z2241,Z3901,Z902⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1276 121),(R u124 Z2687 124),(R (R Z4146 u43 43) u127 127)⟩,⟨Z478,(R (R Z1603 u96 96) u127 127),Z3351,Z478⟩,⟨(R u71 Z742 71),(R u37 Z1911 37),Z3665,(R u71 Z742 71)⟩,⟨Z945,Z2340,(R Z3953 u112 112),Z945⟩⟩,⟨⟨(R Z270 u5 5),(R Z1339 u122 122),(R u120 Z2783 120),(R Z270 u5 5)⟩,⟨Z523,Z1729,Z3437,Z523⟩,⟨Z776,Z2029,Z3762,Z776⟩,⟨Z1019,Z2437,Z3999,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1128,(R (R Z2563 u49 49) u58 58),(R Z4063 u126 126)⟩,⟨(R u71 Z368 71),(R u124 Z1436 124),(R u124 (R u121 Z3028 121) 124),(R u71 Z368 71)⟩,⟨Z599,Z1814,Z3566,Z599⟩,⟨Z878,(R Z2168 u122 122),Z3874,Z878⟩⟩,⟨⟨(R u65 Z69 65),Z1199,Z2644,(R Z4101 u127 127)⟩,⟨Z453,Z1553,(R (R Z3236 u59 59) u64 64),Z453⟩,⟨Z703,(R u37 Z1882 37),Z3616,Z703⟩,⟨Z906,(R u124 Z2259 124),(R Z3910 u96 96),Z906⟩⟩,⟨⟨Z161,Z1288,(R u124 Z2693 124),(R Z4157 u127 127)⟩,⟨Z483,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3382,Z483⟩,⟨(R u71 Z749 71),(R u101 Z1936 101),Z3689,(R u71 Z749 71)⟩,⟨Z964,Z2345,Z3962,Z964⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2798,(R u7 Z303 7)⟩,⟨Z538,Z1749,Z3451,Z538⟩,⟨(R (R Z807 u96 96) u112 112),(R u121 Z2093 121),Z3778,(R (R Z807 u96 96) u112 112)⟩,⟨Z1023,(R Z2458 u64 64),(R Z4009 u43 43),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1146 7),(R Z2588 u122 122),(R Z4070 u96 96)⟩,⟨(R u65 Z415 65),Z1487,(R u121 Z3041 121),(R u65 Z415 65)⟩,⟨Z635,Z1830,Z3572,Z635⟩,⟨Z884,Z2218,Z3878,Z884⟩⟩,⟨⟨Z88,(R u120 Z1221 120),Z2663,(R Z4128 u126 126)⟩,⟨Z460,Z1559,Z3321,Z460⟩,⟨(R u7 Z719 7),(R u101 Z1898 101),Z3632,(R u7 Z719 7)⟩,⟨Z910,(R Z2271 u112 112),Z3920,Z910⟩⟩,⟨⟨Z182,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2758,Z182⟩,⟨Z487,(R u37 (R u1 Z1672 1) 37),Z3388,Z487⟩,⟨Z764,(R u37 (R u7 Z1973 7) 37),Z3713,Z764⟩,⟨Z973,Z2373,(R Z3973 u112 112),Z973⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1375,(R Z2830 u56 56),(R u7 (R Z317 u5 5) 7)⟩,⟨Z546,Z1755,Z3458,Z546⟩,⟨(R (R Z833 u25 25) u49 49),(R u121 Z2106 121),Z3789,(R (R Z833 u25 25) u49 49)⟩,⟨Z1058,(R u121 Z2516 121),Z4017,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1172 71),Z2594,(R (R Z4078 u96 96) u127 127)⟩,⟨Z440,(R Z1498 u125 125),(R u61 (R u57 Z3110 57) 61),Z440⟩,⟨(R Z675 u30 30),Z1842,Z3578,(R Z675 u30 30)⟩,⟨Z895,Z2223,Z3882,Z895⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1268 121),(R u124 Z2681 124),(R Z4138 u126 126)⟩,⟨Z472,Z1566,Z3328,Z472⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),Z3653,(R u7 Z725 7)⟩,⟨Z922,Z2329,(R Z3937 u127 127),Z922⟩⟩,⟨⟨Z189,Z1331,Z2773,Z189⟩,⟨Z499,(R u101 (R u65 Z1704 65) 101),Z3425,Z499⟩,⟨Z772,(R u101 (R u71 Z2000 71) 101),Z3757,Z772⟩,⟨(R Z991 u28 28),Z2385,Z3986,(R Z991 u28 28)⟩⟩,⟨⟨(R u7 Z337 7),Z1393,(R u121 Z2936 121),(R u7 Z337 7)⟩,⟨(R Z569 u28 28),Z1760,Z3488,(R Z569 u28 28)⟩,⟨Z864,(R (R Z2138 u41 41) u58 58),Z3820,Z864⟩,⟨Z1089,(R u121 Z2529 121),(R Z4032 u126 126),Z1089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1124,Z2557,(R Z4043 u112 112)⟩,⟨Z360,(R u124 Z1430 124),(R u121 Z2944 121),Z360⟩,⟨Z587,(R Z1791 u43 43),Z3545,Z587⟩,⟨Z873,(R Z2164 u122 122),Z3866,Z873⟩⟩,⟨⟨(R u65 Z64 65),Z1187,Z2641,Z4093⟩,⟨Z450,Z1543,(R u61 (R u57 Z3118 57) 61),Z450⟩,⟨Z697,Z1869,Z3613,Z697⟩,⟨Z903,Z2251,Z3902,Z903⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R u124 Z2688 124),(R (R Z4151 u112 112) u126 126)⟩,⟨Z479,(R (R Z1604 u96 96) u127 127),Z3353,Z479⟩,⟨(R u71 Z745 71),(R u37 Z1912 37),Z3666,(R u71 Z745 71)⟩,⟨Z948,Z2341,(R Z3958 u126 126),Z948⟩⟩,⟨⟨Z287,(R Z1340 u122 122),(R u120 Z2791 120),Z287⟩,⟨Z526,Z1732,Z3439,Z526⟩,⟨Z777,(R Z2034 u56 56),Z3763,Z777⟩,⟨Z1020,Z2439,Z4003,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1135 7),(R (R Z2565 u49 49) u58 58),(R Z4064 u127 127)⟩,⟨Z386,(R u124 Z1440 124),(R u124 (R u121 Z3029 121) 124),Z386⟩,⟨(R Z625 u5 5),Z1817,Z3568,(R Z625 u5 5)⟩,⟨Z879,(R Z2169 u122 122),Z3875,Z879⟩⟩,⟨⟨(R u65 Z70 65),(R Z1205 u56 56),Z2645,(R Z4102 u127 127)⟩,⟨Z455,Z1554,Z3317,Z455⟩,⟨Z704,(R u37 (R Z1888 u5 5) 37),Z3618,Z704⟩,⟨Z907,(R u124 Z2263 124),Z3912,Z907⟩⟩,⟨⟨Z164,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u37 Z2703 37),(R Z4160 u126 126)⟩,⟨Z484,(R (R Z1631 u28 28) u64 64),Z3384,Z484⟩,⟨(R u71 Z751 71),Z1957,Z3690,(R u71 Z751 71)⟩,⟨Z966,Z2346,Z3963,Z966⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2806,(R u7 Z304 7)⟩,⟨Z540,Z1752,Z3452,Z540⟩,⟨(R (R Z809 u96 96) u112 112),(R u121 Z2096 121),Z3780,(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1047 u5 5),(R Z2459 u64 64),Z4012,(R Z1047 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1163 71),(R Z2589 u122 122),(R (R Z4072 u96 96) u112 112)⟩,⟨(R u65 Z418 65),(R Z1495 u125 125),(R u128 (R u124 Z3095 124) 128),(R u65 Z418 65)⟩,⟨Z644,Z1831,Z3574,Z644⟩,⟨Z887,Z2219,Z3879,Z887⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z1224 120),(R u120 Z2674 120),(R Z4129 u126 126)⟩,⟨Z467,Z1560,Z3322,Z467⟩,⟨(R u7 Z720 7),(R u101 Z1901 101),Z3635,(R u7 Z720 7)⟩,⟨Z914,(R u101 Z2304 101),(R Z3926 u112 112),Z914⟩⟩,⟨⟨Z185,Z1325,Z2762,Z185⟩,⟨Z488,(R u101 (R u65 Z1692 65) 101),Z3390,Z488⟩,⟨Z768,(R u37 (R u7 Z1974 7) 37),Z3715,Z768⟩,⟨Z976,(R (R Z2376 u112 112) u126 126),(R Z3978 u126 126),Z976⟩⟩,⟨⟨(R u71 Z320 71),Z1389,(R u120 Z2833 120),(R u71 Z320 71)⟩,⟨Z550,Z1756,Z3477,Z550⟩,⟨(R u65 Z840 65),Z2117,Z3792,(R u65 Z840 65)⟩,⟨Z1079,(R u121 Z2519 121),(R Z4019 u96 96),Z1079⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1174 71),(R (R Z2615 u49 49) u59 59),Z4079⟩,⟨Z443,(R Z1499 u125 125),(R u61 (R u57 Z3111 57) 61),Z443⟩,⟨(R Z676 u30 30),Z1843,Z3579,(R Z676 u30 30)⟩,⟨Z897,Z2234,Z3883,Z897⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1270 121),(R u124 Z2682 124),(R Z4139 u127 127)⟩,⟨Z473,Z1579,Z3333,Z473⟩,⟨(R u71 Z736 71),(R u37 Z1907 37),Z3654,(R u71 Z736 71)⟩,⟨Z924,Z2330,(R Z3938 u127 127),Z924⟩⟩,⟨⟨Z247,(R Z1336 u122 122),(R Z2776 u56 56),Z247⟩,⟨(R Z519 u43 43),Z1712,Z3433,(R Z519 u43 43)⟩,⟨Z773,Z2011,Z3758,Z773⟩,⟨(R Z994 u28 28),Z2392,(R Z3992 u112 112),(R Z994 u28 28)⟩⟩,⟨⟨(R u7 Z340 7),Z1422,(R u121 Z2937 121),(R u7 Z340 7)⟩,⟨(R Z571 u28 28),Z1761,Z3506,(R Z571 u28 28)⟩,⟨Z865,(R (R Z2140 u41 41) u58 58),Z3823,Z865⟩,⟨Z1092,(R u121 Z2532 121),(R Z4033 u127 127),Z1092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1126,Z2560,(R Z4048 u126 126)⟩,⟨(R u71 Z362 71),Z1434,(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 Z362 71)⟩,⟨Z596,Z1799,Z3550,Z596⟩,⟨Z875,(R Z2166 u122 122),Z3868,Z875⟩⟩,⟨⟨(R u65 Z65 65),Z1193,Z2642,(R Z4099 u126 126)⟩,⟨Z451,(R (R Z1549 u96 96) u126 126),(R (R (R Z3184 u30 30) u58 58) u64 64),Z451⟩,⟨Z699,Z1870,Z3614,Z699⟩,⟨Z904,(R u124 Z2252 124),Z3905,Z904⟩⟩,⟨⟨Z155,(R u121 Z1279 121),(R u124 (R u120 Z2690 120) 124),(R (R Z4152 u112 112) u127 127)⟩,⟨Z480,(R (R Z1627 u28 28) u30 30),Z3359,Z480⟩,⟨(R u71 Z746 71),(R u37 Z1915 37),Z3668,(R u71 Z746 71)⟩,⟨Z952,Z2342,(R Z3959 u127 127),Z952⟩⟩,⟨⟨Z290,Z1341,(R u120 Z2792 120),Z290⟩,⟨Z529,Z1734,Z3445,Z529⟩,⟨Z778,(R u120 Z2053 120),Z3764,Z778⟩,⟨Z1021,Z2450,Z4004,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1137 7),(R (R Z2566 u49 49) u58 58),(R Z4066 u96 96)⟩,⟨(R u1 Z389 1),(R Z1441 u96 96),(R u121 Z3039 121),(R u1 Z389 1)⟩,⟨Z628,Z1818,Z3569,Z628⟩,⟨Z881,Z2205,Z3876,Z881⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1212 120),Z2650,(R Z4112 u126 126)⟩,⟨Z456,Z1557,Z3318,Z456⟩,⟨(R u7 Z710 7),(R u101 Z1890 101),Z3619,(R u7 Z710 7)⟩,⟨Z908,(R u124 Z2265 124),Z3913,Z908⟩⟩,⟨⟨Z179,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z2748 u125 125),(R Z4161 u127 127)⟩,⟨Z485,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3385,Z485⟩,⟨Z758,(R u37 (R u7 Z1962 7) 37),Z3708,Z758⟩,⟨Z970,Z2348,Z3966,Z970⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2817,(R u7 Z311 7)⟩,⟨Z541,Z1753,Z3454,Z541⟩,⟨(R (R Z810 u96 96) u112 112),(R u121 Z2100 121),Z3783,(R (R Z810 u96 96) u112 112)⟩,⟨Z1051,(R Z2460 u64 64),(R Z4015 u126 126),Z1051⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1167 71),(R Z2591 u122 122),(R Z4074 u96 96)⟩,⟨(R u65 Z424 65),(R Z1496 u125 125),(R u124 (R Z3102 u122 122) 124),(R u65 Z424 65)⟩,⟨(R Z647 u69 69),Z1834,Z3575,(R Z647 u69 69)⟩,⟨Z891,Z2220,Z3880,Z891⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z1227 120),(R u124 (R u120 Z2678 120) 124),(R Z4130 u127 127)⟩,⟨Z469,Z1562,Z3324,Z469⟩,⟨(R u7 Z722 7),(R u101 (R Z1904 u69 69) 101),Z3645,(R u7 Z722 7)⟩,⟨Z917,(R u101 Z2307 101),(R Z3935 u126 126),Z917⟩⟩,⟨⟨Z186,Z1326,Z2770,Z186⟩,⟨Z493,(R u101 (R u65 Z1698 65) 101),Z3397,Z493⟩,⟨Z770,(R u101 (R u71 Z1997 71) 101),Z3754,Z770⟩,⟨Z982,(R (R Z2379 u112 112) u126 126),(R Z3979 u127 127),Z982⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1390,(R u128 (R u120 Z2887 120) 128),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z567 u28 28),Z1757,Z3485,(R Z567 u28 28)⟩,⟨(R u65 Z849 65),Z2130,Z3811,(R u65 Z849 65)⟩,⟨Z1080,(R u121 Z2523 121),(R Z4026 u43 43),Z1080⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1175 71),(R (R Z2616 u49 49) u59 59),(R Z4087 u43 43)⟩,⟨Z444,Z1531,(R u61 (R u57 Z3112 57) 61),Z444⟩,⟨(R Z678 u30 30),Z1848,Z3608,(R Z678 u30 30)⟩,⟨Z899,Z2236,Z3897,Z899⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1271 121),(R u124 (R u120 Z2684 120) 124),(R Z4142 u43 43)⟩,⟨Z476,Z1590,Z3337,Z476⟩,⟨(R u71 Z739 71),(R u37 Z1908 37),Z3661,(R u71 Z739 71)⟩,⟨Z926,Z2332,(R Z3945 u96 96),Z926⟩⟩,⟨⟨Z261,(R Z1337 u122 122),(R Z2777 u56 56),Z261⟩,⟨Z520,Z1724,Z3434,Z520⟩,⟨Z774,Z2022,Z3759,Z774⟩,⟨(R Z996 u28 28),(R Z2408 u43 43),(R Z3997 u126 126),(R Z996 u28 28)⟩⟩,⟨⟨(R u7 Z341 7),(R u124 Z1424 124),(R u121 Z2938 121),(R u7 Z341 7)⟩,⟨(R Z572 u28 28),Z1763,Z3510,(R Z572 u28 28)⟩,⟨Z866,(R (R Z2141 u41 41) u58 58),Z3830,Z866⟩,⟨Z1107,Z2537,Z4036,Z1107⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1127,(R (R Z2562 u49 49) u58 58),(R Z4049 u127 127)⟩,⟨(R u71 Z366 71),(R u124 Z1435 124),(R u124 (R u121 Z3027 121) 124),(R u71 Z366 71)⟩,⟨Z598,Z1813,Z3564,Z598⟩,⟨Z877,(R Z2167 u122 122),Z3873,Z877⟩⟩,⟨⟨(R u65 Z66 65),Z1196,Z2643,(R Z4100 u126 126)⟩,⟨Z452,(R (R Z1552 u96 96) u126 126),(R u61 Z3225 61),Z452⟩,⟨Z701,(R u37 Z1874 37),Z3615,Z701⟩,⟨Z905,(R u124 Z2257 124),Z3906,Z905⟩⟩,⟨⟨Z158,(R u121 Z1280 121),(R u124 (R u120 Z2691 120) 124),(R Z4156 u126 126)⟩,⟨Z482,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3373,Z482⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),Z3670,(R u71 Z748 71)⟩,⟨Z956,Z2343,Z3961,Z956⟩⟩,⟨⟨Z293,Z1358,(R u120 Z2795 120),Z293⟩,⟨Z535,Z1735,Z3446,Z535⟩,⟨Z795,(R u120 Z2056 120),Z3776,Z795⟩,⟨Z1022,(R Z2456 u64 64),Z4005,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1143 7),Z2583,(R Z4068 u96 96)⟩,⟨(R (R Z410 u25 25) u41 41),Z1447,(R u121 Z3040 121),(R (R Z410 u25 25) u41 41)⟩,⟨Z631,Z1822,Z3570,Z631⟩,⟨Z882,Z2217,Z3877,Z882⟩⟩,⟨⟨Z87,(R u120 Z1215 120),Z2651,(R Z4113 u127 127)⟩,⟨Z459,Z1558,Z3319,Z459⟩,⟨(R u7 Z713 7),(R u101 Z1891 101),Z3620,(R u7 Z713 7)⟩,⟨Z909,(R u124 Z2269 124),Z3914,Z909⟩⟩,⟨⟨Z181,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2753,(R (R Z4167 u126 126) u127 127)⟩,⟨Z486,(R u37 (R u1 Z1666 1) 37),Z3386,Z486⟩,⟨Z761,(R u37 (R u7 Z1971 7) 37),Z3710,Z761⟩,⟨Z971,Z2362,(R Z3972 u43 43),Z971⟩⟩,⟨⟨(R u7 Z312 7),Z1373,Z2824,(R u7 Z312 7)⟩,⟨Z544,Z1754,Z3456,Z544⟩,⟨(R u1 Z814 1),(R u121 Z2102 121),Z3784,(R u1 Z814 1)⟩,⟨Z1054,(R Z2461 u64 64),(R Z4016 u127 127),Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1169 71),(R Z2593 u122 122),(R (R Z4077 u96 96) u126 126)⟩,⟨Z436,(R Z1497 u125 125),(R u61 (R u57 Z3106 57) 61),Z436⟩,⟨Z652,Z1839,Z3577,Z652⟩,⟨Z892,Z2221,Z3881,Z892⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1265 121),(R u120 Z2680 120),(R Z4131 u127 127)⟩,⟨Z470,Z1563,Z3327,Z470⟩,⟨(R u7 Z723 7),Z1905,Z3651,(R u7 Z723 7)⟩,⟨Z919,(R u101 Z2311 101),(R Z3936 u126 126),Z919⟩⟩,⟨⟨Z187,Z1328,Z2771,Z187⟩,⟨Z496,(R u101 (R u65 Z1703 65) 101),Z3401,Z496⟩,⟨Z771,(R u101 (R u71 Z1999 71) 101),Z3756,Z771⟩,⟨Z989,Z2382,Z3980,Z989⟩⟩,⟨⟨Z334,Z1391,(R u128 (R u120 Z2894 120) 128),Z334⟩,⟨Z568,Z1758,Z3486,Z568⟩,⟨Z859,Z2132,Z3816,Z859⟩,⟨Z1088,(R u121 Z2525 121),(R Z4027 u112 112),Z1088⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1182,(R (R Z2618 u49 49) u59 59),(R Z4089 u112 112)⟩,⟨Z446,Z1532,(R u61 (R u57 Z3116 57) 61),Z446⟩,⟨Z682,Z1853,Z3609,Z682⟩,⟨Z901,Z2238,Z3900,Z901⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1274 121),(R u120 Z2686 120),(R (R Z4145 u43 43) u126 126)⟩,⟨Z477,Z1591,Z3339,Z477⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),Z3663,(R u71 Z740 71)⟩,⟨Z942,Z2335,(R Z3952 u43 43),Z942⟩⟩,⟨⟨Z264,(R Z1338 u122 122),(R u120 Z2780 120),Z264⟩,⟨Z522,Z1726,Z3436,Z522⟩,⟨Z775,Z2026,Z3760,Z775⟩,⟨Z1018,(R (R Z2432 u112 112) u127 127),(R Z3998 u127 127),Z1018⟩⟩,⟨⟨(R u7 Z342 7),Z1428,(R u121 Z2942 121),(R u7 Z342 7)⟩,⟨Z578,Z1765,Z3512,Z578⟩,⟨Z868,(R (R Z2142 u41 41) u58 58),Z3854,Z868⟩,⟨Z1121,Z2553,Z4037,Z1121⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1724139 ok1724139)
