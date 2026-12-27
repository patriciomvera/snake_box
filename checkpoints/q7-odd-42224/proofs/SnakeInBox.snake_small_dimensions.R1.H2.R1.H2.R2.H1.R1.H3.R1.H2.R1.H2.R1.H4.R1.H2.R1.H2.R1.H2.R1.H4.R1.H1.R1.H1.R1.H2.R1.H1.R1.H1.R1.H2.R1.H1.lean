import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s828223 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117661166649416) (lf 155653) (lf 155653)) (lf 10994736881380318601250) (lf 123709622493337) (lf 3211529)) (node (lf 1695919) (lf 101717107974313) (lf 7181492323) (lf 3408201)) (node (lf 13745439023113) (lf 98531217785703672605851654) (lf 7315742821) (lf 3391869)) (node (lf 2617548835) (lf 53331750363153) (lf 2072757) (lf 117659019165736))) (node (node (node (lf 2483101701) (lf 15436734566) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 6510321755) (lf 3490073)) (node (lf 82814444134824463330082835) (lf 104466222637226) (lf 128108608413863) (lf 3473749)) (node (lf 7969822190145161576596) (lf 99135754527527676485877768) (lf 7584211047) (lf 11275395112)) (node (lf 55528088969221) (lf 5839151123) (lf 141303956054201) (lf 123157382692916))) (node (node (node (lf 1122439) (lf 126458199326806) (lf 1122439) (lf 1122439)) (lf 132503030800529) (lf 53332690034775) (lf 3457321)) (node (lf 5704687637) (lf 105015911309471) (lf 62129453998121) (lf 3440993)) (node (lf 4228128799) (lf 1925327) (lf 62129722499121) (lf 15435874311)) (node (lf 56628540153895) (lf 103367511405016791359471638) (lf 208915598770268) (lf 131953610063926))) (node (node (node (lf 92919001325701) (lf 16644964464) (lf 92919001325701) (lf 92919001325701)) (lf 169328347742228) (lf 53332690018337) (lf 3506487)) (node (lf 84022336846697872777953286) (lf 46734412161093) (lf 136905372803241) (lf 3285391)) (node (lf 270367) (lf 14832738501) (lf 974947) (lf 117657945423896)) (node (lf 22542605918217) (lf 48934106505241) (lf 3162371) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 131954818023496) (lf 1204357) (lf 1204357)) (lf 1351139265060569100) (lf 123709622395033) (lf 3244303)) (node (lf 3288473609) (lf 136901614297257) (lf 13134568226422340206660) (lf 3195211)) (node (lf 10330320810210796666888) (lf 8486466157489704943750) (lf 7584194661) (lf 3506557)) (node (lf 11476983971) (lf 101553901350691461298487312) (lf 1135043460841767092) (lf 131952670539816))) (node (node (node (lf 4630683653) (lf 2031823) (lf 4630683653) (lf 4630683653)) (lf 401455) (lf 68725987057749) (lf 3391773)) (node (lf 1220629) (lf 16912982196) (lf 1071984270166769830) (lf 3408215)) (node (lf 2080595987) (lf 8560262142083443769540) (lf 7449927727) (lf 12482723847)) (node (lf 99517145063587) (lf 51133264076821) (lf 8389615723) (lf 16644472884))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 6510338079) (lf 3457325)) (node (lf 99516071190661) (lf 21475344432) (lf 132506789404873) (lf 3391845)) (node (lf 6375596055) (lf 5436448837) (lf 13577312605488242360368) (lf 16912449543)) (node (lf 88859811120685952352403462) (lf 122060287959238) (lf 7449862207) (lf 109963645616186))) (node (node (lf 110512261177481) (lf 11437512784544503578662) (lf 12986944728738332016672) (lf 3350935)) (node (lf 100615582834835) (lf 55530236715013) (lf 7449976939) (lf 3408241)) (node (lf 6509830169) (lf 663631) (lf 1007699) (lf 131951596797976)) (node (lf 89464347790445215167578120) (lf 53332287234073) (lf 3260675) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 14228774996) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 1794139) (lf 3358995)) (node (lf 5436219409) (lf 136901614280857) (lf 13134568226422339960868) (lf 3490125)) (node (lf 10330573015638421438472) (lf 44535120453641) (lf 8389501029) (lf 3408255)) (node (lf 55528088969251) (lf 123709085524113) (lf 7986798679) (lf 102266661453876))) (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 3288670225) (lf 8389402717) (lf 3211559)) (node (lf 5704425491) (lf 4228309023) (lf 57731273498697) (lf 3539287)) (node (lf 6241394715) (lf 8560262142083443753096) (lf 132507192058031) (lf 1695751)) (node (lf 125905424130181) (lf 12544200349672429731860) (lf 1007707) (lf 109963377180726))) (node (node (node (lf 40134926016521) (lf 138553498501216) (lf 40134926016521) (lf 40134926016521)) (lf 3691405347) (lf 123710025195735) (lf 3424565)) (node (lf 1237015) (lf 21475229728) (lf 128108608430249) (lf 3539301)) (node (lf 12819112095) (lf 6241755205) (lf 141303419117745) (lf 100065759117336)) (node (lf 127005875314855) (lf 999917878962077846) (lf 1720442135247568958) (lf 123157785346106))) (node (node (lf 139277) (lf 93696104730988573316399126) (lf 9445746397716005191888) (lf 3473729)) (node (lf 118209782161559) (lf 97926681079912863791333380) (lf 7449960491) (lf 3539313)) (node (lf 2214797329) (lf 1712335) (lf 679987) (lf 100066832859176)) (node (lf 97318121824421) (lf 119311441764505) (lf 3350935) (lf 16107044931)))) (node (node (node (node (lf 873787397950718084) (lf 15034081376) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 14967070875) (lf 3375385)) (node (lf 14027071633) (lf 1116994424494424216) (lf 108203214782563847118798886) (lf 3342673)) (node (lf 101715631349897) (lf 48933703852041) (lf 139104396091597) (lf 3539327)) (node (lf 3557105701) (lf 5839167571) (lf 17249018073) (lf 12080242740))) (node (node (node (lf 73735) (lf 16644735060) (lf 73735) (lf 73735)) (lf 3288670225) (lf 8389369933) (lf 3326247)) (node (lf 29138736029701) (lf 4228341815) (lf 57731273269289) (lf 3318163)) (node (lf 1279039888104259596) (lf 1695949) (lf 62129856946225) (lf 14362402902)) (node (lf 1368103) (lf 1761367) (lf 208915598884972) (lf 117659958689846))) (node (node (node (lf 79791760605864921497911300) (lf 138553766936676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 169328347856932) (lf 1004422578034032798) (lf 3359031)) (node (lf 47832447000599) (lf 811075) (lf 136904835899593) (lf 3457383)) (node (lf 12819095703) (lf 100344827939109294114897932) (lf 9445818464107209818288) (lf 109961363914776)) (node (lf 8486285992611741450374) (lf 48934106603593) (lf 141304224686305) (lf 16644522042))) (node (node (lf 1302673) (lf 104465954168998) (lf 9445746396616225063072) (lf 3178821)) (node (lf 7895918115861830975622) (lf 8412670172895966150788) (lf 62129722712165) (lf 3449251)) (node (lf 123705863954585) (lf 1712209) (lf 2040021) (lf 109962437656616)) (node (lf 8560118009301034123428) (lf 136903762043081) (lf 3514795) (lf 16913031292))))) (node (node (node (node (node (lf 286725) (lf 123158724870216) (lf 286725) (lf 286725)) (lf 128654538793122) (lf 119311307448473) (lf 3227913)) (node (lf 927837191354318982) (lf 101717107974297) (lf 1876069) (lf 3424585)) (node (lf 18143619768329) (lf 127008023060679) (lf 8389501035) (lf 3416479)) (node (lf 2885984291) (lf 62127843385361) (lf 1876181) (lf 123156577386536))) (node (node (node (lf 4630585349) (lf 16107044943) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 68725718605909) (lf 3522841)) (node (lf 10134659219) (lf 104466222637210) (lf 130857454854342) (lf 3490133)) (node (lf 7969822186296669536392) (lf 99135754527527676485861384) (lf 7584210991) (lf 12080021511)) (node (lf 3557072901) (lf 1744981) (lf 136904835801273) (lf 125356405981236))) (node (node (node (lf 1237127) (lf 131955757547606) (lf 1237127) (lf 1237127)) (lf 97318457376912) (lf 6510338139) (lf 3506473)) (node (lf 46732801122309) (lf 105015844126878) (lf 136904835916005) (lf 3490145)) (node (lf 6375612447) (lf 1925339) (lf 13577312605488510992464) (lf 16107044871)) (node (lf 56628540137507) (lf 103367511432038939215052822) (lf 8255299679) (lf 16644489270))) (node (node (node (lf 110511187370117) (lf 138554572243056) (lf 110511187370117) (lf 110511187370117)) (lf 1499191) (lf 12986944728738600517712) (lf 3522871)) (node (lf 84023517438318590189256710) (lf 55530505183301) (lf 132506789159081) (lf 3309935)) (node (lf 2214846489) (lf 15906480325) (lf 974931) (lf 123155503644696)) (node (lf 26940786647049) (lf 53332287332425) (lf 3195139) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 16644636744) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 136904298930329) (lf 3260687)) (node (lf 5435957257) (lf 136901614297241) (lf 13134568226422340206628) (lf 3244363)) (node (lf 10330573015638421454868) (lf 1646665) (lf 68727060930637) (lf 3539325)) (node (lf 93469629776035) (lf 101553901350691461298454544) (lf 974951) (lf 16644374568))) (node (node (node (lf 4630814725) (lf 16912449615) (lf 4630814725) (lf 4630814725)) (lf 3288719401) (lf 6510321749) (lf 3490077)) (node (lf 29138736029715) (lf 1564735) (lf 130857387475110) (lf 3424599)) (node (lf 3959676955) (lf 7969930299079227113608) (lf 110620845065368920025317422) (lf 12483354682)) (node (lf 125905424130211) (lf 48933972254741) (lf 8389615707) (lf 138550545711156))) (node (node (node (lf 40133852209157) (lf 126458870415456) (lf 40133852209157) (lf 40133852209157)) (lf 3557187619) (lf 6376087639) (lf 3522861)) (node (lf 117108257235077) (lf 21475344416) (lf 132506789404841) (lf 3424613)) (node (lf 6375858207) (lf 6241787981) (lf 13577312604388730732592) (lf 16912539772)) (node (lf 100616656707747) (lf 999917878962077846) (lf 1720442135784570974) (lf 12482895930))) (node (node (lf 110512261243017) (lf 11437512784544503578646) (lf 12986944727638820388896) (lf 3375425)) (node (lf 118207768879251) (lf 55531042086981) (lf 7315742819) (lf 3457393)) (node (lf 270353) (lf 647239) (lf 1007667) (lf 16644243480)) (node (lf 10920940888539839889416) (lf 12691792317210438467608) (lf 3285391) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 14362001487) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 6376104027) (lf 3211543)) (node (lf 10805715081) (lf 136901614182553) (lf 1062977070777794724) (lf 3178833)) (node (lf 84122774184073) (lf 57729796874309) (lf 7315693645) (lf 3441023)) (node (lf 3557072931) (lf 132505178546321) (lf 7986798647) (lf 12080144436))) (node (node (node (lf 11074183301) (lf 125358553464916) (lf 11074183301) (lf 11074183301)) (lf 7583703081) (lf 68725718556749) (lf 3227943)) (node (lf 46732801122323) (lf 516151) (lf 57731273498665) (lf 3227993)) (node (lf 6241345557) (lf 745549) (lf 1080995317913600174) (lf 14227767303)) (node (lf 1026919682362613922) (lf 12544182333624451366932) (lf 1007675) (lf 12214460470))) (node (node (node (lf 40134926082057) (lf 126459138850916) (lf 40134926082057) (lf 40134926082057)) (lf 3691405331) (lf 123710025195679) (lf 3473717)) (node (lf 30238247673875) (lf 565315) (lf 136905372803301) (lf 3359079)) (node (lf 14966595743) (lf 7315497029) (lf 9445818464107210014928) (lf 102264782405656)) (node (lf 100617059360931) (lf 122060220711062) (lf 1720439936224313406) (lf 125356808634426))) (node (node (lf 106501) (lf 101717107859607) (lf 8302034753247350751392) (lf 3506497)) (node (lf 118209782145171) (lf 112713432342661) (lf 16040960235) (lf 3359091)) (node (lf 53328528744465) (lf 1695943) (lf 13651140118577370775602) (lf 102265856147496)) (node (lf 128104447402149) (lf 123709622509769) (lf 3416479) (lf 2031683)))) (node (node (node (node (lf 1089541) (lf 15301640271) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 1810525) (lf 3408153)) (node (lf 1543675923) (lf 1531963) (lf 108203214755541699262988326) (lf 3375445)) (node (lf 119307817394313) (lf 57729796874249) (lf 1135037413930598604) (lf 10200743943)) (node (lf 6778331173) (lf 6107603027) (lf 17249018041) (lf 13893009460))) (node (node (node (lf 188423) (lf 138552693194836) (lf 188423) (lf 188423)) (lf 7583703081) (lf 139103322218715) (lf 3375401)) (node (lf 46732801155093) (lf 4228309039) (lf 62129454227529) (lf 3342687)) (node (lf 1279072873453092876) (lf 1794253) (lf 62129856913457) (lf 15033171975)) (node (lf 56627600613411) (lf 52232775721031) (lf 208915598884956) (lf 123157516910646))) (node (node (node (lf 84122371432581) (lf 131956831289446) (lf 84122371432581) (lf 84122371432581)) (lf 169328347856916) (lf 1843297) (lf 3408183)) (node (lf 47830836371475) (lf 1614019) (lf 136904835899561) (lf 3506535)) (node (lf 14966579351) (lf 14027432133) (lf 9445818464106941382832) (lf 10201194520)) (node (lf 8486322024707295297670) (lf 48934106603545) (lf 141303956250849) (lf 138550948364346))) (node (node (lf 1433745) (lf 104465954168982) (lf 6913040483) (lf 3211591)) (node (lf 7896026205551422750854) (lf 1630279) (lf 68727060930667) (lf 3187075)) (node (lf 123705863905425) (lf 53331750395977) (lf 2039989) (lf 11274936360)) (node (lf 8560118005452542083208) (lf 119311441666201) (lf 3547567) (lf 13422420040))))) (node (node (node (node (node (lf 286739) (lf 125357748158536) (lf 286739) (lf 286739)) (lf 1351106279309082636) (lf 136903762026649) (lf 3162383)) (node (lf 1187857) (lf 136901614297269) (lf 57731139018789) (lf 3457353)) (node (lf 18143619751945) (lf 7896134315035445444742) (lf 68727060930661) (lf 3441021)) (node (lf 6644097059) (lf 101553310987325458780586000) (lf 1876149) (lf 125355600674856))) (node (node (node (lf 4630618117) (lf 16107823216) (lf 4630618117) (lf 4630618117)) (lf 16040583343) (lf 6241869909) (lf 3244315)) (node (lf 10403111059) (lf 103366643761306) (lf 130857454854310) (lf 3539285)) (node (lf 7969822190145161576584) (lf 119310502125705) (lf 7449960551) (lf 12080701492)) (node (lf 6778429477) (lf 46734814781461) (lf 1153058409375531192) (lf 126455917625396))) (node (node (node (lf 1368199) (lf 16644751446) (lf 1368199) (lf 1368199)) (lf 131953275027600) (lf 6510338135) (lf 3522857)) (node (lf 99516071190675) (lf 4228259873) (lf 128108608659625) (lf 3514795)) (node (lf 4228112411) (lf 1053962173398220994) (lf 13577312605488510992432) (lf 2031623)) (node (lf 56628540203047) (lf 103367511432038389123694614) (lf 8255168575) (lf 138550679928886))) (node (node (node (lf 92919001391241) (lf 16913465468) (lf 92919001391241) (lf 92919001391241)) (lf 34638307581975) (lf 12986944728738600517664) (lf 3359035)) (node (lf 84023517546408279848181766) (lf 55531042054213) (lf 136904835670185) (lf 3342703)) (node (lf 6509830175) (lf 15906611405) (lf 974899) (lf 125354526933016)) (node (lf 10920688686960707141640) (lf 53332287332377) (lf 3227907) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 138551887888456) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 136903761928345) (lf 3293455)) (node (lf 3288604689) (lf 101716973658265) (lf 13134550210374361710628) (lf 3260747)) (node (lf 10330573011789929414664) (lf 44535120453701) (lf 8389533805) (lf 3359103)) (node (lf 1351717) (lf 132506252353741) (lf 974935) (lf 138549740404776))) (node (node (node (lf 10000343173) (lf 16913129596) (lf 10000343173) (lf 10000343173)) (lf 7583703087) (lf 68725987057741) (lf 3522845)) (node (lf 46730922074131) (lf 516155) (lf 1908841) (lf 3473751)) (node (lf 10404369013426501148690) (lf 8560262138234951729288) (lf 132507192090855) (lf 1105987)) (node (lf 99517145063557) (lf 51132995510293) (lf 8389615675) (lf 102266795671606))) (node (node (node (lf 22541666230281) (lf 131956428636256) (lf 22541666230281) (lf 22541666230281)) (lf 3557187603) (lf 6376054815) (lf 3375413)) (node (lf 117110136316053) (lf 175926021586976) (lf 136904835915977) (lf 3457381)) (node (lf 86441664369572614550798358) (lf 7315529805) (lf 141303419363537) (lf 92369177608216)) (node (lf 100617059377319) (lf 122060287959190) (lf 1720442135784570942) (lf 116560715481146))) (node (node (lf 6198790635083801870468) (lf 11437512780695877238806) (lf 141302345490641) (lf 3408193)) (node (lf 100615985504407) (lf 46734412128261) (lf 7315742763) (lf 3482023)) (node (lf 6509830161) (lf 778319) (lf 811091) (lf 138548666662936)) (node (lf 10920940892388331929608) (lf 123709622509781) (lf 3293443) (lf 15301640259)))) (node (node (node (node (lf 1597587) (lf 14362992726) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 104576584825608357357961242) (lf 3227927)) (node (lf 11879456905) (lf 833265998702641304) (lf 1892455) (lf 3211601)) (node (lf 101715631349911) (lf 44535120437257) (lf 8389501005) (lf 3473791)) (node (lf 6778298403) (lf 132506252353681) (lf 7986667575) (lf 13087703092))) (node (node (node (lf 13221666949) (lf 126458065109076) (lf 13221666949) (lf 13221666949)) (lf 401425) (lf 6241820749) (lf 3260711)) (node (lf 3556974613) (lf 516143) (lf 62129454243913) (lf 3359067)) (node (lf 2214764557) (lf 876635) (lf 1076488969238724782) (lf 14228185172)) (node (lf 1026919682161262724) (lf 12544200348022960848916) (lf 2072701) (lf 13893025846))) (node (node (node (lf 79790579942186610048679940) (lf 131956697071716) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1482805) (lf 123710025162911) (lf 3506485)) (node (lf 30238650343447) (lf 581699) (lf 132506789388489) (lf 3408231)) (node (lf 10671579287) (lf 5167947789) (lf 9445818464107210014896) (lf 10201096216)) (node (lf 127005875298467) (lf 1777753) (lf 14093861976347205419070) (lf 126456320278586))) (node (node (lf 630797) (lf 105015642742935) (lf 9445746397716005191840) (lf 3522881)) (node (lf 118209782210711) (lf 125908377215173) (lf 16040943787) (lf 3539315)) (node (lf 6509830169) (lf 1827023) (lf 2072825) (lf 11274838056)) (node (lf 101716168335497) (lf 136904298930391) (lf 3449251) (lf 2031811)))) (node (node (node (node (lf 872488965) (lf 15302516836) (lf 872488965) (lf 872488965)) (lf 11745452199) (lf 53332555817045) (lf 3424537)) (node (lf 3422724115) (lf 11585104751532957909034) (lf 108203214782563847118569510) (lf 3391829)) (node (lf 6789122479188201341064) (lf 99135754527527676485877828) (lf 1957999) (lf 10201653272)) (node (lf 29139809902597) (lf 5704933395) (lf 16712016089) (lf 116560312827956))) (node (node (node (lf 319495) (lf 123159664394326) (lf 319495) (lf 319495)) (lf 7583703057) (lf 139103322218701) (lf 3408169)) (node (lf 3556941829) (lf 4228309023) (lf 62129454227497) (lf 3375457)) (node (lf 1279072873855746060) (lf 1925325) (lf 62129856716849) (lf 15033491552)) (node (lf 30239724216359) (lf 103367511432038939215151174) (lf 1711436586065690716) (lf 125356540198966))) (node (node (node (lf 92918464454789) (lf 16644882534) (lf 92918464454789) (lf 92918464454789)) (lf 1387137825643986964) (lf 53332690051105) (lf 3424567)) (node (lf 47832446984211) (lf 1630403) (lf 128108474212521) (lf 3539303)) (node (lf 14966841503) (lf 14832771277) (lf 9445818463007429755056) (lf 13892780056)) (node (lf 1384489) (lf 53332287348809) (lf 141304157634800) (lf 13422362691))) (node (node (lf 1695889) (lf 101167352037526) (lf 7181475939) (lf 3227975)) (node (lf 1253401) (lf 56630687899719) (lf 7584194667) (lf 3219847)) (node (lf 88521290481808) (lf 62127843418129) (lf 2072805) (lf 13892911144)) (node (lf 8560118009301034123400) (lf 136903762043033) (lf 3383707) (lf 13893173320))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126457259802696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351139265060618252) (lf 136904298930377) (lf 3211535)) (node (lf 2214731785) (lf 101717107875993) (lf 59930162274341) (lf 3490121)) (node (lf 48930482233365) (lf 8486430125394151096454) (lf 62129722662989) (lf 3473789)) (node (lf 11208532131) (lf 101553901283135817486237712) (lf 1745077) (lf 126455112319016))) (node (node (node (lf 2483200005) (lf 2031695) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 8389369947) (lf 3277083)) (node (lf 84672462880915) (lf 104466155389082) (lf 127558852591782) (lf 3359063)) (node (lf 7969822190145161560200) (lf 128106595147913) (lf 7449960495) (lf 12214255623)) (node (lf 55528894275589) (lf 51133264076869) (lf 1024123) (lf 131953475846196))) (node (node (node (lf 1630343) (lf 138552827412566) (lf 1630343) (lf 1630343)) (lf 3691421747) (lf 53332690001951) (lf 3195179)) (node (lf 117108257235091) (lf 175926021586976) (lf 136905372803303) (lf 3375461)) (node (lf 4228112407) (lf 1679437) (lf 13577312605488510795824) (lf 2031751)) (node (lf 88858040197222780681601030) (lf 119311441649815) (lf 7986733119) (lf 12482797626))) (node (node (lf 110511187435657) (lf 11437260579116744491030) (lf 12986944728738600452128) (lf 3522875)) (node (lf 84023517546408279781031942) (lf 46734143692805) (lf 1925227) (lf 3375473)) (node (lf 270361) (lf 1695823) (lf 1007715) (lf 126454038577176)) (node (lf 10920940892388331929636) (lf 48933972287513) (lf 3252619) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 14227767375) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 9150593986187843240136) (lf 3326223)) (node (lf 5436088337) (lf 136901614280873) (lf 13134568224772871192612) (lf 3342667)) (node (lf 10330573015638421454856) (lf 40136939708425) (lf 68726792429645) (lf 3383707)) (node (lf 29139809902627) (lf 132506252353737) (lf 974903) (lf 100067638165556))) (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (lf 401449) (lf 6510321741) (lf 3522847)) (node (lf 3556941843) (lf 4228309039) (lf 62129454243941) (lf 3490135)) (node (lf 119857371898002) (lf 8560262142083443769480) (lf 132507192090799) (lf 13422362631)) (node (lf 125906229469349) (lf 12544200349672429731908) (lf 1007723) (lf 12214362166))) (node (node (node (lf 40133852274697) (lf 16644833376) (lf 40133852274697) (lf 40133852274697)) (lf 3959873587) (lf 105784551419033653416149022) (lf 3391797)) (node (lf 954862087049461892) (lf 175926021586976) (lf 136904835915945) (lf 3506533)) (node (lf 10805829783) (lf 5436448781) (lf 141303419363505) (lf 98966247473176)) (node (lf 127005338443943) (lf 118761685827734) (lf 1720442135784439870) (lf 117660227125306))) (node (node (lf 7379454313395251101828) (lf 11437512784544503480342) (lf 141302345375905) (lf 3440961)) (node (lf 118208171548823) (lf 55531042021381) (lf 7449960547) (lf 3506545)) (node (lf 794657) (lf 909391) (lf 811059) (lf 98967321215016)) (node (lf 10920940892388331913224) (lf 136903762043093) (lf 3326211) (lf 15435874371)))) (node (node (node (node (lf 1597603) (lf 15033172047) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 14967087323) (lf 3277079)) (node (lf 11879587985) (lf 1116994424628740248) (lf 108203214782563847118798918) (lf 3244369)) (node (lf 119307280507017) (lf 48933166948361) (lf 139104396091627) (lf 3506559)) (node (lf 55528894275619) (lf 8265082710607389065360) (lf 17249018089) (lf 109963242962996))) (node (node (node (lf 13221798021) (lf 131955623329876) (lf 13221798021) (lf 13221798021)) (lf 925745) (lf 8389369941) (lf 3309863)) (node (lf 5704458261) (lf 516127) (lf 62129454243881) (lf 3277151)) (node (lf 6241394701) (lf 12175328519692063703106) (lf 1974385) (lf 14362001415)) (node (lf 1026919682362613892) (lf 12544200349672429617172) (lf 1711436586065690716) (lf 116560447045686))) (node (node (node (lf 79791760533807327459983364) (lf 16644866148) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1387137825643986964) (lf 1008928926708908190) (lf 3522869)) (node (lf 47830836387863) (lf 680003) (lf 132506789388457) (lf 3424615)) (node (lf 12819095707) (lf 7315628109) (lf 8892402629997261095088) (lf 13087473688)) (node (lf 127005875364007) (lf 53332287348821) (lf 141304224751857) (lf 131953878499386))) (node (node (lf 9961593105864873607174) (lf 855785096552431766) (lf 9445746397715736690848) (lf 3547567)) (node (lf 6715326495144419672198) (lf 125907571875973) (lf 1941613) (lf 3252619)) (node (lf 6509830161) (lf 1958095) (lf 2040037) (lf 13087604776)) (node (lf 6789194545579406164104) (lf 123709622509721) (lf 3482023) (lf 16912449603)))) (node (node (node (node (lf 1409359877) (lf 15435874383) (lf 1409359877) (lf 1409359877)) (lf 12819226795) (lf 68725987057755) (lf 3473689)) (node (lf 1812127763) (lf 11585104751532957909018) (lf 108203214782563297027211302) (lf 3424597)) (node (lf 7969714099905612644488) (lf 99135754527523827993837576) (lf 7584211051) (lf 11274616839)) (node (lf 55528894308389) (lf 6107619411) (lf 141303956185273) (lf 117659824472116))) (node (node (node (lf 581639) (lf 125358687682646) (lf 581639) (lf 581639)) (lf 132503030849705) (lf 1826911) (lf 3424553)) (node (lf 5704425477) (lf 105015911309487) (lf 57731139051561) (lf 3408225)) (node (lf 2214846487) (lf 1794255) (lf 62129722695729) (lf 15301640199)) (node (lf 56628003282983) (lf 103367511432038939215151126) (lf 1711436586065690716) (lf 126456051843126))) (node (node (node (lf 110510650499205) (lf 138553901154406) (lf 110510650499205) (lf 110510650499205)) (lf 1387137825643986964) (lf 53332690018385) (lf 3473719)) (node (lf 47832447049751) (lf 1613893) (lf 136905372803273) (lf 3211631)) (node (lf 1318945) (lf 15906513101) (lf 1007735) (lf 116558433779736)) (node (lf 26940786663461) (lf 53332287348761) (lf 141304157569248) (lf 1695811))) (node (node (lf 1695903) (lf 104465886920854) (lf 6778806307) (lf 3375433)) (node (lf 18143619768341) (lf 98530627489893313900199942) (lf 68726792478821) (lf 3375485)) (node (lf 123156108132496) (lf 62128917192777) (lf 2072789) (lf 116559507521576)) (node (lf 8560118009301034107016) (lf 136904298930389) (lf 3178761) (lf 116561655005256))))))
set_option maxRecDepth 524288 in
private def p828223 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a60d281990f09279e16d82dd0651277e4ef848e91eb0ddc1b8855a8d471a8c47a85c093cb16ec2b483ae93c70e641e049e18abe16ea49bc25b0ca3194449b85ba93bf0b7c19849dd81a2276e21f83cc93b3073c29884a493af090403481fc93ab09d40fe49d38492097a220c39f08820ef24e8c7050b6d273e2d385ce8bc31bec2f08006939b03441e046038dee180a474c40d09ca01ac19846ab88ca23a435549cb848e02d44dd49c981b2091c4dd49c787ea0f322fac2e50be9271624d86d30c75270e12d89c191460ec24dfc5a50aea177a4dec4e10bae16920a9c6750595046e0a7815302360f32347c68f066d26ee12d88a5914a04224dcc3e5017626c24dbc19f097a07ba4dac95705a1080e10182a6936716942bd8294929b11ec259894d12f6122a4d8c111114a096a478c27d04f6088447849af879a0c941e949ad93461a7c2dd49ab8ad615bc2df89a98d9a122a4d3c39907b20b941d988f70911269620684e500d60cb24d1c4290761268626f84070b49267e2b483b0933b091c12c499b81aa034c2f348ff833e23fa4ccc1b904f925e61728978932f15c41d848ef8d4e19064778640932b1a7c1d849938b72231c2a54991839623424c7c0d90b2a09aa4c6c2fd0935262e3668488920716dc366c9030d99188647a86208c4714142dc461d8df218722fdc5fb0c45181e303807693132294088498788f6125a4c2c66f1162254a2fbc5f70c81260e0e88278930321fc0f7463f8df218fa43fc87f0c7d25fe1bf846a92fb03cc13e468b8d160cda4bdc6c90c7925e623d848892ef03c41e7497585ca12ec2484973809207ba4b8c3e502ea042a4b7c0c112db10ac4b3496b891a15b41d9413182620ed24b3c3e312cd25a617288e692cf0b941db496581e209ea4b1c2ab04f125861f380530221257e078828704f5257605d83b28d1b072c13c45eb866e17ac346495b8372126a4acc6c50c41255e43f861c82f705e40bd495581e209f24a9c593038209a24a8c58d0b4e111421485cf123616ea4a7c48b0ace16e24a6c4b30382079a460c56b0aca23024a5c1c1097207aa4a4c175119e16e2353c0bb04c106de38786a6836706cc00581b6928f136c0d881fa928b11441e4494385660b22386c70d0e1e193211fc23f01052506078890e927f148422285d081bb09ac13480dd038a070c2f3493d8dfa178a49dc30909a20c1249cc5a70b7124de37c8704926b163c1598521096e21a2499c089010e0b3a498c399077d24be18f808b063924b605d83e704b615c41d945d38372074442e847b0b1612622e8c5d30abe174214ec5b3053924ae2b2856b0b9d24a62b3856b10fb123443e8258924f1ea40cf88568beb10a42fa490b8446086c0fe45f58bea097c2b585710b760ed434fc7050bf31be434f45f58ca219542fa85f90e0a1a8c485446f829e11ba492c56b0b75248e1cd8423076924862908542923f0c0c1e949158d120cda315c5f90c5513b622285ce840b0a4c27289148403081410484ed040124761c7840908f1246e45e86fe830f07f40c381fe92330734041491791460eca48ac40d0b491c0e0d581fa8c531c0c314491391ca0982488c57b0edd05f6238847902a605f2327c1d103f517ce13085f30c9d243e18183ce8be717cc464490d8b4e14442dc490b876a15a42dd49098b022192483c57b0af21e72482c5850f5111be237817e91db082447685b892071bb43834901839609f247fc24704b923f600c88fb85b60b7419648f990fa123247bc6cd0dda1a8247ac6c50e1123ce10c88f182a2020a477c5f70ca518b62fd862c91db1c1c324c6ed0c911ba637486c98e061b22475c1ff03fa061c0da435b865e0cb41ad82f891d317d436048e787320eca465c303094d1a76465869c84af0b1c12b88e590de19b2323c6fd0c8d238e3b5857b0e9d1f8e3f1801891c30e3c19748df881a100c41c48dd8e6a204404146cb8df21b2a146c291051a1e2a46dc40d07f6211231ac6e10c69230646082c891b322f435e48d78cd6059c16546598cb21c3c30c48d58cea224a469c077066e181c37e868891a309e413e815901f117f62fe86588cbb197443f82c6919f221416846c38d8a1b0a466c4650e031c04465c7030d7d232633682d0918f220c37448c5917a1b9a461c23705a123062e688a7914e1c3236bc6f90dad198e2fd8662917f10ac0b78464917b1c3c38645fd8bfa19ac16548bb8dae1be438948b9898a129245ac8b50cb122de0b382d0916b17f433582c891671c4c458c6f90cb922be0e884a6915b0efc455c71311531be435548a78e1e19aa32bc5fb0cad229632787030c351bce2b985bb0de61c3c37f48a3911e1952450c4370b75227e0c681fe82f705ec041489d8de615ca307c07700b2181437d85fe8be301dc2f8860e9137066412c4899834a096244bc18903b522560cf8258912705d4165489190e61c12447c5f90d452236124825a911705d44434889910a0b2a443c2cb0b76221633688838e061c02369c70f0da52206387865890ff1be433745e7800e01dc2f186fd0c0d179600385e70bc921f6329887b8dda1b3243cc24704b519d62fd867490ef1c0c34e4875800e0cdc2f286f70d1521ce2fa865090e30e54120855a90df1c0c327486d899607440fe486b8f921f4c3e682e5075d21a60e084990ade09a2433c2370591) (ReplayFast.packedGroup 6 0x11fc2f24aa9886e1f32553caa511a6058c15b82ca954b08ac15a82c8954707542524aa18476151454b85b90b820b4416485a90b5610cc0b1821511a52a7e11c88d2953b220c4504a9b89d2234a54cc5030b71149e29385cc952f08e454ac17105a12a4e219850b0b6d2a4616b82d3075d2a3e28685b8948f291c53488d2951b206c3f6873f11a52a2e0db83c0951305c42f64a8783de06040f64a85839207b227cc50709f2121c34785ef073a02b41d94a83905a005c00680150d692a0621f85ce8d73204435c4a7f8cae067c3534a7d81a209ea15ec2490ff10aee15e82bb0c0d29ee375868a94f3092c126819d0bca28ea53bc16f059529d60f3802103d9107620e846494e700ec01c810e94e30da41b7854894df0d2c1a483b694db0da41b6846886a30ec41a883b294d700ac2f1863094d30b5c16983b294cf01340b8811094cb08e40b882ce94c7058c0a4810a94c30e6c20983b08cf324f407342f18c0a181c33c85e3073a0ec41d9835105e105060a081430b9d297e1b7836d0b95297616b82d90d11296e0c8847f074a1a2252cc51d0949223605d888c92c3059c4b04a138176067c50946ef8dde152252bc63303912956290858b0b95294e2c6884494a323142a246b9801a1ae2527c23b113621bc33688b6949b123436886cf0cae223c12e857112b9292e1e3827c94270f9c5094a498fae137c3e4488d911a0ab45224a47807600e40864a4591ca0b2a07ac0f5079d290e28e84a2948319f437582d504ba125c51fc60d0ca528f60cc85f294770ad415b85ec947311ec259848a946f1b243404a358d4228ce43d848c946308ec45b4a2f8b660ab42764a2d8336122a515c6750fd51ba6374854481eb03d422b83c88ddf1b0c3774a2984420762513c5b309d928962538273079d288e25184a7044614ca510c5cb11560ef250fc2e50919287612482ad12ad0dee1c0837b141d13b62c684ec94370fe426689be9433162c29085cc942f17b433e803e942b11ec24d4a13897e0b944b54a11899a12923bbc00d0eed283e221844911a505ce0268173022127e602984c103dd08c61188071041127de1ce83b093cf22cc2e649d990de19b44a149578fd624ee336891590de226a3fcc0bb04b513c627887f580ee1b8c22747eb845e0b223f3c9dd08c91f8e16e83ce8d73005c35c479593ee17323bbc017002a1aba3abc3b708d60b7c1bc83308e7b15d439cc57b0f551cd63c787218af61f0a38ec95702211c3e068893a8dfb066c0f746fb8b1e09a237cc77b0eea179a0aac155014a03ea37bc22d09f6234a37ac1b904da034408f81f502411aee2f886ba8ddb091c36c825b10de196a375c24b049a1792370c7850a0a1e2236cc24704d51b1612382688d73005433440198e7a006235ac74b0d711ace38e86b48d5f1d1c35946918e4a1aba334c7350fc514ae39c8690868b1c84334430986e614aa16ec04705b90876022821c860f0dcc184430586e60c1217fc373060d00fe1b5803e85ab0dac17f403f85aa00fa17fc2d505fd005e00b8344801b00341a24015802a0d1200cc7eb00311ae63fc80188d6b1d5c00c46b38fea0062357c79500311a463f380188cd31ddc00c42dd85ba006216dc2db003117be33485ee8c7319a431c40778d7201da003c6b9000d17a637085e88d0f1bdc35946338dee18ca30ac6f70c2919f637b867c8cef1bf448a45e38dfa178a302c6fb0c09053633b814c8c8b19dc322464b8cee192a341c6f90d050d6636283588d0b1b14357462f8d8a1a1a308c6ed0dd5183637686d88c131bb434244158e1e1052050c70f014115ce37a8572882b1ad420a43598d220d620a6c62f0299028630880a080ef183403b46058c0a01da2f6c60900ed001e2f680068bd317a400345ef8bde001a06ec59101b9266e1ee89f892330a1c48c48f591ea279a47dc03b13350cde1b7833686b723ec1ad460f8072183a4ebc4e313ad24ee1fc890e8a570b7449d446f813211ba0e4c03d0391071e01e81c681c300ec070438786d20e1a178c2d305e1113e1b7852a86030db422740598072016202bc03900ad015601c8054807f00fc18042ff807e0bfa1c2c36907090e261b4838887170da41c540e78076039a072c03b01c9038e01d80e29343132c4ec48978bb62682037c04100dd01b6020806c872f0dc41cb40f9808603e207dc04301f503de02180f6843b087444b41d9808a07620edc04503b5115e1ba84568a670ddc299445986ea1162184c2dd06110c1616e83048a6b0ddc29a430785ba0c1a506c52108f61262505c3030945182e3058076927b001c49e8612926f10dc49b4a09849a092c0ce85e4940f0c0c3e745e38bc6001a333c6770ccd1996387866491e7025c479489d8ade122a36fc0f304f51a26387889c866f0cdc29586890dfa1b7a239c409071e11ca502c5cb087e0f22501c0f504f5280600580ce932f265c12d4995932a16ea1e5c0f1079527fe0418043008a09da4fec74d033e1d924fdc44d0896234a4fcc463061a0ef24fbc51d095524de060893693eb169c2dd43d186060f42305c6e10c1527be3e884450f9d279e4f389ee85f30b6c17c43a58ada0e9424640eb81d60f324f9c0f1079927c61bb83730951246613d827901da2462328c5a70ca127be2ad855d06ca13cc1a249ed8066033a4f5c06b02490d761b0835d0651)) (q (ReplayFast.packedGroup 6 0x1d4c05480b3018615942b8824b0bc6184c3f380f104f609f409181210442046c16147e78fa21f3c4f78951077e0adc07046978aea1f6c2bc87cd0b2e1f5c2ed87d10852169c2dd87050bf215dc3e9857b0f2216642cd810716421f243f387cf07320ebc16f86968fcf169c5ae875302ea1f9a5aec06b01e209ec13e8125044205441614b218fa210a42d385bb0e0a17e4395830b130e259c05d875301e22c844bb4aed8e0a24e2569c19f092224a456946978e0a17e42ba87db08520ec405d875300d623a41bc8aec8b2f15d43ed85770fa615ec3c885790f9a165c2cc859b0a0a24e438586450dfe1b4c5ae86970ea5290e25e8a4296bb141449c870b0cae2d6e0d286a696b3245c1304af5873e112c2c6852115e92d5e15a82b711a52d5627d8b548def08b437b88d316ab16a42dc4b538a46147c4694b5184c2282412d4b4f873226b621489ac93470e6405d89a2969b169c466c8cd0b752d2e45e89ce9693195c12c47018e0216ea5a3c4cf09512d1611282c296872a9c5a0c4ff12711f9e21480bb0b761f9c3844b0396061afa59fc9390b762a4c27d8b3d88462a9a477c8ef13f12cee50c8b398a0a246c49c4b3792721b344bc4b358a420ad40df8a1911761272599c09b01c1261e3e783990fa210a44f785a70b1a16ec37f87050e1206dc2fc86c313360eba083c9870fae176c3e881070ea6166c1ea85790f9a0f5c3e780f1165a28161e6827d0442057416149878aea1f6c08387530b360f542bd85770b2e1e443e9850512721bfc38586d30c8a1a5e34b82fb130e1f5450281b903a21dcc25e823b1487067c0f34a05894a09f413c822501da0b0a4c3c4af0b1614844c346978a0a24e437f88bd0da6169c4bb87cf0b1a1a5c1558279037228143ea8a0d895e2832502c505115e128c3b9851d097a08ec56c46979432173452187d4890b14143e94107940a1f5c2ba87db0a1a28143eb85750fb61ca43e387cb020e170437f870b0e0a1c1c45e86750cae17e430885770fa615e42bd87cd0f220f9405d83e704c2169c3fc81a70aca15c437583b50d2e12141758b35047a08b45994b3585a2152c0b88384820f28143eb8107166315ec3c84a058bb61f441f283a78af21f32083c5750fb61ca43e387cb0a6e169c49c86ff0e161c1408388bd0cae1b2c3b98a050aee1f4c2bc87cd07b60f9c1d387f90d4e108c21987cf0f9215bc125824d034e12242f284af0d161f542738303144528162ba87db0b4e0f5439584e5099e1f2417f87d507c2162c2908a050f9d041e37f870b117a19d432b8a97154a2cc40ce818f020e096c2b286eb166717b451d81410595041e05581070bca2cba598c26104b202e408386eb165f28ec1654b2d85162592595c43113e92ca649c82b311110c4617d8049095a0de418887c909b2101c3e9832b05be1222593c23b095a148456c4b2583aa09fa591c9b507852c8613e81d105fd2c7e1bf8468960b2c144494b1d8cde0b22456c27904fa0aac06888ad0ba12c6e11e82d08d3b1a741d74b158b5e2c5258cc39907792c5e0bb82d0962b16c44694b138cea0b22588c3df131e15c41df4b0f8ada123a586c55d0aa6086c29a4b0b845e0b4251cc19f14712c261df856909d90786258847b03c12c1e4a187ac960b239412d4895848e2252581c87707612c060ba82d095ff05d416741e18d521ab436486090c1a123418f81e109352bf624b86db0dae1a1438983bd15f715a456849a78962269a57cc0bb0dd9269e23d839907b2269c172841b091223de47b83ae934f0f6417e8591073211ec17289a709121b1c36781b70c5e0f041de831d063e10fc1bc810108e2102c3a94a4d8176293257bc56912b9261611d82b3130a250a57ac2fd14412bce15987ac8cbb19744a949b58d0a1b6a4b0c167045e26d44b049f9847627e24c0c98105a116f62de88c70a8d2bc60b282ca819f033c0914aef9146096a576c4290e0a1c242fc86c3134611ac054815f024d26e60ba89b895d708dc28682cd110a16e238ec0b90be60b44010871c95d3069c12e4ae78b1e0304573423f848208fa573c2b30dd92b9612382b304d524b64378877125929360cf8a4d0ade15b448b825c95c706e44b14ae191021b4c49a4a4d833e29323f3c9590d861f9c0854adf871e0cc256ec60d0cbd111e141827c87430e7c1d0887481b7234c34584470bca036c4984adb84a2094c2f146618b2612e456d856f0ada254c33083bc95b7164c0e0849b0dba1b6c331868512a615c41de48cf919e170256cc939118e1512550c505033e1a9c329886f10e61844336870515412b5e21f88bd0b4e0acc2c785ce95ab28b42888ad390f61c1c2dc4ad18b1a11142e545438b72231c2a14a5b8a0a067c2dc889104b10e961f184290b761c1436585f90dfe0b9425f8967159e2b2c1d7850f09fe15c42b1839d074a1a3c52d81a10bdd28b62888a2c959f0b9425f84890ada0eba566c5db071e101c23c4961816e2582565c39b08462b2655f85ba8cc31a143304ac781e6243a473c3db11cd2b061f28429158216da562c3e51345222e214888a9587220c2dd4ac18e0a17e41db4abf8e0a17e41d74abd90060c0c41e48b78e1619d445b4abb873a0eca553ca97154d2ae621f89ce956f084c10881e6956b0e142a44ab384220cda558c1c903d52abe2928496955b06e413c4aab8d16) (q (ReplayFast.packedGroup 6 0x18444d381ed0912152c2d485ab009a0d24469431189b21f4c23d85750fb6141411d80db0f5a07042c984ad023624542b589530cba196c32f81750d9217dc30686110fa207b424d83110a9524562ba87db09b21f4c282823b095a24524d3c4d90fa611ec2ba87db0a0a08ec06d87ad0382164c256811b0bee21ec306861103da126c2a5831112921f4248aca190a42294208dc0db0f5a0acc2ba87db0b1e169c08d87730af215ec3e68791134e077c38585ba8ea70704159858f048e1b1448a865a83bf091c33a86570cc6077c16446f58b1e129c25181b90a3a279c3624697910618f208dc11b0f921d4c20680db0f5a15d43ed87290f8e1f2c2d382b30af61e4437a82470cd619b444088bd10de220c12c825b0b76284c2dc46619236286208dc75302361dcc330857b0d2d12162ba84850fb51a5e34b86f4890b138426d84850fad284e1ab80270b1e169c36286d9139e17340c0809b082613a443a46f58f220a4c06d87ad0b1e15d43ed85a70e521f1c3e582b305920b2c37a84e109b629243eb87d31672173237ac15f011a089c123858f0b4e284c2dd893906ae2934326825904b6063405481f90dea22c438989cf0b9a05042098211153529361ab858f0b4e220445e86c5139e17340a0821308262a6a509c2470dfe1c2c44086570d8a09640dc818d03f11a5e2ba86970fb5198650986611661292626784e10faa14843eb4a1381b6163c3d6466181b61eb433588810cc21b144c3c0db15e51a5e1ea83fd0d2d198606d87ad048e19b4437825904b6009c0c082b30cc125d62d585ba8cc319ac44080db0f5a15d43ed87290f8e1f2c135809b0bde19824a5c5bb0b720d5c20f868a8cc319b4441866b117a169c4e785cd127216ec20984e906ae1a3a0efc26903be096208dc11b0ea60a4433087908d2f102c20289870f990c3e2c981c112960c3c24d466181b61eb42ba87db0f8e15e42bb87cd0fa612fc172819f112a24a4326865310e622f443d866f0e0a1244246850f09fe14142b0847b0566273c2e685bb154a104c19b411b8ea6046c3e885750fb61ca43e387cb0af215ec2bb87cd0f221f4c220c4bf033e0b9449483a48237046c2bb86970fa5046e08d87cf07fa15d43ed85790b4a1f34256857b0aee1e443e9819f05ca11043688491091a141423d87d7098e1f52220c0db0f5a284c3c8411b81b61eb42ba87db0cc21f542bb87d30882046c34b85790b4a1f34263857b0fae1e44282819f12ea1b44509c65711291a5e25f85750fb6176c3eb85050af215ec3e686970f21046e1d387d107ba0ee408d44418772102c20284410f99262611c8b168cc3262417e84b901b61eb40e085950aea1f6c2d386610816284c3e9847b09362b0c36a4a1381b61eb44c287d71347176c26985a4931315d43ed8aa90aea1f6c20284b901b61eb42d38661130a1f5c2ed85a509a61f4c23d8ad4930b0acc4c2852104762302330c2b305fa0ee43e889ef07ba1982452c60d0d41036e59880db074d2276452826090d702d40b3898904c11cae13082590d4702e437546098c0e17b42f186eb0156096a2cbc505033e26dc31e886f0d92227412c40db81b62542220c3d5023715d44c387da820f10a44e040db81b61f5c2cb83d50aea1f6c28281070f920fe420684070f9e1d4c3e889a308521a8a083c5750fb6036c3eb85050b2e0f54172810707fa0fd43a987d1017611042b48ac0820f036c3eb84bb061615d43ed85050b2e0f54083872b0f9e0c141cc84410fa2102c3a985c10ee6046c241c4cf115d110617284bb0616141424183a3085221ac35085f910f61c1424485670b6d036e2cb83d5074615d43ed872b0e521f1c3e58a130ea610341fe840b0f921f3c18287d1073210a42bb87d310d61a6c35081b70da6182443d80db0faa131c4578a490ee5036e17284b108f6164417e8979091a110449784970936143c27f81a7032e084c06d4a4985ca1ca43e387cb033e12fc24685670749284e2cb83d50aea1f6c4d389c18176270438587050cae17e44cb49c1817624942dd87f90ad227024adc4ff0d151f9e1ea85750fb6239c1db87cf08520fd43e845c185ca29322cbc1070aea1f6c39487c70f96165c144828b0ee61d4c3f385770fa6067c35386550ca6223c43d8a130f9223bc3eb89a70d4e21cc3828655111e02ec2ba87db12b6170411385f2934f15d421b87da8b8317042dd84f70ad21574562838f0fa1256e2ba87db02be05d43e88acd083627d2477c4bd15411f9e2cb828b0ea60a243b987e70faa23bc4a8c5770fa523be25685750fb6067c23d86a70caa194c447887b0916284c2828a488fcf131c26184cd0fae1f4c3e4819f11dd165e08385750fb6169425685770fa6165c26384cf099a1f5c3b987c90a0a1a5e1728ad28b2f041c2bb87d30b4a12b43ea847b0d2e138426f85970ee61f243e7819f05ca16441ec82fd091a07844f186c701a21b4c4ad827c8d2f1f5408385770fa616942ba87db0fae141434b8b270ee51a5e2ba87db020e15dc3e985050faa169425684e5166e1f222ccc6cb15d9165e08385770fa6169425684e10ee6137c39587c905fe0b944bb875307ce293208dc9a70fa9041e2bb87d30af61e442bc87cd0b32166c08382630aea1f6c39487c70b2e1f5c2ed87d10852169c2dd86ff0e1606dc32b86970ee6067c353826104b2) (ReplayFast.packedGroup 6 0x7e404a81fa81b7133c0e8857b0aee22bc13c84a5044a27c4023827d02b2020c19285a50af215d43f380db01a20aa415285330bb6153c4eb81fd009205a43d087a30f3a1d3c3cb87ab0a220b9405b85a7158105a63eb83c709ea05a444e44f58ebe1d643b285f50ed90f1e3b1816711390a961a184f5054a02940974325808e09f41e3832511a207ec004801303691f9e14d81d104f2133c25287db84fa05645a247d7818202d43af47d5888a1f4e0b787d18b4e1f3e21888cc8f9b074426784a48f9706c40d582dd094d0c9619283048f931a7423147c784760b223d6c2fd0b1a0f742228afd0ace15b451045199052146428b87768953134418184a88ee7267c2db4729833e0934055825c8ddb0ecc2b6848889f3121c27c839b07651ab6210844308c91aa623e8aaa8cf703c41f883ce8cc326a4486464f884e25d2057c26104b202bc05e856b049624942f285b9084e10e44ad45a9860622ba28fc2870c9d121614380ed0249053e093814f0245083e14381d103fa049c091814f047d052e107846b08ca02440a585ec87ff065c0d386eb0bc60946057825a835f09642b7848c823714b450541038a5a1292043c08b010e11a2080c91b0b99035606a87730236036c3d682510b1e06bc14787910566091c08086d90a3e22043358892820304040818a4504b506be2ba87db0b4e03543b980db0f5a12140d784cf09c2136c3ea87d70fa6177c15986610dd906be2d484850aea1f6c2d382510236036c3d687290f8e1f2c15981af0cd61bfc4a1889312660b2c2dd87d107fe058c1ab84230bb61bdc3eb41af81b61eb415985a904a2012406a8773110219ec11389430cda21bc35481b903f606340d7899d0f2106be06a87730aea06bc3ed46a981b61eb42c786c5166119ee06d87ad0b1e094402480d50ee615d43ed81ff03fa06e43628791035f06bc33d45a981b61eb42c785750fb6169c128804901aa1dcc08d85b90dfe22042d4822703fa06e41598b29020609ba2d4c5750fb6169c2dc870b0cea036c583448581b61eb42c785750fb6169c128804901aa1dcc08d82b3090a220445e85cd149216a459485b902061c2c13786750372250c11381fc8b5315d43ed85770cf5121606d87ad0566163c128804901aa1dcc08d866b0d361bfc4a188930596121411387d107fe040c08285a503fe101c3f38af90f921e4417281af0fa512162ba87db0b4e03543b984850b7116562d48a9884a3046c06d87ad04a215e43e6857b0f22091c4ec87f8874f0b443368883085227d2128c9510b2a1f3c35487d107ea0e9c08d857b0f22036c3d682470ff221cc382865310f6193444085750fb61ab437685a515ae0f34068825102be0b1423a826b08362782376c5750fb6176c3eb850512711ab606a8773095a133c24284e50faa25e43e446a9874e046c2bd879101b61eb412389b88cf714443e9459581b61eb408d80d90b2a0e9c2bd879115f20b1405d89c887ff036c3d687cd0fa2147c2c785750fb6169c1ff80d50ee60acc33d88bd0b9a29242d285db046e1f5a33dc8d70235147e06d87ad0b1e1f4406a8773023615d43ed828f0f220acc12384d90f9e02d4376825b01a219344e388bd157113662c780d9016a1bb2128c0d50ee6046c06d87ad051e272c3c8422b8b2603641f082fd04560f042b8856d04da2b7424d422b8b261ac435686630c1a09b42b7849a81ab036c3d682b304561f2406a811b01b6077407e85750fb615e43e682510fae169c26c84070bb626ca128c5790f9a094417d822b0f92046c06d87ad0aea1f6c39487c70f96169c33d86a90faa0c0c3e783db0a3d1aa650c88bb1269147e2c785a701b2278c13786b10d5222a40de867511061c4c5328a930b9a273c28f89fa8cf7036c3d6858f0aea1f6c2d385790f9a094411587c902361ca43e387cb0cb6220445888830cd61c4c5498a650b9a273c50c851f0a461f544fd8a0684a3036c3d6858f0aea1f6c2d382510f9e08ac3e483f907920f3c21f80d10b9e1c6433186d916610b560ba82d489b3222c3e842d587ca10a4232425181b61eb408d80d90b2a08ac3e480d503ba03f42ba87db0b4e0b5418887d704a21f5426c826f0cbb06e425344d983ba046c07e80d504561f2416a83110fae08ec45a42518382094450c4311880e176c1c78329065e00c40368093012a2b3423b841711e90b562ba87db0b4e036c3d6811b01b216541dc87d113de13b438c87170cc61a1458842b18b9e2364232422b845612fc4a84251916609ba115c11b0af215ec2bb87cd0f221f4c1f385c081ab036c3d682b301a907ae21188d281ab03543ea84c70fae130c3e9811b099a1f240f5819b13f107ae06a87d5098e1f5c11d863f16390356256811b01b61eb439487c70f96164c0e082b10fae137c26987c90fa6014c4c382d50cea198c3228a6504d209bc0f581ed04a2094c06a81a10456179a16ac4ad05621f5c26987d308f615d43ed86d114590ac606d87ad038212b408d823b05621f2402981ed15c218ea158c23b01b61eb40e08593095a046c2ba87db0e521f1c3e5830b09b21f4c282847b129a06840c88311055e0ac432f870705aa09b42b585b885ab07042c980d301b223ec2f1804d0cf607b416a89c48563036c3d6831105620abc26c87d308f615d43ed850504760704256811b0e521f1c3e585f710f6)))) (q (q (ReplayFast.packedGroup 6 0xe641ec8994831725d413c818b043e0b0a269c19d031e17921b2c65904d509b6495895284cb12fc37e41c38e7a09942698859098e217c270878d09be203425681c301a209b43e280f10eda0a94187c579107509b60cf847b048e164c0e0826d0cb6197c36485f70c1a0c3c24642658386169439e85770af2216441d836504ca0a2414582730f1a1db4152880d11960a9440680bb033e217c1b1865304c10d8e259847b033e17dc43d8a39091a13dc16f855d0662089c4b942658f8a15e441d857710b2169439e81c301a209941b1878c84cb1f14068829304ca1db21b2c579107615dc42c85a50e7a070c068836505260a243b687c504cb02ec13286da86cb15e441d857710b2169439e81c301a21e341b2828b0eda02ec152880d0db60e3c32a885112b225c21b2c78d0aee216439e81c301a21f141b1c89504cb193444081c58b1e2b920e1c6f70aee15e426f88591076169439e890f10be0994259878d03860e3c0e241c38dee137c2d2890f10be15dc42c826509661e342bc883b0e7a0f343a5882d038608fc22a81c5933621420e1c6f70af220ec2bb885909be1cf42d283cf05f6243c42f88710eda02ec13284b30f1a0a243e28247034a0974439866f0ca621ec32a89590c9a1b4c2c9847b10561fdc2ae855b09ee13cc28d851d091e0d941b1849f05de0cc40e181c5009226e44288acd02be0acc08482c7046a23ea132c73d0aee21640d286f709be1cf42bc883b0aee21642d283cf05f6243c42f88710eda02ec23d88ff05121f142c9824704ba193432a865310e61b4c4ac887b0cde126c24b848b0a3a13dc2a98555071e089c428897102ea099416348ff8dee137c39e8579107615dc42c85a5079e0bec487885f10e21db405d878d11fe1f14353858b08f6193432986d310f6126c24b8a390372147427b827f0aa6155410c8393048523fe23d8593038223fc51f849a90e311ec149828b0f1a1f140cf84b30b26091c0e0849b16921b7237bc3cf101a0bfc2bb84c710b216941e6843f0dee11542bc883b05ca1cf4263874b105a29643c68293051226843b687c501060f9c05d892d0b1e0acc43886db0e22147432a85d5111e2bda52cc2e5033e12fc15289290eda0a2c3e28247112a163c159864d110222f413485d50372296237bc57910761bdc39e499b85260a243b687c50176091c1598b048def15dc42c880d098e169442880c112da1a9432b86db90f209843e2819f05121e3233ec40b0526288a2cbc3d70db5118e25e8596807f10a42d385bb0dfe22f456883d7036e0e642c68445077a1c142fc83af0e121b0c4cd84ed042a24c40a3836f00761194231808f0bda19f401f83490c0a1a4c2908386873f08f437b42f194d20bc202fc3f300bd05161cf8144829729b40a54a998b162cd2187c4b9061d083e265820e94971644525498785a6261a1bdc36d06f529961b78b5290d3164c43449fb86da27ea507c36d141d29461eb8b4e932316c457a43a185ae0e8237cc71f0df123c602288f08f9713143e5401180222642188c4df062116ae2d58aca92f312c44bc42718b1e09c206dc28901b514ce14985328237132408d477790521dda184c04706110c1e023830685ff011c17f47d981aa1f62526c40915bd06260c481d88c83190412c48a588f60e6417e83d905ca126c45283b294970f6417e839908f612c4172848d0d8e1b3c0db862f111e0f0418f83b301a20124054812294931a243634a4580d6049c197846f024517f62fe86c4944713842ed85a4845707041154a2185d2069c246422b897208aa50ac79713961e7a509c805139620fa083c3e5020d281e2828ad293df11ec258848a93db0f541f483dd0ed625dc42249e790ba27960e889e493671d1c034805d05fe26cc35749e5898a129a27cc19709f1234602288d0860b011c18249e1839a0afc13c48b3834a142445949d980ba07fa4e5c4b50a421eb24e4c4b1142926460098990938b0ab406a49b381e60f4a4d4c2e5157e24324d3c38108d12636258847b1319252e5a0894a930f0b8c174887492eb09f40ac8278872f120c0e8804714960c121afc5550ab60d7c04c839692b721dc44189e4808b010c022827c92a307e40b48244805f07e401781fc929b074413e493f8a1a24e23edc4a50fb609e2463c5050852151446385b69267162c15a85290b9922760b7842b113924562828ad891b302dc21b8994916b0d8c17c48ad9076175c41b46db8732164422286db0a4206e445645998a0a166445a46db8a4216342fa86db0dae0344389827b055624fa46bc70513e922d628288b28577163c15d86070892173a459c47b095e122a44ecb0308c9221e28285a70b6e162c29087e78dfe1f5e36985f48db7111429085f50db61b5c342871315f60efa138c24f057209c22fac47b095e12621efc5f50fae20c41ef882e8faf0f941ed883c8beb1d7c3b183d70ec117062bd879c8a67139403581fe88db01a40ff441583aa09f2111c121005a04920a2c8bd036e169c2c6844b082a0f144e7814501c100c601882f880bf0c0c4878a0b0792129c511804306ee088c22a846d067a020c197832900be0be227ac4310b4e05bc44343c7948a0982152c3e7097e170206dc4cf03a227c42bc857b115e129413e8279008e08940ac808302d2063406d80e901e2019418281fd081a23cc4f6812682d3) (q (ReplayFast.packedGroup 6 0x1b6036811b8afe20e2036c7290b1a21142c5885d0b42213c0ee80fd0ac615943fc8655111e1cc416f895d07ce202c18189450c6221842ec811b0a3213241c78777065e1574179806c85b70bdc16d47318aca1fe4439866f0ca617dc2c787c301fa077412a82990b1a21142c5885d0b42213c2be8857054a202c181875d0e6221823aec4c9071e0ca2398c23b14862b8c3e347298b1a21142d0884f07da0fcc41c880b054a1bee2be88568d3f219442883f5108d190e0e1863110c5070e2ed81c28c83159432081ee8c7715d442846318aca293a2f3c57f10c916860cc85a08baf157c46685bb0b8e22222d0c0b50b41168e2af856514b516860ba822f0be50d2e232834b08d1167e2be858310ca041c41c439785120e5c2d2451b85ca257203fc37f05ca0e6403f401f9052007c37d450785c20eba279c6331475130e11e8a94874319d4433437782ee2c6a1b9c0d915f10d9e2578914803f007c2bd8828804708dc011407d85fa0ef200fc36705560acc3da83731042162c03e8521003e1df456b881d0a0a24e437f88290da60a2455685f486e70dcc414436786ce1e6a1b9c01f0efa074426789f086cf0d9c3da83a10b4e01f400f877d06e60ddc49c86ff117a286441081d1168e20a21b3c5a700fa2a3c2c785a700fa1bfc3858881117a19d432b86c50b9a250c4ce8879042608f401387df0e620d9c16586d90d8a026c09f84638302179a1d0c50d00f90dd61a588d286e31114498433991aa0982190c4d30dd602cc12d401f803e20a2148c23b052108ce2828a128377148425b82330045007e00f8ac283130b9428283af01031a7c2db407f88561f2200fc07d0476007c290807f118224ec164407f83761ed415582ad0fb202040ee801f092a01fc0c4827905161d7403e823b03322492148c5210047143456c401f80fa06ec11d87df0e620d9c4108291103a12f437d85a7140e14142318a5b1326007c01186eb011628ea00fc19f00fa08ec3ef8731059219b4337886f0c7e096413089b71486092c12688c1003e178c29186308523130c28d422b8bde141c34741bb80fa08ec15981bb1042146c26188fb103906ee4c2807d905201f40dd875d05260a2c57288210f6a0a443cd87530ef906ee03e882906e60dd40dd85a106421df41158aca86430ce4412837106ee20a403e859f0aae089c2eb882d15ae207414487b505662aaa115c339104a0dc41bb882900fa06ec2cf8557044e175c41685a70bb62064115879b050a1ed41598aff114e13b2115c829104a06ec2ed881902ea0ce41b8837700fa167c2ab82270bae20b42d38ad7103a1f7c3988367033e13cc46441bb80fa2b5c40e882906722094398836706e20ddc2a98559095a138426384df044e1df441087fd08f6014c2d188150b2208ac17e83e10f6a0a143cd819f03de18ec31e8643036e1b4c43786c90c5e126c24b8729147212345108321037613a41a683a1130e112c1de45a3905201f42d1837306ea0f22121ca37063d01f656b881d10520ce4412837106ee01f427085570aa6089c2eb85db105a20642888aab0b4e284c15589490f6a1d7413d80f11022205203ec07d048620b2579c05310d52bb623d84b315a92b964148825098e146a56ec0d1078501f64148339104a020403e837106ee2b942638adc95cb2b5c40e877d10422b86259847b15c1090e4148339104a020403e837106ee175c121855895c3169c56a4add8486155a504ca090d4d0cfe0cc826085730adc18042a78382099a097c24f05710296068826680ff0cfc040807f054e04bc052801303b209fa481c429120625e2408c03f0af22042565c3c910291bee2ba882c8a370dcc1bb84a28683091c15986fa86732b2c1a083390a362b5e2bb8828959715d44144ac38af61e6a50ac28903f1284e4a188851271254620d84709167148445985090f4122ce2908a150a1308dc28446e990a6284c42445098a1222cc25786e8835706ac26d8950958325d44f08082957f101c1fa830495570b24554c88512192a8e2668a0a95431514290885c953720cc05d876491cb239443c426f90a6067c3d2426784de1594133494f90ee1b2437641158ca621cc43d8705129d03e60ea8013164a09e408a80f8878316343cf409587b60f02036c09500d90f061cc80d90781277644088bd038a27742e745ff851625522f0c5e10bfd295e52b8a3a927b24f459949158a422452536c85710c214144324a698f0a1e343c485990f0d2966198832b099a0c1a51fc7a704761dba426c783047621324e9c5a709d926e63d187bd0ea6214a4cdc99b1372214c25b8854937312cc25e885a93371e143c484af0f0d25ce4b984bd098220124b9c855097e20224a5c5050921249605a81670be523fe1fe840d060923ee16488e511290ae615c86fa91bb21bc441892504b5235605e86ea89f302ec57484f904b9232e05d83b090e302b44fb46318c6207223b9c1a30dd516b621485ac8dfb14440cd88ec842b173c10a85ca8b7f21dc44187728b5b14440d285ad13a622442df46f78c161b6e30b80e68d470acc3de465991262d2c33545938aea20ea20fc5a7168224e42dd850f083e234a279c86f1106098412c86a3129506ce41984f30af606ca279c5db1062131c551854f0a6e22b429881d505121a3443689750556237448680650e1623543af421f886e) (ReplayFast.packedGroup 6 0x1d34255876d0b1a1d841fa85770eca168c3b4854f8bb6131c2d24411864e00342b0856505161d34255858d0ec21d743ac85770eca27f425f82590af21042249c58d0ec110463af865305ca28ca193c255082215d4249854f0b3615e427383fd01e216941e782ff0bfe09ec193822103b2004c00580ce8b3715e42bb859b0b1a211c3c0883d107e20bc214819f01e9166e1fe80f10bfe169425083ce892715d4006828b092515562bc875e8823003412a859b082212ac27383fd01e20f3c02382ff0af217fc13d83cd044205740ec80830026002c03380ce8823166c2ba85df0a9e15e424a85370aaa0ff40788577079e0c0c2ff827b079a06e4155843f02ba115c208859f0ac61e0c3bf87790f0a1e3421483e31351167e2b085650b4216a441888030b3e21222d4c9e90aca03d412c8429085a193432988730fc220cc3ff88bd0bee1c1425f85d103ce2d0455945a18ac2159441d8859101a167e0cf82e5097e21f22aac58d0af2211c3c0883d105e10a42bb80f5033e20fa2a7c00d0927124c3b144e78b16163442044ab8b161d9a249c76d0af21d7c21480f50aee27f221ec6df0d5d0c26255830909490f26083874a871b045412c41f5871a1dda0adc43d08761dda07bc3630ca5017e02f85de80130c0c48784a70792056c07b81f500120d6a20fc55f0c450fbe0dc82ab04ed0fb611b8b0087d30f9c28d401f803e2b02107c01f041d08fe00f823e854b007c4794299803e24620dac01f13fd05ee00f88f082a7007c0bd4083803e020a040c5630abe10a40c44011817625c2006c011001a1e2c2c5885d0b1a21142c787c3021a202c0e887f3104e09542b185650102116c0a98865036a0e8c1f389c10ff2162421984230c9a195443984c5117a223c3378705094a257449c851d05be13dc24987cb01e6165413f85eb05561adc16585d102c60c020dac011107200442c1885702a6159444c858310ae21940d9c8730e0a24320a9c011001a1e2c2c787c30b1621742c68845021a202c2b185650afe15f441c885707ce06d2040c011001a1e2c2c787c30b1621742c68845021a202c0e88563109e05d42cf83e910ae0204432857f107202ec28d86a50bf625c4068827f0556054a040c011001a1e2c2c787c30b3e215c2c5885d0b1a2114086880b07d21d143f988270aca020444c410d89a216a2040c1750caa21cc361866f0e0a224c15a82b70b8e269c20f40118b1e020400885750f8900462c78081002216343dc83ef0f6e02ec1fa87bb07aa0432040c01107aa16342c5808110820fbc1fa8835109602ec086857510bd04362b1855f13590206008800d0b1a02041fa8abf09061e02040c01101fa09541528289099e07442bb8325115d00462c7855f0aca15e400887b70aea24dc3e240118af200342c580110f0e20d426682890102288c42d857510be14142b2893911221fe2040c58b001a00443c382890af220d4425808110b626f4083885e8103162c008884b0af220d405d84cd0ac6157c2ba885f085214140408ac48023036c086825501fa163400680110af2158c2b2877f0eba1de42bb83e70531043600f825501fa163400680110af215d42bb82a50512120c3e684cf03a21694022827904fa25d411280d1010605a42ef818d051207444be8303099e1f342b2854f03fa00bc02482dd036602ec12e865512b204341f283e710050a9600685790aea158c2af877f0f061e3405d83e513590a663c281b58e52146a008c01f0f020a2424184cf03a215dc0088047060a2344508827912ea00241128083036a05a207ac56500db194412c4017900220bc152883e802b12f4245400d8aca01b400688270fe61d1400b88390ff221cc3378705127227d41ab84230029005e00680f510e61c1400b40f584aa159412c8583124d005e2c6800d108a1684427858b10ba01b42da893901ea02d400b40f587da0124029880b0606160c53684c911c1005e2b2825b10e619bc32a89590b1e00343e180fd03ba095414c8167059604241558a7c801b15e400640158a062a9a006c0f50b42003441882a50c8500362c68015001a1e6a00ac7b501ea014c0368565033e168c15284bf04b2045440787330fc220dc320887309ee13fc28785db098e089c3378aa70aaa1574208852d071a1ae2006c01f07ea15dc07a805300da03f42b2881b0e7e1fb454d883304b60f9c3be865510e627044d8885512b219bc20d84330846057c0b881630bb604345528a8d08ea11e406884e708a20e3400b800d002a1f8a3dac0f50b1620d415284cd8aee214a07ac06d0b16159407a881f0fde1d042bc88350ff221cc337870513ea15dc21984231686214a07ac58d01ea13343cdc577107d13362c785a101ea190c0ee80fd099a1d742bb88048efb01b42af85650ff221cc3378705167d1d763988272899b15dc3de4273899a0fd43ae877d0b4a09cc487477d899a15e42bb805e8ebb0c0c26684a68c8715dc42440f580da16842c6858f0aca067c2d1825910e619bc38289391682143c321883d0e761fa440b87bb10062af455383f9082203d2321c9f50b1a190c3f2873710262a9c2bc8423105d190e4fa81dd01fa190c2bc87310ff61cbc3ff87dd16791cc618183108c87208c3f887430c9e2a9a036c5a10b1a01b44328851108e1a7c321406d8aea01b2394c6a50cae1fe2318c97b13f1))) (q (ReplayFast.packedGroup 6 0x20e41f8886d088a0f5408d88aa825705bc22282fd0b660ab4517824905621c6438b8715085e108433a86670d0a1b0c30682cd053e0f0c1de816d0256027c2b680e10c26185c33b860b0a4a083424f412982de111417e83c30d6206dc35e86ad02da11941a58129056e23c2094c6570b9e24ac2e885af0a52234c345814d025204cc12f819303461792478c2b511a62c542928ad08f6b0aac4af440f87460f543da840e913715a454083d2881f0e0405e83a3081e03c417f828707aa09ec15587a91136166a46ac5cd1266149450748d18ace170c24c459b885605bc15885690b35226e21f83d2817b226c2bd80bc919311ec17288f70919226e44d884e916b10dc4fa489b817a226c3c583fd080a16042e5489b817a15ec44d46ab85fa05bc21586ab0a3d226e05e83d50b02226c22288ab8fa6219244dc89b108a0fc441c489b913622ac457c03f10c922ae44d80bd104e1fcc3a2886511b6169c40583a5114f161442b489b8b0202f22e3c4370b8d22463ce87a303c30b940f0487f84fa28a413d487d90de21dc4cb486d908a1014417482d845e0b24335866d117a21bc495889a81eb010407a4829844a0c223e7c16f0f9d0dc642383711075133621b84cc8b97172c3c6482583a2258c276416d82da269a410c2391475207e0b0816b0bd9207626983388fc70adc578451f888a2c621b5c36b142d100e12680e086730ce412c416582ca11921c0c4030fc607441c0844701e203a408b85a30a3e134440cc587081d1f8e201828307aa15ec427816f0fc6236c46f84450856205623286bd036e22f449880d104f60aac4e989088fc7100c2bd87e31023161c41c47e39016213c3c587450fe6209c2c0858510ca1f8c42b47fd818a0324357469d888a0e6401f880d10b205bc21582e50d3a11920c4c43703111f8e2d383a48fbf111451388ab12611f2e36684908f37111451787110e2e220c342893110762434419440387aa02f40e882870702213c3cd83f108062114182880b088a1f24430816f163e1af40db88bd04fa09e406882ab16111f260e884cb094d1e6e1c0884f07aa1e6c3dac8db088a1ae23cdc381050e07444aa840e8b6b17e4360897e870323fc24140bd87aa16d405e828b080a0e043d0879f0f3a11140b7842b08ca1af40db88bd1262034413d82ab13a611021c0c405081a0f541c0883d0f06200c418839901821c0c321477d8b4e087a381c19f05ca2d621c0c405081a0f54381877d0faa0e023bec3d5080a1dde2ba875d908e1b7c41d4185830a0722394c6df107d1c0e3c0877f0dbf111432845cb8f0200fc3bf4469866e2a9443f8ab6842b085419b85ca835f1c6438886570d9206ba220c5750f550e0639b88130fca200441784410f3502f642785b5108a11143d4878b07aa1ae4201880b088a1d143f9882702de08bc0cc82d10be619ac3368673017a22f443786c3113611a449586eb070228ea35cc7a9107219461cc859a871b066425f8ad50a2215bc1c64641845e28f22e3c0c10b4e24dc2b88994813b169c21485bb0e16195c37f88bd04b2098404e824b0186178c2f28607147611244e745b587fa1e2c1fe87a907fa213c1f888390b5308bc0cc816f018217ca2d1c1a9035a1aba2d0c1750abe0f94214888b0b8e23320c5c28103a206a40c543c1801a0f022cfc31f125e01522cdc0c1113909de14381d104ed15962c68846855f0abc11682c88aaf08fc436454d850e09f229ac1d5094d107e0e5870286870d0c20f417f80f605fa040c3e30101128625083d707c62002250c82f07ba1ffa07ac0670105003600680f50b1e1f0a139c4cf07fa0a4c2d2830300d62a8c2a6832e81eb157c2b2858f0aea1f142bc89370f6d003600680f504e61dac2c5858d050e217442281d112a90c9e143894c844701841118123054a00cc0fb4273851209cc193840b094203c4255804509cf17fc4bb81cd05fe054c4f544ab83a217fa250c0db09cd0d0e172898a84e70a240068273064e0ff40788577079e011c2498579137e17fc13d83cd039a07440ae82ff08ae020c11f8343072614cc29a88e9006e22d42ab4493899e139417f4327801a036c255427389ce133c24981b311fe22ba0d9c1d1099e0a2424189bf1342011c182897513ae020a07ac2550aca09cc3c580f5064e21942508857124e06cc12c44a184e61e2c07a832710ca157c2b28583126e20e2193c00d0ed6163442283f701e2162c42e82550aca15f442b892704b2194c43d83268823158425040f584e61e2c427841110ca10c40cc80f4899b220c4fa43278ac2243c193441184e61634422858b10ba1e2c006876b04aa15842b2857d10ae249c12c865310f6104446d83f1101620e4250c4bf143d1046422856112820c9e40584bf091a0b9408d4273864e10442ba859b081609cc2d285770816162c2c684a109ce217c3c3885312ee168c17f889710b51286263859f0bfe12844bb4273864e15d42ed858b04e6217c3c3885b0b461332139c3270aea176c2c6859f0af209cc2bb85610b4216a43c4877f0ef21e1437082e50976262c20f45a9864e15d42ed858d0b3e15dc13985a10af215842b289730b52067c2d18259106e194c43d848d05ca20222d4c3270aea15dc2ed858d0b3e09cc2d085790abe159449b88328b431e342bc85a08b3f210c42387810aee168c41f459b801a) (q (ReplayFast.packedGroup 6 0xcc17c440f8a421422206c06b05ea13741964405847e07f216dc74710ae1374196841f05b50e4e271839287871d143f984ad09c6126c43086dd0daa1b4c36b85210cea21dc37387130b9a174416685690b5e117c11683b5141e0d4c490437f80d60a1c26e841f065e0cb417b88fd01d2049404c817a8027202c41c83c30fb1002e005857b00260dfc42887830e761fa440b800b0f4215e441883f1886e04cc38589f48027002c2bd801287a706e41e7414d836e2b740a643cf931a0f7417e8b228027002c2bc837f0026172c1bf83cf00260dfc1e94013801e002c14580130aee0dfc07889770606024c13d83cd055610fc1f8877f0f1a1e143bc8429139e0b941f1895b0e210fc61e780a907e21e8c3cb87ab0852273c4b3888f0e2d0fc605483f1101a0f8c2cd43f18852273c46e871080270dfc005800f0026172c007800b06fe004c1e9879d0e661f8440782510b250f4e1e987ab007e1e7a1e9c3d3007e0f5c3ae439387260cba1e9c84710261cdc3f28250879f1e741c0c7330fc2203c128883a83b3067c52540138516024c07885ff04f608840ec801314010dfe2ba800a86f711141eb86508017002c427434f850603c404983cf082a0c4e062812981920b72005c00b001e217409482a58b0e097c4228445050620e40b7842b07ae205212fc28301e2024c20a87fc82531e2c3a287f3104e1ea409485e704a32cac099870a825304a43c541f38332244c3f54129825220e20b6c6570cea203c39987e10235002e005884e826719d432b811b819e20741268250819f2a9440f82cb10420b42066c0f1140a09ea005c00b019e03340f9878a819f002c0998495001e024c183878b108a1114067886502de10c408d89ed101605b448681e98b06215a0b6c5a70dfe1c1438488bd0d961b0c52a846710c20de40b6885703a711ec2598a2c82db0bd426a8328823710c42d384451199033e00583a30235002e007800b019e20e43ec8865055a10a401f89f5108a1bfc0788151917a276c4e740cf801620e43ec80cf108a11141eb816c819f002c09987d9055a1e2c00780f1019e111c13d81b902a205bc092822f00920b342be866f10ae18fc259819b03d1033e3c58a1d0f51002e12f80a90266003c005883910ca074c067884483a7125407883cf04fa09ec43f82ff03a60aac16080f5024a057c124c8891655002e12f80a902661254007800b108a20e4067c44507ae0922005c0f1079e21fc13e827b05fe004c00581d3058203d42c080ce84bf04cc007825f012620e414fc865007e211212fc25f04eb16043d4425f84aa04cc007809302af20e4422844502ad024e07881230242024c0bd41f382de1ea40548640835706ac38841338f1604cc432816f16561c2c33a8b0a826704cc08d41ab91062caa0abc3d70d7104ce141878b025316a43d4411d88c20b2a05ec4430839003e099857b001e1e840998405001e20c41fe883d081a200c060877d0c75003e099857b02660e04007840507fa0f541e98405081a0ff41ea80bd088a10843e98776817b02a4202840d07fa0f54436879f0e6e1f944008777008710ac0b785a70fa627d44ca86ff0e0a1c242b686d3117a17e43618933076e11ac1bd8313061a2aba007c00f026610141fe80bd07020f541e980d1080a10341fe83d50842010c36f87ff101e1ccc3f08128822f138436f840e8087045c07680e9008610341fe828707aa21b4400816f0856055c08e868d0a5604ac0ff8227047e210c25a837f0a421bbc4bf415787fa05bc20283d509b613841a783ee825720040c681b1107e11ec25882e5091a1b2c382890d0aea211a08ec04304ea07f410c823f053e06ac4a3852a801f04cc20283fd017a0a1c1c083d503e609ec155800f0f4a20d41f88840814f0aac0e6826301fa019404183f105821ffc40787330fc204ac06a400f87aa0ff4206840508420a1c13d82ab001e05bc053811d02f60a94042825e814f0a1c13d827d039a003c032808302ae029a210c79f0f2e1e7422286aa84bf101420683fd050e0f5412f81ff09b613841f7834f07e2103e3ff89cb106d0d3e20683fd07aa21b4400884305c310ac2da896e84bf101420683fd07aa063412f84450fa21dda12fc3d510da1cdc3f288010b360304215834f076e0ec417085710ad2097c38688d4869f1a6c35285f9117a195c31686c104be04f4235856b069e23520f9c0bd050e04cc480840507fa0e041ea817f00c207cc1e9c7a5106a1b7c420417f8d2214ac36f866882a305440bf82c283e702f4143811d0266240420283fd07aa09f4022827b05560a940f986910a560fc433441f3855607cc2ce81fe83e7101420683fd07aa06340d881f307a60fbc459835f0f2e1e742588399085623221afc44502be0fc43ff883709621eb43e8851d115a0d7a1f8c4450b350fbe3d1872910650f4e20683fd10da1e7c400883f09620b944b7847b14690f0e51782fd0e2e1a1428f434b8dd2215214fc83f1166210a099c133109d053645e814c826704cc14f80f1108a16042c38865007e20e20d4c1a9035a19a214fc13307020a7c46f88db0b0222ba14fc2ff10320f541f8883902de10ac2c083d310ca10fc5a6416d82da28ba124c399113905b638b86c3117d05360db86d3077a15a42b685cf07de126a099c40f026504a617e8445078622a438981288267) (ReplayFast.packedGroup 6 0x23a42d6855101aa061c0fe821d03b6088415041578d9617e458783ae818b0f541fe816f018a0acc0ab873d007e0d3e2bd879e86971f0c15984f510c9047637f870b117a19d408e89ce866f091c49b40418aea01020bdc4cf137d01062c08041056605ea167c0c305de245c19b4165889205920d4c0b3035105de0bb82cf012211aa19bc0c315d10cb60598aba82f705bc0bd432186de0db42e842e1814e0acc439866f14ed01062ba8040846708ec1194251856609063f584cd0cd906ce15981b282530944120800b025207062bd87a0836707040d9412982521e0a128c241109d04a609487ba848309042bc8250854b0acc4ee4251854a0904128800b05c20acc27a85870f550b862c3878e84a3002c12082a504a21e2a16ec8730e0a2caa128c2510ea6160c43282b30b4e07c40ef836d088611243858719127227d42e684e9085a11742fe87f30e8a215c0de8337073e23ea128c7270f5e1ecc12887c4854b15fc12042778cb61b6406883cc848305fc00582410ee21dfc159816f02ae2442136c70f0389099e1cc839d01c5092605989f6848305fc0b78241056615d413382491075099e159816f0856055c03f873c848305fc00587b30f5e1c9c2ba87c504a207de2bd878e838307040fb856b12a5088e12980e283ef148425b8a19038222ec43441f18566077c38c89ce8397217c42985a714b5070645887130cbe18340e084b711a22862094c2b3025106ce15985210ba21c6438a86630c1a24d20d5c5a7085216ec3858675154a195c2f68321013906a61ce89c282ff010441c816f08560acc0bd807f121105ee41c87a902af03040a8c8e50595053e27a883a82570d6c01b832c802706840094117917a220418183d101a2045a094c24712ad045e133826b037215ac3ca408b811611aa065c239018f05ac16740c58f8a1f543dc40a7818221e203fc88913e9010e01d803d04cd010600587c280330d5c20986a880270bbc246400f910222f4136400b803215ec00c800b050e003c021804100ca161c009834f03a20a644ba88290105004e005804300ca0064143800f00260314074817b0241004e007800b008601ac17f8977109e01ac032806100820a1c250884510ba004c35781cb003d010e00c800f0b0e010c152884e8087010c007800b050e006404b804500fe0c1c1bf80a7109e211442e885710720a1c2cb803f0b02218a053c37f050e138c03c835b035a07fa03fc28701e2024c4bb89010251010e427800f00160a1c17f8977008a006425080430b0a0d2c4228445014e20d4403807f10b5029e05387ff0b2e2022053c9cb10c1010e14380970086026603c85a303fd025e06280e9024501e6143823f048203b40bd84848087217426b84ad10ae2114222880b050e010c04b80a9018a026406880ed079e08fc03c4099850e111c48081b9114a19a204bc287029e048c11f80d101d20f3c03cc1b903ee063452581a8808703240d6814f024608fc06883d303ed0066007800b018e025c143857704c6010c3f4873b0f4221244258019107a01e4024806b100602642bc883081330bf425880fd07320f641728a4b063e065c0d3867f0d0206dc43b89e3077a0ecc0a4809b127901e6007800b018e025c02187a10af2025c00c8307050e15dc41880790132200a03cc097003220f414385771092212c0d28a4a803325dc00c807900d60bfa04bc287008a088c0d94043818e002c00780430f4a15e43ce809700d60bfc3cb897707c6108204bc04300160a1c063800f0aee01e418380970133081427289a5137e0d6c19780370aa214ca04bc79d0f3e0f5c21087a48087031c2bc800f018e002c04b806b05fe25dc0328061050e01142bb84a107de010c06880e901da05fc041868d13c2054415580d5137e032c08b87df1069010e03584a100ca0a1c13e817b04f60734090808301520b042ba80d50eba16cc0218a51014e20d204bc00b018e003c04b8579050e15dc03c83070132128204bc0c70af2002c14380c7001e15dc03c8307012e026610284e5134a291401a835a812f002c14380c7001e15dc03c83ef008a025c07480ed013226fc0ab80cb905e2004421816f05c102664de84e1019608fc3ae81cb03fe05fc3ea8841025620ba04bc00b050e031c007857700f20fbc091812504fa02a40dc80990a6e26f427080970eba07c413d82ab00861a741af883480871cdc3f28841105e010c40040998aee0fbc4df809902af111408b865110690266420882f1002210c4b685210fae1a6a04bc4e103fe09040bd4079850e15dc0788977024a124c17f817b079a01e404b809908ae07fc474833b006e0be20a8c9e101aa16cc2bb89bd0f36210441f882f1002211c28889028197138420240c782a2213a00cc28701e2024c48080c7019600620a8c15700160a1c007874710ca169c0a88223108a06ac412415190ca169c42e8151060e2114222816f165610c43e986ff0e120f7445e86c310162954233806b10c20de4271832e82a303c43da8b2b02a21bfa0aec51d0611055e0058287001e057402282230afe055a111c1d1050e03c44bb897d04ee240411182dc82bb002c007857f0afa1ea40ab8839018210ac0b7885d10ae11ec143804501e2024c4bb83cd0f6a09ec13e82fb05fe10fc0ae84570b3606e40e6806b01060cec09280850132025c1e181ff0662))))) (q (q (q (ReplayFast.packedGroup 6 0x1f643858709087e0a0450186750d86278413d82790d1a06d416883ed01e6074404289b3044e21842d1803703fe135c42b4027804e1daa086c91b0b6d02f600580410ed61e2c0ba822f074e219201bc5f10d3210a42d380bd08d60434469838709fe0b9401b85b6821b143c08689d0823b10a42d38505097a16dc46387090b921b0c16a41118b4e222a052c6bb0601022e1408a7c804f05d41f280b7085629dc04586730d8605d41f280a5004d022e33786730c3a1b0c0458110814b11240b282b10d7e21dc4cf402787ca11ac05e866b0cda19bc45e88770c3a0f94539832102220edc4cf8a6f05a6009a020c5810081009e18a8027014904361a4834d02ad02961c386950d2619dc30285af0a4d021e181810d094e247c3c781b9014901062ba80110f51009e2e682bb0b9d0046005814b055e004419b875f106220ec01382b30f6e0ab406a82ab07021dfc14489e104f6034416e82b30f6e0aac3af883102ea203c3f087330e56096451d8571010a06d450183df105e11141df86b1036e17ec35e8087021d009e2d3880f0fc21ccc44986590cd619b422188bd10de220c2e6893913ea13a41ab868f0d161cac0c981a30bde1bac0558b0480230abc0a580270082004442882e1023905ce4418595069d047635388730e0a22d2083c167013b10dc03f409b8b4e193443988bd0cde1c142e682cb154a2a5c49c89f502c6181c1ab84e9084619da008c14b055e009c020800b020e0f940ba83c910c6223406a809b05560acc3e2809d0f1a138414489e10d1a09ec06880110c32186c30e81b710de19bc1b886a705a2280c079818d044e020c4ec86b4813b0adc159810710561d241f280bb085621f4336861b019e0704008404180161d8c3b6876900820aac15982b7056a1d4408e84e1051201144e2868d007e1d8438d87550eb6278413d8a0301e6020c11f86b3010a017444f809c823b10a44fa870b0cea1c6c3aa875b0e9a26240d54041885227d438486c30e0a17e438586750dfe22f42d3871b0eaa1d6c4e785cd08920474164824902ee084404e80410c0d009e157814b004e0aac15982b7056a05cc192853704aa002c42887bb031e15dc144817b109209e44258505037214843f38938831f1cec3f488170a6e1e0c426834b031e06741af89390e1619d432b8a970c110d7e05d850b09f60d3c3368a970c12234c439842311ad0d3e43788dd04b6108c53d434b8b4e02ec35385f310e605c438289f515262d540f5417382960abc01382ab05660adc15a8325017614dc12a800b020e0f943fb874910561f140b9878d0aee0a240bd885904f609e41a5885e82e705d411d8b010be61c74336866f031e21bc30e81730c110d2e06881b90a4200442fa860d0c3d0c9629b85df00161d6c3aa871b0ec61db43a8803f08521d844fa870b0cea0c943a68377035706ac04e43258a6e15dc144834b0eca09e43b381b9110d06ae0ce81aa804f0abc0a5800b004e026c0058027017621442d383250f060d3c3dd88790c9a21cc45e866f0e0a1734164853912710d3e2d3853704aa15dc0bd88491676212a192c73b0fd2205c477864282f70a242bb81d1099e120c192817a86970a2450d84cf072d009e3ad87550e361d8c3b685a7085227d437f870b110222f433a86570b9a173c50c87c70a3a11243b3874d0f9a1d4443c802713390cde0d283318aee20ca176c22f0332244c16342e1834a190a15ec2bd055a21cc3378866843b1fe43b986a6838318541bd842b0439026e0ba83e501760b2c582866b0cda19bc2b58571048e092c12688bd10de21dc30e84ed0b9e257435381c1013625c4224802b0cf10b5e26781d114290aee2248a64855f15d40a542a183a222e20a5c84f107210ac0a5427385de257202cc5710496093428d85e30c0201620a5c00b0ed6213c41c83e5017605d43a2887d0cda186c35f87e311260b444b884650566052c2228615043b039c12681a8840b13a434541c185ae0b4c3f0895d0ea9026e01d873300221c6a013c0270db2026c0e041fd81662bbc19641db91f226720e0c2c905961b14046820d08c500ce2888b288017002c0198579109d002e019884f00160702094c2ed017e0ed206ecadb01b9002e019800b0f7604a44288187106105761598881117a0d042e681b902b906563268898830f169c19b417f8c9a1bfc43c83a913e905be16482cb055e02340a7c161018904a62ba884f006700cc2bc800b069615fc01940c58c0e17b41ff83388083068c0c985e2806700cc00587b7056601040a7403382fe00cc020857b055100de0ab8704806704a40bf8041001603140c382b3032a0f5c1f182e10e7a0d3c0b78b2b0dfe1c2c45e8675139e0b3421f8227052615dc0ed820500d613942bd853311d600cc01b83cd024e11bc47441db8af61e5a0cac04102fe002c09480c5030e0acc0ed873d0b4e10a40b787cf16560db437f870b0e0a1c2445e86750d8615dc2e682cd08d6089c048821106f214f42bd87a709c20a4c0ca806b0a660cc401b88ea832b10a42fc8a910b4e1c8c3cb87a3057625b41728511016202fc0ab81950bc5076e020817f0016031417081878252002c3e284290af61e3c4fa87050e1217e436586c3007e1ee40b780c10aee1ef44b787b1040a01ac27285df04e61efc23d875709ca01ac1028293034a144424782df0756) (q (ReplayFast.packedGroup 6 0x94616482510cd900d611d85a7006a00e401e85770e7e12f40f68a9d0c790c4e28285b70e161c1438386450bf21b2c3088a7503da152c02b8319159d00d615980350f5e15ec1f8878e806b00d42bb83f105a61fb425e8a06817b1d541f84035806a0246142828b0e9d00d6155823b0b4e0454013804504f609e406881d703aa15ec3a7840b0aee03b407880e902a61e8c3cf86910a0a12f40488993024e0de4054803514b202f2184ca090ff10aa650c83a10e31008611b82b7056a02ec29085a700420ccc219850b138223742de83db0e220df40528a5480430adc15a834b01760c240b882d10cda19bc44182a911ba18745aa80010e3a008421185eb07b61b6c0844309856e0ad41a585210b4e28ec2f8869906122d5c27d8b5515b21c1c25a8611070a151a184c0bb084616ec38587050cae17e43fc892305c300ac37542dd830e1dc216ac0bb0b4e16ec46e870b0cda195c54b87f914f21a9a0ddc2b3020d06ce52f88c514e1045608a81bb0f1a218c42f81b30f8906ee08a85a703761dc43c48787056628643888251910624fa0ddc115037609443e041bb83761efc11d850d14250b36310810a857715dc3c242b1896a008a154c88316aa0d3a151c5a7052328c413ec885114104562bb811484df1e7c40987e50e6e0fc208ac57b04c604543b7871f0ef61e343c487870f0a29a42d386e106ce065c49c823d045a1bfc36988bd141a28640e5c4f3038d04562bd81150f56218c42f840f10b104564cd857b04fa1e9442d885304de281c0e58505135604541d6826084fb266c2bd82910e86208c3f8827187e21e9a0fcc70b1141073e271823f039e07340fc41cf89c608fc236808282b31a3421e41558a0a0b942dc87050bf21b2c376412387ee0c143e4411383a21d1c13e89750226155a07dc40900d6032c09180f1060d01e603c88ea81ab12ec28282e5114210dc38285f90d9612242b6847f076a02fc05885e5103e2baa051c40b0af61c942d385750372073c0a98127024a03440aa80a301f622840ac86ff01aa22041388790842f0c1c06540ef89c601ac20481fb03fe085c11f815301de049214fc39907b205ea122c39104890a3e48685110e0a1b2c4bc42498e8e153409281cd02a504ae2bb840b09ca01ac4d2812b06b614cc0fd8035042e04820dac40b01e2139a0a6c47b05fa0e6413186d3117a1a240da89c91266092c30b8635038d052e2b386d3029605320f1c85d09621bea0e0c6d3133227220dac39904c606dc0a6868913c6113420141b182ca06c40e8804504f209f44ba80e906120894041857b1016168c2688168824310240a98121024e03b407a41b18af6217201bc30b004e00dc0b28305036215dc4f341b182ca15ec42b82e5121221141ec83990357169c0bd4037806e16140d5410f887e043c4e741ab8af61e2c42b82e5097e2434288819b0f95063e42a82e502f710dc564417785ca2284366894a82cb0fdc078809302ae2404189415787ee25da0a5c5c3092d05061fb80f1012624043fe40cb89c6238204cc74710162184204806b09c6025c04c407590c2202c26a85a7092a1bfc3858709117a19d42e689330a4a032c21b89cf087e009c430880b071e102441387450b4e116c11782cd028217c434c838b13e61d143f98845060e27ec194851500ea0b7c1ac410d886e032c086411d87ee0f2a088c5b90e0a1b2c4bc8856821f2a7438840f384760f6417e807d089a2a64079407d87320f6403e410d873227ec1ec850681e70bf429084b5132215242a28497069a0e0c24088d281ab0aa415140bd8efa1e5a048c1b908160e8c031805b0f2e020c1ec81d70f4a12e417e809113c6148444889a30f4d02461ec82fd13c626d424e40418b461e2a016c02d006a2b7a013c027074600443d0857b109d00fe0b88606804f0e8c008803f0f520e8c008803f004e110201fc027006f15ec484402787460044005803f0e9e04441d18011007e1ea401f83a300220acc3c782b7056a01043cc800b0e9e009c14480370edd01061d18011007e1ea427a83a3002200fc159878f0556009c005874f04f603442bb87a3016e0f9421480bc807f13d40208091004e0adc15a82b3007e1f0c4138281006e1e2a01fc28f050a13d415982b5056e1ecc3b8803787ca05d4214803f13ea1c2c38286750bf617e454b8b0110e2078c01b810e8123009c2bd804109ea16141f28429012102f64b8861b10ee16fc24383b681230adc15a82b3055605d42d389f5119a1f0c41388570dfe1c2c38485c904f209ec36986750bf61b0c0688b0108d6043c048802103c61e2c307831b0ba501062bd800b0ed500de01d86f6804f0e8c0138011008215ec01b405d8b4e156c2ae851d09ee04342e640378f5610a42d3800b0e9e052c15582b3055a0adc15a878f01aa0174144857704f609e44f0868d0f4606e40e887a5110e1e9c270803680bb01743d584290b4e1c0202ec76f0f561d3c0ab87a7147e047405e40378e0214dc0ba83e50f321e4c391872505aa11143cf8a0301e608fc0418691010a017401b81ff03621e8a0abc76f0a6e0ad415b87ab085205d41f287990f261c8c4fa870b0cea262401b80bc82971eac00581110e9d02f62bb87a2804f002c00880410f5202f401382ab05660ab415b82b50ed60f940ba874510ca169c21489f5119a1f0c41387f3053e) (ReplayFast.packedGroup 6 0x58c01f4095818e14142d3802712721bfc3858705117a19d432b86830d96297c08285cd139e0b2416585230a7614f421f823d02c600d40618115012a02ec3538879034e065c3938608812b06dc391878f0f2e0dac2038117012a1e7a082c2b3056a0adc3c787270f5e041208ac7410fde1e94082c6a70ff2069c0cb86eb0c12067458d40c7818e006a07bc1870ea1039e33a865705920b2c11e822d029d037e1ec8968818f077401ec4af0a4214142d389390b320d9c2a186ff047a08b41b486d3117a28342e6803d03020acc0e540c387ce0b940aa8105064502f611b88b7127d006e2ba801a80ff014c1f3807e81371a541c4403b837a0b9411782650a260b1c028813f11a6030401d405d891a1b4432b80ec807710941da402b912a19344408341037a0acc47d85cf0b9a08e40a487f48037009c00d85db00561e3401d876d00b6017404d8407071e0c442bb82fb10b2067c35383db0732193432a81b7111e0ef4465843f12a1026e02e801b005600ec3b6878d101a014c013805b07b601fe0cc886a80bb00ac39e405b88b61a7c0e18846807700ac3c6802700360e8c39e803b0aee102c0e1885902320c1c44b828b0f8a0acc1c784df0816070c423874b10561fdc3a485db112a19344398881117a19bc36286d9037206f406f8103094a14742988153159a11dc20b843f150623d42ea8347044e16bc2d880c711a500ee01581b30056009c00d878d0e7a203401d87c50566102c0e18305097e0b940cf889503b6193423d888110be1b14263865c8077102c0e188470bb609ec1458577098e21640ec885e8057009c00d805b005600ec07e805d062201fc181878107b6171a03fc0270b4e01fc02e85770f0a03f418883070772041c13185a7056a0adc0fc80bb0ef61dd438f86750cae17ec3fc86a7049609340d386eb0bc61be40ce861305a2039c044810880ff02ec013877105660dcc43c87810c9a0fd4152405d81861de2023c6ff0e1606dc45e867500fa24cc2e682cb0a4a05c44fd403b8056016c013801b0bb61d3401d889709be0e3c14587710566017201dc2bb05ba1de417280270e9a102c2d385db04f6131c17f8977053e1e02015c05b0b4e009c00d85db00fe137c203838f0aee00ac07e80bb0622011c01d82d30fda067c35386550ca6223c1b188e70fde0c0c3f2404794be206c53f871880770bec0238303042a067c04d86a700761cdc326839907b62a2a023c027071e101c26f85db042a067c04d86a701ee1d02015c027112e169c01580470e5a1d540d7828b0dfe1ebc1238a5c80571d6c145802a808f009c44b8255074602f414a8119008e06bc10a870b0cae04520d7c38f09be176c49c89f509ee106c2ae8553159a086c0a94119871e101c26f889706520cbc08c803106ba2b3205ec4df0bb609ec38d83f080ff016c05e807e8137067c3538873013619bc38282b5056e0b5454b8b41086607aa05ec0bd01870f9c2e3407f80b601fc05ec7fb0fba1cbc1f8407f8036016c2bb85a70a6e009c0618495098e02f403f83f5005606bc3d787ed054a193444a402b86da00aa0d7c3b9035e085639f83f0835f169c013845b033e12fc1728ad3035e090428784ff084611a410a85eb0b9a1adc15c407f8aee169c182807f04b30acc37a40bd898e009c2ed827b0179030e02d857704aa169c12c802700b615dc061840b05fe25dc13740c38ece12e4061427b88160a2c2d2426f80b609540f8826e84b30e344dc42418b4e01b42dd856f0e0a1b2c24640c38b4e1d9c4fe876508f60b9424686d10d96195c382825904c227d42b883a9018507c61ec85c681871d6c3aa871b13fa1d9425f82e50e062b4c2d580c30166143c27f86a90d1612343758a48817b1d6c38d80bc80b72444013801b00b603f40f8857b04820c44181879f07b60e64138c5a711b10906120805a83e3169c2bb857b03e109062bd89610f2d07de0b380b7059a228202ec5a7086e228402e870b044e2c4a0f8c7a515da1e8a02dc01b00b6090203fc07f0f79016e2bb82b3004e07dc02d80918af61d3c205828b0a9d01fe3dc87b105ca0a7a02dc02700b6024444b405b8af61e943d1804d851e1e5a00dc01b0f1a01fc02d80bb009a07ca0cec1631511013602d807f00361e3415b82b3017620ac3fb874903e219b4337886f0c3a1fe43538309049609340ce8a3b0bc605c40268a670c2604241ed80e683e328c44314127950e2a1203fc01b10c61e343b6805b00fe049c0d9c57710b1049e3e3866d10de04560cf80ed8182098203fc23b10561fdc3a482ab05661f1414582790aee06e442c8a430c7a18fc437866f0235016e39c801b80361fc441187430f1215ec138401b8036016c2bd876f00fe15dc3bd87750e3e169c370878512721bfc38588bd0cea195c2e682cb0ff21a9c291816302e2092c0d3860880ff15dc15b82b50dc21e1449c870b0cea195c3fc86a7049609340d384c30df1016e151801a806b0b4c16c84888037169c00d877b047606cc25e8577103500ae0f887b28037045401380350e9a006c48885a7018210dc49b88a100fe23742b8824b049a1c2c382816b02c219b432b85f9059209841da822d00561be200dc40b0eea1c7c2d382ab05661dc4145804504f609e407680e903ae07541a2808302a6006c042805b1476049c064876f0dd624da01ac0350476))) (q (ReplayFast.packedGroup 6 0x4002c66d10de0cfa000c0090e8a209c3b582b30b021ea43f981330de21a94060823b056e0ad408d80cf05a2193430a816b018e03540708267000a000412681a906a21a2421288d314ca11f427582f109821512063c569018d03560048745104e08ec15987c30b021ea4168816b0fe6046c32985f70266030415580d5108a03c413f81b914861bea06ac009104e1d1415b82b50c0a1a4c37886b10d4a08ec1cc89e3077e0d441d985c901a60dac260830d0a91034e37886dd0d6208ec00488270e8a1fcc013845b096e03cc55a40238012008c43240c786a22c52062c167016e042a011c00910c2008c058405f904e1d143f985a70dfe1c2c45e80e71432173442b802990ba147415040238052017c00485dd0fe61d1441380230ed60adc15a8237127e0d2c38581a3032619d432b8a950c11008e00482b30f860aac01382871306008c42e40bd8732096c130856f0496093424b84990776071c53583b2804714842d38237127e143401186ff0e161c1c25a88bd0cea18444058a5505a2151c204843f02be0de423b409794c629845234029817a00a404b40b1846e094204bc5a711420e84385402980be0ad415981dd0012009c3f98745104e1ea43b587c3050205044228399046e24fc28684370e16233c325881f00520f541ec81b11016125401e806b060e025c16d4029886e169c0d58995005202c409a85e511da060c103405f8012219402f80090f160024051c7f30e8a209c1f8405f80122194004886100121e2c15180090f16017c0048904811f09f4164405f80121ea442b8a6d097a1dac41387450476169c119893913261f0c38582830cea0b2416882ab011e09e451d81b9086e180c189404d8866143c2db40098aee0022023c9c10866108c023804c801315d4004402181820f6443c88a312d1006e0d281da8013009c00d80090cfa00843b2857b0f4602ec42c85a700be1ef4351887906e6193441f83f513b9017e01088590af61e8c013801b00120a2451183d50b8d01362d385950cee1a2c10e864d10e622f43378933007e0b2a010c0270036002433e80210eda016c39e804d10be025402f404d804e006c39e805b0cfa1db4026805f820a1f12026c67d0eda1cf405d805b07b60a2444b805f10190086004804d010e008202fc39912d2017c34d404d8012008400d8027009a028c061c57b012a1e92026c009009a0084051c57b03761e3a026c01b004e0a242bd88970099017e17e81b7139a0702010c5a700361384013867d0af61d3c0108767012a1d441238259157e017a04ac4e10bb60a2444b83968043009c00d867d0af61d3c07b8027003619f41448897051e1d62004c57b0012218c42a87a7004215ec3d380878b4e2d6c4398705114100862d388550036009c3b4840b0042216c06d87c1048e017e05181948043006c3b48293004e169c1d18495030e1f0402281b510860c1c1cc812b029e2022004c57b0036009c22d800910b21cfc3f6881b0f46169c02f80bb0042214c26780870f7a096443c8abf01461932043c4cf051201140e8827912ea12941558225010614742e681690e32063432b826080430464159802080bf15ec3d185a70036009c3b2840b00be214c26780db0f7a096405182fb0c9a19ac33f86ff02fe21e44ce8943127227d41d6818d044e14fc2a08533063a201202fc7650036009c02f81870f79017e290849505260e8c02281b5060e04ac1588804801315ec00d80270746021c07e80c5012a1d243fb882b0f56217c26780db0f8a0acc06185670ad216bc2d880d3101a101c082884700be00242d24095818a021c2bd801b0b4e14140638939012a1bfc3858289117a19d432b8a5f0d4e063406a85cd05920b2c291822702c60b5c08a40d585560ad415b827903a20452063c0c5010e15ec00d87a501b60252062c0c70af60552043c57b0036009c0b780870e921fdc415874b0eda1eac42f80db0f8a031415984cf0526102c44088bd0db20d0406881b9094a129c28e85d1087e271c182806b024a242c0a940c58566045a051c2a502b9021e2bd816f0036169c282808712721bfc45e8a5f0146035426780c5006b169c28289390dfe22f452f87050d961c2c33a88810b9a0b2428e853b094a00d40dc86c50e4e039a062c50512721c2c32b82b3056a0adc39387af0a0a10dc062823d02d6233a06ac5a70a0a24e437f88bd14be1c2c3a087ef0f7e0acc07340a38b4e141449c86ff117a297c38286cb0bf2006c0138289008a036c144850507461d9c3a087ef036a210418383990256201c17284bb02ee0f642d583af09120cb40d384330d51021e2bd816f0f4a15ec013801b0e9e0a4c06d878f0566133c3cc87230f2614142d385b914261bfc1168881117a03542e689cf0f2e147421f808700d6028c252416f818e055620787aa829f0f640c741198b4e0aa2069c24701760f9c17284bb07d20b3c34d86a50d42220432b887b04d6097424480d3032e08aa061c2470036133c01380c3101a046438c8663131e09b442341198b9a14745058105108d030e12380bb10561fdc3a4830b07ce0b9425d80c30b9a173c28e843f0232053c0aa865b04ee263c423415590de21dc27c414f957e128a08cc4a3157e0c144a78276822f1934335816e820b036457340c385ca0f9c05d87190e22195c43b86c907d21bb42b884f8807f) (q (ReplayFast.packedGroup 6 0x27421b88a102c205ac37f870b0e0a22f433a862d0bf217342e789430422182c03b86070d6e189c371844f066a13bc18083990de6094c56d812d017e0ed4012813a8083002442e80378b4e002441387f30e8e1d143b5800110c2009c04e8437114205840b586ff0e0a220445e85f90b9a173c4998525087e207c30a8029108a0fdc01b878b01d601040778071101500de4a98223054d00a63038399008604a44fd401f80121dac3d48029006e160400f4037850600040048861004e125401b880b09921f6c141874703aa075c3fe8120803f00a400488650ed61ea41418747004e007400f884501e225941fb8045088e024c11080c902a60b0c033812508aa26bc037401f8012219401487d90b661ea400e801e80e30a3c453401f801221743b587f30e8a009c000809d1142007c0b586ff0e161c143c588bd0cea17e436585cd0b9e24cc292810d13f601d442b847b09660bac2878488805300243d4890900121dac3d482830e8e00044308027003a0e8c03882c1057e054c0148495006e161440584c9081203d4090825f15be032417c833b06c211642394029801200743d480090ed601c415f87470582020c013815300ce21142d380010051019e2d38283004e03c41fb812500ce0bfc087811c80e3169c004802700020a0c4b288450053228400f870b14561e2a00ec02905661cd4155801d0e9e1ea459683c0803b0aac0388283003901c6155876b050a0072014c0090f520aac004876b05661f0c1418965108a160443285a7104e1d14450870b0cea192c3228029010216143c5885704f2033c11785110dfa066c0dc860305a208c4039813503ca087c02b402980120acc3e1876b0b0221942d388a10e0a1b2c155828312ca2114000802710ba007c3c581d3114d007e1cc828301320f64141809902f60b94453401d803a029c3a7401d803a25942bd8a52803b15ec3b54001803a00a400082bd0fb1007600f808f003900a607b8001016e007c082800d0012039c336886f10f21f0c014801f01ee041400080e70cda21bc314800d0012209c3f987450536001615b8005016e059c10e8625147601c409c813d084a04b2082c7a90012162c2c7878f01b61e92073c0e7000103de000801f016e059c00e857501e71ea4320878a81cf059c46140818502260a017c2811299008e1b280c4803f160400ec537004600342c5858f003a1ea43c787a5003e036c3b7401f803a14dc011800d0002157c14887aa803b14dc011858f0e4214dc011858b0ac615842af80010af62194529885d003a1e2c0e8828112fa09e44ba85a3003e062c16186af044a086445c84a9005e215c536880b095a0d0a00fc28103a2007c0b484c509a2215c40583e70311007629b80230af621942af829100030004006801d0102023e2ba87a88103160400ec01d0002163c2c6858b001a023c3d480810f85023e00e80010b1e162c006855f0af61eac3c783c101ce0a2c11d89650556023a00ec01d0001039e00687a90f1e1dbc3d284ab078102062bd886514a6217412f83f711b6213c4058081114d029e4b283c0803b00344714001800219b4437801d00121f0c0538537001209d401140018a6e0004433401d8a6e0072072c58f04ed00661b6801881bb12c44644059801a2902021c04301b900e601c805881c3158c44d401985b2006206ac00d03bd034e2048122818f0a1c08940458506059200fc045003d02f612681fc80fb164403e406980d20e4a059c5911319028600686d8813f0034362401d8046000400e80090b021ea4060802990ce08dc335866d117a21bc130825b034a15ac4608857143200a200ec0230b0200243c587a9018207ca002c0b3049a096a001c16b1615000601180090ed60004004878b05560acc3e1828713062174290895f060e211401185810f521d143f982b5004e0304001866b0cda1b4c45e886f10ee098412d818d0ad6295405e84ad03c6202c204806b03f60cbc0ff81cd0489000e00482b30f8616043d482ab050e260c42e895f108a0014001823d02d60b42002c287130621744af8307108a0f541ec880b00d608dc20782d105b6057c0748124800700243a28827147603041cc87f3056e0ad446182c5000615ac58a84351385000e3a280c107321fcc00186a50cae0ce43b9825a8007030441387450fe60d441d883b3084a04dc46984810006193432986890c921bac27e81a30411000e19c82e104b5000600485810f52030400280090e8a209c15985810f521fcc09986a5018208ec15b82b50236033c16886550c2a05ac315800101ca03841338003013e2c5421a83b506aa04ea000c00905661f0c2c087a90e8a209c3f9811b0ca617dc11d82d102d61934067800102661bc435886a501820adc15a82ab004e116c050839907b2000c2e28b15078a10d41b583b5092a12dc1a98aa08007002400083d907321d1415b82b5104e08ec15682b30b021ea4168816b0c0e191c3f9811b0ca619242fb80cf0c66180c3268133018e12dc0cc80d3000607240f2801d0401034e31986030dd6015c344818503c9031e00488270e8a0adc15a86050d2608ec15980c7024e015c00181c914e9031e378823b001212542908aa101a60d342a440a18d0e03043b587450fe621141f580f1098209fc0dc81ed03ce29d418b84d30dd60e7409880a0800300242c087a90182) (ReplayFast.packedGroup 6 0x107c35780e904910076204828700d6257c4c182168037135403182f7149900660078839004a1ea401e800f1072000443080250f5200343b5800b008a1e2c00f849505fe00640ab88448033003c01287a9107207c44054013801e20e40008861004a1ea4006876b00161d1c009885d00321e2c265801d0bb20084204838f0036154c2ad8519047e10ec0bc891c8043003c01287a910ae06940168025001e1ea43b5800d001620e40008861003a03b43268881002600643c5801f0f86071406882b3013e06e442e84cb0042211408184a5079a006c22881f48043003c3b580250f52003400588390002218400980190f16007c3e188570042202a016c025001e1ea400688390ed6002c0008861002600643c5801f0f86215c40583f70042211200fc85d09961d1c06380d303a2083c2a6806101e203a418285350d5d007600780250b110066007801310ba215c41c800110c200943d4800d0ed6002c0cf804510ca176407688730cde00644058409071e132400d85530a3210ec48e815f1615006e2ec87470a5a14c40a9815b08f1006600780250f5220e442b819f01da21cc337865310f617dc32a888f0c9a220441387450fe612fc172849100ba15b423e80190f860acc04f803b038900660078857004a1ea43b5800d001620e40008861097e0114432819f05ca017423f847d0ada03b4329892910e619bc2fb8655111e193445e85d900261d1c413874504c6006400d80f105ca12fc000822f04ca079c0248051003e0b1c0af811f01520ed420d847908ea0e5421f845501061754105844f003a072200fc2b514ad006e42280c101bd00663b584bf033e0b9402e847f0ada15bc076865310f61244439866f0caa223c32681b7001a1d143f983d507ee02f41d983af059e21142f480190c2e24c4599822f028e04fc1634013801e215c41c800110c200943d4800d0ed6002c3a3849508f6004c00f88650bb201043e18055003601ac271838f15be0b7c0d2899d0c9a194c440887b038a123c06884f70aa62c3419e852f05f2054c016811e8037003c01287a91072125423d801a80ab003400588390812006e40581e305ca006a020c00f1072000443080250f5200343b5800b003e219442b8013092a1d1c1438055008201ac27180fb005a01e2020c055001e1dac009828703ba125401288390f521d143f9880b05fe078c1728977108a292c1ec82fd0082069c0cb867f0d36167c19685e080ab003c3b58013050e077423d8495004a20e43d4800d00161d143f983d508120fdc405884503c60b9417e80410cfe1a6c363831f125e0cb4510848d00aa065c2f0404185fa00340a5814c803f003c41c80250f52007c01ec1870f85007e00788570026125441c800110c200943d4800d0ed6002c143801f007a01ac065830701e2092201ec00f10ae0a3c405401f801e1dac42b8013050e169c01287a903ba20e4000800d0016116c41387f307aa10241fb880b108a12c41728111029a0bf42d5850f09fe19fc18e892f0cee026a009c00f0ed600943d4800d001620e43c5819f008212cc23d8495008a219407686530bee21ec0098a39091a13dc16f82e5101600f41dc8025001e1ea4006876b001620e4000886110160e3c07688730cde194c2fb85d9104e1d143f980c1019e180c02c851d0ab2089c00f82d0807b009400787a9001a1dac0058839000221841c783070656012401e4045804a003c3d480a310710106259847b104e1d143f983d508120fdc405884505fa0b941cc81e1091a037403e86c70d9e112c22686d30c5e02cc24b831d125e06fc2928374801f15e4007403d845e07ba01ac19f0082169c00681330e161c6449c864f0b9a143c5a08468801f009401e800f0aee003400480451066164c006800900ae1edc159880f0e66002c033883500561dfc33e84cf006a20da015c5a70566003444a823301aa1934385871911022d0401580a080cf0034004800b0ea6019c3bf4057801a0024198800d00120a2c00585751076015c06d854f0efe20dc037c19f0081015e0068009001615d441d883500ae0774033c67d005220da02bc00d001220d42ba883b0b4e2bb43bf400f804a003c3ce404587fa102c1e0800a807b009401e4043897e169c00681330da21c2c2b9848b1442193c5a0850f14f501062d384bd14b614142b78660807b1d3c00680090aa900de34b8938805f08bc55540298b1600f2012c255001e241c408401f83de05ac02b400f801e157c2c5858f003e1ea43b58a5310ba1f0c078825f07ee0fec017884f10161e2c2c288571212209c3f987450749007e007858f0b16158c000857b0e9e1e9c3c783c10f4a0a2c07883fd012225dc3d0830301260f343cb80a9087e0f8c44e400f80121ea40078908803b18e4372400f8012007c3e188270fe61d143b587a9003a00943ec8029051a003c01b4029804a1f64004801f0f86209c3a2801d005200de12785a700020274450816102d61bfc38588810cca22f433a812f053a17344a1820d09e100a6004801f0f861ea400e8036804b002400f87c3104e1fcc3a287a9003a0a6c01280090ed61f0c020828d104e1fcc3a2800f8b4e027421b88a102c205ac37f870b0e0a220445e800f0cea17e44a982a70b9a24cc06782530a4a185401480e280830a6c00488270fe61d140208495004b169c013845b0002)))) (q (q (ReplayFast.packedGroup 6 0x225c3d2878f05121cc2003c0070afe009401a800700661ea441c880b104e1d143f980030df6059c05d83e7000200340d282e510d60984496804b009e1954329861b0e22223c43d83e9076e00e44b585690ada0e6c21a84b1091e14045ab825704522acc04b85d4806b009401987a9000620e403f880a8067160400340258aea001a010c79d001a00443ce4007800e00943e18021007e21940dd8002804b001c43280410f5200cc1dc803d101600d4001800d104e1d143f983e7004a27042118433007619b438882cb0592273c0b1817104520292020c585004100ce0108007101600cc01e884514a60c144f2885d007e000c1f088650b4e209c3a287f30b0a011c3d4403d806600840038865101600f401fc583107100f6155800307ce169c00185c703ee022c0824035806a20e201dc0bb125a0b9c0b940378fd6255c41681f30cda092c126844b0172220c2f789390a2a140c3474033806600d62c180208067001c4058003107225843c540258b4e222c0014021800e00843e1886510ae000c0b38032802724340d28aab0e1608a4009867502c60b2a010c00710ae0094010402f805a000a012c003000e00943d48865005e0694007402f80061fcc3a28827005b0ad415b890d034a1c2c00986750cae0b44395819c804b0094003881110ca00ae0838002804b001c432880b0556020442e828f10210086003878b000e202c4328857005e215c010800300a60b14486869704c900865548b0a800f15dc003401f8cea195c54b801d94761cac26980ab16a100663ce83c10011005e1598167016a0542009c90d046a1c2c2f686570e55003e0b380b5078d001e2bc8003001e00340088009107620cc003877f002620d400a87b70566091c26c882f07ea2264006864d10de22f455c80e4802b133c2d3800d00120044144809503a220dc13c84a50a0a0aac28e81011271004e00680090ffe069423d84b10029001e00680091066203c39980070f6e1d4c0154007801a0024419819f0ffe12fc00180530fc2203c39982630026001c00c8034800f12fc0cf806d048227d4125824d05d21c2c00386750c8a18dc5528ab08027003400487ff10661f844078733092a11ec17f801f003a0f8400b819f0fc2203c399816d0086004c00c871901a2038200ec00d00121ffc00e8832803f12fc0cf85a700da09044fa824b049a0ba437f870b0bc6179445e867512662a5c01f8b2e803b067c579401b92721b3451c401380a6067c0b380b5008615c44dd400f8006003c2bd879d0f561e5c3d0800907ce10a40ba85d6801f003c00989070012162c2c7857b01861e3a00ac5110cc1004e2bd879d00021e9a007c003001e0054009855f0ac2158c2c5858d0b1e15ec02d879d0e461e4c3cc87a30f2e1dbc1e087a50f1e0b940d0819100a60f9c25f83f5098e153c51282fb063e1a0443b86c911060ecc1d78489009a02b421184ff10e90056001800f0026162c2c7857b0f3a1e5c3b783c10f4a1e3c02983e707ea131c2a78a2505f61e8c17284bf04861042009c0090b81003e0078013000221540cd8788802720cc0cd877e801f003c2b080130af61e9a009c0010ffe20ec419877f0a0a18c400a400f80121ffc41d88330efe20dc282803713f1000e00185830025000e001800f004a002e3d481a510ad000e009857f004a003c3d4800d104e1d143f988650b4e000c3e182b3003d000e00d800f10ca00943d48013001a1dac005800300d6007417a84dd149a2184058800f0ed600943d4800d0016004c200840d050e0aac4af8983060d0076007876b050e01ac43280250f520034005801308021d1c42b803b005a032c00e80cd060e031c107401d89c6003c3b580250f520034005801308021d1c010801c805b003c43280250f520034016401d801e1dac14381dd004a1ea4006801d001500ee007876b050e077401287a9001a002c155801d803a260c430802910b9000e012800f0f1621942d387a90026209c3a287f302661c2c38c89390b76193c1ab81e9001a2d0405788730cde2a940018b5711a6273c0a182ca803f091c4ce806d0c9a21cc2138439110222f43378705013e07144e785cd059624e4109814909d2007a00dc0130b06006a010c28705820afc11f8153010601944ea8124803700ec00788650b4e00943d4800d104e1d143f9885700361f0c123899d00da193443984270872220445e866f0e0a027c0e289cf0b9a0b2c5a082130292007e0b588d28037003c42b803b0036202c43280250f521dac006800b0026209c3a287f304c600f44228021003e00b64308a6d00be24e2010c5a7001a12c417e8021084e10e40168b41015e193443988bd0cde273c49982c9059602344fd403d8cf603c419382fe8077004c2c1800f10160aac00d876b05661f0c4af8845050e260c42e82fd004a1ea44328747104e1d143f98857096200842138439005a2d045ab8085053100b6258847b001a1bfc38587050da6195c3658497067208144f7402193ea090403686ff05c60ba4125824d13561bac2f184ff0d16184c0a2401b8026160c00780250f16202c43285a70f520e3442b4019897e0ad415b8133084e10e43858b41153e193c469805102d62602009c00f003221942be80128033003c3b580250f52003400588390002218400980190036135420481870f8601143c5828700d6) (q (ReplayFast.packedGroup 4 0x16143d48003055a169c00488270e8a1fcc450870b0cae18b40024011801220e443280030022213c2d080268023002442b883910ca000c00880870f510046004883910ca000c0088107000e0fcc0048839000221841c788570e8e0aac15987c3002a2174570878b0502056450181ad039d00561818ac7099214d4194832f0d5e0bcc01840118012219400488450732000c1ed8270801315e42ba85770af600440128003002e0022008c57b0031002600880070af6000c012800d001220ec41987b70512005444b8836802315d4008857b0f560034004830e802300442bd85790033008400140118af2000c2bd8007002203f4012800d00121dfc00c883506060c4441b8015066100660068009000e0fe4198800d00121f84399880f000e000c037801b106e13dc1c784df0bb60d8c2ae86710ca6089c54b801d059100462bd80190af2004200cc5790af60f040048003004a00a4417877f101e1ccc3f08577106600dc3f08733101e00ba008c3c100220062010c021001200342bd879d0f421eac2d08008805320ec2b28008803f0e3c01940158b4e003400487e1101e1ccc31185050dfe1c2c4408657003e1dfc0148835002a1edc15980a1165203fc43c401f8cea007c3e3403380d205f2012c007000603f43ce800100121e9c2c5858f0782) (ReplayFast.packedGroup 3 0x1c004800510720004430800f05560ab43ec80110f52003415780bb00160e3c2ec87a901fa059c49280f3044e138c2ae85190a2e10ec238801f08f205f4228841908a60c1c07c807b0405004e1cc80030d4e1954447895d05de02ec439866f12b2002441380070616059c43580c5058e035c04482ed0452183a007c3d5001220e442b8005000e000c00887a9001a0abc1f988450732004c005800e8027002441380070616000c15b82b502ce02ec0d286410d4e24944358655046a223c139860e80231604002c0050b06002443288270e8a1fcc001885700221ea401680128023161c002c00910ca20e4008802b0012))) (q (ReplayFast.packedGroup 2 0x364422400d8006002441c80110f52003400282af0002218400385d9071e002c35388730cde194c43d865512b202ec00b800f10ae059c1638013108a005442e801b021203441c785d90032146422883cc803711ec02482ed00321e2c27b84e313bd004e00183db00250066113822f0aba138c3c540178006) (q (ReplayFast.packedGroup 1 0x14159800301fa059c05b80110f520a5c0058247133a095c007864d110209a40dc838f0bb203f417680190f1614644eb843b02f9003e1ea83f30046) (ReplayFast.packedGroup 0 0x142bf80010afa0012000c00910720034004800110c2001c3e1858f004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok828223 : (runProg 6 (evenMask 217) (s828223,get4 s828223 0) p828223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h58 h60 h63 h64 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s828223 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4106,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1049 u5 5),Z2262,Z3352⟩,⟨(R u71 Z332 71),Z1422,(R u57 Z2499 57),Z3653⟩,⟨Z548,Z1788,(R u22 Z2760 22),Z3874⟩,⟨(R u1 Z814 1),Z2029,(R u122 (R u121 Z2979 121) 122),Z3991⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4123,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1172 71),(R u14 Z2333 14),Z3437⟩,⟨Z410,(R (R Z1495 u89 89) u125 125),Z2630,Z3712⟩,⟨Z595,Z1843,(R u63 Z2811 63),Z3900⟩,⟨Z880,(R u57 Z2080 57),Z3097,Z4027⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4142,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1227,Z2383,Z3512⟩,⟨(R u14 Z459 14),Z1591,Z2666,Z3760⟩,⟨(R u7 Z713 7),(R u101 Z1896 101),Z2875,Z3929⟩,⟨Z926,Z2194,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4046⟩⟩,⟨⟨⟨Z181,(R Z4162 u60 60),Z181,Z181⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2442,Z3578⟩,⟨Z514,Z1723,Z2691,Z3823⟩,⟨(R u32 (R u14 Z761 14) 32),(R u101 Z1936 101),(R u57 Z2920 57),Z3952⟩,⟨Z973,Z2232,Z3317,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u22 Z1102 22) u30 30),Z2267,Z3385⟩,⟨(R u7 Z340 7),Z1429,(R Z2562 u58 58),Z3663⟩,⟨(R Z567 u28 28),Z1817,(R u22 Z2766 22),Z3878⟩,⟨(R u65 Z849 65),Z2035,(R u122 Z2998 122),Z3995⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4127 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 (R u22 Z1184 22) 32),Z2341,Z3452⟩,⟨Z440,(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z2645 u123 123),Z3718⟩,⟨(R u14 Z600 14),Z1865,(R u63 Z2824 63),Z3907⟩,⟨Z892,Z2130,(R u57 Z3110 57),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,(R u57 Z1242 57),(R u63 Z2392 63),Z3531⟩,⟨Z480,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2679,Z3776⟩,⟨(R u7 Z723 7),(R u37 Z1906 37),(R Z2884 u64 64),Z3935⟩,⟨Z943,(R (R Z2217 u105 105) u123 123),(R u63 Z3231 63),Z4053⟩⟩,⟨⟨Z186,(R Z1363 u28 28),(R Z2460 u64 64),Z3613⟩,⟨Z522,Z1728,(R u37 Z2703 37),Z3827⟩,⟨(R u14 Z771 14),(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57),Z3956⟩,⟨Z993,Z2241,Z3323,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1139 7),Z2276,Z3401⟩,⟨(R u7 Z344 7),Z1436,(R Z2567 u58 58),Z3677⟩,⟨(R Z572 u28 28),Z1825,(R u22 Z2771 22),Z3882⟩,⟨Z868,Z2055,(R u57 Z3013 57),Z4018⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u22 Z1194 22),(R u14 Z2345 14),Z3500⟩,⟨(R u14 Z447 14),(R u32 Z1559 32),Z2650,Z3724⟩,⟨(R u14 Z656 14),Z1870,Z2839,Z3918⟩,⟨Z906,(R Z2140 u58 58),(R u63 (R u57 Z3117 57) 63),Z4038⟩⟩,⟨⟨⟨Z160,Z4151,Z160,Z160⟩,(R u57 Z1250 57),Z2409,Z3566⟩,⟨Z493,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2683,Z3783⟩,⟨(R u71 Z739 71),(R u37 Z1910 37),Z2905,Z3943⟩,⟨Z952,(R Z2221 u123 123),(R (R u63 Z3235 63) u64 64),Z4058⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1367,Z2482,Z3617⟩,⟨Z529,Z1735,(R u37 Z2716 37),Z3832⟩,⟨(R u32 Z775 32),(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57),Z3982⟩,⟨Z997,Z2253,Z3328,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1163 71),(R u101 Z2317 101),Z3432⟩,⟨(R u71 Z369 71),(R Z1446 u96 96),Z2616,Z3696⟩,⟨Z589,Z1836,Z2793,Z3886⟩,⟨(R u22 Z875 22),(R u57 Z2067 57),(R u122 Z3090 122),Z4023⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4137 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u32 Z1199 32),(R u14 Z2349 14),Z3506⟩,⟨Z454,(R u63 Z1566 63),Z2657,Z3756⟩,⟨(R (R u14 Z673 14) u30 30),(R u101 Z1889 101),Z2863,Z3924⟩,⟨Z917,Z2170,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4042⟩⟩,⟨⟨⟨Z164,Z4156,Z164,Z164⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2434 u127 127),Z3572⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),Z2687,Z3789⟩,⟨(R u71 Z748 71),Z1931,Z2909,Z3948⟩,⟨Z966,Z2225,Z3304,(R Z4062 u60 60)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1389 u89 89) u123 123),Z2487,Z3632⟩,⟨Z541,Z1763,Z2754,Z3861⟩,⟨Z791,Z2011,(R u122 (R u121 Z2975 121) 122),Z3987⟩,⟨Z1018,Z2257,Z3337,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4107,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1072 u69 69) u86 86),Z2264,Z3353⟩,⟨(R u71 (R Z333 u69 69) 71),Z1423,Z2541,Z3654⟩,⟨Z551,Z1799,(R u22 Z2762 22),Z3875⟩,⟨(R u1 Z817 1),Z2030,(R u122 (R u121 Z2980 121) 122),Z3992⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1174 71),Z2335,Z3439⟩,⟨(R u65 Z415 65),(R (R Z1496 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3713⟩,⟨Z596,Z1844,(R u63 Z2815 63),Z3903⟩,⟨(R u22 Z881 22),Z2117,Z3098,Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4143,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1229 u86 86) u96 96),(R u63 Z2385 63),Z3514⟩,⟨Z460,(R (R Z1603 u96 96) u127 127),Z2675,Z3762⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),(R Z2880 u64 64),Z3931⟩,⟨Z932,Z2195,(R u63 Z3225 63),(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z182,Z4163,Z182,Z182⟩,Z1341,(R Z2456 u64 64),Z3579⟩,⟨Z515,Z1724,Z2692,Z3824⟩,⟨(R u32 Z764 32),(R u101 Z1937 101),(R u57 Z2921 57),Z3953⟩,⟨Z982,Z2234,Z3319,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4111 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,Z2268,Z3386⟩,⟨(R u7 Z341 7),Z1430,(R Z2563 u58 58),Z3665⟩,⟨(R Z569 u28 28),Z1818,Z2767,Z3879⟩,⟨(R (R Z859 u89 89) u113 113),Z2036,(R u63 (R u57 Z3010 57) 63),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1187 32),(R u14 Z2342 14),Z3456⟩,⟨Z443,Z1553,(R (R Z2646 u113 113) u123 123),Z3719⟩,⟨(R u14 Z602 14),Z1866,Z2829,Z3908⟩,⟨Z894,Z2132,(R u57 Z3111 57),Z4032⟩⟩,⟨⟨⟨Z156,Z4148,Z156,Z156⟩,(R u57 Z1244 57),(R u63 Z2394 63),Z3534⟩,⟨Z481,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2680,Z3778⟩,⟨(R u7 Z725 7),(R u37 Z1907 37),(R Z2885 u64 64),Z3936⟩,⟨Z945,(R Z2218 u105 105),(R (R u63 Z3232 63) u64 64),Z4054⟩⟩,⟨⟨Z187,(R Z1364 u28 28),(R Z2461 u64 64),Z3614⟩,⟨Z523,Z1729,(R u37 Z2706 37),Z3829⟩,⟨(R u32 (R u14 Z772 14) 32),(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57),(R Z3957 u60 60)⟩,⟨(R Z994 u28 28),(R Z2248 u60 60),Z3324,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1148 7),(R u37 Z2278 37),Z3424⟩,⟨(R u71 Z365 71),Z1440,(R Z2590 u113 113),Z3689⟩,⟨Z574,Z1830,(R u22 Z2772 22),Z3883⟩,⟨(R u22 Z869 22),Z2056,(R u57 Z3014 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u22 Z1195 22),Z2346,Z3501⟩,⟨Z450,(R u63 (R u32 Z1560 32) 63),Z2651,Z3727⟩,⟨(R u14 Z659 14),(R u37 Z1875 37),(R Z2856 u127 127),Z3921⟩,⟨(R Z912 u86 86),(R Z2141 u58 58),(R u63 (R u57 Z3118 57) 63),Z4039⟩⟩,⟨⟨⟨Z161,Z4153,Z161,Z161⟩,(R u57 Z1251 57),Z2412,Z3568⟩,⟨Z496,(R u37 (R u1 Z1666 1) 37),Z2684,Z3784⟩,⟨(R u71 Z740 71),(R u37 Z1911 37),Z2906,Z3944⟩,⟨Z954,(R (R Z2222 u105 105) u123 123),(R (R u63 Z3236 63) u64 64),Z4059⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1375,Z2483,Z3618⟩,⟨Z535,Z1751,(R u101 Z2729 101),Z3833⟩,⟨Z776,(R u101 (R u71 Z1997 71) 101),(R (R u57 Z2929 57) u58 58),Z3983⟩,⟨Z1000,Z2254,Z3331,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4120,Z35,Z35⟩,(R u71 Z1165 71),Z2329,Z3433⟩,⟨(R u1 Z389 1),Z1447,Z2618,Z3707⟩,⟨Z590,Z1837,(R Z2804 u86 86),Z3895⟩,⟨(R u22 Z877 22),(R u57 Z2070 57),(R u122 Z3091 122),Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4138,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1200 32),Z2358,Z3508⟩,⟨Z456,(R u63 Z1571 63),Z2659,Z3757⟩,⟨(R (R u14 Z677 14) u30 30),(R u101 Z1891 101),Z2866,Z3925⟩,⟨Z921,Z2175,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4043⟩⟩,⟨⟨⟨Z178,Z4158,Z178,Z178⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2435,Z3574⟩,⟨Z506,(R u101 (R u65 Z1692 65) 101),Z2688,Z3791⟩,⟨(R u71 Z749 71),(R u101 Z1932 101),Z2910,Z3949⟩,⟨Z969,Z2227,Z3307,Z4063⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1390 u89 89) u123 123),(R u57 Z2490 57),Z3644⟩,⟨Z545,Z1765,Z2755,Z3866⟩,⟨Z802,Z2022,(R u122 (R u121 Z2976 121) 122),Z3988⟩,⟨Z1020,Z2258,Z3339,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4108,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u22 Z1097 22) u30 30),Z2265,Z3382⟩,⟨Z334,Z1424,Z2557,Z3656⟩,⟨Z557,Z1813,Z2764,Z3876⟩,⟨(R u1 Z827 1),Z2033,(R u122 (R u121 Z2981 121) 122),Z3993⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4125,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1175 71),(R u14 Z2336 14),Z3445⟩,⟨(R u65 Z424 65),(R (R Z1498 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3715⟩,⟨Z597,Z1853,(R u63 Z2817 63),Z3904⟩,⟨(R u22 Z882 22),Z2126,(R Z3103 u123 123),Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4144 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1232 u86 86) u96 96),(R u63 Z2388 63),Z3515⟩,⟨Z469,(R u32 Z1614 32),Z2677,Z3763⟩,⟨(R u7 Z719 7),(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64),(R Z3933 u60 60)⟩,⟨Z935,Z2196,(R u63 Z3227 63),Z4048⟩⟩,⟨⟨⟨Z184,(R Z4165 u60 60),Z184,Z184⟩,Z1358,(R Z2458 u64 64),Z3589⟩,⟨Z518,Z1726,Z2693,Z3825⟩,⟨(R u32 Z768 32),(R u101 Z1939 101),(R u57 Z2922 57),Z3954⟩,⟨(R Z991 u28 28),Z2236,Z3321,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),Z2269,Z3388⟩,⟨(R u7 Z342 7),Z1434,(R Z2565 u58 58),Z3666⟩,⟨(R Z570 u28 28),Z1819,(R u22 Z2768 22),Z3880⟩,⟨Z864,Z2051,(R u63 (R u57 Z3011 57) 63),Z3997⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4129,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1191 32),Z2343,Z3458⟩,⟨Z444,(R u63 (R u32 Z1557 32) 63),Z2647,Z3721⟩,⟨(R Z625 u5 5),Z1868,Z2833,Z3913⟩,⟨Z904,Z2135,(R u57 Z3112 57),Z4034⟩⟩,⟨⟨⟨Z158,Z4149,Z158,Z158⟩,(R u57 Z1245 57),(R u63 Z2401 63),Z3563⟩,⟨Z482,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2681,Z3780⟩,⟨Z728,(R u37 Z1908 37),Z2893,Z3940⟩,⟨Z948,(R (R Z2219 u105 105) u123 123),(R (R u63 Z3233 63) u64 64),Z4056⟩⟩,⟨⟨Z188,(R Z1365 u28 28),Z2469,Z3615⟩,⟨Z525,Z1730,(R u37 Z2710 37),Z3830⟩,⟨(R u14 Z773 14),(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57),Z3958⟩,⟨(R Z995 u28 28),Z2250,Z3325,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1149 7),Z2299,Z3425⟩,⟨(R u71 Z366 71),(R Z1441 u96 96),Z2594,Z3690⟩,⟨Z578,Z1831,(R u22 Z2773 22),Z3884⟩,⟨(R u22 Z871 22),Z2057,(R u57 Z3015 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4135,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 (R u22 Z1196 22) 32),(R u14 Z2347 14),Z3503⟩,⟨(R u14 Z452 14),(R u63 (R u32 Z1562 32) 63),Z2653,Z3733⟩,⟨(R u14 Z663 14),(R u37 Z1885 37),(R Z2858 u127 127),Z3922⟩,⟨(R Z915 u86 86),(R Z2142 u58 58),Z3158,Z4040⟩⟩,⟨⟨⟨Z162,Z4154,Z162,Z162⟩,Z1288,Z2415,Z3569⟩,⟨Z499,(R u37 (R u1 Z1672 1) 37),Z2685,Z3786⟩,⟨(R u71 Z742 71),(R u37 Z1912 37),Z2907,Z3946⟩,⟨Z958,Z2223,(R u63 Z3237 63),Z4060⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z1384,Z2484,Z3619⟩,⟨Z538,Z1752,(R u101 Z2742 101),Z3841⟩,⟨(R u32 Z777 32),(R u101 (R u71 Z1999 71) 101),(R u122 (R u121 Z2973 121) 122),Z3985⟩,⟨Z1004,Z2255,Z3333,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4121,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1167 71),Z2330,Z3434⟩,⟨(R u1 Z395 1),(R Z1469 u30 30),Z2619,Z3708⟩,⟨Z593,Z1839,Z2806,Z3896⟩,⟨Z878,(R u57 Z2074 57),(R u122 Z3092 122),Z4025⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4140,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1202 32),Z2369,Z3509⟩,⟨(R u14 Z457 14),(R u63 Z1572 63),Z2660,Z3758⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 Z1892 101),Z2869,Z3926⟩,⟨Z922,Z2191,(R (R Z3182 u30 30) u64 64),Z4044⟩⟩,⟨⟨⟨Z179,(R Z4159 u60 60),Z179,Z179⟩,(R (R Z1312 u28 28) u58 58),Z2439,Z3575⟩,⟨Z509,(R u101 (R u65 Z1698 65) 101),Z2689,Z3792⟩,⟨(R u71 Z751 71),(R u101 Z1933 101),Z2911,Z3950⟩,⟨Z970,Z2228,(R (R Z3312 u96 96) u127 127),Z4079⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1391 u89 89) u123 123),(R u57 Z2493 57),Z3645⟩,⟨Z546,Z1773,(R u22 Z2757 22),Z3868⟩,⟨(R (R Z805 u78 78) u96 96),Z2027,(R u122 (R u121 Z2977 121) 122),Z3989⟩,⟨Z1021,Z2259,Z3341,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4109,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u22 Z1100 22) u30 30),Z2266,Z3384⟩,⟨(R u7 Z339 7),Z1428,Z2560,Z3658⟩,⟨Z559,Z1814,Z2765,Z3877⟩,⟨(R u65 Z840 65),Z2034,(R u122 (R u121 Z2982 121) 122),Z3994⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4126 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,(R u14 Z2339 14),Z3446⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1499 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z3716⟩,⟨Z598,Z1854,(R u63 Z2821 63),Z3905⟩,⟨Z884,Z2128,(R u63 (R u57 Z3106 57) 63),Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4145,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1239 57),Z2389,Z3519⟩,⟨Z470,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2678,Z3775⟩,⟨(R u7 Z722 7),Z1905,(R Z2883 u64 64),(R Z3934 u60 60)⟩,⟨Z938,Z2205,(R u63 Z3230 63),Z4051⟩⟩,⟨⟨Z185,(R Z1362 u28 28),(R Z2459 u64 64),Z3596⟩,⟨Z519,Z1727,Z2700,Z3826⟩,⟨(R u32 (R u14 Z770 14) 32),Z1958,(R u57 Z2923 57),Z3955⟩,⟨(R Z992 u28 28),Z2238,Z3322,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1137 7),Z2270,Z3390⟩,⟨(R u7 Z343 7),Z1435,(R Z2566 u58 58),Z3670⟩,⟨(R Z571 u28 28),Z1822,Z2770,Z3881⟩,⟨Z866,Z2054,(R u63 (R u57 Z3012 57) 63),Z4017⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 (R u22 Z1193 22) 32),(R u14 Z2344 14),Z3467⟩,⟨(R u14 Z446 14),(R u32 Z1558 32),Z2648,Z3722⟩,⟨(R (R Z647 u69 69) u78 78),Z1869,Z2836,Z3915⟩,⟨Z905,(R Z2138 u58 58),(R u63 (R u57 Z3116 57) 63),Z4036⟩⟩,⟨⟨⟨Z159,(R Z4150 u60 60),Z159,Z159⟩,(R u57 Z1248 57),Z2404,Z3564⟩,⟨(R Z491 u78 78),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2682,Z3782⟩,⟨(R u71 Z736 71),(R u37 Z1909 37),Z2894,Z3942⟩,⟨Z950,(R (R Z2220 u105 105) u123 123),(R (R u63 Z3234 63) u64 64),Z4057⟩⟩,⟨⟨Z190,(R Z1366 u28 28),Z2481,Z3616⟩,⟨Z526,Z1732,(R u37 Z2712 37),Z3831⟩,⟨(R u32 (R u14 Z774 14) 32),(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57),Z3981⟩,⟨(R Z996 u28 28),Z2252,Z3327,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4118,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1161 71),(R u101 Z2304 101),Z3427⟩,⟨(R u71 Z368 71),(R Z1443 u96 96),Z2615,Z3691⟩,⟨Z581,Z1833,Z2781,Z3885⟩,⟨Z873,Z2059,(R u122 Z3089 122),Z4022⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 (R u22 Z1197 22) 32),(R u14 Z2348 14),Z3505⟩,⟨(R u14 Z453 14),(R u63 (R u32 Z1563 32) 63),Z2654,Z3754⟩,⟨(R u14 Z667 14),(R u37 (R Z1888 u5 5) 37),Z2859,Z3923⟩,⟨(R Z916 u86 86),(R Z2143 u58 58),(R (R Z3179 u58 58) u64 64),Z4041⟩⟩,⟨⟨⟨Z163,(R Z4155 u60 60),Z163,Z163⟩,(R (R Z1309 u28 28) u30 30),(R Z2432 u127 127),Z3570⟩,⟨Z500,(R u37 (R u1 Z1677 1) 37),Z2686,Z3787⟩,⟨(R u71 Z745 71),(R u37 Z1913 37),Z2908,Z3947⟩,⟨Z961,Z2224,Z3301,Z4061⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1388 u89 89),Z2486,Z3620⟩,⟨Z540,Z1754,Z2753,Z3854⟩,⟨(R u32 Z778 32),(R u101 (R u71 Z2000 71) 101),(R u122 (R u121 Z2974 121) 122),Z3986⟩,⟨Z1017,Z2256,Z3335,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4122,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1169 71),Z2332,Z3436⟩,⟨(R u1 Z398 1),(R Z1470 u30 30),Z2620,Z3710⟩,⟨Z594,Z1842,(R u63 Z2808 63),Z3899⟩,⟨Z879,(R u57 Z2076 57),Z3096,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4141,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1215,Z2382,Z3510⟩,⟨(R u14 Z458 14),Z1590,Z2663,Z3759⟩,⟨(R u7 Z710 7),(R u101 Z1895 101),Z2872,Z3927⟩,⟨Z924,Z2193,(R (R Z3183 u30 30) u58 58),Z4045⟩⟩,⟨⟨⟨Z180,Z4160,Z180,Z180⟩,(R (R Z1313 u30 30) u58 58),Z2440,Z3577⟩,⟨Z512,Z1712,Z2690,Z3820⟩,⟨Z758,(R u101 Z1934 101),(R u57 Z2919 57),Z3951⟩,⟨Z971,Z2230,(R (R Z3314 u96 96) u127 127),Z4082⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1393 u89 89) u123 123),(R u57 Z2497 57),Z3652⟩,⟨Z547,Z1787,Z2758,Z3873⟩,⟨(R (R Z808 u78 78) u96 96),Z2028,(R u122 (R u121 Z2978 121) 122),Z3990⟩,⟨Z1022,Z2261,Z3351,Z4105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p828223 ok828223)
