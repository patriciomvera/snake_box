import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318390276241) (lf 1859795) (lf 17047404630)) (node (lf 1220629) (lf 8389042221) (lf 3227975) (lf 1220629)) (node (lf 86322065875085) (lf 14430150867) (lf 126454038577176) (lf 86322065875085)) (node (lf 1368103) (lf 192420910841886) (lf 105565330604086) (lf 1368103))) (node (node (lf 188423) (lf 12550824099) (lf 2072812) (lf 16912449648)) (node (lf 117108525703317) (lf 105015911309487) (lf 3391859) (lf 117108525703317)) (node (lf 12819095707) (lf 103367511432038939215151174) (lf 125354795368476) (lf 12819095707)) (node (lf 22542605918217) (lf 1013431976446263456) (lf 15033909306) (lf 22542605918217))) (node (node (lf 110512261243017) (lf 11437512780695877238806) (lf 3514795) (lf 110512261243017)) (node (lf 87421443301523) (lf 581699) (lf 10470088732) (lf 87421443301523)) (node (lf 123705863938193) (lf 123709622509781) (lf 125355600674856) (lf 123705863938193)) (node (lf 102266259726498) (lf 1892455) (lf 17047224384) (lf 102266259726498))) (node (node (lf 95668115996806) (lf 4362559541) (lf 3162407) (lf 95668115996806)) (node (lf 972861642219094152) (lf 4899528773) (lf 1106040) (lf 972861642219094152)) (node (lf 1351717) (lf 1728667) (lf 138550008840236) (lf 1351717)) (node (lf 12819243183) (lf 8121098281) (lf 917583) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 864788446912512144) (lf 8121147495) (lf 1835128)) (node (lf 46730922074117) (lf 35738356244535) (lf 3490133) (lf 46730922074117)) (node (lf 990879889489084564) (lf 14430134419) (lf 17046896664) (lf 990879889489084564)) (node (lf 88859811084653856798556166) (lf 140202833862871) (lf 15033876534) (lf 88859811084653856798556166))) (node (node (lf 1237127) (lf 1387137825643986964) (lf 17114710238) (lf 17047715964)) (node (lf 99516339626117) (lf 140200551866527) (lf 3408249) (lf 99516339626117)) (node (lf 35736342732825) (lf 999917878962176150) (lf 138548935098396) (lf 35736342732825)) (node (lf 97318121808009) (lf 15504023779) (lf 12483231802) (lf 97318121808009))) (node (node (lf 95118293082253) (lf 104465887019158) (lf 3162383) (lf 95118293082253)) (node (lf 6715326495144419672198) (lf 97926681079912863791333380) (lf 12214919222) (lf 6715326495144419672198)) (node (lf 123708011454617) (lf 119311441666201) (lf 17047027752) (lf 123708011454617)) (node (lf 130304007577771) (lf 130857387475110) (lf 983107) (lf 130304007577771))) (node (node (lf 10805715081) (lf 3959857197) (lf 3522869) (lf 10805715081)) (node (lf 102814874558611) (lf 972888033719779464) (lf 85772107743256) (lf 102814874558611)) (node (lf 125905692565667) (lf 15101305045) (lf 105565196386356) (lf 125905692565667)) (node (lf 16040452267) (lf 68727060930661) (lf 117661971955796) (lf 16040452267)))) (node (node (node (lf 2483101701) (lf 3691405347) (lf 7986798647) (lf 15301804132)) (node (lf 86321931657363) (lf 106115691405487) (lf 3539287) (lf 86321931657363)) (node (lf 4228128799) (lf 12544200349672429731860) (lf 100066027552796) (lf 4228128799)) (node (lf 127005875314855) (lf 17114587295) (lf 12214796342) (lf 127005875314855))) (node (node (lf 22541666230281) (lf 99517749035156) (lf 70926889590897) (lf 22541666230281)) (node (lf 6641530511650192507012) (lf 11806492703664705503264) (lf 3187075) (lf 6641530511650192507012)) (node (lf 123705863954589) (lf 1777753) (lf 100066832859176) (lf 123705863954589)) (node (lf 92919873962120) (lf 1876069) (lf 116561118134336) (lf 92919873962120))) (node (node (lf 647215) (lf 1531963) (lf 3293455) (lf 647215)) (node (lf 1253401) (lf 125908377182341) (lf 14362001415) (lf 1253401)) (node (lf 11476967587) (lf 123709622395033) (lf 105564659515436) (lf 11476967587)) (node (lf 130304007577741) (lf 8121016393) (lf 125357748158536) (lf 130304007577741))) (node (node (lf 14027202705) (lf 8389091357) (lf 3522871) (lf 14027202705)) (node (lf 12550660251) (lf 1486246156383649858) (lf 100065759117336) (lf 12550660251)) (node (lf 125905692598437) (lf 14832803997) (lf 15033860148) (lf 125905692598437)) (node (lf 1450033) (lf 16913375404) (lf 14228062292) (lf 1450033)))) (node (node (node (lf 13221601413) (lf 12148170899) (lf 2072701) (lf 15436021862)) (node (lf 117108525670547) (lf 106115691372703) (lf 3342687) (lf 117108525670547)) (node (lf 10805829783) (lf 990910679573217428) (lf 10469629980) (lf 10805829783)) (node (lf 6715398561535624495238) (lf 1013431976714764496) (lf 12482797626) (lf 6715398561535624495238))) (node (node (lf 110512261111941) (lf 34638307581975) (lf 3195139) (lf 110512261111941)) (node (lf 1237015) (lf 106115624206496) (lf 3441021) (lf 1237015)) (node (lf 88521223381137) (lf 66526426882073) (lf 11274936360) (lf 88521223381137)) (node (lf 102816082665643) (lf 1062975421309026468) (lf 126456722931776) (lf 102816082665643))) (node (node (lf 1433745) (lf 104466155454634) (lf 3490073) (lf 1433745)) (node (lf 10330573015638421438472) (lf 98531217785703672605851654) (lf 15301640199) (lf 10330573015638421438472)) (node (lf 15235080355) (lf 1810643) (lf 15033794604) (lf 15235080355)) (node (lf 1062944631225090188) (lf 8121000009) (lf 14227767375) (lf 1062944631225090188))) (node (node (lf 12013707411) (lf 4362444829) (lf 3178821) (lf 12013707411)) (node (lf 2214830101) (lf 123709085524113) (lf 109961363914776) (lf 2214830101)) (node (lf 99517413499013) (lf 139103322218653) (lf 12080578612) (lf 99517413499013)) (node (lf 97318524526761) (lf 1007699) (lf 126458199326806) (lf 97318524526761))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 1859763) (lf 15302656100)) (node (lf 46730922074131) (lf 8389042205) (lf 3195211) (lf 46730922074131)) (node (lf 88521223348365) (lf 1745107) (lf 10201464856) (lf 88521223348365)) (node (lf 30239321546787) (lf 15101321431) (lf 109963377180726) (lf 30239321546787))) (node (node (lf 319495) (lf 12550824083) (lf 2072796) (lf 2080880)) (node (lf 99516071190661) (lf 105015911309471) (lf 3539315) (lf 99516071190661)) (node (lf 12819095703) (lf 103367511432038939215151126) (lf 126454307012636) (lf 12819095703)) (node (lf 3288670247) (lf 1013430876934635680) (lf 125356808634426) (lf 3288670247))) (node (node (lf 6198790635083801870468) (lf 11437512784544503480342) (lf 3547567) (lf 6198790635083801870468)) (node (lf 100615582834835) (lf 680003) (lf 11275395112) (lf 100615582834835)) (node (lf 123708011454621) (lf 119311441764553) (lf 11275206696) (lf 123708011454621)) (node (lf 1417261) (lf 130857387704518) (lf 14227767363) (lf 1417261))) (node (node (lf 1187857) (lf 4362559533) (lf 3309863) (lf 1187857)) (node (lf 972865490711134344) (lf 114912455614661) (lf 16912449543) (lf 972865490711134344)) (node (lf 99517145063587) (lf 122060556353690) (lf 17047060524) (lf 99517145063587)) (node (lf 16040468655) (lf 7583899689) (lf 983119) (lf 16040468655)))) (node (node (node (lf 1335431) (lf 3691421747) (lf 8121147479) (lf 16913268860)) (node (lf 46732801155093) (lf 35738356211759) (lf 3539285) (lf 46732801155093)) (node (lf 990879889489084556) (lf 1728659) (lf 92369446043676) (lf 990879889489084556)) (node (lf 127004935774371) (lf 123710025162911) (lf 125356540198966) (lf 127004935774371))) (node (node (lf 1368199) (lf 12148162724) (lf 17114710206) (lf 1368199)) (node (lf 117108525670533) (lf 140200551833775) (lf 3424633) (lf 117108525670533)) (node (lf 35736342700049) (lf 972895731106496662) (lf 17046929436) (lf 35736342700049)) (node (lf 792726454291169416) (lf 15369789603) (lf 138550948364346) (lf 792726454291169416))) (node (node (lf 95118293049477) (lf 100617260679318) (lf 3211535) (lf 95118293049477)) (node (lf 7895918115861830975622) (lf 125908377215173) (lf 12483354682) (lf 7895918115861830975622)) (node (lf 123708011454609) (lf 123709622493385) (lf 98967589650476) (lf 123708011454609)) (node (lf 95119232770189) (lf 1071983720075411622) (lf 13422420040) (lf 95119232770189))) (node (node (lf 11879456905) (lf 3959857181) (lf 3359031) (lf 11879456905)) (node (lf 10537361555) (lf 972891882211819656) (lf 92369177608216) (lf 10537361555)) (node (lf 125906229436579) (lf 16980386013) (lf 109963242962996) (lf 125906229436579)) (node (lf 12819226791) (lf 139104127590573) (lf 15034122324) (lf 12819226791)))) (node (node (node (lf 4630585349) (lf 12282405043) (lf 7986667575) (lf 138553766936676)) (node (lf 99516071190675) (lf 106115691405471) (lf 3162463) (lf 99516071190675)) (node (lf 6375612447) (lf 12544182333624451366932) (lf 102265050841116) (lf 6375612447)) (node (lf 127005338427555) (lf 140202699579551) (lf 138550679928886) (lf 127005338427555))) (node (node (lf 40134926082057) (lf 12148048020) (lf 70926889590849) (lf 40134926082057)) (node (lf 7822122132367603810436) (lf 106115624206496) (lf 3219847) (lf 7822122132367603810436)) (node (lf 106113677910169) (lf 66526426882133) (lf 102265856147496) (lf 106113677910169)) (node (lf 96768366002312) (lf 6778806309) (lf 117660629778496) (lf 96768366002312))) (node (node (lf 9961593105864873607174) (lf 105015911276699) (lf 3326223) (lf 9961593105864873607174)) (node (lf 10330573015638421454868) (lf 116561655931012) (lf 14362402902) (lf 10330573015638421454868)) (node (lf 15235063971) (lf 977398781112287384) (lf 109962706092076) (lf 15235063971)) (node (lf 792728653582860428) (lf 8121016361) (lf 13422690376) (lf 792728653582860428))) (node (node (lf 7674638256168252833928) (lf 4362510381) (lf 3440961) (lf 7674638256168252833928)) (node (lf 12550627475) (lf 6241755205) (lf 102264782405656) (lf 12550627475)) (node (lf 99517145063557) (lf 16980353181) (lf 125356405981236) (lf 99517145063557)) (node (lf 62126769446959) (lf 140203773452463) (lf 138552693194836) (lf 62126769446959)))) (node (node (node (lf 11074183301) (lf 12550856883) (lf 8658067579) (lf 138553901154406)) (node (lf 117110136283283) (lf 140200686117047) (lf 3514795) (lf 117110136283283)) (node (lf 12819112095) (lf 972894631594852500) (lf 116558702215196) (lf 12819112095)) (node (lf 8486285992611741450374) (lf 8302034753247350751392) (lf 109963645616186) (lf 8486285992611741450374))) (node (node (lf 92919001391241) (lf 11437260579116744491030) (lf 3227907) (lf 92919001391241)) (node (lf 30238247673875) (lf 106115624206496) (lf 3383707) (lf 30238247673875)) (node (lf 106113677893785) (lf 66526426865737) (lf 116559507521576) (lf 106113677893785)) (node (lf 102815948431523) (lf 125909249589412) (lf 12885819456) (lf 102815948431523))) (node (node (lf 1302663) (lf 104466155454618) (lf 3522841) (lf 1302663)) (node (lf 88520954929301) (lf 127008023060679) (lf 15301927012) (lf 88520954929301)) (node (lf 12013887651) (lf 1810587) (lf 125355869110316) (lf 12013887651)) (node (lf 1062946280693858444) (lf 8120999977) (lf 14362001487) (lf 1062946280693858444))) (node (node (lf 10403111059) (lf 8389140525) (lf 3195205) (lf 10403111059)) (node (lf 6241394717) (lf 14027391120) (lf 117657945423896) (lf 6241394717)) (node (lf 125906229502117) (lf 139103053717661) (lf 138550545711156) (lf 125906229502117)) (node (lf 106114751783085) (lf 811091) (lf 14362214486) (lf 106114751783085))))) (node (node (node (node (lf 1204357) (lf 106114751733905) (lf 1728691) (lf 15436873830)) (node (lf 29139004497941) (lf 8388976669) (lf 3375445) (lf 29139004497941)) (node (lf 121506572181645) (lf 14295916691) (lf 10201530392) (lf 121506572181645)) (node (lf 30239724216359) (lf 17114603743) (lf 116560447045686) (lf 30239724216359))) (node (node (lf 581639) (lf 1482805) (lf 16980476124) (lf 16912449656)) (node (lf 117108257235077) (lf 140200551866551) (lf 3252619) (lf 117108257235077)) (node (lf 14966579351) (lf 103367511405016791359471638) (lf 10469900316) (lf 14966579351)) (node (lf 2751782921) (lf 1859683) (lf 126456320278586) (lf 2751782921))) (node (node (lf 7379382255801213173892) (lf 855784546461073558) (lf 3178761) (lf 7379382255801213173892)) (node (lf 100615985504407) (lf 1613893) (lf 11543830572) (lf 100615985504407)) (node (lf 106113677861009) (lf 123709622509769) (lf 11275272232) (lf 106113677861009)) (node (lf 97318390292645) (lf 130857387704486) (lf 14362001475) (lf 97318390292645))) (node (node (lf 2214731785) (lf 4362559517) (lf 3391797) (lf 2214731785)) (node (lf 972865490711117960) (lf 119310502125765) (lf 16912539772) (lf 972865490711117960)) (node (lf 125905424130211) (lf 1810525) (lf 100067638165556) (lf 125905424130211)) (node (lf 11745452199) (lf 8120770601) (lf 16912449615) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 8121147447) (lf 2080992)) (node (lf 46732801187861) (lf 35738356211743) (lf 3359063) (lf 46732801187861)) (node (lf 990878240020267148) (lf 1744981) (lf 94568469331996) (lf 990878240020267148)) (node (lf 100617059377319) (lf 140202833862815) (lf 126456051843126) (lf 100617059377319))) (node (node (lf 1630343) (lf 12148162708) (lf 17114579134) (lf 1630343)) (node (lf 117110136348821) (lf 140200551833759) (lf 3449251) (lf 117110136348821)) (node (lf 10625612834976808796176) (lf 999917878962077846) (lf 94569274638376) (lf 10625612834976808796176)) (node (lf 96768366002340) (lf 15504007331) (lf 17047175226) (lf 96768366002340))) (node (node (lf 647185) (lf 104465886920854) (lf 3244303) (lf 647185)) (node (lf 7896026202252887867526) (lf 117111478853765) (lf 12886007872) (lf 7896026202252887867526)) (node (lf 2617548835) (lf 123709622493337) (lf 100067101294636) (lf 2617548835)) (node (lf 130303739125925) (lf 8121016421) (lf 116561655005256) (lf 130303739125925))) (node (node (lf 14026940553) (lf 8389091381) (lf 3408183) (lf 14026940553)) (node (lf 12550643867) (lf 647245) (lf 94568200896536) (lf 12550643867)) (node (lf 99517413531813) (lf 15101304989) (lf 116560312827956) (lf 99517413531813)) (node (lf 16040452263) (lf 16913375460) (lf 125358553464916) (lf 16040452263)))) (node (node (node (lf 10000343173) (lf 12550840499) (lf 1693423836756623448) (lf 17047519332)) (node (lf 117108257235091) (lf 140200686117051) (lf 3277151) (lf 117108257235091)) (node (lf 4228112407) (lf 12544200349672429617172) (lf 105563585773596) (lf 4228112407)) (node (lf 127005875298467) (lf 123710025212113) (lf 17047142454) (lf 127005875298467))) (node (node (lf 79791760605864921497911300) (lf 1499191) (lf 70926889525313) (lf 79791760605864921497911300)) (node (lf 7822230218758660702340) (lf 12953567408) (lf 3391869) (lf 7822230218758660702340)) (node (lf 123705863954585) (lf 48934106603545) (lf 105564391079976) (lf 123705863954585)) (node (lf 96768365985928) (lf 129757741859012) (lf 15033958464) (lf 96768365985928))) (node (node (lf 1187975) (lf 105015911211163) (lf 3375385) (lf 1187975)) (node (lf 10330573011789929414664) (lf 1630279) (lf 1835015) (lf 10330573011789929414664)) (node (lf 11476983971) (lf 1008925627771322520) (lf 116559775957036) (lf 11476983971)) (node (lf 1062946280693907620) (lf 8121098341) (lf 13422755912) (lf 1062946280693907620))) (node (node (lf 10134659219) (lf 4362510365) (lf 3522881) (lf 10134659219)) (node (lf 837756402579759250) (lf 647239) (lf 105563317338136) (lf 837756402579759250)) (node (lf 125906229469349) (lf 139103322218709) (lf 126455917625396) (lf 125906229469349)) (node (lf 62126769446957) (lf 16040902830) (lf 17047388244) (lf 62126769446957)))) (node (node (node (lf 13221666949) (lf 12282388643) (lf 8389615709) (lf 17047535718)) (node (lf 86321931657349) (lf 140200686117039) (lf 3285391) (lf 86321931657349)) (node (lf 14966595743) (lf 990909030104334484) (lf 117658213859356) (lf 14966595743)) (node (lf 8486322024707295297670) (lf 1013431976714764448) (lf 116560715481146) (lf 8486322024707295297670))) (node (node (lf 110511187435657) (lf 11437512784544503578662) (lf 3252619) (lf 110511187435657)) (node (lf 30238650343447) (lf 12953452704) (lf 10201653272) (lf 30238650343447)) (node (lf 123705863938201) (lf 66526426865689) (lf 117659019165736) (lf 123705863938201)) (node (lf 95669055742114) (lf 1062975421309026468) (lf 12885884992) (lf 95669055742114))) (node (node (lf 1433735) (lf 104466155389082) (lf 3178785) (lf 1433735)) (node (lf 720660063086346376) (lf 117661167575174) (lf 917511) (lf 720660063086346376)) (node (lf 15235113123) (lf 1827027) (lf 11543642156) (lf 15235113123)) (node (lf 4228243495) (lf 6778593321) (lf 1835087) (lf 4228243495))) (node (node (lf 12013756563) (lf 8389140509) (lf 3227973) (lf 12013756563)) (node (lf 88521223397517) (lf 1728595) (lf 15033630744) (lf 88521223397517)) (node (lf 125906229436549) (lf 1135030266232471708) (lf 17047126068) (lf 125906229436549)) (node (lf 106114751783081) (lf 679987) (lf 14362280022) (lf 106114751783081))))) (node (node (node (node (lf 1335429) (lf 797232803100295312) (lf 15168323762) (lf 1835120)) (node (lf 46731190542357) (lf 1564735) (lf 3391829) (lf 46731190542357)) (node (lf 720662262378037388) (lf 1761491) (lf 138548666662936) (lf 720662262378037388)) (node (lf 56628540153895) (lf 15101321375) (lf 117659958689846) (lf 56628540153895))) (node (node (lf 1122439) (lf 3557187621) (lf 140203773386943) (lf 2080888)) (node (lf 117110136316053) (lf 140200551866543) (lf 3375481) (lf 117110136316053)) (node (lf 8191210140627843104918) (lf 999917878962176198) (lf 10469965852) (lf 8191210140627843104918)) (node (lf 97318121824421) (lf 6913040483) (lf 12483166266) (lf 97318121824421))) (node (node (lf 86321394720901) (lf 104465887019174) (lf 3211529) (lf 86321394720901)) (node (lf 118209782161559) (lf 55531042054213) (lf 12080701492) (lf 118209782161559)) (node (lf 123705863905425) (lf 123709622509721) (lf 138549740404776) (lf 123705863905425)) (node (lf 97318390292621) (lf 127008761233574) (lf 15301640259) (lf 97318390292621))) (node (node (lf 10805715085) (lf 8389140539) (lf 3506485) (lf 10805715085)) (node (lf 102815008792731) (lf 972891882211819716) (lf 2080903) (lf 102815008792731)) (node (lf 99517413499043) (lf 68725718556701) (lf 102266661453876) (lf 99517413499043)) (node (lf 12819226795) (lf 1941613) (lf 2080847) (lf 12819226795)))) (node (node (node (lf 89070240841860) (lf 3959873587) (lf 7986798679) (lf 15301738596)) (node (lf 46732801122309) (lf 106115691405495) (lf 3490135) (lf 46732801122309)) (node (lf 990879889489035404) (lf 12544200349672429731908) (lf 98966515908636) (lf 990879889489035404)) (node (lf 127005338443943) (lf 17114587351) (lf 12214730806) (lf 127005338443943))) (node (node (lf 1122313) (lf 99517749035156) (lf 140203706269886) (lf 1122313)) (node (lf 117110136283269) (lf 1581121) (lf 3539321) (lf 117110136283269)) (node (lf 106113677910173) (lf 999917328870719638) (lf 98967321215016) (lf 106113677910173)) (node (lf 792726454291169416) (lf 126459139874978) (lf 109964048269376) (lf 792726454291169416))) (node (node (lf 647199) (lf 855784546461073558) (lf 3260687) (lf 647199)) (node (lf 7896026205551489900678) (lf 125907571875973) (lf 14228185172) (lf 7896026205551489900678)) (node (lf 11208532131) (lf 119311307448473) (lf 102266124582956) (lf 11208532131)) (node (lf 130303739125901) (lf 8121098343) (lf 15034024008) (lf 130303739125901))) (node (node (lf 11879587985) (lf 8389091373) (lf 3506487) (lf 11879587985)) (node (lf 102815008776339) (lf 876623) (lf 98966247473176) (lf 102815008776339)) (node (lf 95119098552453) (lf 16980353237) (lf 117659824472116) (lf 95119098552453)) (node (lf 16040583343) (lf 15906668716) (lf 14227996756) (lf 16040583343)))) (node (node (node (lf 13221568645) (lf 12148170915) (lf 8389615675) (lf 15435956326)) (node (lf 99516339626131) (lf 106115691372719) (lf 3318163) (lf 99516339626131)) (node (lf 6375858207) (lf 990910679573217476) (lf 109961632350236) (lf 6375858207)) (node (lf 127005875364007) (lf 123710025212065) (lf 105565599039546) (lf 127005875364007))) (node (node (lf 84122371432581) (lf 34638307680295) (lf 70926621089857) (lf 84122371432581)) (node (lf 7822230220957683957892) (lf 12953567392) (lf 3416479) (lf 7822230220957683957892)) (node (lf 123708011454623) (lf 48934106505241) (lf 109962437656616) (lf 123708011454623)) (node (lf 96218878664867) (lf 129757741858980) (lf 125357211287616) (lf 96218878664867))) (node (node (lf 1302673) (lf 855786745484361882) (lf 3408153) (lf 1302673)) (node (lf 10330573015638421454856) (lf 56630687899719) (lf 1835143) (lf 10330573015638421454856)) (node (lf 12013854883) (lf 1827037) (lf 117659287601196) (lf 12013854883)) (node (lf 1062946280693907596) (lf 7584129065) (lf 138551887888456) (lf 1062946280693907596))) (node (node (lf 10403094675) (lf 8389140533) (lf 3547567) (lf 10403094675)) (node (lf 1286173) (lf 778319) (lf 10201096216) (lf 1286173)) (node (lf 125905424130181) (lf 123709890928797) (lf 12080513076) (lf 125905424130181)) (node (lf 62126769446929) (lf 974899) (lf 15034138710) (lf 62126769446929)))) (node (node (node (lf 73735) (lf 12282388627) (lf 14020102025499227553884) (lf 983152)) (node (lf 99516339658901) (lf 140200686117023) (lf 3359091) (lf 99516339658901)) (node (lf 10671579287) (lf 1761367) (lf 15033663516) (lf 10671579287)) (node (lf 1384489) (lf 1013431976714698912) (lf 117660227125306) (lf 1384489))) (node (node (lf 110512261177481) (lf 11437512784544503578646) (lf 3350935) (lf 110512261177481)) (node (lf 47832447000599) (lf 565315) (lf 10469212167) (lf 47832447000599)) (node (lf 106113677893777) (lf 66526426767385) (lf 15033761832) (lf 106113677893777)) (node (lf 102266259734699) (lf 129757741613220) (lf 138551351017536) (lf 102266259734699))) (node (node (lf 1433759) (lf 102816283967642) (lf 3244321) (lf 1433759)) (node (lf 7969714099905612644488) (lf 1646665) (lf 1106032) (lf 7969714099905612644488)) (node (lf 8338730055520019054755) (lf 1826971) (lf 11543707692) (lf 8338730055520019054755)) (node (lf 11879702695) (lf 8121098313) (lf 15301640271) (lf 11879702695))) (node (node (lf 7748434236364146507923) (lf 3557138461) (lf 3211591) (lf 7748434236364146507923)) (node (lf 121506840682651) (lf 5839167571) (lf 125354526933016) (lf 121506840682651)) (node (lf 8412526040113556504708) (lf 1826911) (lf 102266795671606) (lf 8412526040113556504708)) (node (lf 106114751766697) (lf 13651140118577370775602) (lf 138552827412566) (lf 106114751766697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ae2c583d50b1d 0x163a316c2cb062d 0x8fa317c58d079e 0xae2318c32307fa) (w 0x4c403046338286 0x12dc23246358282 0x18e625b84a88c6f 0x11d231dc4b7090d)) (q (w 0xc1c19744758886 0x421e843a8c7b 0x10e4259844a8877 0x11ca21ec00100a6) (w 0x11aa31fc4ab095a 0xc2c20346418976 0x12d625b84b48c87 0xc4a220c4410911))) (q (q (w 0x52c0304645858a 0x5140304647826e 0x10fc22941338266 0x2b4118443f80a6) (w 0x1124258844488a7 0x182222c053006a 0xb4c1dd4449828e 0x110622084668c93)) (q (w 0x11a2325c301064d 0xc0c203464d8886 0x26c057800e8c9f 0x5ac0be800e8ca3) (w 0x19561d483c48ca7 0x12aa32bc305080d 0x110c2384659895a 0x86404d822c88e3)))) (q (q (q (w 0x1976180832a8cb7 0x108a1bdc37b0845 0xfc41de436f86de 0x112c25984828cbf) (w 0x1152178c05305e2 0x34c225c46b0976 0x19861d584068907 0x6c2331c3890851)) (q (w 0x524071466582ea 0x132c007466786a2 0x19ae04a800e8cd3 0x1052336c4cf00c1) (w 0xfac212466f8666 0x19c631d84a8884b 0x16ea339c3eb0841 0x6aa33ac55d03fe))) (q (q (w 0x8b20d5c1ff02da 0xac233bc2190126 0xbfc189463f8c7e 0x19ac18d46798666) (w 0xc62335c4010756 0xa54216467b8606 0x19fe10b822a8cfb 0x8aa340c29504b5)) (q (w 0x7f4030468382c6 0xb2c33583ba8d0b 0xa4e14980608cd7 0x8a2343c29b0855) (w 0xb2c1dd46898416 0x254182831a8d17 0xb2c3358165001e 0x474216466b869e))))) (q (q (q (q (w 0x1a3e0b3822a8d1b 0x5ec348c3eb076d 0x1a560b382308d27 0x3a34bc1e700c1) (w 0x1a6e11186998442 0x158234ec3850739 0x141a34fc27304ee 0x110418946a184ee)) (q (w 0x6360c680608883 0x6d2351c28f0491 0x182352c1b3029e 0xadc353c29d053e) (w 0x9cc130854e8d53 0x1ab61b785288d57 0x1abe03081b904b9 0x17da358c13d0b69))) (q (q (w 0xde421146b38816 0x1ade27e85070d6b 0x97412c80e90d31 0x92234cc1b9054e) (w 0x1a6403046b9854a 0x97c08d86968d33 0xa44149469784b6 0x1aee0dd825e8527)) (q (w 0x18235ec3890739 0xe2421646bf81ce 0x1b0e1c485c08d83 0x182362c4310c0d) (w 0x1832363c2a70552 0x4d408e811b085a 0x1b2e13d85588d93 0x98c2d546cd8c16)))) (q (q (q (w 0x1ac609d86b08d9f 0x962368c38d0859 0xeac1db46d38542 0xed616583b48dab) (w 0x1b4a35fc1b90d7d 0xa8c12d46d38372 0x1b4e369806101ce 0xc8a36bc1bb04b1)) (q (w 0x78c03046d985fe 0xa6c21641e380de 0x14a421885248db7 0x1b7e052831a8dbb) (w 0x1b8629183cf0a49 0xb2c33581770775 0xf84290850b0752 0x13a428d852507aa))) (q (q (w 0x1b8426083390666 0xc5c1ca82e68cd7 0x1b8e180864b0596 0x3c1c58309064d) (w 0xba417c82cf00c2 0xcf4274804105d6 0x62c0c786e30a36 0x148428583a9078e)) (q (w 0xcc426083d507c2 0xc1c193438b85b6 0x1492372c3830dc7 0x1b84335851d0716) (w 0xdac211438b8a3e 0x105421885290cd7 0x644288840d0dcf 0x148428583a9078e)))))) (q (q (q (q (q (w 0x147c29283d507c2 0x1b9a370c6e10716 0x148c16d851d0816 0x147c3708525079e) (w 0xb441dd438b8716 0xf7c292452382ee 0x1a2a1c5c38b0a2e 0x1bc03046e18752)) (q (w 0x5dc0d8411d823a 0x1ba610a822a8dcf 0x1bae0a282050575 0x1bb610d828f04b5) (w 0xf1a377c4bb0919 0x1122378c3a905b6 0x5c1694135826a 0x5dc00bc1b10776))) (q (q (w 0xb3c1dd44498a46 0x116624d84588de7 0x5560f281550381 0x18720f2c08b0625) (w 0x10342ca46f58812 0x1bde0bd82308b2b 0x91a37cc1750455 0x2b411646fb8322)) (q (w 0x110e221845a8dfb 0x116e10181fb00c1 0x1bfe05f8413047d 0x121c11483fd0621) (w 0xfe418843fd88ca 0x1c0e16d86e48e03 0x1c1604e8091001d 0xc6a383c08b01b1)))) (q (q (q (w 0x902384c22f080a 0x854118470b8416 0x1c3e13b85c08e1b 0x1c4629582750b81) (w 0x108a389c1ff0569 0xeb4203435986b2 0xc3e338830e8e2b 0x43a23ec4a508f9)) (q (w 0x6ca338c0490272 0x3a408441b3807e 0x1c660dd81d28e2f 0x18238dc4310b75) (w 0xe4373471d8996 0x1b9e1ab842c8073 0x1ca38fc2ff0649 0x1bbc253403b8076))) (q (q (w 0xbe4353842c8e43 0xaac15680608e47 0xca4202824a8557 0x1a1610286848e4b) (w 0x1c9e1c487230741 0xa5e14c829700c1 0x1ca609d814906f9 0x92412380c50319)) (q (w 0x1cae17f8310831b 0xee60b883a90771 0x1cb6141836d0a29 0xc3c20a472f8b6a) (w 0x1c8a187c2ff0666 0x1c9a1cac4df072a 0xcf42fd85030e52 0x137c18683310666))))) (q (q (q (q (w 0x50c14185248e47 0x181c31183450e4e 0xbaa398c43109be 0xc9406a82d5005e) (w 0x12ec25b848d08ae 0x2fc1888485090e 0x1cce17f840d0116 0x1494167803d0d31)) (q (w 0xa0c2d382e705d6 0x1234190826d05aa 0x103418884850976 0x1ccc28182ff09be) (w 0x1840fd82b885d7 0x80c03946998d4e 0x149434c803d0092 0xdfc1c682eb011a))) (q (q (w 0x1ccc28187290742 0x181c39184df06ca 0x10c439885fb0c46 0x1112175c419061a) (w 0x45c00881a100ca 0x34c06a822903ba 0x119c37f82410db2 0x126c235848d08ae)) (q (w 0x121c24484bb096e 0x22c05f8311090a 0xbfc17583510a06 0xb7c1b287310bf6) (w 0x13742f0820b081a 0x10c431186070e46 0x188c30383950832 0x106c1ff42eb8862)))) (q (q (q (w 0x127c23382290766 0x121424484bb0936 0xbfc105840d0622 0x2341b68524872b) (w 0x17ea046c4310c0e 0x1c8c04683950e62 0x106431186070c1e 0x236175843106ca)) (q (w 0x1cba175c3450e4d 0x10c4140855d011a 0x144a046c4310b1e 0xa5415c439586da) (w 0x106e02481068767 0x115e205840d0b0d 0x1a6a233c35b04b5 0xd6c23381070096))) (q (q (w 0x122635f81d688d7 0x13f2246c46b06f9 0xf9c20f449f867a 0x5841fc81db0977) (w 0x20408283fd0622 0x12ac25684b906ca 0x41625484b7090e 0x123407f812f0d5d)) (q (w 0x4142d080ff86fa 0xdf424f841504da 0x1052246c419061a 0xf843034105820a) (w 0x3c352853f09bb 0xd6c0838091013a 0x154101803d0092 0x1064186837d0e52))))))) (q (q (q (q (q (q (w 0x161e13685a0807b 0xf4352c4d70526 0x1ca410182b8807b 0x1abe01e8419061a) (w 0xae2227c49d089d 0xc3401e849d8e52 0x41a391c72f0832 0x9740dd81c70e0a)) (q (w 0x1842c3870581ce 0x1064186837d09ae 0x1c1638280608e4f 0x1c9a398c40d0b11) (w 0xf4357872303f6 0x1064186872f0e52 0x41a01ec2810ab2 0x80c024810506b6))) (q (q (w 0xc341be86af827e 0x127c35287238832 0xdf424f86ae8d4b 0x123224fc419061a) (w 0x1236352849f09ae 0x182357c6a5056d 0x4bc24681fb09ae 0xc341be849f0d5e)) (q (w 0xf42ac87310832 0xf6140872f011a 0x1ca417c83570741 0xb6c196435786a2) (w 0x127e13685ac891b 0x37a357c6a70526 0xa40018027016e 0xd5c1b686af0012)))) (q (q (q (w 0x10641868729044a 0xa0c29540b786a2 0x1064186849c86af 0xa0c1368512893b) (w 0x2de05b849c8d5f 0x127601480270ccd 0x1274149826d0729 0x1843688356893b)) (q (w 0x7ec14184c1093a 0x2de1b680b70406 0x115c2ca84c905d5 0xa0c28642eb881a) (w 0x2de05b836d06af 0xf9c1f483bf0a41 0x5841fc82c5083e 0x121c1fe8311062a))) (q (q (w 0x12b425b808b0972 0x12ac25484e90a4a 0x13a21f4c4150506 0xfa424ec33d0506) (w 0x14421f4c36506da 0x103417582830286 0x23401e80b707d2 0xa4a01ec2810e5e)) (q (w 0xcec2e7408d8e46 0x3fc09f846a816f 0xc341be8105011a 0x2dc2da84d70832) (w 0x23438240ff807a 0x1ca410181fb06fa 0x2dc26b8419061a 0x18409782b6811b))))) (q (q (q (q (w 0x1a9426b820303f6 0xc341be80ff011a 0x168401e85b50832 0x1564362873104da) (w 0x2de396808d8502 0x3fe14a86d10d31 0x14ac14a82b90406 0x1064186872906da)) (q (w 0xdb426041058506 0x2341ca8283020a 0x2de1368283016e 0x4161b682830a21) (w 0xb1c29083e7077d 0x5842438315058a 0x107c1b2808b07fa 0x12e4243831107f2))) (q (q (w 0x145c25684b70116 0xa0c25584a909d2 0xdb4206849d082a 0xd9405b803d011a) (w 0x1c6c01ec08d020a 0xae41cb842c816f 0x3fa082c623052a 0x80c26f86230c8e)) (q (w 0xdb4357810503f6 0x23401e8431016e 0xd5c1b6808c807b 0x119a01ec281007a) (w 0x3a046c21b054a 0x86c36940b78376 0x41610d846681ff 0x16d401e8587051e)))) (q (q (q (w 0xbae15585c0858f 0xa5a163c36d058d 0x9121bec29b09ce 0x1702122c0290056) (w 0xa0c28a4397854a 0x188a1f4c2c7077f 0xa6c24f43f98862 0x4163578105051e)) (q (w 0xff6199833d09f5 0xf4163810507d1 0x41636385c0807b 0x74a163c0ed0211) (w 0x1a2212ac10b04aa 0x19c412a808102c2 0x11dc23481050092 0x133401e8415095e))) (q (q (w 0x16ca1f4c6b1081a 0xcc4199839d0d86 0x11ae136859688cf 0x16d4358846707d2) (w 0xfa638d8581007a 0x12c233c69b04bd 0x46c090810b038e 0x121e076810a8237)) (q (w 0x46c030804900de 0x11ac0f084cd0237 0x1fa1f4c3e9007a 0x39c04880c10616) (w 0x6ec34d8061001e 0x76c0ea804b0372 0xb1e04082c680ff 0x1fe0ed804900fd)))))) (q (q (q (q (q (w 0x1a2400781610e31 0x19c40408091013a 0x1afc0e9449d8092 0x1a6c12c44ab8216) (w 0x12e602581cf095b 0xbe4255c07f0956 0xe8c2d785b702e2 0xcc419d83d50a6a)) (q (w 0xcee266841507c2 0x12742dd84650c72 0x16d420684cd007a 0x11a416382288747) (w 0x16ec19d84af08ee 0x16d41d184ab02c2 0x82c20684cd007a 0x24404e80b6858f))) (q (q (w 0x2de024867103ae 0x12b20ebc4890215 0x2dc0eb804b0396 0x1a6c36b407f80fe) (w 0x2de048809d001e 0x1c6c23586b1058d 0xf405b810e83af 0x12c25640b7899a)) (q (w 0x1ac405b41c7838e 0x11ac26681d7038e 0x41205bc58107d2 0x1a240b082550092) (w 0x1054257847708d2 0xcf420684cd007a 0x41627a871b0116 0x16d431a82a70b81)))) (q (q (q (w 0x46a082c4cd020a 0x133401e810503c2 0x46e074825a820b 0x6ec025800f0d36) (w 0x16d20eac1d503b6 0x121c0ebc1b90c6a 0x5840ea84b903a6 0x12bc23b84690d12)) (q (w 0x1034266803d082a 0x1c6c27a808b067a 0x724076825c83c3 0x7240eb81d88393) (w 0x11dc234868902c2 0xcf42068415095e 0x1c6c26681c70116 0x4140f081c7090e))) (q (q (w 0x11ac27a84cd007a 0x2de1df8581016e 0x12e42434105872e 0xf4082807f0393) (w 0xefa03fc3bf099a 0x1fe235807f0d62 0x42c00d80e90169 0x12412a81d7821e)) (q (w 0x11ac15082a300c2 0x133401e830d044a 0x7520f0c07f016e 0x3b412b41c98392) (w 0x86c0e481d70396 0xa0c28a81e108d6 0x133401e830d044a 0xbaa03fc07f016e))))) (q (q (q (q (w 0x2dc26685b50282 0x1fe141851500fe 0x86c0e4c0ed04b5 0x2dc141851500fe) (w 0x414235407f88d6 0x1fc0e38486820b 0x11ac082803d099a 0x3fc2cb4105877e)) (q (w 0x1bc05b84cd04da 0xaf41df807f020a 0xf6c1f0860e80ff 0x621c8000816f) (w 0xc8a082c44f00a5 0x72e17f81c7817e 0x3320dec1e90379 0xac0ce40cd8052))) (q (q (w 0x6660158198833b 0x33a0cdc02b0335 0xa406440cf8052 0x32e01480ca8193) (w 0x10a022c0270089 0x85c3474043804e 0x75e01282d883ab 0xe0201ac01f0069)) (q (w 0xafc16441e185ee 0x626011818884ab 0x1a5212bc0410cc9 0xcf438342a1842e) (w 0x72e19a81ca8547 0x14a163c01f0889 0x114402942c9889a 0xb6625083fe80a7)))) (q (q (q (w 0x123a175c4a307fd 0x12dc16c43238936 0xcee258849285b3 0x11ea1c0c4b108c1) (w 0x12cc00043978966 0xe8e25284808003 0x75a029c49700a5 0x3a0ebc2f50582)) (q (w 0x131400742c1805a 0xfa6261800e877f 0x3a1ffc4e7001d 0x1304007443989b6) (w 0x1136269800e888b 0x3a227c4cf001d 0x13340074451898e 0x1196264800e88c3))) (q (q (w 0x3a234c4e1001d 0x1394007446b897a 0x11ee26b800e88ef 0x72a240c4df001d) (w 0x3cc00741cb8826 0x8f6105823c81e7 0xc72244c20b047d 0xd6c233448f880a)) (q (w 0x119e07686ec86b7 0x124e23583390899 0x153a103c057040d 0x144a24bc26504f2) (w 0x98e24b850d04c6 0x125e23783230649 0x72c143837f0859 0x16aa24dc6ef0dfe)))))))) (q (q (q (q (q (q (q (w 0x8b224ec52904ca 0x11da250c219012e 0x9842d544a3842e 0x2a404b8468894b) (w 0xaf410186a88957 0xb241d181d6895b 0x78419d845c8747 0x72c0188113025a)) (q (w 0x116419180d501a6 0xcee05f833508de 0x8aa22ec4230c49 0x1c05944b18426) (w 0x1bbc22a44b3801a 0x12de094851e88ab 0x169a25cc3850859 0xa6422d44c184c2))) (q (q (w 0x822262c2bd056e 0x2d202bc05f00ae 0x5e411940b580ee 0x145e2118546899f) (w 0x161e2b184250c29 0xc4a07dc0fb0621 0x8b2179c31105e6 0x7c06b45cf8426)) (q (w 0x2a4235401f8042 0x2a43344639812e 0x1592333c0970ccb 0x102c36c468f881a) (w 0x1a661a286bc8d2b 0x91a352c29b0491 0x1882354c2130536 0x117421186b187c2)))) (q (q (q (w 0x1afe183840688bb 0x145a361c29b0d81 0x1364178445d88ba 0xeda26cc5df0b8e) (w 0x86423245178752 0x25c054847a8b8f 0x85c24045df8a3e 0x12c362c2310432)) (q (w 0x1574307810f02f6 0x85c11846d18a4a 0x99c13685688da7 0x1bb60bd822a8db3) (w 0x8cc10c82170cc9 0x99c2dd46658456 0x17ec37886168e0b 0x5ec1de47078ba6))) (q (q (w 0x2a404b844e8e33 0x168c378859a8e37 0x11741f087048e47 0x1c9e04086788e0b) (w 0x19e42fd83450e05 0x18ec13886d10102 0x103420a86070952 0x13141dd858f058a)) (q (w 0x174c26f81c302f6 0x185e30786170752 0xcf430b826f0ab9 0xf841e983e507b6) (w 0x11741f087050a06 0x15da30bc3e10bde 0x117430b83e104da 0xc2c10c840688bb))))) (q (q (q (q (w 0xf8422e85a68c2f 0x1b4619a872a88bb 0x1c0e10c821708d1 0x662382c17d077d) (w 0x864116472983da 0x5e40b386690cce 0x159c2a785130cca 0x1cae13b827b04fa)) (q (w 0x322396c3690d39 0x9d42df472f8232 0x110622082288e63 0x1ba2351c21b0d45) (w 0x88c08d473382da 0x1b5e11086d68237 0x110239ac11b08ee 0x10aa220c0110026))) (q (q (w 0x1caa0f5c1eb03da 0x99c2b3472b84ce 0x108a39cc2770e6f 0x5d4119473b86ea) (w 0x1cfe20283188e7b 0x1d062cd83df0b4d 0x16823a1c3a9078d 0x7bc1fa47458cd6)) (q (w 0x1d1e1c2842d0852 0x112e120844b01a9 0xaf23a4c3730845 0x1d3609f874b840a) (w 0xc5a3a7c09f0459 0xbfc19043178602 0x1d460b6822a8643 0x6c2241c4830911)))) (q (q (q (w 0x200dc0150036 0x354000c0830112 0x85c10c86688913 0x324091842c8ea7) (w 0xe24193832d0612 0x48e0d080d48193 0x11c406b81110dfd 0x10b206bc0bf0886)) (q (w 0x7f435382b7023a 0x6c3a9411d840a 0x169a3aac2330456 0xb3c2cd47578862) (w 0x1d662d483df0776 0xadc15a868d03c5 0x4ec15e468d8536 0x1d761b284228eb7))) (q (q (w 0x1d5c2d5475f8da2 0x1d162d484150e8a 0x159c28981750cc9 0x16a2332c281050a) (w 0x7fc0d647418e82 0x1823b0c1710eaf 0x1fc0248763825e 0x165c2d484cb0d5e)) (q (w 0x159c3a986f88997 0x62c0e081d30996 0xea43ac8761031e 0x5c4370859d03fe) (w 0x14cc2cb86650a9e 0xf3c2d2874107c2 0x1cac2d483d50b46 0xf5439144cb8b4e)))))) (q (q (q (q (q (w 0x165a391c5a907be 0xf542d347418eae 0x5c43b0c5a30eaf 0x144a3a0c5a90e82) (w 0x1d962a7827f0e92 0x1d0626585ab0e82 0x1d9e2d481750ec1 0x1d063a085670eaa)) (q (w 0x1d4c00e83bb0ec1 0x1d9c119822b0806 0x1d5c2d447558b52 0xedc1f587648eaf) (w 0x4fc38e43b78752 0xacc13f8513025e 0xedc0b881a70a9e 0x8f414387570b46))) (q (q (w 0x6442bf87550ace 0x19043a08181031e 0x132c2d58745094e 0xf842d341a78b2e) (w 0x169a3a0c5a9076f 0x14cc0d385a5079e 0x167a0d3c5a90e82 0x199c33c818b0de2)) (q (w 0x16743a982310102 0x1b843ac8263058a 0x166c0ba86930776 0xf3c2d283a907be) (w 0x5c428b46678b52 0x199c2b386ab07d6 0x16a42d383cf0b4a 0xfac1db853287d7)))) (q (q (q (w 0x1d14254863b0b52 0x1d840d384cb0b56 0x64429941a78b52 0x169c2d483e10e46) (w 0x10342d2859f0afe 0x16a40d384090816 0x4fe09f8762834f 0xede1f9829d0855)) (q (w 0xa5c03080c50499 0x107a102c20503fa 0x48c12043eb8e02 0xc2c03b83628247) (w 0xb04014863c80ef 0x19fa185c00f089a 0xa0c398441f82d6 0x6b403581b0889b))) (q (q (w 0x132e10e82c080d7 0x32a2d2c3670da1 0x5cc119411f823e 0x85c341463d8152) (w 0x1ee03d811e8ccf 0x47e136826f0a95 0x47c2bd82690ac1 0xa4015824a823f)) (q (w 0x11e02381068497 0x932065c21f0195 0x4fa33fc0290056 0x1a0e15e82b5053a) (w 0x141c277827709e9 0x1aae074810c8d27 0xeec0ef83a90339 0x5400d801d036a))))) (q (q (q (q (w 0x7f409f4015800e 0x6c2380c2b5056e 0xb72022c06b008a 0x19141dd406b805a) (w 0xa5a16ec3a507f6 0x91a14bc7010e9a 0x1d0a147c28f0436 0x18f41ff43a58322)) (q (w 0x7821fdc4a10cce 0xc6a21fc43f0932 0x1b402144998596 0x52409e87108087) (w 0x9cc2c386288c7b 0x8543a9458784ee 0x18e604f86388c8b 0x1a52388c0ad0e35))) (q (q (w 0x9bc33246958666 0xe601c84488ccb 0x18c2047c08f0881 0x102c18744418826) (w 0x16602c83f4861f 0x432224c0ed06c5 0xd1c1ce463181da 0xedc0cc471b8712)) (q (w 0xf241e183ad0d0e 0x1c8e0dc81d28793 0xfae31d84b507d5 0x8c22e3c2170b8d) (w 0xb44247473182d6 0x1d160db81d28e83 0x9623a9c29104b9 0x1a6c35d4755852a)))) (q (q (q (w 0x85411646bb81da 0x2c00386ba8eaf 0x1d6610586fe8d77 0xc923b0c2770b01) (w 0x1d8e19a82ff017e 0x16c221ac4350b81 0x77c1044765807a 0x8ea104c1d302be)) (q (w 0x8ca11dc24307ee 0x10d43114243813e 0x45608a80d287ef 0x10d63a682930e01) (w 0x173a1f7c3ef0841 0x5b41194767815a 0x1dae0bd870c8ed3 0x3a3b6c0a30465))) (q (q (w 0x5ac0be876f860a 0x3e607c80fa8ee3 0x76207dc04b0219 0x5cc3b641018202) (w 0x175437886108edb 0xb4a378c6190bfa 0xc1c22440198032 0xd0c31642d386da)) (q (w 0x1dce38786288687 0x14a43bac2770a29 0xa940e44777889a 0xa042a847798436) (w 0x162a3bdc69f0b7e 0x1df6298858f07ae 0x18a23bfc38f0859 0x1c523c0c5630502))))))) (q (q (q (q (q (q (w 0x1d2429547838442 0x160420985b28f0b 0x1d863b085928f0f 0x12e21a1c3010685) (w 0xe3c1934789850e 0x10a402c82aa8f17 0x16601683890d82 0x1e361d481710775)) (q (w 0x1e3e30683790a55 0x1e462f583790a35 0x12e2346c68d0d0d 0xb41954793854a) (w 0x1e3c2c3432b8052 0x189c13a83db0b0f 0x1e5e1f086228f2b 0x17042a487950ee5))) (q (q (w 0xf941f085d28f2b 0x137626e86088f33 0x14fa3cdc2610a65 0x86c203479d89ba) (w 0x1e8613b860a8f3f 0x15642d0808d0849 0x1624046c27304c2 0xf6c30147a3881a)) (q (w 0x16d43d0853f0f46 0x149a3d0c7950c12 0x1e843d1c2750d6a 0x9dc31247a58b7a) (w 0x1e962de87a50f4f 0x13023d4c40b0bf5 0x10342c786c1054a 0xf843ca840b0bf6)))) (q (q (q (w 0x16ba260c7a10f4a 0x192c16d87ab87ca 0xe2420485b90682 0x14523d6c40b0b66) (w 0xa942cb826b0d6a 0xe242068581085a 0xaaa3d7c40b0b66 0xa41cc842d05f2)) (q (w 0x16e416d8345065a 0xe2420685810812 0x16fc01e840b0b66 0x16e63d685b10f5e) (w 0x1eaa35cc21b0d71 0x1e843ca84c10b72 0x9dc2a344c18f4a 0x1b04152879a8b73))) (q (q (w 0x14f420685310a6a 0x13043d087950816 0xf7c2a144c18f4a 0x1aec23447958a6e) (w 0xdcc13f85268f37 0x1e8621186730abe 0x17dc2c4829b0efd 0x1824206840b0982)) (q (w 0xf6c2e847a58c1a 0xa6c2c845d187ca 0x1eae30c86c10822 0x158a3d0c7a10c49) (w 0x1ad4295827f0ce6 0xa6c25c47ad8c52 0x17fa3d8c4570f5f 0x3d23d9c5930d86))))) (q (q (q (q (w 0xc1c35f836300fa 0xa542c683a906d6 0xe24360829b053e 0x103420486b50f62) (w 0x1eb4206840b0f66 0xf6c30a47a18f42 0x1e943d087ad8c4e 0x1ebc2c847b38982)) (q (w 0xb6c06447af8826 0x175420883450c32 0x1b0414d83dd0b22 0x34430887af0bfa) (w 0xd141d040c98f42 0x191c030858305f2 0xa742c584c907ba 0xe24360829b053e))) (q (q (w 0x1ecc064840d0f62 0x3263d284c10f42 0xc04203821b093d 0x180437a83a90b2a) (w 0x117224fc6270816 0x1654068846707f2 0x32424f85f5007a 0x1e940a18627055e)) (q (w 0x324141852b0982 0xa74323872c88cf 0xcae1a0832b0d82 0x127e14a826d0b51) (w 0x119c06485838972 0xcaa2c5c4c10f4a 0xa6c22b85850602 0x1e86206832b8972)))) (q (q (q (w 0xae4122845b0aad 0x50c22e821b0502 0x1ea428e838d0862 0x344360842d08ae) (w 0x1e84141830d0816 0x13043d284670b16 0x10c42c747a98192 0xa74264864708ba)) (q (w 0xc343d4829b052a 0x119c06480d10f42 0x162c20684c10f4a 0x1e8401e832a8f43) (w 0x1e9423380c9055e 0xcae2c5840d0982 0x1e9425c84678f5a 0x1a641ee85d48b17))) (q (q (w 0x164432384130bfa 0x1df21eec61109c2 0xa6c14e83dd081a 0x1e94233832b0b16) (w 0xda42c2432b8982 0x103401e84b90536 0x324233832b0b06 0x32626082af0f4a)) (q (w 0x14c414d84b90f49 0x3242a28549081a 0x87c26540c98982 0x96c03d824e843f) (w 0x9842cf82a50436 0x64410f87428657 0xa9410d824e87bb 0x13063bc85a088cf)))))) (q (q (q (q (q (w 0x115c2fc81910655 0x1862195c40b0812 0x17e2207c5fd081e 0x103e20784090816) (w 0x98429387790b51 0xcac2d944cb84ea 0x9ac28a432b8816 0x130428f45838b2e)) (q (w 0x16242da827504c2 0x1306304840d0c1a 0xa6c12680290d19 0x183406485890322) (w 0x18142608609081a 0x121a2c5c6090812 0x16b407f81410092 0x984295878f0ac6))) (q (q (w 0x139c2e0827504e6 0x132e26585bc890f 0x160c13a82610a25 0xcac36082a50d6a) (w 0x32406884870996 0x12942df44878b16 0x1b6413b8596894b 0x1b02252c225094a)) (q (w 0x132c19584a5054a 0x32406884870ee6 0x1e8c2de432b8b16 0x9d435a8510890f) (w 0x162c243840d0b02 0x1e9c2de44878656 0xcac2438761081a 0x91c1c680ca8657)))) (q (q (q (w 0x64414d86db049a 0x17f420985910197 0x157c0ff83b2890f 0x132e13682810b52) (w 0x16a435a826b0a4d 0x160e31386c1052a 0x132c14181430a4d 0x34424385830c4a)) (q (w 0xcac2c586270192 0x121c3d5840e890f 0x121e195858b0c4e 0x139c13582970a55) (w 0x1bd40c8828f0b5a 0x121c19580c90b2a 0x32e0658456852f 0x15fc35a826b0a21))) (q (q (w 0xe2436d86c1052a 0xa540ff86328997 0xa0c2bf854d0a22 0x132c2c9826d0502) (w 0x34406583890db6 0xa5c243840d0192 0x1632064c32b0b16 0xa5c064840f0d86)) (q (w 0xcac2438409081a 0x19c407f40c98b16 0xa5e35084f48197 0xcae13a874909d1) (w 0x1182243c0c909f9 0x1ad429544cb8122 0x1704306877304ea 0xa5e06482968b07))))) (q (q (q (q (w 0x63612582ab0319 0x9842af80cb0b51 0x1e6a065c4e104e6 0x157c2d4809d0122) (w 0xdcc13982610196 0x32428282750a4e 0xca2065c5bd0f4e 0xe241a382ab860e)) (q (w 0xe2402c832c8b17 0xf1202cc0c7068e 0x634030840307e6 0x5c4348418d8322) (w 0x4d41b5871a8bf3 0xe24270842907e6 0x17f433186088c67 0x160c06585910826))) (q (q (w 0xdb414185268c8f 0x191c1f981350e36 0x1824319862509c2 0x104430c84130bfa) (w 0x32428280cb0b22 0x18cc30440cb8b06 0x160e2c884130bfa 0x32c270868d0c4d)) (q (w 0x32428286270b06 0x18ce1c783288b07 0x1822102c1910409 0x189c24f86270972) (w 0x127e2c186250196 0x66c1c986eb00c1 0x93410e842d03d6 0x164414d80c70492)))) (q (q (q (w 0x103c30c84110c4e 0x32c2708505093e 0x9d42c340cb8192 0xb4436f419b8762) (w 0x17040cd877283d7 0x8760c8824c8337 0x66c06583d50c29 0x13142b1419b8c46)) (q (w 0x1a8c2d684e704d2 0x16542058601018e 0x66c06580c90a12 0x142431e860c8337) (w 0xa5a0cdc19b0192 0xa5e06484f50656 0x66a195c6b30195 0x4e406f4393811a))) (q (q (w 0xde07f809d006e 0x1dec27282a50e6a 0xe4c07fc4a50eee 0xcac063819b04ee) (w 0xdcc2124393852e 0x9cc3b085110a9a 0xe4c2c4442584ea 0xe4e2da80cb081a)) (q (w 0x127e13a83db0a41 0x91408d803708f5 0x1684152821b0d76 0x9cc130849f0ab2) (w 0x1624063819b0196 0xe4c14b80cb081a 0x9dc07f40378656 0xde01b85b481ff))))))))) (q (q (q (q (q (q (q (q (w 0x102c22b87930b3d 0xa941ca8422848b 0xe4e360826104ea 0x14441b981350739) (w 0x10a41f983930992 0x9d413082450712 0x4d60cd80cb081a 0x17fa1c9c297006e)) (q (w 0xe56065840b04ee 0x3fe3b080c701fd 0x127e21984370c41 0x10341c980ff0729) (w 0x3fe14b80cb0336 0x16041c480c70555 0xa5c01b80ff0b66 0x32c0cd840d0816))) (q (q (w 0x32c1308244806f 0x66c20585b30656 0x23421240ff8196 0x1744065840d0336) (w 0xdc24383490196 0x1de43b0408d81fe 0x103404684a50eee 0x2362da819b0196)) (q (w 0x1b04152826109e5 0xd1c27a84f1048b 0x32401b80ff011a 0xde065819b081a) (w 0x23614d867f0d19 0xdc065840d0b12 0x741dd42978336 0xdc046819a803b)))) (q (q (q (w 0x5241b5839c8557 0x115c2788389068e 0x32c20680c90556 0xcae01b819b052e) (w 0x1af401e872d0b09 0x13c42c983470292 0x32c20680c908ae 0xdc0cd8297055e)) (q (w 0xf7201bc2ab0656 0xe620181910072 0x4cc15d82050a7d 0x130414d83b70cfe) (w 0xf60cd8037090e 0xb6c099c38f0dc5 0xf42c442058692 0x162a01ec0cb081a))) (q (q (w 0x324275853d018e 0xdc0cd80cb0816 0x3140c64297807a 0xa6c10e86eb0cfe) (w 0x102c06484fb01fe 0x31614b819b0196 0xf406282450335 0x1b6c06484f50192)) (q (w 0x66c01e80c50712 0x31c1a3872481ff 0x644062838901fe 0x31601e819b052e) (w 0xf41a381350ec1 0x160422b80c909e2 0x31e065840d018a 0x5241d0874b05f5))))) (q (q (q (q (w 0xe241a38205018e 0x31422b84f10a62 0x3240cd8037007a 0x181201bc0cb081a) (w 0x1bd4280858d00b2 0x10242068037081e 0x112201bc0c90196 0x274227403d8606)) (q (w 0x27423b40598122 0x28c23440c58122 0x12942bd40c78126 0x16e429740c98e72) (w 0x15ec13d854a8197 0x28402c40ff8d3e 0x9438f84d080b3 0xbd41d140218042))) (q (q (w 0x63604e8450826b 0x24074841b00c1 0x81639084148337 0x5cc23d421d8d2a) (w 0x9c070424582c6 0xf0c0a7872881c3 0x274265414f878e 0x3ee04e80fa852f)) (q (w 0x11a2155c1790461 0x1d3a15dc16b02fa 0x88c321432b842a 0xd2605184ce868f) (w 0xe4e2b082670a9d 0x1c8a1cac2c50e4d 0x5340c443a383f2 0x3b41b980fa8313)))) (q (q (q (w 0xdce0b6824281f7 0x11ea1e1c7570e55 0x24c11743dd8cee 0x91411944098432) (w 0x106e3b486cc881f 0x9f420d809f0a3d 0x11fc0eb441b8c16 0x1dc418d44258e3e)) (q (w 0x8ca18dc2cb0dc2 0x13da243c0a302fa 0xb0c15f85c303ca 0xb0e1cb8254857f) (w 0xfa21cbc2130ea1 0x14b435d80970152 0x58c24044c18a16 0x115406a44c582e6))) (q (q (w 0x1aec31c44558e3e 0x149c35d84aa8997 0x5ac36a44ab8abe 0x3dc35d85de899f) (w 0x5e40b383e889ef 0x5cc1df45018a5a 0x1406280816d02c6 0x142617f83330621)) (q (w 0x14f60b5817d0901 0x754063c0c70459 0x58e0b184768b07 0x6322c3c36104bd) (w 0x12434b418d8122 0xdb435581090b17 0x4222c6c00901d2 0x42a2cac0e906da)))))) (q (q (q (q (q (w 0x130438645b98c6a 0x17042c685008b83 0x101a260c2150982 0x5e438645878b0e) (w 0x17060a086968b1b 0x131c228869b0c85 0x16a4255876a8b87 0x174613e85790abe)) (q (w 0x1052300c2150391 0x1ccc2864619867a 0x7dc158432b8656 0x21c069412b8256) (w 0x84c2e341298252 0x32615780c883ef 0x8f20c6c09f0319 0x9409a423d806e))) (q (q (w 0x4d60cf845c804b 0x5222ec0370905 0x854376401582ee 0x7600e86488907) (w 0x1c322e3c1b702bd 0xd94368463d82da 0x5760ae83ae8c87 0x58a1d7c3450919)) (q (w 0x5f4117416382e6 0x1dac27641738146 0x1236133827b09e6 0x1c42323c6bb0e21) (w 0x1926119822b042e 0x101a331c0af0889 0x72429346718442 0x9dc13d85d08cff)))) (q (q (q (w 0x26c23445d184ce 0x854229468d815e 0x24001846a8d23 0x170607485c08d2b) (w 0x15ba34cc2750af5 0x13ca2bac57505b6 0x99c27484ed0996 0x1a4c246827d04f6)) (q (w 0x1b3a246c2af0a0e 0x1a621c9c39304f6 0x79c2dc44cb84fa 0x170c0e4825f0096) (w 0x1aec2638401080a 0x162c2ca440181da 0x85400480970d56 0x3c607880608b17))) (q (q (w 0x101a10ec40b0439 0xd7c216459586c2 0x170e10a867e8b73 0xbc233fc1c90a55) (w 0x170a178c5c509a2 0xa1c0e444d1850e 0x18c07845c5842a 0x1344001821d087e)) (q (w 0x12fc146828b088a 0x147405f83350dae 0x147c12c81b90d82 0x85412d827b0a1a) (w 0x3c613e85c5050e 0x12542e181e10439 0x3bc0308063020a 0xcd405f80f10012))))) (q (q (q (q (w 0x147c0dc86c10a3a 0xa342e284bf0a1a 0x96c13d827d0516 0x3be10a828704b2) (w 0x147c360807b0d71 0x34407786010a22 0x854143825b04fa 0x9f410a82870cfe)) (q (w 0x3be206841480f7 0x96a078c0a90555 0x101a082c2150b72 0xa1c08241e186ba) (w 0x1ee03d82af07ee 0x41620582050641 0x1ec300827d0a31 0xbc203dc72b050e))) (q (q (w 0x9dc2b842058bb6 0x4460888114843b 0x9dc03d87890ae1 0x15f4157870e822b) (w 0xfd203dc11500f6 0x1b9c211411583d2 0xea42fc85308517 0x163c31783e10c56)) (q (w 0xaae3358608851b 0xa1c03d84b90c15 0x18a2178c2870516 0xbc403d83218cd6) (w 0x1e1203dc2f10c1a 0x1ad430642f184ca 0xb4e1c482d286bb 0x1aec07884a108c9)))) (q (q (q (w 0xfde2a68511042a 0x10fe074836d0b15 0x105407780370ac9 0xe461c8842c88cb) (w 0xc2a24ac4370c31 0xc2e00480030016 0x16921d7c3af0bad 0xf041fa44a1810e)) (q (w 0x9f425583c287eb 0xf0e13385a904f6 0x12ae28584c10a59 0x18ca1e1c3c30c49) (w 0x100422444bf860e 0x15c4200c38506da 0x132c28780ff0192 0xaac31283c304ee))) (q (q (w 0x19ac3a4851e8557 0xefa260c2750893 0xc00584e504f6 0x18d434e44d18012) (w 0x9ec2ab4519854e 0x9ec2c9451d8bfe 0xdfc28e81cb07ee 0x14641a982f9073e)) (q (w 0x115c30c84a70dde 0xa9c15286350d8e 0xc3406881c909a2 0x1ccc10a80f70556) (w 0xdb4155849f05a6 0x9640f4842e86a7 0x9ec28041e9854e 0x161a0b1c19f02c6))))))) (q (q (q (q (q (q (w 0x3c115815102a6 0x134410a80a9012e 0xf6c26d41538eae 0xaac0e184ab0906) (w 0x1aec078843f001e 0x85407b835302a6 0x434033810881e3 0x8b427b86cc821b)) (q (w 0x3fa078c0f1042a 0x3c42b880f10802 0x1d6416985fe81e3 0x18620a9c4a70c82) (w 0x1ec3b08153093e 0x9dc15780370556 0x9dc305877901e2 0xebc30d40f181e2))) (q (q (w 0x18840a9c3cf07be 0x8fc2ff80b90712 0x3bc25386410dfe 0xaac206833d00f6) (w 0x1cac2d58593041e 0x182c155849f01e2 0x69a169c0f10e56 0x99c07882ab067a)) (q (w 0xb4c1cb8392834f 0x151a078c0f10192 0xaac07882d38d62 0xf5429240f1834e) (w 0x142c1f08524834f 0x9f413d850d0e66 0xd4e13e850f0556 0x3c415787770c42)))) (q (q (q (w 0x17fc1c48152875f 0x110c09480b9017e 0xcf41d78495095e 0x14a41558593081a) (w 0xabc078877706a6 0xabc3bb83530c16 0xe5c2bd415381e2 0x9e42b0815305a6)) (q (w 0x1ddc15583530a52 0x144a0a9c2af01e2 0x54c24e827d04ce 0x4421e40f181e2) (w 0xafc05e80bb029a 0x1174151823d0d12 0x3442ee85710116 0xcf400f807b061a))) (q (q (w 0x2ee3a480f0803f 0xe2a0a6c66b01e1 0x53430341538c7e 0x9e40fa8152847b) (w 0x54e03d8559086e 0xb6c0d781590339 0x12fc0f4832f06aa 0x17dc1c786bf060e)) (q (w 0x36405c80bf005e 0x5b425784430252 0x147c2c4853f01de 0xf8421b8215061a) (w 0x54c3ab8081067a 0xaac05d814d047a 0xa32017c1f101a2 0xac4239865901de))))) (q (q (q (q (w 0x8f421b8153005e 0xaac19e807b029a 0x1492017c0bb01e2 0xbc2bb80d984ea) (w 0x7c28841298176 0x110c32684a70c82 0x7cc09584a90c76 0x119425784750562)) (q (w 0x7e21b807b067a 0x4a400f82750ae1 0x2ec155802f029a 0x7c33584b6803f) (w 0xa2a00fc0f10176 0x7e078801f054a 0x19ac2d082650a3d 0x7e00f80bb01e2))) (q (q (w 0xffc0bc80a90e19 0x158c30686bb087e 0x18a2017c01f04f6 0x183400f802f0d6a) (w 0x9f4190402f803e 0x183400f802f0a56 0xbc4314402f803e 0x7c01785ad04ce)) (q (w 0xabc1ae8772805f 0xbc2be82750a56 0x9dc2bc401f803e 0x18c2017c6250786) (w 0x196c280407b86e2 0x17cc13d85548177 0x1c5c28040f1803e 0x1bfa094c0ad0d22)))) (q (q (q (w 0x4a2095c20f0512 0x114c1bb81630b82 0x9ec13e82150a1a 0x3fc078839309a2) (w 0x42408686968253 0xddc348816301d2 0x9e410a8529015a 0x158427280f10726)) (q (w 0x1b2c078c0ff0252 0x91a078c0f10c16 0xd3407241298426 0x5f4160414d814e) (w 0x165a0a9c6e102d6 0x16fc2a8815984de 0xa407041638726 0x5fc04980dc81c3))) (q (q (w 0x16002800d0182 0x30609f81b90ea5 0x18b429181650edd 0x9020bfc3a90dc2) (w 0x11fa0cec2eb08e2 0x940eb80310912 0x60c0c38185022e 0x110c32082410dfe)) (q (w 0x1bbc19281cb095e 0x9605f82ff094e 0xc61d381870339 0x139208bc1a10311) (w 0x62626684c704ee 0x1cba0cec35f04b9 0xa4a06dc0db00ea 0x51615e82b5028a)))))) (q (q (q (q (q (w 0x14c16b8463022d 0x48c0088065058e 0x354069811103ba 0x1d64120871f0452) (w 0x1904377864d0886 0x82c01b84850916 0x1832029c0bf0116 0x48e19386e5071e)) (q (w 0x11820d0c0410361 0x43c084804b01d2 0x1dec35d82970d76 0xccc08241b1894a) (w 0x18743a38604820b 0x75e1b385088397 0x720f4c0af0465 0x76119822b0806))) (q (q (w 0x34c08881130881 0x110c25386ef0c82 0x1d5205ec0bd095e 0x28c1184111842a) (w 0xadc10182928227 0x1040da41f1857a 0x7ce0b783a2836b 0x97412d815b0379)) (q (w 0x56e215842d06be 0xa438e846709cd 0x17402d80550056 0xd0423d402b8992) (w 0xc01480090cba 0x137a0fac02d0016 0x7dc12542298862 0xaa0fbc4c90006)))) (q (q (q (w 0x13940fb84c704da 0x8f613584448457 0x8aa123c65d0925 0x7dc263823d0e92) (w 0xac00580030012 0x24001847a8057 0xf5426f41f78016 0x1cec0fb422b89b6)) (q (w 0xcb41c484e68497 0x113c19984d309ae 0xa4004824b04bb 0xcc4016800b0006) (w 0xa4004825c8497 0xcc4016800b0006 0xa261f084de84bb 0x37c02c82830889))) (q (q (w 0xc01480090292 0x139419880270016 0x62412e830d0496 0x38202cc24b098e) (w 0xcc412e8059014e 0xc0148009048e 0x974198802d0016 0x2c001800908f6)) (q (w 0xa40c680dc805b 0x16609d80270016 0xc4406fc75d09c9 0x21c254863b0942) (w 0xb4015840d0c32 0x75c06f40e185fe 0x20417f802d0622 0x524013802901ba))))) (q (q (q (q (w 0x37e07084bd03ee 0x38601680ef0055 0x137c23e83d504a9 0x194009812d08be) (w 0xbcc06980d505c2 0x110c15780bd0626 0xc94254863b095e 0xbfc016840d017e)) (q (w 0xac07084a70dde 0x2f614484c28027 0x20405e873d0455 0x111402c86950026) (w 0x24254863b01be 0x38400582250006 0x16613e84448027 0x111431c813d01b9))) (q (q (w 0x7dc013802904fa 0x4c230801f097a 0x4e00580090006 0x1394014c66b03ed) (w 0xe2418540138026 0x2c001800907fe 0x4e00981f709a6 0x16c00981f50cd9)) (q (w 0x1a0205ec05500ba 0x1c7432282950b72 0xc02e805b00aa 0x3760a4814c81ab) (w 0x37434a87890dfd 0x17402d80130cda 0x2c01381f700aa 0x83c07084a70c82)))) (q (q (q (w 0x35405e84d30056 0x19b2013c4cd09ce 0x15402e805b0dfa 0x1394005800900b2) (w 0x4ac00186450e76 0x2f426984a70c82 0x9c015840d082a 0x17402d80130cda)) (q (w 0x9e01681f700aa 0x29c0fb834d0cf5 0x4c3368027097a 0xda402a805d00b6) (w 0x16c009866d03ee 0x1392009c05500ba 0x24334826d0d6a 0x131c0fb800b0006))) (q (q (w 0x24334823d0026 0x4c263800b0006 0xae14a82b6804f 0x50c013800b07fe) (w 0x2400181f7099a 0xa0c33584e4804f 0xc0048027088a 0x4c26381f70016)) (q (w 0x2c13a8444804f 0x131c01380030012 0x1ad40c440038026 0x4c0138003055e) (w 0x8a4272400383ee 0x10aa001c0030052 0xea40e54009852a 0x4e1e381ca8017)))))))) (q (q (q (q (q (q (q (w 0x72a013c3c50395 0x6440e540298796 0x1561d681ca805b 0x72a02cc3f30395) (w 0x6540e5405b85b6 0x2f60c581ca80bb 0x72a06ac18f0395 0x64c0e540dd832e)) (q (w 0x38637081ca81bf 0x72a077c7150395 0x145c0e5412d8772 0x6261db81ca829b) (w 0x72a0c5c7430395 0x1e0c0e5418d8792 0x6463c681ca831f 0x72a01cc0390395))) (q (q (w 0x53c0e541938caa 0x65618d81ca829f 0x72a0cbc3a50395 0x54c0e541f58df6) (w 0x5fe0bf81ca82a7 0x57208ac3c10229 0xf043a3415d8782 0xe00184e08397)) (q (w 0x10cc20a400f801e 0xa5425c860683ef 0xc03042298b76 0x8ae001869680c3) (w 0x1a9a0f1c00303c5 0xc363423d8006 0x92e001835a848f 0x116a12ec0030d35)))) (q (q (q (w 0xc07942898006 0xa3600184ac81e7 0x47209fc003027d 0xc380411d8006) (w 0xa5e00186828527 0x10d2151c0030d09 0xc32842ab8006 0x6560018194857f)) (q (w 0x3020a2c0030289 0xc32940c18006 0x5fe001817e8583 0x169a001c00303e1) (w 0x1aec2ae41f18452 0xb1e14182810a4a 0x28c169c6770901 0x16c3b185fa85af))) (q (q (w 0xb1c2d342db85aa 0x1bc03042c784da 0x77e15b81df0232 0xa5e1578675052d) (w 0x182a0adc29502b5 0x19cc2ac42e186de 0x14c3af42eb84d2 0xc2e11e842c85e3)) (q (w 0x1682189c3e10c11 0x1d6c28f826b028a 0x183414f8390828b 0x1a1a0a2c1450546) (w 0x51429f431b87ea 0xb20a2c4fd09ba 0x1b6c092824d0636 0x7f415182990c1a))))) (q (q (q (q (w 0x496306829b056a 0x17743bf82f10bed 0x7f619e808b09aa 0x168417583d50c05) (w 0x162430681fd052a 0x17ac3058607024a 0x4963ce8609028a 0x182a0a2c3130a7d)) (q (w 0x16d413a851f0e92 0x182092c2e1024a 0x18320fec23d0722 0x9140f4424d811a) (w 0x912170c65b08f6 0x15c411682330432 0x540594245824a 0xf5430186f90432))) (q (q (w 0xb8412285df01ee 0x93409285710cce 0x15c405183dc802b 0x54303424d824a) (w 0x15c43338245049a 0xdbc2f54015824a 0x542da860b003e 0x934207401589fa)) (q (w 0x4942b886670cee 0x84c0b94015802a 0x11d407c82b0824b 0x3e6254863b095e) (w 0xfba089c1790225 0xf8429f41738386 0x563048607002a 0x652122c27d0a3d)))) (q (q (q (w 0x6f20a9c1530136 0xad42158151038a 0x54637482950222 0x6f600a82850ab1) (w 0x1b342d082ab0b69 0x156400a841904de 0x181c0a281bd0a3e 0x3c620c80f0837b)) (q (w 0x520e2c2670b41 0x9dc00a4245848a 0x15c434881c4849b 0x5400f85eb049a) (w 0x5b410e41c5848a 0x7160de8015038a 0x71427e84190835 0x9342b841c5802a))) (q (q (w 0x8ac08441c5838a 0x8f4306410d821a 0x40c3a2421d8092 0x8740e9422b827e) (w 0x3dc2ef822b0566 0x16d40ff816d0ed2 0x15c210ec1bd038a 0x4fc15e422b84da)) (q (w 0x16d40de81ff03ce 0x87411541e7838a 0x16d4149801503ce 0x7cc23d41e7838a) (w 0x4fc06080e901fa 0x168415e81bd0d76 0x7142da81ff03ce 0xa5430640c1837a)))))) (q (q (q (q (q (w 0x16d40de81ff056a 0x9c42d040fd838a 0x30428f801501fa 0x8040fc8060802b) (w 0x181c00a81448183 0xa2414882b4802b 0x3f6001812f027e 0x672097c2d50025)) (q (w 0x2bc2c64115822a 0xef41b284ba828b 0x67620182d1091e 0x6f600a81cb0bcd) (w 0x17820e2c66b0029 0x4a0e5c5e307be 0xdac00a41e780b6 0x7e61a5801483e7))) (q (q (w 0x520a1c1430029 0xd3400a421d86ea 0x9161bc80148457 0x520a0c1410029) (w 0xddc00a413d827a 0xa461c48014849b 0x52158c3850029 0xe3400a42b3870e)) (q (w 0xbae17c801485c3 0x52178c3510029 0xd0400a42f9868a 0x5260a480148627) (w 0x5218dc3690029 0xe0c00a432186da 0x4de09b8014864b 0x52098c1310029)))) (q (q (q (w 0x51c00a414b8296 0xcb61cc8014828f 0x52197c39d0029 0xe6c00a4341873e) (w 0x561d08014868b 0xf21a5c21d0f21 0x1044018403d86e2 0x3c60cf80f08063)) (q (w 0x41617b82f50209 0xed20f7c1ef07e9 0xc6c0bf42f58016 0xf841ea853909b2) (w 0x6f42f185cb03f2 0x144027804d0396 0x10a17bc2ef05da 0xb9c0ba817d014e))) (q (q (w 0xb2c070819505d2 0x1782021c1f902a6 0x5d4204415385ee 0x41421885e0832b) (w 0x17642f181c50bca 0xbe4099410582a6 0xbb4082820500b6 0xbbc0268051009e)) (q (w 0x72c2e5404d8bce 0xbe4193404d809a 0x1360de804c809f 0x56175814b0029) (w 0x146276801f0aa1 0x13ca082c1b700c1 0x11ac35d813384ce 0x27c00f80a9012e))))) (q (q (q (q (w 0x14400f86b702a7 0x199c23041bd813e 0x72e0de80970152 0x15e02b806f0209) (w 0x1182037c2170d7d 0x15c0ec4105899e 0x1bfa02bc10303b6 0x160410782870676)) (q (w 0x37c2e341d98b2e 0x7640f0812700c2 0x15c2ca810b0092 0xfb4018832100aa) (w 0x1604066820f017e 0x13d407b80810962 0x14d410b8167013e 0x16fc20b82ff063e))) (q (q (w 0x1aec2cb85b70e92 0xc604b80a908c2 0x50403081b70411 0x90202bc1030262) (w 0x1e1c10780bf0676 0x57c0c084b10b02 0x15c2ca810b039e 0xc41d581050642)) (q (w 0x13d407b8081063e 0x165c10b8167013e 0x25c05484610d76 0x1bc23040318a6a) (w 0x15e2d980970152 0x5741b183ed0201 0x59c02b83ab00aa 0xc1c04b80a908c2)))) (q (q (q (w 0x108c2d983250642 0x6f40e580310642 0x81a018c09f00a2 0xf7c29b405780be) (w 0x1be02682c880bf 0x101a026c04d00a5 0x120c2b140538426 0x33613882850b5a)) (q (w 0x37e181831b0c59 0x108a080c0ed0219 0xfc0d741038696 0x5d412b8016820b) (w 0x99c2ce40178016 0x4dc0a58060821b 0x17b41eb85ee824f 0x576399853b02f6))) (q (q (w 0x9f40b3c1c50be5 0x191c28d81510b62 0x17d410a815d0462 0x57620c83ec82a3) (w 0x1820d7c14b0479 0x52e0a581370312 0x167413886490a35 0x59c0ae817b02a2)) (q (w 0x17cc0a8810c82bb 0x146a086c15d0842 0x6de0fd813f04e2 0x6dc0dec1af0569) (w 0x17cc08685b1051a 0x5740a8859d0842 0x4dc151410d8bea 0xa5409bc2b5056e))))))) (q (q (q (q (q (q (w 0x19dc243844e82a3 0x9ec2d8415d883e 0x4341428554836f 0x40a0b3c51b02ce) (w 0x56c2ce410381ee 0x17cc086855504de 0x15540db81670206 0x59c08185f3021a)) (q (w 0x4360a080608207 0x392081c1030be9 0xf5431141678292 0x71431441b78c4e) (w 0x71406686288397 0x6dc1fd852b0c2a 0x6de01b870a819b 0x14aa0e5c4190395))) (q (q (w 0xa0c3c085ad01fa 0xa3a07ec41904da 0x5e40f441d9805a 0x76e0ea865b088a) (w 0x18820bbc1770de5 0x2f40f341e184ee 0xdc4080405580aa 0xaa409c819a83d3)) (q (w 0x24408d8247054e 0x66c07d84808337 0x17bc00f85030c46 0x3642ae86bb06f6) (w 0x3660f082610b4e 0x36207dc22303d1 0xc1400740d984e6 0x51c36480608337)))) (q (q (q (w 0x37e0fc80de828f 0x3920f0c3250651 0x3a036c2fb00da 0x1ac01440c38186) (w 0xdf415181b28053 0xdbc2b041b38532 0x816126867a83d3 0xefa103c1c50ac1)) (q (w 0x154a104c65b015e 0xc6c18c426187ca 0xa660b58704851f 0x10b2164c2130c9d) (w 0xb40d942e78562 0x77e0ef82b48367 0x15742af83e10a59 0x58c19580fe85d3))) (q (q (w 0x154413e80510aa2 0x1432028c2e90832 0x153c11e82710e9a 0x120a8c151026e) (w 0x158a002c2a30352 0x146174805102a2 0xcba0a8c41d05b1 0xd5c2a541638636)) (q (w 0x15820d4c0a70142 0x19ea16cc2830846 0x8ac21185610352 0x55c1e8818a8353) (w 0x55e2af83ab080e 0x101c0c5c3d10015 0x157c0ab83bf00fa 0xac41b182df00d6))))) (q (q (q (q (w 0x1ae33d83130606 0x1aa03ec3d10abd 0x62c2af406b85a2 0x2c41bd811e82af) (w 0x9741df854f042e 0x1ac0ab840700f2 0x158c18182d10352 0x1e6005865e80d7)) (q (w 0x2641df83d1031d 0x157c181831d0156 0xeac33840b180d6 0xefc03e818e82af) (w 0x152a03ec09b015e 0x143418e807d05b2 0x1f603580b10606 0x1dc14c83d100f1))) (q (q (w 0x157c18182b1063a 0x1432035c42300d6 0x152c08f826b06f6 0x158c03e854f00d6) (w 0x1ac1ec855a80d7 0x2b4102406b8abe 0x152c028855503f2 0x9443a4826280f3)) (q (w 0x5fa03ec2670ac2 0x1442aa40b183f2 0x14342b182b1007a 0x158403e854f04fa) (w 0xc4c18c403d838a 0xbc40b3407d8602 0x1dfc00a823c823f 0x14320b3c2f90522)))) (q (q (q (w 0x1e6138826d00f2 0x158403c815b0a9d 0x158c01e8551038a 0x67c05d8232807b) (w 0x157c01e826080f3 0xc0418981e08177 0x199c10480788317 0xa0c2a580bb0a5a)) (q (w 0x81a03cc50d03d2 0x1e603c855500a2 0x1442aa824d00d5 0x1e401e85530ac2) (w 0xf43a48078807b 0x146098810c807b 0xadc15e829f0545 0x1e608e81bd00d7))) (q (q (w 0x2ee03581af0515 0xc2a086c1670af9 0x7142bd4015802a 0x4c600f84ee823b) (w 0x9341a183cd0ae5 0x132c287418f8af2 0x192c2ba856b031e 0xcfc2b583310522)) (q (w 0xcf42b683390ade 0x15a20c7c57d0af2 0xce42b7818f021a 0x4362bc833f0ad6) (w 0xa4432582e30659 0x4342be821d062e 0xcfc2b7856d0ad6 0x15e41988339067a)))))) (q (q (q (q (q (w 0x63e13d8568821b 0x7d20bfc17f0a5d 0x5c401e40398072 0x13ec00f85e88353) (w 0xf9438380b6835f 0x78600f84fe837b 0x2fc045833508a9 0x18441eb861e83d3)) (q (w 0x7e438f85f083eb 0x11bc19180150662 0xa542d4820f047e 0x10b405f8413084e) (w 0xec41f186f10baa 0x9c00982d50c3e 0x61c0fa81810016 0x18c0fe42058562))) (q (q (w 0x124421d80d700de 0x115438f80890106 0x8dc06f85f1066a 0x61401180bf040a) (w 0x4c16a81a50306 0x1724005802700b2 0x1bc420985d50b7a 0xec40c3861f07c6)) (q (w 0x52011c18103ea 0x141417880158562 0x16f41f185d50046 0xc0c24c40238c3e) (w 0x1be0b4803c80c7 0xcba041c17d0e05 0x7c282814705e2 0x37c15881f30be2)))) (q (q (q (w 0x2242e886248113 0x16430f83e30baa 0x61c0c0800b004e 0x125a011c02303ea) (w 0xbfc05f86ff066a 0x8e01186268113 0xf840c381810379 0x9a40f840d78046)) (q (w 0x188c06c8673007a 0x8ca0a3c02307c2 0x19dc20f853d05ae 0x85c1ac80ee82d3) (w 0x14f41dd82cf0902 0xf840a385770c2e 0x18840c3800b0046 0x8c3cc802307c2))) (q (q (w 0x2fc0008424828f 0x60e0e183f08003 0x185c172853d0775 0x9b42bb800b002a) (w 0x188c00985bb03e2 0x61c0a387990016 0x5601183e10302 0xf429281530ed5)) (q (w 0x1c7c11c827b01f2 0x1bbc2d3801305aa 0x7dc2bb84a704ce 0xccc00a849f01b2) (w 0x1e6406f85ef05fe 0x60400581470832 0xf8420681a3030e 0x6d200ac0d70046))))) (q (w 0x75401e402382e2 0x3e60be86f281af 0xe20a3c17b0079 0x85c39840398366) (w 0x5c60e2850682a7 0x19dc1a481d5001d 0x29c160870882f7 0x61e081856c830b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31240913380764592159845748161821230036170324484102),(1,106115422855328),(2,4624867287989058972553838895243411),(4,140203706032315),(5,15369789542),(7,10872832132),(9,124258102853734),(10,125897772703783),(11,69218825407669225529745510),(12,116561655931021),(13,92919873839237),(14,1031440876323643556),(15,5704785945),(16,12618536781614682906631),(17,8449514106052710572185),(18,4203851097823481878875399682963338270123171846),(19,130857051668582),(20,8781668110262699606118),(21,140200686084256),(22,100616656707686),(23,16912416833),(24,7084364962158684577836),(26,9740205152083120300036),(27,974901),(28,8449514115399230496870),(29,62870636635070971071570060),(30,1409068),(33,1031441426146566246),(34,7379458829091318464644),(35,5903665253400882323589),(38,844301706370777174356961468422),(39,999917328870744262),(40,11678261405),(41,124258908299445),(42,968384432145981542),(43,97318323159199),(44,140203772993638),(45,118210990497894),(46,100616522457190),(47,900812292571930664),(48,11678236816),(49,1031443076219478164),(53,140200685936800),(54,7969934802126548181140),(55,125905155678252),(59,122060555853971),(60,17114341545),(61,959369535504416908),(62,120960709206164),(63,435807185773673309542933856309),(65,1031423832483995768),(68,292180146544188141653834743833),(70,17114341559),(71,26599504347338682325344261),(88,8449599694788474773606),(90,7822230220408129495172),(91,15301812265),(93,140204712665257),(94,92919941062758),(96,97318390276254),(97,824247802519543940),(98,9297888682611179692156),(99,815249399961821304),(100,138550948823105),(101,1135006073418686504),(102,17047134377),(103,963870386419859607),(106,96218610196582),(107,12148039724),(108,7516725301),(109,100066363891861),(110,100617059360870),(111,15369674953),(112,1031441426146426982),(119,115460667629670),(120,774712053029412889),(121,102815210102916),(124,1031448572972146821),(125,959369535504416915),(126,139650929762357),(127,138550546104385),(128,990894734305370260),(129,14228562004),(130,7416383844085530919057),(134,98962019614745),(136,1148524020402397354),(137,815249400700018821),(138,1076482919240261735),(139,10847144907794593128457),(141,104466155282579),(142,12080611380),(143,905329638242418824),(145,118761685926086),(146,1031424932129742981),(147,12953436321),(148,104465887043750),(149,11437373174605591011353),(150,8707894634869326946406),(151,124255954845767),(152,810731501515186228),(153,837753101963763736),(154,544757697216916351233681203241),(155,12953567401),(158,10805813401),(159,106114550341789),(160,10805813393),(161,12953329821),(162,959369537115234437),(163,125906229436460),(164,12953329817),(165,140200685871206),(166,129757741351014),(167,8338820134109770457190),(168,126035128912322157192298546),(169,125906229420180),(170,12483649703),(171,125908175773859),(172,864793391425650733),(173,140200686084268),(174,1031440875048345684),(177,122060287942816),(179,140202162593985),(180,125906229338224),(184,10201563160),(185,16980410413),(187,1031448572972048517),(189,12148121753),(191,4645216558143371571892739855777832),(193,16913375277),(194,69218973125751847695622290),(195,14227767348),(196,140200685985894),(197,14430150806),(198,9408911443167790039142),(199,864790092890669101),(200,1031432078418583654),(201,130857252995174),(202,1031423831812808851),(203,1031433178601300070),(204,819750800968704162),(205,117112149655684),(206,63142974998999302412656333094153855098),(208,905316444975431833),(211,85770027966492),(212,125905424130092),(213,7121258459103539544200),(215,963886878691082305),(216,623988277804180849720545509429),(219,1396146124611698710),(226,253),(227,846786653651262990050518294553),(228,104466155454621),(229,2081021),(234,12148121763),(235,102763306898245296610058260),(236,869297544702009446),(237,959366238043340828),(239,106115624132759),(240,1026904284635766849),(241,131403519107230),(242,102761941677051505598177305),(243,1017931726775959654),(244,292180146544188137805409624072),(245,8449581680390569140357),(247,16040583271),(248,140195249258554),(250,15301804073),(251,13872514559911377174593),(252,14564368585),(270,16980353237),(271,109413689352324),(276,140200282816576),(277,14564368537),(285,1396149973036613654),(289,99516809453721),(290,16980353181),(291,140200551866512),(293,121508585619588),(294,14832803997),(298,11953940561512800755716),(299,8449514108801221181593),(324,106114751766686),(326,140200685969568),(327,118761551708308),(329,106115624149149),(331,9408708765239223386156),(336,99517413482644),(337,106114751733918),(341,106115422822557),(344,2089183),(345,1826975),(349,1031423831544316024),(351,117110136389781),(353,14499591243684718878724),(355,89618587189301),(356,124259109626037),(361,815240603264647280),(365,6937081796493077469748905346785305),(366,102767144014674009445277716),(368,17114587295),(371,2089150),(373,14027399313),(376,14564270233),(377,12544182333624451440660),(378,1062975420436652134),(380,14564384969),(391,4722911469007931088964),(393,14564384981),(397,1810645),(400,1810589),(402,1827031),(407,122060556402848),(413,6308044813994540255788253755678740),(416,122060556337312),(418,999920078052524192),(419,15168135315),(420,99517413400709),(439,2072789),(441,815246651652546713),(445,16980287645),(448,3186983),(453,206718655995932),(458,12544673261170824241237),(473,1148524020402356384),(500,756693807639068712),(501,1032480683002407275170045272084),(508,139646634795129),(510,963853891261898837),(527,15369412771),(540,1026909785281298532),(546,729668911339962396),(548,2072604),(549,2393542227302386202213211216969736),(550,138551350435869),(552,810737003167514676),(555,117659958976631),(556,3514649),(564,89070240825464),(565,729666712316706840),(568,3547447),(571,1134996176338190460),(576,89070240825456),(577,125906632220845),(582,1135033010379825176),(583,990909029164671124),(589,1022632173608975578320104472601),(593,9297974263098257735804),(594,138551351525429),(601,954852741670437013),(602,3416445),(608,16979075125),(610,815244452360765552),(613,138550545227805),(644,12544330956260780974100),(657,1031448573777354885),(670,1031423831544316016),(705,815249400700018808),(707,124257364754602),(714,15168061595),(743,12282405012),(779,15168086163),(795,3416373),(797,3416405),(798,842272647731814548),(800,3383607),(801,12544781313474604245012),(802,99517815881786),(804,99516809453652),(806,3547445),(807,15168348338),(811,124259109585043),(813,14295670931),(816,125908175700131),(817,64381978345502597952192540),(818,1031426580591648813),(819,12148088995),(820,837758600931737658),(823,13872528070710259277909),(826,797230050293841964),(827,12147957907),(828,12544330953511867547668),(829,120960776315028),(830,140202632290491),(836,1387138925356941332),(837,1031448573777617060),(838,959366237305086072),(839,819754096349077556),(850,1148524020133937302),(852,1148524020133961894),(854,117108458356764),(855,102265051390005),(861,102815948365981),(866,815241702440730736),(868,10805829785),(873,99516809502868),(878,1134992876662366236),(884,12550840484),(886,125906229543085),(887,3383639),(891,1031423832416952468),(897,99517815881848),(902,102816485245076),(905,106115624181929),(908,8707894651363544965293),(911,103367511405016791560798230),(923,837768495126552628),(926,125906229469332),(927,990910679572963476),(928,8449599694786998206597),(932,2072733),(939,12550840468),(941,106114684526745),(946,66800973817955370804969525),(947,117110270763165),(950,99517144965253),(953,139654889734197),(954,864776898751143964),(955,138551351279669),(957,138551351410741),(965,1148536666665402566),(970,109962438058024),(971,17046642729),(972,13422764073),(975,124258908332215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3920d1c1c50c41 0x3a03ac0e300ea 0x19dc20f818505a2 0xb1c24040e382ba) (w 0x106407e877281cb 0x5760e9803c81fb 0x13120c2c1b90079 0x131411941a58cb6)) (q (w 0x199c16941b38cee 0x6960d28648836b 0x6ce06c81b30aed 0x1cf426280050eb5) (w 0x16ec09d83730486 0xa042bb40058366 0x19d43ad4005800a 0x160d985bb000a))) (q (q (w 0xadc08481210545 0x1431082450eb6 0x160d985bb0276 0x2443a480e50c41) (w 0x1404f8577013a 0x15dc06c85ba800b 0x169c31e80f081cb 0x7dc25386410256)) (q (w 0x15dc00f85ef015a 0x187c19c840d01b2 0x1882078c0050a06 0x1f42fd80f106f6) (w 0x7c2f780ad049a 0x3642bb80050a06 0xa7414940f18b76 0x163a090c5bb027e)))) (q (q (q (w 0x3c42bb85ef0ece 0x48415780d9003e 0x17ba078c0050a06 0x9bc14b4121834a) (w 0x169a095c37b0c42 0x15da095c12b0556 0x4ac2dd80d90242 0x1ac2dd4121861a)) (q (w 0x3c409085ef003e 0x1631180050a06 0x7c281876d0369 0x3642bb836f0bde) (w 0x1ac133862080d7 0x169a06cc5bb0b4e 0x14292862104e2 0x486141857681e3))) (q (q (w 0x188c06c80bb01e1 0x16c17c878a8177 0x188c11480ba81b3 0x484292406b80d6) (w 0x3c60358621000a 0x14940b682850079 0x1ac31086e9000a 0x150a002c0f10176)) (q (w 0x1c62035c005016e 0xb1401e806b0016 0xfac18a828507ce 0xcf420a84a90c76) (w 0x2ee1b38087081a 0x7b40cc84b30da5 0xb6c0c68013029e 0x34400583e50ba6))))) (q (q (q (q (w 0x7c2dd80050a86 0xfe407b840d046a 0x1bbc05b85ef0176 0x174a009c0050a86) (w 0xf942fd82fd01b2 0x4c24281d70622 0x21c1b380bb07f2 0x142a185ef067a)) (q (w 0xeec1ca86c48027 0xa1c08d85a6810f 0x11c4120823b041e 0x53c29e82db0922) (w 0x2ee0058235000a 0x1214107833b0935 0x1b1404381f10102 0x59c2fd80bf0176))) (q (q (w 0x2dc00a800b01f2 0x142a183e50ba6 0x7c2dd8525081a 0xf4c31185ef0026) (w 0x1aa2009c0050a86 0x1e5c14d86a503be 0x150c009858f0426 0x17bc00f85bb000a)) (q (w 0x75424040138346 0x140a00ac6770692 0x4e009806b02d2 0x80c01e406b8c3e) (w 0x2ee0b6803c810f 0xf206cc2010079 0x5bc01e40f182f2 0x4860e181be8237)))) (q (q (q (w 0xf2095c1ff0079 0x12c01e413f8376 0x59e0e6803c8097 0xf20b4c1fb0079) (w 0x73c01e416d83a2 0x126024803c82df 0xf20bcc1ab0079 0x1fc01e418d8542)) (q (w 0x666144803c80ff 0xf20d1c6ed0079 0x1bdc01e41a5851a 0x6ce35d803c8357) (w 0x3fa0dac1c30ef5 0x160c01e40ff8386 0x6ee241803c8373 0xf2001c0030079))) (q (q (w 0x64401e412d825a 0x6f6389803c8323 0xf2060c0c10079 0xd2401e4145828a) (w 0x44e089803c837f 0xf202bc1c300ad 0x8c01e41cd83b6 0x56e0e1815a8047)) (q (w 0xf20bdc17b0079 0xc428a4015802a 0x7842db403184e2 0x8c4078819a807b) (w 0x123c18e80f1831a 0x51c05d85408337 0xf601e85ec8387 0x16042c2801f09e1)))))) (q (q (q (q (q (w 0x7460028542839f 0x74e27c801f0b99 0x756283801f0be5 0x75e10c809b0355) (w 0x45633e81150011 0xb8409381990765 0x149a0edc67d0312 0x1e428541e187a6)) (q (w 0x148203cc52b03c2 0x144c28781bb079a 0x145413d852704ce 0x1e428a827700f2) (w 0x7860e2852880f3 0x9dc294407980f2 0xb840cc41ed838a 0x52403f842d03e3))) (q (q (w 0xa041368513052a 0x7b428a81c50a52 0x66403f41ed8a4e 0x62417081270502) (w 0x145414a8079085a 0x14a41368513003e 0x149c0f684e9038a 0x56c28941998a56)) (q (w 0x14540e2852904de 0x714294852b04f6 0x10b40f883b283db 0x4440c28295024e) (w 0x1e40a581a48223 0x99c294407983da 0x1e603c8515038a 0x52e29081a70a4d)))) (q (q (q (w 0x1e4289850f0376 0x1e6295819903da 0x8a0ccc13f0b0d 0x60c0a640238256) (w 0x145413d81e0834b 0x7b6181879e834f 0x1ab20f8c2170cc1 0x143c03c851b0eea)) (q (w 0x1e40e6851a83e7 0x198a0d3c1a703e6 0x26e03c851b0136 0x11120adc15b03b5) (w 0x7c4203809b033a 0xe2c25484b50606 0x51c20b800b0a4e 0x146c289826f03ae))) (q (q (w 0x56c357850f00f2 0x149c1e7852b034e 0x1b7203cc1e10a4a 0x52c2938079038a) (w 0x3cc0b3825e80f3 0x3343cb85488137 0x50c03c40cd8c4e 0x8b406b82be81e7)) (q (w 0x72c14186288287 0x18a20a5c0cd0afa 0x3342be874901fa 0x1e2066c14b00f2) (w 0x6cc03c40fd849a 0x28605080788297 0x3ba0adc13d00f1 0x7142a340ef842e))))) (q (q (q (q (w 0x2b6056807882cf 0x1a3a088c1110199 0x63c2bd419d806e 0x30408d815c831f) (w 0x91c12980468237 0x11c17380cc808f 0x11e04e813d019a 0x33209ec2b10199)) (q (w 0x1d942df41a7885a 0x11c00741cb8ad2 0x16ca023c2230442 0x74c2d741af835e) (w 0x14d400f853a839b 0x36c03e80ce83b7 0x4540c4407d8232 0xae14a802b024e))) (q (q (w 0x151c30980b10bad 0x2c61f083d507be 0x9a067c1d50b7d 0x5540ae402781ba) (w 0x1e206dc1790256 0x4c07240dd8642 0x46613785a8822b 0x1e2063c41f018d)) (q (w 0xa94066410f821e 0x57613885a882ab 0x5e60dc81bf0e05 0xa3a0c4c1c900f1) (w 0x29e05383030456 0x3c618c873f01e1 0x11220dcc27b0c25 0x3320dcc1b904f2)))) (q (q (q (w 0xac06640098012 0x6fe13b81868057 0x6fc2f984c1030d 0x23604680cc830f) (w 0x84c09481df0491 0x2ac04c8476837f 0x11dc025807a8133 0x6cc0ea809901f6)) (q (w 0xabc252827704e6 0x37203dc27500f2 0x6cc062810104ea 0x1e403d804704e6) (w 0x9dc15784a504ea 0xc6c0c340478982 0x14403c407b803e 0x2c021802880a3))) (q (q (w 0x2660c385b08053 0x19ba062c00b01f1 0x6c43bb40f98816 0x13619a804c81f7) (w 0x222080c03703d1 0xf3c05840898826 0x9620980248163 0x332000c4130001)) (q (w 0xa5406641878536 0x16602c80cc8363 0x3320d9c2ad0199 0xa7c06641c9853a) (w 0x77e15480cc83ab 0x3320f0c2a70199 0x10a406641e98856 0x3a60748078819b))))))) (q (q (q (q (q (q (w 0x1e2075c0eb00f1 0x3b403c40e781ce 0x27e04f807881db 0x1e204bc09700f1) (w 0x4ec03c40918122 0x4e609c80788277 0x1e2054c0a900f1 0x27403c40ab8156)) (q (w 0x12e0258078813b 0x1e2024c04900f1 0x42403c41418282 0x42e08580788213) (w 0x3d203cc10700f1 0x3dc05940f581ee 0x3340f781a68167 0x1840608104819b))) (q (q (w 0xbac024807281ef 0xd8412d403f807e 0x4160aa8073880e 0x41e09f80ed04bd) (w 0x3320f7c31b0cf5 0x12408540cd827a 0x7ce125842283e3 0xaf2083c1070b2d)) (q (w 0x464312413b8276 0x14e00580528233 0x7de0ea81c900c1 0x175a0fdc0f30579) (w 0x7f6312861307b2 0x3c605680fd01e1 0x82c2d581d90b25 0x31423b41d9841a)))) (q (q (q (w 0x60c09541ff832a 0x5d40a680cf035a 0xe0408b41ad8086 0x1a24120847903ba) (w 0x23c326847104aa 0x22438f81010922 0x4bc04582ff017e 0x22c02682f30cf2)) (q (w 0xce4205800b05fe 0xb2c0c18190809b 0x164c02685f305ea 0x11c2df803903b2) (w 0x138c28381ad0af6 0x79c2ff83e10a8e 0x184c00583df0bae 0x11da01cc3cf07aa))) (q (q (w 0x6e0d0801b02ca 0x2f423b827f0139 0x52408f80750036 0x6e02082f10046) (w 0x6c011c0470b7d 0xf842a383cf0af6 0xf7c2eb83d50c26 0x95c05e81fe8037)) (q (w 0xf5430983cf0036 0xf7c2eb83e10a8e 0x8640c181a28037 0x5d4062814d08ee) (w 0xf7c2eb83d50c26 0x151c00d8039017a 0xb0a020c3cf07c2 0x111c17f81e505e6))))) (q (q (q (q (w 0x19434580350be6 0x1a2406981610022 0x82c2eb86130896 0x1164236863b0c6e) (w 0x4605f81b708de 0x22c2f980fd0161 0x15ec00d8507010a 0xce400840358082)) (q (w 0x5dc0074011881a 0x16c091804d8612 0xd400885ff05f2 0xb42c980410af6) (w 0x141c01c8181017a 0x2c2a385d70036 0xf3c1f083df0c26 0x61412c401187aa))) (q (q (w 0x12c04e810e8037 0xe613485aa806b 0x1062d980470add 0x196111822108a1) (w 0xf542b940758e6e 0x7c04c80ab0e82 0x3942bd80750996 0x3f40238579055e)) (q (w 0xabc00f80990996 0x1d410e842300eb 0x1d6157801f0132 0x166c2d183d90b51) (w 0x123c166821504ce 0xafc10c800f0e82 0x85c157801f0132 0xb3421181fd00ea)))) (q (q (q (w 0x8640078741091e 0xabc00f8099057e 0x184a03ac075042e 0x1ec03a408584ce) (w 0x1ee19281a680eb 0x128a044c2b30545 0x44310408f8432 0x2ae0248060813b)) (q (w 0xf2058c0e704b5 0x184a069c09f015a 0x108430941018892 0x85438681130136) (w 0x63408082650b46 0x8c41f081c28137 0x184404d84ff00ea 0xdbc309409b8c1e))) (q (q (w 0x168c09f81f2822f 0x28c049843904ca 0x40404d8117007a 0x1e204dc2af0c26) (w 0x6a03cc04901da 0x77c058401b83c2 0x18409c80788147 0x85400d80d30146)) (q (w 0x26c13e82af007a 0xf413385a2807b 0x8640a1403d8136 0x2142d14079807a) (w 0x63403c8439028a 0x26c20c82af01a6 0x6e404d827d007a 0x6c413785a2807b)))))) (q (q (q (q (q (w 0x7a203cc03d0b6e 0xad415b805703c6 0xf42db8079026e 0xadc0b4812680af) (w 0x7240934079856a 0x7da042c03d0b6e 0x21415e8087810e 0xf42db805700f2)) (q (w 0x15e0c381be807b 0x7a203cc2150035 0x714309408580b2 0x7dc0d3403d807a) (w 0x1c0e0811a8137 0x2c602c8126800f 0x34e01e80470ae5 0x34c2db80f30005))) (q (q (w 0xf4136857281a7 0x34c2d181c50c26 0xaf404382b681a7 0x184c14080d2810f) (w 0x34e01e8573038a 0x184a076c1b1056d 0xf42b981c50506 0x2c4001403d81a6)) (q (w 0x11c2de40098012 0x5e413d85bc8163 0x2dc069c0b10af2 0x2ac08741018a6a) (w 0x182055c0a30036 0x114203cc0790146 0x324074c14b01d2 0x37408781090096)))) (q (q (q (w 0x404023841902b6 0xc341ea8114822f 0x45a069c0d3007a 0x26411580f10142) (w 0x34e080827b01a6 0x3c60bc80470af1 0x2dc06984490c49 0x40422485468203)) (q (w 0x7c28240d381a6 0xf41ed81f48203 0x46e054800e822f 0x76c05680750459) (w 0x34c27580470a5e 0x16f2069c1170a6a 0x165a08bc03d07b6 0x9d408e411f84e2))) (q (q (w 0x47608b80d304fa 0x45c091c27d01a5 0x18940b98178825f 0xf208ec12f023a) (w 0x47408a813787aa 0x7c13e8170827f 0x45c0698099027e 0xf41ed811c827f)) (q (w 0x11c1b7857a823b 0x9e40a1414584fa 0x514097817100ea 0x45c069813f023a) (w 0x45e1b7862481a7 0x59c06981230a69 0x89c0a840d381a6 0xf542de411d806e))))) (q (q (q (q (w 0x85403c4123807a 0x48e09185ba80f3 0x18402482eb0075 0x56c051801b0182) (w 0x28c00d80608077 0x1861ea80048037 0x36401f40a381e2 0x13cc0e980790282)) (q (w 0x11c13383d909de 0x40413e801f02e2 0x28c04c801f02e2 0x1e601e80d30246) (w 0x1894051c27b0245 0x364051809c81b3 0x3c203cc1c500f2 0x28e091862504f6))) (q (q (w 0x8b206cc0470245 0x141403a827d015a 0x48c06c8579022e 0x1e41b780a300f2) (w 0x34c030803c80f3 0x3cc043403d80f2 0x46203cc03d00c3 0x1e603c803d0056)) (q (w 0xf601e811102b9 0xc940c5807d065d 0x1894141807880fb 0xc4c18d807c810f) (w 0x2fc0c585fc80fb 0xf42bc40a38172 0xa143128079010e 0x159a01ec0790c4a)))) (q (q (q (w 0x4f40b1407984e2 0x2de05b803c810f 0x15da05fc0f30571 0x9c429940d38026) (w 0x2dc09b81d081b3 0x2f4346403d807a 0x1dc07a8362816f 0x1de18d830303de)) (q (w 0xf2078c12b017d 0x2d4087403d838a 0x22405f40b583e2 0x4e400d4089834e) (w 0x5540c4401b8156 0x25e04b811a8157 0x6e050873f0035 0x36a05fc12b0275))) (q (q (w 0x6c40fb806700d2 0x2ec09581bd057a 0x254052845080cf 0x42402580e880d3) (w 0x542814095821e 0x29613e811e802b 0x2ee01e80ad0e79 0xfa206dc0df0079)) (q (w 0x2b40a9819b05a2 0x5fa06fc1d70176 0x3a601e804303f2 0x3f406f83df0ad5) (w 0x6c404440df807a 0x3d629785670113 0x9bc07a80bb00bd 0x74407e80e901be)))))))) (q (q (q (q (q (q (q (w 0xdfc17e81c68177 0x1ec0d384070ade 0x9c42b381b100ca 0x148c20a84a70dde) (w 0x1594297810d033a 0x1ee01e84310016 0xa14033811101b1 0x1ee0e880bb00f6)) (q (w 0x38411780b70089 0x151429181750e06 0x344005807b0af2 0xf842bb407b807a) (w 0xf40218798816f 0x36618d87408177 0x2ee03d80bb016d 0x75c0d580d908d1))) (q (q (w 0x3ba06fc03d02a6 0x37e06f868d0606 0x3a616881830779 0x37c00582310e06) (w 0x20c32b40ef807a 0xf400580ef0576 0x57c02c81208107 0x5ac10b81810052)) (q (w 0x20c040868d0896 0x83c19b841301be 0x1f42d480330bfa 0x28c021802b0baa) (w 0xf42c880d10016 0xa603d80bb0af2 0x2c2b480750c9d 0x2b41194033807a)))) (q (q (q (w 0x562021c03d028e 0x2b4021875704f6 0xf40dd80a48087 0xcc0218075850a) (w 0x36423b40298052 0xf40eb818d0356 0xc0c04784068067 0x2c01980af0087)) (q (w 0xf2019c03d0af6 0x2c327407b834a 0x3a4047407d807a 0x20601e800b00fa) (w 0xcc040817d0085 0xa401e857b0016 0xd7c03683448053 0x8ac05080fd0212))) (q (q (w 0x1a403140338292 0xf4070834f00de 0x7ac03280788087 0x8ac019807d080a) (w 0x7ba019c03d0086 0x8ac03d816500d2 0x2dc2974043807a 0xce2bc80330086)) (q (w 0x159c13e80fd0035 0x15a40c7822b04ce 0x6e01484ef0066 0x2c291841f08d5) (w 0x193a019c03d03ae 0xf842754043842a 0x13ca00ac033002a 0x141400a826f0056))))) (q (q (q (q (w 0x5411580e2802b 0xf400d8029061a 0x2c0218132802b 0x54053803d09ea) (w 0x141a00ac01b0052 0xa400a857b014e 0x7b200dc08d002b 0x15a4064803d0016)) (q (w 0xf200dc0150036 0x5f401e402982ea 0xce1dd803c8057 0xf2021c5230079) (w 0x107c01e40638cca 0x1b616e803c80d3 0xf2037c1eb0079 0x38401e4079891a))) (q (q (w 0x2060a6803c80fb 0xf200ec01d0079 0x65c01e400b8016 0x23e0c9803c8107) (w 0xf2050c1250079 0x5c01e40a382ee 0x29e0ca803c802f 0xf2056c1570079)) (q (w 0x4b401e40af818a 0x2ee0a3803c816f 0xf2062c1a90079 0x14c01e40c7818e) (w 0xf6026803c80a7 0x5400d800b0591 0x6e025810e802b 0x1e52025c79900bd)))) (q (q (q (w 0xa0c030404d8f32 0x3c075836280bf 0x11405e8303027a 0x3f403e800b0086) (w 0x17c072807d0096 0x17c2268015044a 0x10e00a8281002a 0xa04022c05f0161)) (q (w 0x112021c0150086 0x5406280db009a 0x106400a82810086 0x45c1b7809d002b) (w 0x5bc0854015802a 0x2c2021c15f0b2a 0x1bc0074045811a 0x12e1818347015a))) (q (q (w 0x56a02fc0d5011d 0x4f402586c900ee 0x54005822b010e 0x16c0a78080802b) (w 0xa4040404b8016 0x17e02c805e80df 0x92002c0110009 0x129c37780010422)) (q (w 0x2c0d880728003 0x12e0c1804a804b 0x4ac078803f03ed 0x144002808900c6) (w 0x28c032400580be 0x13bc13385670076 0x15a40c7857b003e 0xfe00a80990016)))))) (q (q (q (q (q (w 0xc9402d803d009d 0xbfc08e403d8016 0x10403686890a12 0x193406280990116) (w 0x1054254863b095e 0x1e427a4041833a 0xfc0e780cf0082 0x2640a5803d07fa)) (q (w 0x10c408a4041802a 0x6d400a80cf0082 0x28c0074041807e 0x6d40a5803b0446) (w 0x129401f800b0082 0x2da002c005007e 0x39c085801902da 0x6600a807f0182))) (q (q (w 0x12400380dd0169 0x5415b81d503ee 0x1e044805f00a2 0xee2bd826f01e9) (w 0xec01c808900c5 0x2240cf80070073 0x1c01c80be800f 0x15a2003c19f0112)) (q (w 0x72c00c40398262 0xee1ef81148033 0x26201fc0150ad6 0x14402380150032) (w 0xfc252803f00be 0xfc0da803f0046 0x34a002c005000e 0x1e297801507c2)))) (q (q (q (w 0x25401a809108a1 0x99c2b380dd0296 0x14003401982b6 0x184140809c800f) (w 0x32c29a4007800e 0xd60e580fa8047 0x5408a83e10045 0x15a2002c005000e)) (q (w 0x49c001400784fa 0x159c0d88285010a 0x142bd800704e2 0x9ac00485aa8007) (w 0xc13f8283089a 0x1ec0334003800a 0x2f402140058052 0x1bc014800b042e))) (q (q (w 0x3c054801a800f 0x2c06e8617000e 0x1bc0c1805f00a2 0x101c10a80a4800f) (w 0xc3c0d7800b060e 0x4c218800706ce 0x2c0148033058a 0x5400180050132)) (q (w 0x3c057801c800b 0x1400b80a7017a 0x1600180150052 0x2c0578617001d) (w 0x3740f8809a800f 0x1c10b8595027a 0x190a004c0f30016 0x166427981350002))))) (q (q (q (q (w 0x842bf85330b3e 0x1914377863b004a 0x105413784a70952 0x24025845707fa) (w 0x4c21882df015e 0x13407980150206 0x34059818c8003 0x13400a80af000e)) (q (w 0x8ca000c001050a 0x1e05d80d7012e 0x8cc116802b0c89 0x1c1378069012e) (w 0x403a80078006 0x19a2000c0050006 0x1a4119826f0056 0x3b4142809f0cee))) (q (q (w 0x3a002c14902f6 0x1c3408980930332 0x2c05280bb042a 0xc0008005000e) (w 0x4a000c007050a 0xc002c0150022 0x15401e40018002 0x60e280008007)) (q (w 0xd040fb807103f5 0x3cc09e80dd034e 0x69c0d8815c800f 0x1c0008625027a) (w 0x1c01785bc800f 0x234000c1c50002 0x2c02c8026800f 0x36051821e8013)))) (q (q (q (w 0x3412781b301ed 0x1c7c14080b9018a 0xff407c84a70dde 0x20c00182d5035e) (w 0xdc04c800b005a 0x5408a84310012 0x360ed84ea8007 0x72c09a821b0155)) (q (w 0x33c08a800d0862 0x1440018047002a 0xe406780010012 0xe00a80070132) (w 0x1c001803b0399 0x33c01c8283002a 0xe00a80070132 0x15ec2b480ff0031))) (q (q (w 0x11c00a80348013 0xc003800902b6 0x113426585688007 0x41a001c0070006) (w 0x2ec11980970062 0x400a80990426 0x9bc08285968013 0x4109800b0012)) (q (w 0x2400f80788013 0xc02b80cf0132 0x173a004c0150002 0x40018009013e) (w 0x6bc18380528013 0x2ec01982c5061e 0xa1400a80990016 0x54218809906ce))))))) (q (q (w 0x2400a808d00d6 0xc00280010006 0x92402e80c2800b 0x28410981870252) (w 0x1a423b400b80ea 0x1400580a10cee 0x71400080030012 0x15e402280008007)) (w 0x31c28240058006 0x17c400385bd003e 0x1410980150006 0xcd0002))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h28 h30 h48 h52 h58 h63 h92 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1220,(R u121 Z2942 121),(R Z4146 u63 63)⟩,⟨Z440,(R u30 Z1518 30),Z3645,Z440⟩,⟨Z683,(R u121 Z2093 121),Z3955,Z683⟩,⟨Z917,(R (R (R Z2406 u45 45) u48 48) u63 63),Z4035,Z917⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1279 121),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z4163 u120 120)⟩,⟨Z479,Z1590,Z3835,Z479⟩,⟨(R u71 Z745 71),Z2191,Z3974,(R u71 Z745 71)⟩,⟨Z973,(R Z2486 u128 128),(R Z4058 u48 48),Z973⟩⟩,⟨⟨Z187,(R Z1365 u28 28),Z3337,Z187⟩,⟨Z520,(R u37 (R u1 Z1672 1) 37),Z3898,Z520⟩,⟨Z799,Z2250,Z3993,Z799⟩,⟨(R (R Z1075 u69 69) u117 117),Z2594,(R Z4078 u63 63),(R (R Z1075 u69 69) u117 117)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R u30 Z1501 30),Z3498,(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R Z596 u92 92),(R u52 Z1821 52),(R Z3934 u124 124),(R Z596 u92 92)⟩,⟨Z864,(R u109 (R u101 Z2320 101) 109),Z4015,Z864⟩,⟨(R u71 Z1163 71),(R u52 Z2665 52),(R Z4124 u120 120),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1233 u120 120),(R u57 Z3001 57),(R (R Z4150 u48 48) u124 124)⟩,⟨Z455,Z1554,Z3713,Z455⟩,⟨(R Z701 u94 94),(R u121 Z2106 121),(R Z3959 u63 63),(R Z701 u94 94)⟩,⟨Z940,Z2414,(R Z4043 u48 48),Z940⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1312 u28 28) u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4167 u63 63)⟩,⟨Z483,Z1595,Z3859,Z483⟩,⟨Z770,(R Z2219 u123 123),Z3978,Z770⟩,⟨Z1008,(R u121 Z2516 121),(R Z4062 u124 124),Z1008⟩⟩,⟨⟨Z287,(R (R Z1390 u92 92) u123 123),Z3382,Z287⟩,⟨Z540,Z1735,Z3906,Z540⟩,⟨Z803,Z2258,(R Z3998 u63 63),Z803⟩,⟨Z1106,(R (R Z2645 u116 116) u123 123),(R Z4097 u124 124),Z1106⟩⟩,⟨⟨(R u71 Z365 71),(R u30 Z1505 30),Z3570,(R u71 Z365 71)⟩,⟨Z631,(R Z1868 u116 116),Z3939,Z631⟩,⟨Z897,(R u109 Z2356 109),Z4019,Z897⟩,⟨(R u71 Z1171 71),Z2764,Z4132,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1250 57),(R u57 Z3014 57),(R Z4155 u124 124)⟩,⟨Z467,Z1581,Z3724,Z467⟩,⟨(R u7 Z713 7),(R Z2140 u58 58),Z3963,(R u7 Z713 7)⟩,⟨Z952,(R u109 Z2424 109),(R Z4047 u124 124),Z952⟩⟩,⟨⟨Z158,(R (R Z1339 u94 94) u122 122),Z3275,Z158⟩,⟨Z487,(R Z1631 u28 28),Z3866,Z487⟩,⟨Z788,Z2223,Z3982,Z788⟩,⟨(R (R Z1020 u92 92) u116 116),Z2541,Z4070,(R (R Z1020 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z1447,Z3388,(R u7 Z316 7)⟩,⟨Z546,Z1758,Z3923,Z546⟩,⟨(R u65 Z843 65),Z2267,Z4002,(R u65 Z843 65)⟩,⟨Z1118,(R u52 Z2655 52),Z4108,Z1118⟩⟩,⟨⟨(R u71 Z370 71),(R u30 Z1510 30),Z3579,(R u71 Z370 71)⟩,⟨(R u109 Z641 109),(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3943,(R u109 Z641 109)⟩,⟨Z903,(R u109 Z2362 109),(R Z4027 u48 48),Z903⟩,⟨Z1182,(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z4137 u124 124),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1271 121),Z3158,(R Z4159 u124 124)⟩,⟨Z473,Z1585,Z3757,Z473⟩,⟨(R u71 Z736 71),(R Z2166 u122 122),Z3969,(R u71 Z736 71)⟩,⟨Z964,(R Z2482 u128 128),Z4051,Z964⟩⟩,⟨⟨Z183,Z1358,Z3319,Z183⟩,⟨Z493,(R (R Z1656 u94 94) u128 128),Z3876,Z493⟩,⟨Z795,Z2233,Z3988,Z795⟩,⟨Z1051,(R Z2590 u116 116),Z4074,Z1051⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1495 u94 94) u125 125),Z3437,(R u71 Z321 71)⟩,⟨(R Z572 u28 28),Z1788,Z3927,(R Z572 u28 28)⟩,⟨(R u65 Z853 65),(R u109 (R u101 Z2307 101) 109),(R Z4010 u48 48),(R u65 Z853 65)⟩,⟨(R Z1127 u94 94),(R u52 Z2661 52),Z4114,(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z421 65),(R u30 Z1514 30),Z3632,(R u65 Z421 65)⟩,⟨(R u30 Z664 30),Z2055,Z3948,(R u30 Z664 30)⟩,⟨Z907,Z2371,(R Z4031 u124 124),Z907⟩,⟨Z1209,(R u57 Z2924 57),Z4142,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,(R u121 Z2943 121),(R Z4147 u48 48)⟩,⟨Z444,(R u30 Z1519 30),Z3663,Z444⟩,⟨Z689,(R u121 (R u109 Z2096 109) 121),(R Z3956 u120 120),Z689⟩,⟨Z919,(R u109 Z2409 109),Z4038,Z919⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1280 121),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R (R Z4164 u63 63) u120 120)⟩,⟨Z480,Z1591,Z3841,Z480⟩,⟨(R u71 Z748 71),Z2193,Z3975,(R u71 Z748 71)⟩,⟨(R u52 Z977 52),(R Z2487 u128 128),Z4059,(R u52 Z977 52)⟩⟩,⟨⟨Z188,(R Z1366 u28 28),Z3339,Z188⟩,⟨Z522,(R u37 (R u1 Z1677 1) 37),Z3900,Z522⟩,⟨Z800,Z2251,(R Z3995 u120 120),Z800⟩,⟨Z1076,(R (R Z2641 u116 116) u123 123),Z4085,Z1076⟩⟩,⟨⟨Z334,(R u30 Z1502 30),Z3505,Z334⟩,⟨(R Z597 u92 92),Z1845,Z3935,(R Z597 u92 92)⟩,⟨Z892,(R (R u109 Z2325 109) u125 125),(R Z4016 u63 63),Z892⟩,⟨(R u71 Z1165 71),(R u52 Z2666 52),(R Z4126 u124 124),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1239 57),(R u57 Z3002 57),(R Z4151 u48 48)⟩,⟨Z456,Z1558,Z3715,Z456⟩,⟨(R Z702 u94 94),(R u121 (R u109 Z2109 109) 121),Z3960,(R Z702 u94 94)⟩,⟨Z947,Z2415,Z4044,Z947⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 (R u65 Z126 65) 71)⟩,⟨Z484,Z1597,Z3860,Z484⟩,⟨Z775,(R Z2220 u123 123),(R Z3979 u63 63),Z775⟩,⟨(R Z1017 u92 92),(R u121 Z2523 121),Z4063,(R Z1017 u92 92)⟩⟩,⟨⟨Z290,(R (R Z1391 u92 92) u123 123),Z3384,Z290⟩,⟨Z541,Z1752,Z3908,Z541⟩,⟨Z804,Z2260,Z3999,Z804⟩,⟨Z1108,(R Z2646 u123 123),Z4103,Z1108⟩⟩,⟨⟨(R u71 Z366 71),(R u30 Z1506 30),Z3572,(R u71 Z366 71)⟩,⟨(R u109 Z632 109),(R Z1869 u116 116),Z3940,(R u109 Z632 109)⟩,⟨Z899,(R u109 Z2358 109),Z4022,Z899⟩,⟨(R u71 Z1172 71),Z2797,(R Z4133 u48 48),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1265 121),(R u57 Z3015 57),Z4156⟩,⟨Z469,Z1582,Z3750,Z469⟩,⟨(R u7 Z714 7),(R Z2141 u58 58),Z3964,(R u7 Z714 7)⟩,⟨Z956,Z2427,Z4048,Z956⟩⟩,⟨⟨Z161,(R (R (R Z1340 u92 92) u94 94) u122 122),Z3277,Z161⟩,⟨Z488,(R (R Z1653 u92 92) u94 94),Z3868,Z488⟩,⟨Z790,Z2226,Z3983,Z790⟩,⟨(R (R Z1021 u92 92) u116 116),(R u52 Z2545 52),Z4071,(R (R Z1021 u92 92) u116 116)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1485,Z3390,(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z569 u28 28),(R (R Z1760 u97 97) u102 102),Z3924,(R Z569 u28 28)⟩,⟨(R u65 Z847 65),(R Z2273 u124 124),Z4005,(R u65 Z847 65)⟩,⟨(R Z1123 u94 94),(R u52 Z2656 52),(R Z4110 u120 120),(R Z1123 u94 94)⟩⟩,⟨⟨Z386,(R u30 Z1511 30),Z3616,Z386⟩,⟨(R u109 Z644 109),(R u37 Z1910 37),Z3944,(R u109 Z644 109)⟩,⟨Z904,(R u109 Z2365 109),Z4028,Z904⟩,⟨Z1191,Z2850,Z4138,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1274 121),(R u30 Z3162 30),Z4160⟩,⟨Z476,Z1586,Z3763,Z476⟩,⟨(R u71 Z739 71),(R Z2167 u122 122),Z3971,(R u71 Z739 71)⟩,⟨Z966,Z2483,Z4053,Z966⟩⟩,⟨⟨Z184,(R Z1362 u28 28),Z3321,Z184⟩,⟨Z496,(R (R Z1657 u92 92) u128 128),Z3881,Z496⟩,⟨Z796,Z2237,Z3990,Z796⟩,⟨Z1054,(R (R Z2591 u116 116) u122 122),(R Z4075 u120 120),Z1054⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1496 u94 94) u125 125),Z3439,(R u71 Z327 71)⟩,⟨Z573,Z1799,Z3928,Z573⟩,⟨(R u65 Z854 65),(R u109 (R u101 Z2311 101) 109),Z4011,(R u65 Z854 65)⟩,⟨(R Z1128 u94 94),(R u52 Z2662 52),Z4116,(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u30 Z1515 30),Z3633,(R u65 Z424 65)⟩,⟨(R u30 Z668 30),(R (R (R Z2060 u102 102) u103 103) u120 120),Z3952,(R u30 Z668 30)⟩,⟨Z908,Z2374,Z4032,Z908⟩,⟨Z1210,(R u57 Z2926 57),(R Z4143 u120 120),Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1225,(R u121 Z2944 121),(R Z4148 u48 48)⟩,⟨Z452,(R u30 Z1520 30),Z3707,Z452⟩,⟨Z696,(R u121 Z2100 121),(R Z3957 u124 124),Z696⟩,⟨Z922,(R u109 Z2411 109),Z4041,Z922⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1288,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4165 u124 124)⟩,⟨Z481,Z1592,Z3854,Z481⟩,⟨(R u71 Z749 71),Z2194,(R Z3976 u120 120),(R u71 Z749 71)⟩,⟨(R u52 Z980 52),Z2488,Z4060,(R u52 Z980 52)⟩⟩,⟨⟨Z189,(R Z1388 u92 92),Z3351,Z189⟩,⟨Z525,Z1712,Z3902,Z525⟩,⟨Z801,Z2254,(R Z3996 u124 124),Z801⟩,⟨Z1103,(R (R Z2642 u116 116) u123 123),Z4087,Z1103⟩⟩,⟨⟨(R u7 Z339 7),(R u30 Z1503 30),Z3564,(R u7 Z339 7)⟩,⟨(R Z598 u92 92),Z1846,Z3936,(R Z598 u92 92)⟩,⟨Z894,Z2329,Z4017,Z894⟩,⟨(R u71 Z1167 71),(R u52 Z2667 52),Z4128,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),(R u57 Z3003 57),(R (R Z4152 u48 48) u63 63)⟩,⟨Z459,Z1559,Z3716,Z459⟩,⟨(R Z703 u94 94),Z2117,Z3961,(R Z703 u94 94)⟩,⟨Z948,Z2418,Z4045,Z948⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨Z485,Z1598,Z3861,Z485⟩,⟨(R Z782 u48 48),(R Z2221 u123 123),Z3980,(R Z782 u48 48)⟩,⟨(R (R Z1018 u92 92) u116 116),(R u121 Z2529 121),(R Z4064 u63 63),(R (R Z1018 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1392 u92 92) u123 123),Z3385,(R u7 Z306 7)⟩,⟨Z543,Z1753,Z3910,Z543⟩,⟨(R u1 Z814 1),Z2262,Z4000,(R u1 Z814 1)⟩,⟨Z1109,(R u52 Z2649 52),Z4105,Z1109⟩⟩,⟨⟨(R u71 Z367 71),(R u30 Z1507 30),Z3574,(R u71 Z367 71)⟩,⟨(R u109 Z635 109),(R u37 Z1873 37),Z3941,(R u109 Z635 109)⟩,⟨Z901,(R u109 Z2359 109),Z4025,Z901⟩,⟨(R u71 Z1174 71),(R (R (R Z2800 u102 102) u117 117) u120 120),Z4134,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1268 121),(R (R Z3075 u28 28) u58 58),(R Z4157 u63 63)⟩,⟨Z470,Z1583,Z3754,Z470⟩,⟨(R u7 Z722 7),(R Z2143 u58 58),Z3965,(R u7 Z722 7)⟩,⟨Z958,Z2463,(R Z4049 u63 63),Z958⟩⟩,⟨⟨Z164,Z1341,Z3279,Z164⟩,⟨Z490,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3874,Z490⟩,⟨Z791,Z2227,Z3984,Z791⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z2588 u116 116) u122 122),(R Z4072 u48 48),(R (R Z1022 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z1487,Z3432,(R u71 Z319 71)⟩,⟨(R Z570 u28 28),Z1765,(R Z3925 u48 48),(R Z570 u28 28)⟩,⟨(R u65 Z849 65),(R Z2275 u124 124),Z4008,(R u65 Z849 65)⟩,⟨(R Z1124 u94 94),(R u52 Z2658 52),(R Z4111 u124 124),(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z415 65),(R u30 Z1512 30),Z3619,(R u65 Z415 65)⟩,⟨(R Z646 u69 69),(R u37 (R u7 Z1971 7) 37),Z3945,(R Z646 u69 69)⟩,⟨Z905,Z2367,Z4029,Z905⟩,⟨Z1197,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4139 u63 63),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z1276 121),(R u30 Z3168 30),(R Z4161 u63 63)⟩,⟨Z477,Z1588,Z3823,Z477⟩,⟨(R u71 Z740 71),(R Z2168 u122 122),Z3972,(R u71 Z740 71)⟩,⟨Z969,(R Z2484 u128 128),Z4056,Z969⟩⟩,⟨⟨Z185,(R Z1363 u28 28),Z3322,Z185⟩,⟨Z499,(R (R (R Z1658 u92 92) u94 94) u128 128),Z3896,Z499⟩,⟨Z797,Z2239,Z3991,Z797⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2592 u122 122),(R Z4076 u124 124),(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1497 u94 94) u125 125),Z3469,(R u71 Z328 71)⟩,⟨(R Z593 u92 92),(R (R Z1813 u97 97) u103 103),(R Z3931 u120 120),(R Z593 u92 92)⟩,⟨(R u65 Z856 65),(R u109 (R u101 Z2313 101) 109),(R Z4013 u120 120),(R u65 Z856 65)⟩,⟨(R u7 Z1146 7),(R u52 Z2663 52),(R Z4118 u48 48),(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z430 65),(R u30 Z1516 30),Z3635,(R u65 Z430 65)⟩,⟨Z680,Z2064,(R Z3953 u48 48),Z680⟩,⟨Z910,(R Z2381 u102 102),(R Z4033 u63 63),Z910⟩,⟨Z1213,(R u57 Z2928 57),(R Z4144 u124 124),Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1231 u120 120),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z4149 u48 48) u120 120)⟩,⟨Z453,Z1553,Z3708,Z453⟩,⟨(R Z699 u94 94),(R u121 (R u109 Z2102 109) 121),Z3958,(R Z699 u94 94)⟩,⟨Z926,(R u109 Z2412 109),Z4042,Z926⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u30 Z1293 30),Z3257,(R (R Z4166 u63 63) u124 124)⟩,⟨Z482,Z1594,Z3858,Z482⟩,⟨Z754,(R Z2217 u123 123),(R Z3977 u124 124),Z754⟩,⟨Z997,(R u57 Z2490 57),(R Z4061 u120 120),Z997⟩⟩,⟨⟨Z284,(R (R Z1389 u92 92) u123 123),Z3352,Z284⟩,⟨Z529,Z1726,Z3904,Z529⟩,⟨Z802,Z2256,Z3997,Z802⟩,⟨Z1105,(R (R Z2644 u116 116) u123 123),Z4091,Z1105⟩⟩,⟨⟨(R u71 Z362 71),(R u30 Z1504 30),Z3569,(R u71 Z362 71)⟩,⟨Z628,(R Z1865 u116 116),(R Z3938 u63 63),Z628⟩,⟨Z895,Z2348,Z4018,Z895⟩,⟨(R u71 Z1169 71),Z2753,(R Z4130 u63 63),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u57 Z1248 57),(R u57 Z3013 57),(R Z4154 u120 120)⟩,⟨Z460,Z1580,Z3722,Z460⟩,⟨(R Z704 u94 94),(R Z2138 u58 58),Z3962,(R Z704 u94 94)⟩,⟨Z950,(R u109 Z2420 109),(R Z4046 u120 120),Z950⟩⟩,⟨⟨Z141,(R (R Z1338 u92 92) u122 122),(R (R Z3263 u123 123) u125 125),Z141⟩,⟨Z486,Z1606,Z3864,Z486⟩,⟨Z787,(R Z2222 u123 123),Z3981,Z787⟩,⟨(R Z1019 u116 116),(R (R Z2537 u97 97) u117 117),Z4067,(R Z1019 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1393 u123 123),Z3386,(R u7 Z315 7)⟩,⟨Z544,Z1754,Z3922,Z544⟩,⟨(R u65 Z840 65),Z2264,Z4001,(R u65 Z840 65)⟩,⟨Z1112,(R u52 Z2652 52),(R Z4107 u48 48),Z1112⟩⟩,⟨⟨(R u71 Z368 71),(R u30 Z1509 30),Z3578,(R u71 Z368 71)⟩,⟨Z637,(R u37 Z1880 37),Z3942,Z637⟩,⟨Z902,(R u109 Z2361 109),Z4026,Z902⟩,⟨(R u71 Z1175 71),(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z4136 u120 120),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1270 121),(R u57 Z3112 57),(R Z4158 u120 120)⟩,⟨Z472,Z1584,Z3756,Z472⟩,⟨(R u7 Z725 7),(R Z2164 u122 122),Z3968,(R u7 Z725 7)⟩,⟨Z961,Z2465,Z4050,Z961⟩⟩,⟨⟨Z178,Z1352,Z3282,Z178⟩,⟨Z491,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3875,Z491⟩,⟨Z794,Z2232,Z3987,Z794⟩,⟨Z1050,(R (R Z2589 u116 116) u122 122),Z4073,Z1050⟩⟩,⟨⟨(R u71 Z320 71),(R Z1494 u94 94),Z3433,(R u71 Z320 71)⟩,⟨(R Z571 u28 28),Z1773,(R Z3926 u48 48),(R Z571 u28 28)⟩,⟨(R u65 Z851 65),(R u109 (R u101 Z2304 101) 109),Z4009,(R u65 Z851 65)⟩,⟨(R Z1126 u94 94),(R u52 Z2660 52),Z4112,(R Z1126 u94 94)⟩⟩,⟨⟨(R u65 Z418 65),(R u30 Z1513 30),Z3620,(R u65 Z418 65)⟩,⟨Z652,(R u37 (R u7 Z1973 7) 37),Z3946,Z652⟩,⟨Z906,Z2368,(R Z4030 u120 120),Z906⟩,⟨Z1202,(R u57 Z2922 57),(R Z4140 u48 48),Z1202⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1277 121),(R Z3179 u58 58),(R (R Z4162 u120 120) u124 124)⟩,⟨Z478,Z1589,Z3833,Z478⟩,⟨(R u71 Z742 71),Z2170,(R Z3973 u48 48),(R u71 Z742 71)⟩,⟨Z970,(R Z2485 u128 128),Z4057,Z970⟩⟩,⟨⟨Z186,(R Z1364 u28 28),Z3328,Z186⟩,⟨Z503,(R u37 (R u1 Z1666 1) 37),Z3897,Z503⟩,⟨Z798,Z2243,(R Z3992 u48 48),Z798⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z2593 u116 116) u122 122),Z4077,(R (R Z1073 u69 69) u117 117)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1498 u94 94) u125 125),Z3471,(R u71 Z330 71)⟩,⟨Z594,Z1818,(R Z3932 u120 120),Z594⟩,⟨Z859,(R u109 (R u101 Z2317 101) 109),(R Z4014 u124 124),Z859⟩,⟨(R u71 Z1161 71),(R u52 Z2664 52),Z4120,(R u71 Z1161 71)⟩⟩,⟨⟨Z436,(R u30 Z1517 30),Z3644,Z436⟩,⟨Z682,(R u57 Z2067 57),Z3954,Z682⟩,⟨Z915,Z2382,Z4034,Z915⟩,⟨Z1219,(R (R u57 Z2929 57) u58 58),Z4145,Z1219⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
