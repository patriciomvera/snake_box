import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2272157 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 3959840803) (lf 130857387475110) (lf 17314365444)) (node (lf 1761431) (lf 12819325087) (lf 9445818463007429755056) (lf 1761431)) (node (lf 12819095703) (lf 14832771277) (lf 3277079) (lf 12819095703)) (node (lf 30788876009480) (lf 123709890977949) (lf 1966192) (lf 30788876009480))) (node (node (lf 24740957888517) (lf 1515673) (lf 62129722712109) (lf 24740957888517)) (node (lf 7969822190145161560200) (lf 141300197744829) (lf 8523800663) (lf 7969822190145161560200)) (node (lf 53328528744465) (lf 132506252353741) (lf 3277117) (lf 53328528744465)) (node (lf 33538393350181) (lf 140202833862875) (lf 33538393350181) (lf 33538393350181))) (node (node (lf 2214731785) (lf 103366643761306) (lf 69826438324327) (lf 2214731785)) (node (lf 33537319477269) (lf 56630687899719) (lf 140754603065534) (lf 33537319477269)) (node (lf 123705863905425) (lf 6174572564) (lf 3244369) (lf 123705863905425)) (node (lf 7449468967) (lf 141302345474265) (lf 7449468967) (lf 7449468967))) (node (node (lf 15944596496389) (lf 35738356244511) (lf 62129722499121) (lf 15944596496389)) (node (lf 8117414157133615890572) (lf 8560262142083443753096) (lf 3285391) (lf 8117414157133615890572)) (node (lf 3020201989) (lf 119311374549144) (lf 3309935) (lf 3020201989)) (node (lf 4362477613) (lf 7315431461) (lf 4362477613) (lf 4362477613)))) (node (node (node (lf 4630618117) (lf 12819308695) (lf 16108036296) (lf 4630618117)) (node (lf 13745439023113) (lf 17114325151) (lf 974899) (lf 13745439023113)) (node (lf 18144022470681) (lf 14832738445) (lf 3326241) (lf 18144022470681)) (node (lf 32438747504683) (lf 53332690034775) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 112710479126669) (lf 34638710399027) (lf 62129722466349) (lf 112710479126669)) (node (lf 50031738740763) (lf 7121298999747529801888) (lf 8523833403) (lf 50031738740763)) (node (lf 87046201075363972919820304) (lf 132505178546321) (lf 3211591) (lf 87046201075363972919820304)) (node (lf 6936768500368374268044) (lf 140202699579551) (lf 6936768500368374268044) (lf 6936768500368374268044))) (node (node (lf 5436088337) (lf 35738221912093) (lf 13503584177088541573166) (lf 5436088337)) (node (lf 2213753419977885646860) (lf 127008023060679) (lf 141304358904033) (lf 2213753419977885646860)) (node (lf 2617548835) (lf 531472590289027094) (lf 3277149) (lf 2617548835)) (node (lf 11745452199) (lf 8302034753247350751392) (lf 11745452199) (lf 11745452199))) (node (node (lf 1253525) (lf 69823216705583) (lf 62129789599792) (lf 1253525)) (node (lf 6375612447) (lf 181426532859980) (lf 3227913) (lf 6375612447)) (node (lf 6912532515) (lf 6107586587) (lf 3219847) (lf 6912532515)) (node (lf 62125695672337) (lf 7248314404) (lf 62125695672337) (lf 62125695672337)))) (node (node (node (lf 1122313) (lf 12349390998) (lf 7449960547) (lf 1122313)) (node (lf 252215324504653832) (lf 35738356260897) (lf 811091) (lf 252215324504653832)) (node (lf 53328528793625) (lf 62128917192781) (lf 3326247) (lf 53328528793625)) (node (lf 10994736881380318609451) (lf 53332690001951) (lf 10994736881380318609451) (lf 10994736881380318609451))) (node (node (lf 385055) (lf 4501284810151336230954) (lf 132507057627309) (lf 385055)) (node (lf 10671595675) (lf 9445602264933327044768) (lf 572024230805094494) (lf 10671595675)) (node (lf 123708011454623) (lf 745555) (lf 3162443) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 53332690051153) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 10805715085) (lf 12685107373) (lf 140203907735783) (lf 10805715085)) (node (lf 88521223397517) (lf 1646665) (lf 141304291786976) (lf 88521223397517)) (node (lf 3615787041520735256611) (lf 999917878962077846) (lf 3342687) (lf 3615787041520735256611)) (node (lf 16040452263) (lf 9445746396616225063072) (lf 16040452263) (lf 16040452263))) (node (node (lf 47830836387863) (lf 106115691405487) (lf 132507192074449) (lf 47830836387863)) (node (lf 4228112407) (lf 15705260236) (lf 3162383) (lf 4228112407)) (node (lf 15436464295) (lf 122060556427418) (lf 1277980) (lf 15436464295)) (node (lf 62126769446929) (lf 531485236082262054) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 9740205143287027277828) (lf 532537) (lf 16040943787) (lf 9740205143287027277828)) (node (lf 6789122479188201341064) (lf 292768064666533920) (lf 1040503) (lf 6789122479188201341064)) (node (lf 53328528777241) (lf 62128917192721) (lf 3309867) (lf 53328528777241)) (node (lf 129205167038635) (lf 69825364418591) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 1433759) (lf 4501284809600976371738) (lf 62129856929839) (lf 1433759)) (node (lf 120409073885339) (lf 630853) (lf 572022031244836926) (lf 120409073885339)) (node (lf 106113677893777) (lf 6174687300) (lf 3293515) (lf 106113677893777)) (node (lf 4228259887) (lf 53332488618016) (lf 4228259887) (lf 4228259887))) (node (node (lf 1269909) (lf 12953559197) (lf 1080995317913796782) (lf 1269909)) (node (lf 6936696433977169445004) (lf 43985364615176) (lf 3187075) (lf 6936696433977169445004)) (node (lf 3020202019) (lf 119311441666201) (lf 3309933) (lf 3020202019)) (node (lf 3288719405) (lf 7181492323) (lf 3288719405) (lf 3288719405))) (node (node (lf 14429659287) (lf 17114341567) (lf 9445818464107210014928) (lf 14429659287)) (node (lf 10805829783) (lf 7315529805) (lf 3293455) (lf 10805829783)) (node (lf 3288637449) (lf 6510321741) (lf 1638472) (lf 3288637449)) (node (lf 106114751766673) (lf 131407143297191) (lf 106114751766673) (lf 106114751766673))))) (node (node (node (node (lf 872488965) (lf 1515669) (lf 132506789404873) (lf 872488965)) (node (lf 14429708439) (lf 17114325179) (lf 1007735) (lf 14429708439)) (node (lf 14966579351) (lf 14832738501) (lf 3195163) (lf 14966579351)) (node (lf 30789547114504) (lf 123709890863261) (lf 2080894) (lf 30789547114504))) (node (node (lf 9887797112474236461060) (lf 12953526425) (lf 7315742765) (lf 9887797112474236461060)) (node (lf 1269787) (lf 141300197744825) (lf 7986798679) (lf 1269787)) (node (lf 53330676293657) (lf 132505178579089) (lf 3326269) (lf 53330676293657)) (node (lf 2213825486369090469900) (lf 140202833862871) (lf 2213825486369090469900) (lf 2213825486369090469900))) (node (node (lf 3288473609) (lf 1548349) (lf 69826438324271) (lf 3288473609)) (node (lf 51129505521685) (lf 179226167279687) (lf 140754602934462) (lf 51129505521685)) (node (lf 123708011454617) (lf 1761367) (lf 3260753) (lf 123708011454617)) (node (lf 7449600047) (lf 123709890896033) (lf 7449600047) (lf 7449600047))) (node (node (lf 1946361877) (lf 69823350956091) (lf 62129789829200) (lf 1946361877)) (node (lf 1302559) (lf 745549) (lf 3326211) (lf 1302559)) (node (lf 1409189) (lf 1794139) (lf 3342703) (lf 1409189)) (node (lf 3288702993) (lf 7248560196) (lf 3288702993) (lf 3288702993)))) (node (node (node (lf 2483200005) (lf 104465954029718) (lf 1925227) (lf 2483200005)) (node (lf 18143619768329) (lf 9371810785588751483038) (lf 1007715) (lf 18143619768329)) (node (lf 35736342749213) (lf 15906480269) (lf 3211559) (lf 35736342749213)) (node (lf 32438613270563) (lf 69825498701915) (lf 32438613270563) (lf 32438613270563))) (node (node (lf 112711552966797) (lf 34638710399019) (lf 7315497005) (lf 112711552966797)) (node (lf 1270046982769180699) (lf 9445602264933595545776) (lf 8255266875) (lf 1270046982769180699)) (node (lf 123705863954589) (lf 132506252353681) (lf 3227975) (lf 123705863954589)) (node (lf 8707709976289488486564) (lf 1008928926708973726) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 5436219409) (lf 1423171021246398492) (lf 13503584176538450182190) (lf 5436219409)) (node (lf 3394345040695296950284) (lf 14362935495) (lf 141304358904001) (lf 3394345040695296950284)) (node (lf 2886000675) (lf 122060287959238) (lf 3211615) (lf 2886000675)) (node (lf 12819226795) (lf 9445746397716005191840) (lf 12819226795) (lf 12819226795))) (node (node (lf 1286293) (lf 69823216705567) (lf 62129655382064) (lf 1286293)) (node (lf 2080595991) (lf 1794253) (lf 3178765) (lf 2080595991)) (node (lf 6912598055) (lf 4501428942933745877018) (lf 105563317338136) (lf 6912598055)) (node (lf 4362477585) (lf 1892455) (lf 4362477585) (lf 4362477585)))) (node (node (node (lf 1677795333) (lf 12752044182) (lf 7449960491) (lf 1677795333)) (node (lf 252219172996694024) (lf 35738356162593) (lf 811059) (lf 252219172996694024)) (node (lf 53330676293663) (lf 53331750395921) (lf 3162411) (lf 53330676293663)) (node (lf 10994736881380318601250) (lf 69825498701855) (lf 10994736881380318601250) (lf 10994736881380318601250))) (node (node (lf 148437157003280) (lf 4501284810151336230938) (lf 130307833036972) (lf 148437157003280)) (node (lf 102815008792731) (lf 9445602263833815416992) (lf 572024230805094462) (lf 102815008792731)) (node (lf 88521223381137) (lf 6241804309) (lf 3195211) (lf 88521223381137)) (node (lf 1433647) (lf 53332622934096) (lf 1433647) (lf 1433647))) (node (node (lf 10805715081) (lf 12685107357) (lf 132507192058031) (lf 10805715081)) (node (lf 121506572230797) (lf 44535120437257) (lf 141304291786944) (lf 121506572230797)) (node (lf 1351717) (lf 122060220711062) (lf 3178861) (lf 1351717)) (node (lf 16040583343) (lf 843875) (lf 16040583343) (lf 16040583343))) (node (node (lf 152834129723415) (lf 106115691405471) (lf 132507192074417) (lf 152834129723415)) (node (lf 6375596055) (lf 1679437) (lf 3211535) (lf 6375596055)) (node (lf 3288653861) (lf 1810525) (lf 1409068) (lf 3288653861)) (node (lf 106114751783085) (lf 531481387455791142) (lf 106114751783085) (lf 106114751783085)))) (node (node (node (lf 110511187435657) (lf 4362543129) (lf 130857723322538) (lf 110511187435657)) (node (lf 7969822190145161576596) (lf 292768064398032928) (lf 974951) (lf 7969822190145161576596)) (node (lf 35736342732817) (lf 12396644407632368042000) (lf 3178813) (lf 35736342732817)) (node (lf 128654538801323) (lf 12913153249393756520478) (lf 128654538801323) (lf 128654538801323))) (node (node (lf 11678236816) (lf 105015911211163) (lf 69826572574823) (lf 11678236816)) (node (lf 1286173) (lf 565253) (lf 4686022498755334094910) (lf 1286173)) (node (lf 123705863938193) (lf 6174687252) (lf 3342667) (lf 123705863938193)) (node (lf 7449485359) (lf 123710025212113) (lf 7449485359) (lf 7449485359))) (node (node (lf 1269911) (lf 12684992669) (lf 1144045712696983726) (lf 1269911)) (node (lf 8117414157133615939732) (lf 8560262142083443769540) (lf 3195139) (lf 8117414157133615939732)) (node (lf 3020201989) (lf 123709622395033) (lf 3342701) (lf 3020201989)) (node (lf 4362477615) (lf 6913024035) (lf 4362477615) (lf 4362477615))) (node (node (lf 10671562903) (lf 140200686117039) (lf 8892402629997261095088) (lf 10671562903)) (node (lf 12819112095) (lf 6241755205) (lf 3326223) (lf 12819112095)) (node (lf 252227969962246152) (lf 6510321693) (lf 1753174) (lf 252227969962246152)) (node (lf 132504104607917) (lf 130857454854342) (lf 132504104607917) (lf 132504104607917))))) (node (node (node (node (lf 2483101701) (lf 1351829) (lf 16108036326) (lf 2483101701)) (node (lf 1253401) (lf 140200551866543) (lf 974947) (lf 1253401)) (node (lf 14966841503) (lf 15906480325) (lf 3277083) (lf 14966841503)) (node (lf 30789547098120) (lf 121510666272924) (lf 30789547098120) (lf 30789547098120))) (node (node (lf 9887797121270329483268) (lf 12953526425) (lf 7584194637) (lf 9887797121270329483268)) (node (lf 32437673631771) (lf 141300197744801) (lf 8523833451) (lf 32437673631771)) (node (lf 53330676293649) (lf 132506252353737) (lf 3277119) (lf 53330676293649)) (node (lf 3984712917445207425036) (lf 140202833862815) (lf 3984712917445207425036) (lf 3984712917445207425036))) (node (node (lf 5435957257) (lf 35738222026797) (lf 69826438291503) (lf 5435957257)) (node (lf 51131384602653) (lf 179227241021511) (lf 1153061708313116862) (lf 51131384602653)) (node (lf 123708011454609) (lf 531476438915366982) (lf 3342673) (lf 123708011454609)) (node (lf 11879702695) (lf 141302345474209) (lf 11879702695) (lf 11879702695))) (node (node (lf 1677893637) (lf 69823350956079) (lf 62129789829168) (lf 1677893637)) (node (lf 2214846487) (lf 876621) (lf 3350935) (lf 2214846487)) (node (lf 1368103) (lf 6376104027) (lf 3252619) (lf 1368103)) (node (lf 7583703085) (lf 7248560164) (lf 7583703085) (lf 7583703085)))) (node (node (node (lf 4630683653) (lf 12752191654) (lf 7449976939) (lf 4630683653)) (node (lf 18143619751945) (lf 1581121) (lf 1007699) (lf 18143619751945)) (node (lf 53328528793629) (lf 8707854109071898083468) (lf 3227943) (lf 53328528793629)) (node (lf 58827831861283) (lf 53332690034719) (lf 58827831861283) (lf 58827831861283))) (node (node (lf 253969) (lf 67624193466427) (lf 13429734148749316948012) (lf 253969)) (node (lf 1270064574955225115) (lf 9445602264933595545760) (lf 8255135803) (lf 1270064574955225115)) (node (lf 106113677910169) (lf 1080978823225868432) (lf 3260743) (lf 106113677910169)) (node (lf 8707709976289488486540) (lf 1144036915530088606) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 2951695242168969035784) (lf 1423172670715166748) (lf 132507192090855) (lf 2951695242168969035784)) (node (lf 3394471143134332141588) (lf 15436677319) (lf 141304358772929) (lf 3394471143134332141588)) (node (lf 3422871587) (lf 122060287959190) (lf 3277151) (lf 3422871587)) (node (lf 16040452267) (lf 9445746397716005126304) (lf 16040452267) (lf 16040452267))) (node (node (lf 10537345173) (lf 11732696719070832476190) (lf 141303419363565) (lf 10537345173)) (node (lf 4228112411) (lf 1925325) (lf 3195149) (lf 4228112411)) (node (lf 1324114368627269666) (lf 14967087323) (lf 1245208) (lf 1324114368627269666)) (node (lf 7583834161) (lf 61029808365639) (lf 7583834161) (lf 7583834161)))) (node (node (node (lf 1677860873) (lf 1515577) (lf 7181459499) (lf 1677860873)) (node (lf 252219172996677640) (lf 2398355985748246003744) (lf 679987) (lf 252219172996677640)) (node (lf 18143888220177) (lf 62127843418129) (lf 3195179) (lf 18143888220177)) (node (lf 102816082665643) (lf 69825364451415) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 1302673) (lf 4501284810151336165402) (lf 1957999) (lf 1302673)) (node (lf 12550643867) (lf 1613893) (lf 572024230804963390) (lf 12550643867)) (node (lf 106113677893785) (lf 5570600981) (lf 3244363) (lf 106113677893785)) (node (lf 3288719403) (lf 53332622934048) (lf 3288719403) (lf 3288719403))) (node (node (lf 11879587985) (lf 103916399599773) (lf 140203907735727) (lf 11879587985)) (node (lf 121508719730843) (lf 43985364631620) (lf 141304291655872) (lf 121508719730843)) (node (lf 3020202019) (lf 123709622509769) (lf 3195245) (lf 3020202019)) (node (lf 8781505959783715651750) (lf 876643) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 152837887868951) (lf 12953575599) (lf 141303419363537) (lf 152837887868951)) (node (lf 6375858207) (lf 5436448837) (lf 3244303) (lf 6375858207)) (node (lf 2617548809) (lf 6510321755) (lf 1523770) (lf 2617548809)) (node (lf 132503030849709) (lf 531485236082032678) (lf 132503030849709) (lf 132503030849709)))) (node (node (node (lf 13422952585) (lf 466969) (lf 1941613) (lf 13422952585)) (node (lf 7969822186296669536392) (lf 292766964886405152) (lf 974935) (lf 7969822186296669536392)) (node (lf 53330676293661) (lf 12396716465226405969936) (lf 3195197) (lf 53330676293661)) (node (lf 128655344124075) (lf 12913288357932669026334) (lf 128655344124075) (lf 128655344124075))) (node (node (lf 1187857) (lf 104466222637226) (lf 62129856897071) (lf 1187857)) (node (lf 18143888236565) (lf 1671365) (lf 141304358756543) (lf 18143888236565)) (node (lf 123708011454621) (lf 5503483924) (lf 3178833) (lf 123708011454621)) (node (lf 7449468971) (lf 141302345490653) (lf 7449468971) (lf 7449468971))) (node (node (lf 10335994004) (lf 1564735) (lf 1974385) (lf 10335994004)) (node (lf 8117414157133615939724) (lf 7969930299079227113608) (lf 3227907) (lf 8117414157133615939724)) (node (lf 368677) (lf 123159866687688) (lf 3211631) (lf 368677)) (node (lf 7583703087) (lf 7181459491) (lf 7583703087) (lf 7583703087))) (node (node (lf 14429659287) (lf 140200686117023) (lf 9445818464107209818288) (lf 14429659287)) (node (lf 12819095707) (lf 7315497029) (lf 3211543) (lf 12819095707)) (node (lf 30789547114532) (lf 6241755165) (lf 1835104) (lf 30789547114532)) (node (lf 132503030833297) (lf 130857454854310) (lf 132503030833297) (lf 132503030833297))))) (node (node (node (node (lf 4630585349) (lf 103366442385556) (lf 15638249672) (lf 4630585349)) (node (lf 18143619768341) (lf 17114325167) (lf 974931) (lf 18143619768341)) (node (lf 1318945) (lf 15906611405) (lf 3178785) (lf 1318945)) (node (lf 1400875) (lf 1826911) (lf 1400875) (lf 1400875))) (node (node (lf 95118293082253) (lf 1531963) (lf 7584194605) (lf 95118293082253)) (node (lf 50031738724379) (lf 141300197695665) (lf 8523833435) (lf 50031738724379)) (node (lf 87046200935750735069642768) (lf 123709085524113) (lf 3350935) (lf 87046200935750735069642768)) (node (lf 3984766962290204639244) (lf 140202699612375) (lf 3984766962290204639244) (lf 3984766962290204639244))) (node (node (lf 3288604689) (lf 35738222026781) (lf 13503521126143666995246) (lf 3288604689)) (node (lf 51131384569877) (lf 179227241136199) (lf 140203706269886) (lf 51131384569877)) (node (lf 8265006124671624741008) (lf 531476438915366934) (lf 3178845) (lf 8265006124671624741008)) (node (lf 16040468655) (lf 9445746397716005191888) (lf 16040468655) (lf 16040468655))) (node (node (lf 1946329093) (lf 69823350956063) (lf 508967238280806448) (lf 1946329093)) (node (lf 4228128799) (lf 876635) (lf 3211529) (lf 4228128799)) (node (lf 3154436131) (lf 6376087579) (lf 3187075) (lf 3154436131)) (node (lf 62126769446957) (lf 6577225764) (lf 62126769446957) (lf 62126769446957)))) (node (node (node (lf 4630814725) (lf 12752191638) (lf 7315742763) (lf 4630814725)) (node (lf 252219172996694036) (lf 35738356260913) (lf 1007667) (lf 252219172996694036)) (node (lf 35736342749209) (lf 1712209) (lf 3309863) (lf 35736342749209)) (node (lf 10994736874783114616866) (lf 69825498701911) (lf 10994736874783114616866) (lf 10994736874783114616866))) (node (node (lf 385041) (lf 67624059232299) (lf 132507057873069) (lf 385041)) (node (lf 1270064576834289691) (lf 9445602264933595480224) (lf 2089087) (lf 1270064576834289691)) (node (lf 123705863954585) (lf 712787) (lf 3342663) (lf 123705863954585)) (node (lf 8707709974640019669132) (lf 1843297) (lf 8707709974640019669132) (lf 8707709974640019669132))) (node (node (lf 9731940489) (lf 12953559227) (lf 140203907735787) (lf 9731940489)) (node (lf 3394471143134332092428) (lf 15436792007) (lf 141303419248833) (lf 3394471143134332092428)) (node (lf 6644129827) (lf 118761685827734) (lf 3318163) (lf 6644129827)) (node (lf 12819226791) (lf 9445746397715736690848) (lf 12819226791) (lf 12819226791))) (node (node (lf 1237015) (lf 12953575611) (lf 141303419363561) (lf 1237015)) (node (lf 6375596059) (lf 1925339) (lf 3244301) (lf 6375596059)) (node (lf 15503581351) (lf 14967070875) (lf 94568469331996) (lf 15503581351)) (node (lf 7583703057) (lf 531485236082262086) (lf 7583703057) (lf 7583703057)))) (node (node (node (lf 4899151881) (lf 4362543129) (lf 16040960235) (lf 4899151881)) (node (lf 119307817394327) (lf 292768064666533936) (lf 549504032302579762) (lf 119307817394327)) (node (lf 35736342732825) (lf 62128917192777) (lf 3244331) (lf 35736342732825)) (node (lf 129204361732267) (lf 69825364451359) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 1433745) (lf 4501275802401721630746) (lf 69826572574827) (lf 1433745)) (node (lf 14698127515) (lf 598085) (lf 572024230268092478) (lf 14698127515)) (node (lf 123705863938201) (lf 6241689621) (lf 3260747) (lf 123705863938201)) (node (lf 3288719399) (lf 53332622835744) (lf 3288719399) (lf 3288719399))) (node (node (lf 7674638256168252833928) (lf 12953559213) (lf 140203773485287) (lf 7674638256168252833928)) (node (lf 121508719730837) (lf 40136872591368) (lf 141303352131776) (lf 121508719730837)) (node (lf 303139) (lf 123709622509721) (lf 3244397) (lf 303139)) (node (lf 1450033) (lf 811043) (lf 1450033) (lf 1450033))) (node (node (lf 1253527) (lf 12953575583) (lf 141303419363505) (lf 1253527)) (node (lf 3468267126628559306774) (lf 6241787981) (lf 3260687) (lf 3468267126628559306774)) (node (lf 3288653833) (lf 6241869853) (lf 1572928) (lf 3288653833)) (node (lf 132504104607919) (lf 131407277777063) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 1155085) (lf 1581241) (lf 7584194667) (lf 1155085)) (node (lf 7969822190145161576584) (lf 106115691421873) (lf 8523800679) (lf 7969822190145161576584)) (node (lf 35736342700049) (lf 12396716473473078755344) (lf 3244349) (lf 35736342700049)) (node (lf 1417261) (lf 12913288357382577635358) (lf 1417261) (lf 1417261))) (node (node (lf 1140957193) (lf 104466222637210) (lf 69826572574767) (lf 1140957193)) (node (lf 18143888236557) (lf 1630279) (lf 140754603065566) (lf 18143888236557)) (node (lf 106113677861009) (lf 50583038361620) (lf 3211601) (lf 106113677861009)) (node (lf 4228243495) (lf 123710025212065) (lf 4228243495) (lf 4228243495))) (node (node (lf 1220629) (lf 35738356244527) (lf 62129856716849) (lf 1220629)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 3252619) (lf 8117414155484147122316)) (node (lf 303109) (lf 123159866687640) (lf 3285391) (lf 303109)) (node (lf 62126769446959) (lf 7315677253) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 1302679) (lf 12819325103) (lf 9445818464106941382832) (lf 1302679)) (node (lf 14966579355) (lf 7315628109) (lf 3227927) (lf 14966579355)) (node (lf 26390829498376) (lf 12839366271999406604316) (lf 1884262) (lf 26390829498376)) (node (lf 132504104607889) (lf 127558852591782) (lf 132504104607889) (lf 132504104607889))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161609d812b0075 0xba426e85650a69 0x137c26e45878002 0x15a427944dd8002) (w 0x137e000803309b6 0xf322c4c0770421 0x48c14c458b8656 0x6760ce81ac8b1b)) (q (w 0x13ea2c7c2b50679 0x14bc27dc03309ca 0x164e01381b08b23 0xa722cac1410075) (w 0xe3c1da4597822e 0x166e037820e8b33 0x85c14d459d84ba 0xdec08e83b48b3f))) (q (q (w 0x168e03b820e8b43 0xba427985690a65 0x73c0b845a58066 0x14522d3c211041e) (w 0x15a428145158ad2 0x16a61bd83408a07 0x82a2d5c32f0679 0x3ec01d45ad84ea)) (q (w 0x9ce139803a8b5f 0x131a2d8c3d307cd 0xb241a743f987f2 0x14b62af852c869f) (w 0x83a2d9c1cb0075 0x9f401d45b584de 0x103c0c945b784f6 0x16ca0d3c1a3034e)))) (q (q (q (w 0x16ce11f824101f6 0x9ca2dcc38f0969 0x139429d427184e2 0x1396140820e84e7) (w 0x8e22ddc3a30985 0x9142ba4415882a 0x16fe13f823c8b7b 0xba22e0c251047d)) (q (w 0xb241a945c38a66 0x171e21d84628b8b 0x8fa2dfc1950b7d 0xec2e4c0b30502) (w 0x12a411845cb8b7e 0x12e424184b68b9b 0x12e61978346896f 0x173e206841107c5))) (q (q (w 0x174602180410535 0x174e11f836f098d 0x136a2eac31908d5 0xf4c1f245d78ad2) (w 0x136429882e88bb3 0x1540e3803a89b3 0x1e603c834c838f 0xea2edc3290075)) (q (w 0xfea2eec1ff03ee 0x1ec01d45df8592 0x13dc2af85248bc3 0x13aa136c03304da) (w 0xba401185310ace 0x842292c3110632 0x4bc2ca453180fa 0x178e12e82128b2b))))) (q (q (q (q (w 0xb5421a82bf0801 0x5c04845e588d2 0x17a60b283f28bcf 0x138617484e10a6d) (w 0x61229bc245052d 0xac070415b82b6 0x17b600b80948bd7 0x1f410745ef8232)) (q (w 0x17ce15b83408be3 0xa722fac2b70b55 0x124419e45f783da 0x48c04745f987ce) (w 0x17f615b83e88bf7 0xce22ffc3d307c5 0x45c14c4601865e 0x14d629a82e88c07))) (q (q (w 0x842301c2470c05 0x18c2f746058102 0x182603b80988c0f 0xa72305c32f0675) (w 0x159c278460d823a 0xc74307c0330a7a 0x9740b2820c8c23 0x17c230ac17d0c27)) (q (w 0x164070461784ba 0xf4c1f7405981ba 0xca30dc2c10c33 0x7cc01d44f389e6) (w 0x5a41f9461d83f2 0x17fe15b85fe8c3f 0x161a310c48d0675 0x81a311c3d907b6)))) (q (q (q (w 0x724109462584b2 0x83c0e785ae8c4f 0x59410945af8422 0x14ee29d82e88c53) (w 0x13a21fdc45107f5 0x10640cd44e98aca 0x18b600881808c57 0x27a317c32f0691)) (q (w 0xa2401d463180fa 0x9d401d4289850e 0xc0416d463384ee 0xcd41f343038606) (w 0x7cc15746358922 0x11f231bc5b70076 0xe1231cc44f085e 0x114423f463b8176))) (q (q (w 0x157c27b463d8806 0xc3c21a846889ef 0x13c42b385068c7f 0x9cc28445078066) (w 0x18d419c427385d2 0xc04183847c8a13 0x190e0cc823c8c83 0x83a1a8c07d06a1)) (q (w 0x15a42ae40838106 0x14ce17484470a66 0x7d60fe81f50075 0x83a1fcc3f90425) (w 0x136c00046458102 0x42eb84fc89b7 0x13de27b80328baf 0xf4c1f846478a02)))))) (q (q (q (q (q (w 0xf32325c43b0c93 0xe9431fc4c50c7e 0x18aa326c5b7099a 0xa0c263462b839a) (w 0x179e10e85e68c9f 0xca000c4e30001 0x13c401944e389ea 0xce27c803289e3)) (q (w 0x144a174c53905d1 0x159c27844f58ace 0x13b62b484ec89e3 0x155227cc5690a39) (w 0x15a426d45138ad2 0x14762b485c289b7 0x13fa295c5650a55 0x159428644ff8aca))) (q (q (w 0x14e62af85428a1b 0xba2019c54f0065 0x149c28842e98a9e 0x148e29385228a23) (w 0x172a000c5270001 0xf5c24b452784aa 0x6c19480568a87 0xf2419284d28a9f)) (q (w 0x190c17845558796 0x159622b841a8abf 0x11aa2b3c15d0309 0x78429b456983ca) (w 0x170e18885a48a6f 0x104c0198561088d 0x12a42598239037a 0x172e21385fc837b)))) (q (q (q (w 0x602328c3670159 0xf6c0a846538026 0x5c0c246558316 0x5409080948caf) (w 0xe2c1c985a48cb3 0x63c05682388cb7 0xcc27b85190a0a 0x197e03185708cbb)) (q (w 0xb12330c2b70bf1 0x12ca331c4e30a56 0x16e2332c49f0876 0x10dc28e45b98942) (w 0x19a61f581708ccf 0xf9a335c2b707cd 0x12a4332466d856a 0x19c625485b88cdf))) (q (q (w 0x19ce031837b0675 0xf9233ac2b705b1 0x98c2dc467782ba 0x42a246798952) (w 0x14f233ec31f0cf7 0x19fe18e84d989b2 0x1a06132826709c5 0x84a341c02b00b1)) (q (w 0x1a1e0b2868580de 0xff2301c2630c05 0x142a344c17d02ca 0x12d2345c16d09b6) (w 0x107c232468d84d6 0xa8c109468f886e 0xdd419d42a38422 0xf541f246918662))))) (q (q (q (q (w 0x117c25b4693883e 0x127c2584695876e 0x95c2b946978876 0x1a6e03585708d33) (w 0x75c0f286990565 0x1a7e13b85dc8d3b 0x1472337c2630cdd 0x1a4c1f486a18572)) (q (w 0x55c0af84da8d47 0x1a4c35085f88d4b 0xaec26d46a18d4a 0x10fc25946a7867a) (w 0x199a354c4a904d2 0x199e23584650622 0x199c21084290a39 0x18d424b46ab83ca))) (q (q (w 0x1a32356c15707ae 0x1d2357c4a90726 0x1ab2358c4f70a02 0xc6402646ad8402) (w 0x4a2026c01503de 0x3a425a41298a0e 0x3cc34646b381ce 0x175c03a468d8952)) (q (w 0x8da35ac32f0baf 0x6040f2814b049a 0xdaa35bc201030a 0x1ae619883750716) (w 0x1a82026c1210099 0x1ab426d46bb8d22 0xcea35ec6bb00ca 0x23a35fc33106ca)))) (q (q (q (w 0xa6a360c10f01e6 0x23a361c1eb023e 0x1b1625486b30d1a 0xa5a363c54b0735) (w 0xa62364c1db04be 0x13ca365c10f04c2 0xf7428e46bb8d76 0x1b3619d849706fa)) (q (w 0x29c1bb86bf06d5 0x31419d46cf8662 0x1b4e10084da8da3 0x125c25883ed0589) (w 0x1d4197838f068a 0x138c29584f70a02 0xfb625484f30da6 0x524352850b02d9))) (q (q (w 0x60c23481850876 0x2540248047005e 0xdfa369c21d002a 0xcbc2d5833b05f6) (w 0x13dc2a3854d0736 0xdfa2a3c6bf09e2 0xbec1bfc4e10a92 0x138619785ab0676)) (q (w 0xbee19d82fb0679 0x3c0c245498a3a 0x704234400f8026 0x11ac17e83408dab) (w 0x137236bc31106f2 0xf5424b86d98402 0x1b6e34882fb0a3a 0x147236ec32f00e9))))))) (q (q (q (q (q (q (w 0x1b7417d86db0956 0x13cc27b84e30a02 0x97c14d46db8d22 0x150a370c1db0dbf) (w 0x105424b45438402 0x12ac0c68238882b 0x137428e86e38402 0x1b9618e85410a7e)) (q (w 0x11ac0e083e102f9 0x1192373c1dd08d2 0x6fc0e1817d07c2 0x55c26d46e983ba) (w 0xc741cf83b68dd7 0x13c427b853d0a9a 0x48c10e85ed0dc2 0x1bb60f6829a8dc3))) (q (q (w 0x1bb412f86470db9 0xd02323c21d011e 0x11ac36ec2f705ea 0x98408786ec8ddf) (w 0xc741dc46f1843a 0x1bd603a80928de7 0x60237bc3750769 0x6ec25946f9802e)) (q (w 0x1bf613185368df7 0x1bfe0c2808d0535 0x137427984390a69 0x91c306443989b6) (w 0x5f400281828e03 0x1c0e17d837e800b 0xa62382c6bf0676 0x13ca383c247023a)))) (q (q (q (w 0x199e23586670632 0x252384c15302f9 0x18a2385c015023e 0x3c4047470d84ba) (w 0xaa2388c1110e1f 0x55c1f24713843e 0x7b4091829c8e2b 0x4a238cc21d0e2f)) (q (w 0x10dc2f6851d0d9e 0x11ac23286dd0636 0x13ec2a284f30952 0x10dc19785488253) (w 0x12d425986bf0736 0x1c6e00a81848a93 0x12e238ec3250799 0x7040be471f893a))) (q (q (w 0x12a413481d90966 0x5408a809483b3 0x1c860f18184822b 0x1c4a391c15709b9) (w 0x91c2cb472584ba 0x11ac36e84388e4f 0x704279472988ca 0x1b52395c4650d46)) (q (w 0x147429f84f30636 0x5436ac72b084a 0x1cae32b817d030a 0x183c18d472d8d26) (w 0x119423581c10e5f 0x112c0b484dc8e63 0x70401984e30ac2 0x13c40b384dc8e67))))) (q (q (q (q (w 0x11a418d85410a7a 0x61400980150e66 0x7b410e865702fa 0x138a0b3c2e705c6) (w 0x23426e81830382 0x974361829b0e52 0x7b42328435098e 0x109420f858685cf)) (q (w 0x57c0ab82e70e6b 0xd8c1d0872d05cf 0x60a396c3af03da 0x12e403780890c52) (w 0xe8c2bd849d09c2 0x8741738387097a 0x135c1d784d303da 0xc6a173c45d051a))) (q (q (w 0x5c00a84bd8cf6 0x1a14049462985c6 0x1ccc361811f04ba 0x11ac314818302ca) (w 0x1bc40f6821d08ca 0x23436f84e28cf7 0x84c0b28183002a 0x1374013805b0512)) (q (w 0xcf402f80e101b6 0xb9c198867b07c2 0x12bc1d7815f02ae 0x134c0f687270ae2) (w 0x1bc422e828d09ae 0xb9e2b6821d0aea 0x5433dc1670da9 0xb9c32b817d030a)))) (q (q (q (w 0x15b437881ed043a 0x12bc26b83af0aea 0xb9e22e828d09a6 0xb9c205868305e1) (w 0x135c26986f10e5a 0x1c9c2b8845d051a 0x15b42ba821d03da 0x1a0e13c820e85cf)) (q (w 0xc4421c4685843e 0x11ac18c846508d6 0x10e60af81570e6a 0x59410f82790419) (w 0x87421c86d582fa 0x9c2db87128873 0x18740a981b10e27 0x1574225472d81c6))) (q (q (w 0x1a4c23285d90d46 0x1b5610e86d48e6f 0x18c1bd80a50195 0x6c42b8801f014b) (w 0x187436a81530e5a 0x134421c80e30222 0x161a065c45d075e 0x1cd423584df062a)) (q (w 0x1264354815f02ae 0x874347872b0d1e 0x17c2f58570862b 0x1b5619886910ce6) (w 0x9402c80a50ae1 0x57c0ab84dd09de 0xc401681110e6e 0x32c21c841d0616)))))) (q (q (q (q (q (w 0xebc26884af0daa 0xbcc0cf845d0aea 0x1a8c212851c814b 0x1bc34240cb8d26) (w 0x19435684dc8617 0x138c27986a109df 0x125c100816c8d0b 0xf7c287843b02fa)) (q (w 0xcf401984b107c2 0x1b4c36785470252 0x87424c86a90952 0x126c1f7450f8662) (w 0x11942bf82bf07be 0x15ec21a845706a6 0x16dc1c38389098e 0x28c02d802706d6))) (q (q (w 0x17c2b880db01c2 0x1a4417886730672 0xd8c256833106ea 0x15f42ba80a50872) (w 0x2341dc40a5899a 0x12b41ba84610d6e 0x55c05180cb07ca 0x15c426e80db07ae)) (q (w 0x1aec02f806300ca 0x13c427184f30a36 0x15f405281dd03de 0x15dc10e8575099a) (w 0x54c1538206814b 0x5411a81850e4a 0x138c051818f049a 0x137406d85170a3e)))) (q (q (q (w 0x18c03286ad0ae2 0x1a3c18a850f00be 0x126435484a90aee 0x13bc35f42a7843a) (w 0x1c9434284e3096a 0xebc15381d703de 0x134424c84a90d52 0x11742ba80a50b06)) (q (w 0x382052c577033e 0x17c03185710e26 0xc2c2be8111011e 0xa9e071861d099a) (w 0x147c0c7824d0469 0x137407784370a2e 0x12d4259806300ca 0x12a413586c50d5a))) (q (q (w 0xc415385830932 0x67c1738577014a 0x2962b6821d0aea 0x11942ec86930895) (w 0x3be0f2842702ba 0x60a153c4290ddd 0x158407742e78d0e 0x1b2437886fd0066)) (q (w 0x9140f2829d023e 0x1af439840ef843a 0x121424582b909e6 0xf941f481c1002a) (w 0x119432b817d030a 0x9160f2842702ba 0x1c41a44315843a 0x100415f82c90af6))))) (q (q (q (q (w 0x59424284910afe 0xf942ec84350af2 0x574232865702fa 0x15cc0f28315084e) (w 0x15b410e8575014a 0x1b842658576814b 0x126424e82fb0b06 0xc563488581090e)) (q (w 0x97c1a4c0130db5 0x48c2fd829b012a 0x7ec392436b8cb2 0x108c20685730966) (w 0xae429d83d507ca 0x13cc35284a90bf2 0x100c2ef43df89f6 0x60c00b84298af2))) (q (q (w 0x11140e0857b0afe 0x9a42598671086a 0x132c2c184a907be 0x196418a836b0aee) (w 0xdae2c0821d0d22 0x5f41cd86a50a95 0x151c0e0844309c2 0x98c25a84b30d7e)) (q (w 0x1c9c38584990952 0x133c26485770b06 0x160410e836b0afa 0x59402d821286d7) (w 0x60a22bc15702a2 0x142c00a846182da 0x115c26e84db09c6 0xa6c12e825f0456)))) (q (q (q (w 0x132c2bb8123053a 0x121424c849b0b06 0x14ea270c21d0912 0xf9c25584ad0572) (w 0x13741eb81570d5a 0x1b7a277c4fb09c6 0x1c24103450f8246 0x9a4259821f0382)) (q (w 0x15dc26585830952 0x19402f84ef0a1e 0x152e2f186c28a37 0x1bc2a582a30aed) (w 0x4840c1809302ca 0x874270851b002a 0x18c2b880db00ca 0x60a151c05f0ada))) (q (q (w 0x12cc277808d0382 0x12a413186c30536 0x13242bb85830932 0x194151857d099e) (w 0x16042b6821d06d6 0x76c1a480948547 0xd2632c81230bf6 0x12a41ef87250df5)) (q (w 0xd242bb84cb0b06 0x8743488659062a 0x12d21b5c1d70b02 0x180c13183df8a8e) (w 0x1c2c0ed84990952 0x133c26485770b06 0xdac270c21d0afa 0xae4216436b8b02)))))))) (q (q (q (q (q (q (q (w 0x16de1f3818d0a37 0xa240ab845707ca 0x138c013855309ba 0x7ac0ed857309e2) (w 0x160c265857703c2 0x160424484850932 0x7ac0ed84ee8bc7 0x8d4209818e8d43)) (q (w 0x147c27181e3049a 0x12cc26e81bb0a2e 0x160c25487250d5a 0x178c35085770996) (w 0x28c2b881d70b02 0x1942b880db01c2 0xa8c1b5805f00c6 0x43c14d41e38ada))) (q (q (w 0x1264362423584c2 0x4c17b86e4849b 0x25407583b5076e 0x1c442fd86c10bda) (w 0x15f42bb81110d22 0x9342c184c90996 0xa8e0168581043a 0xa2422a816f03a9)) (q (w 0x8e42c1857f030e 0x122424184990936 0x105419a83e283ab 0x8e40c7840f07aa) (w 0xadc19b86f286d7 0x1bc31344158572 0x5e420e80930356 0x10541f383e302a6)))) (q (q (q (w 0x15041b58493050e 0x19435684dd0a2e 0xce20d5c57303ae 0x150429a841506f2) (w 0x15fc0cb856486d7 0x5a405b82f1083a 0x13740ab815107ca 0x12ac256822f06d6)) (q (w 0x6ac247848b091a 0x1942c084c90afa 0x15cc05180630ae2 0x15e41aa8554845f) (w 0xe1c1cc80170af6 0x12a434684b50126 0x754117858309aa 0x15cc01580270076))) (q (q (w 0x8d429b829903ae 0x8741468261021e 0x38c01680310b02 0x15c406d80a301c2) (w 0x78c151805f00c6 0x1264357422f8ada 0x133c265857d0b06 0x16040f1822f0aee)) (q (w 0x60a052c575014a 0x15ca0f1c1850292 0x15c4077c25b01de 0x8be10e81ed0e4e) (w 0x15dc12b82450ae5 0x160a117c21d045e 0x98c151c57d0992 0x120e14e82970246))))) (q (q (q (q (w 0x1c2c27083150691 0x96c32f8581043a 0x90c24181e10ae6 0xc561178581043a) (w 0xfb435a815503b1 0x23c04a80130693 0x18c08a86730c0e 0x15c42b981190932)) (q (w 0x96412b857d0b06 0xc542bb84cf0996 0x8be10e822f0b02 0x934047830b0b05) (w 0x9642b880630212 0x42436585768213 0x15d40528243045e 0x17ea052c56d043a))) (q (q (w 0x7b4378850f0d62 0x8be10e849d0e16 0x103400b87330305 0xd54234846b0af2) (w 0xe8c1e683cb061e 0x15ec007822f0afa 0x1bc4243849d067a 0x160c10e870b03da)) (q (w 0x14ec1ee84de845f 0x13ec1168013092e 0x1bb404a86470452 0x48c38c850f0d22) (w 0x1c2c0f686f10dae 0x1a940b3430b843a 0x1bc4279830b0d0a 0x14ea0b3c21d0e16)))) (q (q (q (w 0x123425584ad05f6 0x1bc427d8167062b 0x1ca20b3c21d0e16 0x18a40c143dd8e6a) (w 0xcf437383e10e62 0x55c1ee82e30662 0x19ec0be42e383da 0x7b437882e30d26)) (q (w 0xcf2171c21d0e16 0xf7615b81570d6a 0x87417185e70cae 0x612171c1ed0de2) (w 0x59c171801302be 0x8bc18581ed043a 0x59e2b685750b02 0x1aa4131830b07bd))) (q (q (w 0x1c2c0b384990952 0x16040f687270de2 0x59e2b68575043a 0x8ac271845709b9) (w 0x48c38c850f0dda 0x7b4378821d009a 0xf2c1aa832c8457 0x8ac2be83a3079a)) (q (w 0x15cc01580270512 0x1c9c2b886f1048a 0x122400f858103da 0x15ec24c8583090a) (w 0x13ba115c21d093a 0x1940f6804d0a1e 0xe9407e863e809b 0x594037854a845f)))))) (q (q (q (q (q (w 0x5408f81830126 0x8bc01d81b309de 0x8be2b6806503da 0x1aa413186c309dd) (w 0x1342be822f0b06 0x9141158573004e 0x19406d80e1003e 0x15c4378816700be)) (q (w 0x8742c081ed0e4e 0x15c4077856d0aea 0x15d42c081ed0e4e 0x15ea00fc56d043a) (w 0x1362c184510852 0xe8c2c582890989 0x17b4091857d01df 0x15ec2bf8451009a))) (q (q (w 0x126424e849b0b06 0x76c287404d843a 0x17ec04a80130db6 0x125a0b3c70b0246) (w 0xb1426e83d30402 0xe8c2bd832f068a 0x15e419283cd070e 0x14bc18a86a50cc2)) (q (w 0x8ae27d84e309e6 0xe9401d802700b1 0x15e400b8674845f 0x15ca171c30f064a) (w 0x14dc1218571045e 0x76c12f86c90e4e 0x16ac15d822b0366 0xb8c1e683a30af6)))) (q (q (q (w 0x59c2be85830e16 0x7c2ba821d009a 0x1d20b3c56d014a 0x151c28085fb0cf2) (w 0x874301870b09ee 0x8ae2548263096a 0x8be1e683250af1 0x143c0c1857d002e)) (q (w 0xe1c11581db0382 0x12a413184b50966 0x8742ba804d02ce 0x136052801f0ada) (w 0x18f419481d50075 0xfca0b3c49b0afe 0x14ac1e9822b8586 0xc7431e85410afe))) (q (q (w 0xc2e2bc845d061e 0x15f417183a30799 0x17e415c830b076e 0x59c2bd821d0bda) (w 0x1c4075817902ee 0x2540eb85830af2 0x8d412685ed011e 0x38c3608261021e)) (q (w 0x8742ba870b009a 0x136052801f0ada 0x59e14d825d0981 0x13740ab841507cd) (w 0x76c27884e30a7a 0x15f4091816703d6 0x15ec2bf845101de 0x874242849d0936))))) (q (q (q (q (w 0x3be2b6806508ba 0x540b3c2e70125 0x143c14d825d09de 0xb9e2b680650246) (w 0x21c0c1870d0535 0x15ec25c806f0112 0x138a044c3870746 0xb8c1e6430b823e)) (q (w 0xb9c2be8089065b 0x87407786a10ada 0x15f2044c56d00ca 0x15b414d8123065a) (w 0x98c25a83870d42 0x2242c184990952 0x2262b68065043a 0xf9c15c84d90829))) (q (q (w 0x12b41b584dd02ae 0x6ac245848d0956 0xe8417840ef80ca 0x15f417183cd0c72) (w 0x28c0eb845d01de 0x17c070802b01b6 0x3be2b980630ae2 0x12d42be83870659)) (q (w 0x3bc2c184a90d5e 0x28c013803b03aa 0x15cc12180db01c2 0x8d429b829903ae) (w 0xb40718261021e 0x18c2b880890062 0x15d400f804d00be 0x7e2b6821d014a)))) (q (q (q (w 0xab2016c21f0561 0x10e42bb4031843e 0x18da026c6910b06 0x9e415740898c9a) (w 0x15cc12b808903f2 0x9e40184089848a 0x15b20d5c57701df 0x15f42c085770112)) (q (w 0x16042c1821d009a 0x87c34e404d8ada 0x160402685770113 0x42608480ee809b) (w 0x15dc2c1821d009a 0x964077404d8ada 0x134077c0630ae2 0x1362bb856d0b06))) (q (q (w 0x126435486d30d75 0x152412e803083ab 0x13cc254857703aa 0x1aa436984f70a9a) (w 0x108409440318932 0x79415386ab0a3a 0x95c2b885730d9e 0x1b4c279803104b2)) (q (w 0x126435484a90aee 0x87c3124031843a 0x13bc00a818502a6 0x19402f86a90aee) (w 0xc404480630ae2 0xc624c8577043a 0xf2c2bd83550af1 0x24c1c38399002e))))))) (q (q (q (q (q (q (w 0x1abc35984b50afa 0x12a4018826b0d1a 0x8742c0804d0932 0x14e42a640318ada) (w 0xed436e839f063a 0x464303832f0772 0x454348867306f6 0x40c2f3822e809b)) (q (w 0xb410785dd00de 0x56a044c279043e 0x2242be41298026 0x6ac12c8571009a) (w 0x160c22e8577043a 0x4242c1857701de 0x15dc2b6821d0b06 0xacc34f82ac809b))) (q (q (w 0xd22077c21f0113 0x181c067808f0042 0x1264339837b0232 0x23a010c21d022a) (w 0x8dc19780bf00ea 0x5540c586cd0346 0x13fc27986cf09ba 0x1b6410e811509c6)) (q (w 0x2fe10e811509c6 0x110c24a82fb0b0d 0x62425981550462 0x426254826903b2) (w 0x18cc25a83870b15 0x42405f415b84ba 0x20c2bd85ab001e 0x56c01681d70bba)))) (q (q (q (w 0x15cc36780210afa 0x90c12c82570ae2 0x126410e821f01de 0x96407740218952) (w 0xb62bb80630ae2 0x874016824d0041 0x7c018804d0aee 0x7e052856d0aea)) (q (w 0x1c52010c05f0b1d 0x3ac11c402d87ae 0x95c2b7403181e2 0x20c30e404d84b2) (w 0x10dc25940a58552 0x7ac08f829c817f 0x56e22184b28213 0x106a0c4c2e90ab1))) (q (q (w 0x57c2fc418b832e 0x99414b41ab8576 0xf5c26e41d583b6 0x113c25f41d98a6a) (w 0x8c61ea83e2845f 0x8d60e081bb02f9 0x39607280f30769 0x1ae2079c3d50ced)) (q (w 0x7b42cb40a7814e 0x936040834e848b 0x85c03181170bd9 0xf8c248833884d3) (w 0x7ec12b82b2854f 0xabe03884de84af 0x3ca171c2210421 0x5bc2f040f38846))))) (q (q (q (q (w 0x88c319820d041e 0x4c030809485cf 0x5ac2c882c280c3 0x14d2196c3f107de) (w 0xdae16183498a56 0x3b401284ed09e5 0xb72067c0cd019e 0x2d411f40ed856a)) (q (w 0x66e0e4819a873f 0x81a1f6c5290585 0x48c2cf441580d2 0x10a61c783b28843) (w 0x170a21cc42708c9 0x129c25844438632 0xf9c00880ec88af 0x120e25385a481db))) (q (q (w 0x199425b84a50cb5 0x77c14d44858876 0xcbc1a241df84ca 0x120e25284828913) (w 0x8a247c1650b11 0x186a26ac4f109d6 0x186226cc4a10876 0x169226fc49f0876)) (q (w 0x83a21bc43f086e 0xe242d244e181f2 0x49414e43898722 0x19426d44ef83d6) (w 0x44608880928a1f 0x114425f81050981 0xe8c26484be8a2f 0x18f428b85da8a6b)))) (q (q (q (w 0x14de22683fc8a2f 0x14d229cc44d0bbd 0x6dc1f8454988a2 0x3d427141b78376) (w 0x6e41dc83b50096 0x153621d83f08a97 0xf920ecc3d503b1 0x12441f145558926)) (q (w 0x7404f4565867a 0x164622684008b1f 0x192a2cbc2bd05b5 0x9bc155459f893e) (w 0x99422284b28b87 0x12341a24445893e 0x37a2edc38f0b72 0xdaa2f0c255016a))) (q (q (w 0x8321b5c38f0716 0x85c12245e384de 0x9060cc8240848b 0x5f2301c36d0759) (w 0x61c0d6461b83da 0x189605180d30472 0x1ae229cc4030a71 0x80432a4627894e)) (q (w 0x29e25680a68c53 0x42231bc2170e15 0x8643764109842e 0x191e12a839e8c7f) (w 0x176a326c4ad0d9d 0x10bc17844a18942 0x141c09344318862 0x176e111820e8a0f)))))) (q (q (q (q (q (w 0x24a05cc0b9047d 0x12c2090c121002a 0x15920e1c4b50386 0x14940d24565856e) (w 0x149603281aa834b 0x6a420e815307c9 0x1bc0474655835a 0x197e04581828caf)) (q (w 0x10ca33ac15d0bb1 0x82402e467b833e 0x542104c0b5073e 0xb40b6468587ae) (w 0x1a7e06086d08d3b 0x14ba350c1ed052d 0xbdc1db452f8002 0xf434042f7876a))) (q (q (w 0x1a9607880928d47 0xfea355c4550075 0x13242c043fb8806 0x1ae618e83b28d6f) (w 0x20a35dc01b0075 0x49a041c03b0512 0xe04178412784e6 0x4fc096803a84e7)) (q (w 0x18f6194863c8d7b 0x88c35e816f0b59 0x1b2e05a805c8b5b 0x1b2a366c1330b5d) (w 0x25c36646cb80ee 0xa2c01a801c812f 0x3ec00e80988d9b 0x44c1da46cf806a)))) (q (q (q (w 0xadc28485f28227 0x1b460b2817c8a13 0x83c04c816f0d99 0x19e42ba46cd8422) (w 0x76c14d46798af6 0xd22369c4e30d02 0x129425382c505ea 0x16e425086010766)) (q (w 0x10341f24349871e 0xdd428e440d87aa 0x138a250c3b505ee 0x1a022dcc10b0236) (w 0x1b436546d583d6 0x1f41ac86cd0d97 0x25e110809700da 0x160c04b86cb0cf1))) (q (q (w 0x1b3a04bc5770afa 0x15ba365c28b00d2 0xa5c14c81e1023a 0x1b3610c824304a2) (w 0x15c42bc837b0a11 0x1a4366820702a6 0x88403e820f04ba 0x88403e820f0d96)) (q (w 0x5bc1ac80970afa 0xa72365c07d05c6 0xd22366c21903c2 0xb442b8857b06f6) (w 0x83c12e83eb06ba 0x25e04b86cb0442 0x25a1a4c38f0e3d 0x15dc2be858300ee))))) (q (q (q (q (w 0x5c60e48170812f 0x1a021aec213047a 0x72411e46cb89fe 0x141a36bc27f0416) (w 0x7ac28340418082 0x832283c2970532 0x19aa36cc23d02e2 0x1dc2d3466b87a6)) (q (w 0x25e04b82210b4f 0x12cc22284410cb5 0x1b6e2d08570888b 0x1b3236fc38b0ded) (w 0x14c2d746e18492 0x1b9603e809d0136 0x26c36b80530075 0xfac2d34053813a))) (q (q (w 0x1394029409d8442 0xa6436a829c80a7 0x14a272c1d50b72 0x1b6c25c825300de) (w 0x1b942bd838f0442 0x9442b940538442 0x14e04b80528b4f 0x19e236ac21909dd)) (q (w 0x14c04b82210dca 0x3c41a3405380d2 0x15f40298576812f 0xfc4245869680a7) (w 0x14e02985828cf3 0xfa236bc2bb07cd 0x1b6e15c860105fe 0xb12373c2f50671)))) (q (q (q (w 0x92414b42c58a5e 0x46c14d452f83c2 0x62421646ed83d6 0x17642d882b90313) (w 0x1600280188ddf 0xbc236bc15f0dad 0x10da120c0b50482 0x1bc625b84b5094e)) (q (w 0x1bce21b84830965 0x62233cc43b0cf1 0xc4c27d46f785f2 0x110c22385330ac6) (w 0x14ce0a982068627 0x49414d804b0771 0x44e1c98112824b 0xea37dc05f040d))) (q (q (w 0x1ad419d4709832e 0xe4c34a470b8226 0x77e0ef829b0de6 0x11ea009c0130129) (w 0x151435c43238646 0x77a23dc4fb0cb6 0x187a0efc29b03e2 0xd0419c850f0922)) (q (w 0x1ae6205819c8d2b 0x80403a850f011d 0x1b7c22280ad037a 0x138c27f84f3071e) (w 0x48c1c984f70a0a 0x13c4252815a815b 0xc7429f853d0a3a 0x92c291853a82b7))))))))) (q (q (q (q (q (q (q (q (w 0x6f625484a5094e 0x1a52222c48d0dce 0xb9417a83130586 0x1bd2189c4f302b6) (w 0x14ac27f8313002e 0x12cc22f81bb0da6 0x1b7c14d8299088a 0xe3c1dc8113024a)) (q (w 0xc4e10d8123076a 0x1b7404a82d302b5 0xee409280630b52 0x86c36f83130226) (w 0xc440ef41138246 0x86c36f83b90226 0x5c18e41138246 0x542092c4fb0a8a))) (q (q (w 0x64419c84950922 0x4940bb82e505ea 0x24c14e850f0e2e 0x146403a824b0bf6) (w 0xcc27984ff0a42 0x99c131868109ee 0xed41c783b904ca 0x13e427e415b8246)) (q (w 0x24c14e80750496 0x98c0ad80450096 0xed41c783b904ce 0x114365415b8246) (w 0x18c047809500ea 0xed41dc838f02b6 0x125a0adc2670246 0x16942878411029a)))) (q (q (q (w 0xec409284b10302 0xccc279837506f2 0xe00184d4824b 0x61411a808d0a8d) (w 0x6063818620829b 0x10820c8c1cd0339 0xde40de41df83da 0xde405642d38226)) (q (w 0x13dc29081130496 0x76c16984b50726 0x77c2c6842103d6 0x2b41bd8112815b) (w 0x2b40f08420815b 0x120a056c0530ada 0x5ea089c1bd0daa 0x13dc00a81210d0e))) (q (q (w 0x974147824b0a42 0x4942f6831c82f7 0x1d42fd412586f2 0xe3c1ea83e7066e) (w 0x13fc2a28125076e 0x17dc34085a509f6 0xdd4089817b0daa 0x99c131815b06f2)) (q (w 0xe7a089c12304ca 0xdec0ad412584ba 0x4942ba41138226 0x90c124857104c6) (w 0x44c0f08123053a 0x86402980ad0ada 0x44e040834c815b 0x2b2009c0650025))))) (q (q (q (q (w 0xa72056c4af051a 0x17c0bc82070486 0x48c0a985fb0126 0x97410c856d0b36) (w 0x56e029856c824b 0xdec385417b851a 0xa740ae81570496 0x254279817909f2)) (q (w 0x99413185fb0cb2 0x77e091801304ce 0x15cc26e86a30a4d 0x18c2b8815d02ae) (w 0x854091801303be 0xa34029812502f6 0x98c2ba84af015a 0xa34257815a824b))) (q (q (w 0x147c357824a82b7 0x55c28784dd09e6 0x5e40f5809500c6 0x108400981db0342) (w 0x2b410c81230532 0x2b62be815b024a 0x2ba092c11f09e5 0x109c2ec415b86d2)) (q (w 0x54c37d417b82ba 0xb8c15f85e88343 0xce20efc07d06a2 0xa2a169c37d0572) (w 0x1ec35d428b82de 0xd6c2ca809b0142 0x79e0f384388627 0x1fe03f80b100b9)))) (q (q (q (w 0x75414c80e90a0d 0xe041c1824081d3 0xcce01385b28483 0xd3600a80170e5d) (w 0x7b430d818502d6 0xec605c82f086d3 0x36e05a824101b5 0x104604686dd0699)) (q (w 0xc2a210c1e308c1 0x103c28d430b821e 0x43c092443987ce 0x11161108616824b) (w 0xad42d881a10679 0x13642bc835b05b6 0xad626f82bf065e 0x169c15a85310af5))) (q (q (w 0x11a40b28575061e 0x8840bd864b0cde 0x16042b681ed0876 0xad61f58405015a) (w 0xcf61ae805b0b81 0x1cd419883650671 0x1a5c133836907c2 0x161a1b4c2f90cca)) (q (w 0x5a417c8369094e 0x192c347846908ca 0x16040f6843b0a4a 0xad410c80ad075e) (w 0xda611085a2856b 0x78c287440584ba 0x3a607484b488bf 0xf3c1b183010709)))))) (q (q (q (q (q (w 0x15441ab839b0796 0x1bb430584fb0af6 0xebc05d80c1018a 0x81a180c387020e) (w 0x6141b1c1530442 0xc042b8804100da 0x12cc25a86b3087e 0x90c2b680ad075e)) (q (w 0x8640f6829b052e 0x147436386f08083 0x42c19f860b0572 0xebc06080c50dda) (w 0x1a3c14d8297015a 0x6f2060c21903da 0x19dc23583e305ea 0x109c0de40c58916))) (q (q (w 0x304062c0c5084a 0xa5c020848d094e 0x15b4202821903da 0x1604257828d09a6) (w 0x5b420881828083 0x17aa060c02d08d6 0x190c34d83b10706 0x3020dec57104a6)) (q (w 0x14340de8573084e 0x42414e8681020e 0x7b405683af048a 0x99c132825d0432) (w 0x5f2060c2630aea 0x1bc10981650e46 0x1a0412e8063011e 0x109c34e817c8603)))) (q (q (q (w 0x98c180824b02ba 0x13e4340850d0026 0xa440b3801509e6 0x99410c81ed04ba) (w 0x143a060c0c104ce 0x151c0a6812502ae 0x31425984b5087e 0x45c14b80ad075e)) (q (w 0x7b414d811f021e 0x160402080c10432 0x12340c04041856a 0x31625284a70183) (w 0x16920a6c06f0c5d 0x23a0c0c6c10d7e 0xc0608b82b580c6 0xe1624682fb0905))) (q (q (w 0x7c41cdc11b0539 0x11a417c831a8823 0x13c0d6446188ca 0xcfe248833e88d7) (w 0x36a120c2550481 0x40436740db84aa 0xe01f80028203 0x44201fc49f0cf1)) (q (w 0x354312411180e2 0x95610c85f681ab 0x134e22e84990081 0x4540be8157055d) (w 0x135603182170602 0x24c00b80150cc5 0x3ac35844d98c5e 0x15ec03e856c81d7))))) (q (q (q (q (w 0x13f6288856289bf 0x12cc22384130b99 0x61408d80188a0f 0x5740f086e10cd6) (w 0x15e208dc3d30dae 0xc4c0a9850d8cd6 0xda413f8069040e 0xcc437745118b4e)) (q (w 0x1374220854302ae 0x14442ba82630966 0xf4c27486d70236 0x86405684d309ca) (w 0x42c1c2451b8932 0x81c376829900be 0x1bbc1b4815304ba 0x1394274811b0b4e))) (q (q (w 0x12a425284a70aea 0x8640ea84d30a36 0xebc20280e88237 0x46c24c8219015a) (w 0x19ac189857881d3 0x81c36c815304fe 0x15d40368253070b 0x46c07484a90ae2)) (q (w 0x3a624c83eb015a 0x91c12485110ae9 0x77a08dc499015a 0x1b41c241df86ae) (w 0x12640568571070b 0x15ea202c24307d6 0xe1c37781df072a 0x12cc25a81530882)))) (q (q (q (w 0x98c37e83d3040e 0x10142b8857500da 0x46c12180ad09a6 0x15d20efc4990432) (w 0x77c2548571070a 0x2b407482430236 0x3a62b683eb0932 0x1dc03f828b05c5)) (q (w 0x1854297411b86d2 0x10520efc15d03c2 0x1074235428b8b4e 0x1742fe80990476) (w 0x814189857900ee 0x165401d828b02a6 0xda4140827f03ea 0x77e0ef85730b4e))) (q (q (w 0x124c10086d709b9 0x42c01985610a0e 0x1b24376829909ca 0x15d413184a9048e) (w 0x2b410c84d303be 0x174409341df8932 0xe641ca86db0536 0x1bc26f825d0e3e)) (q (w 0x440b28099041a 0x784079818502fa 0x15c409b83af0432 0x15ca093c499015a) (w 0x81c0a9812701b6 0x15c409b806d04a6 0x1b408d8499015a 0xa342bf81df0ae2))))))) (q (q (q (q (q (q (w 0x15b424c8041095e 0x49e0f5839a8237 0xfba0efc3e105ad 0x7842b3420587b2) (w 0x9442b7423b802e 0xb0c30f427f84a6 0xa2e11085f08503 0x15b411080e90235)) (q (w 0x17d4061860081d3 0x16f42b9411b856e 0x178419980da85af 0x90c24c80ad00d6) (w 0x12640568241016a 0x82410342418ae2 0x904035824302c6 0x1fc384406b8ae2))) (q (q (w 0x9c21882f10836 0x7c06c83810706 0x10c40c582f081b3 0xae06f83710056) (w 0xf141e1843108f9 0x16140fa802b0702 0x21434d80d90256 0xb5c0208243015a)) (q (w 0x12d41c384b3086a 0x1ac2ba84a904c6 0x2340c1402b8932 0x1254109870502ca) (w 0x7d411c829b01fa 0x6c4205818703ae 0x10c402d82f1035e 0xebc1c0838301a6)))) (q (q (q (w 0xb5c0208243015a 0x126410d8263096a 0x28c03585750952 0x5e404940d38056) (w 0x8e4109855500de 0x10740c381c90396 0xa6c0fa81b10352 0x41c09580d10b0a)) (q (w 0x2b404280d3003e 0x126402082430436 0x15d4254826305ae 0x34e01580a300d6) (w 0x415c855b0859 0x8042aa840b07ce 0xe0c06a82f10926 0xc3206ac0b7033e))) (q (q (w 0xbc424983210cda 0x6b40c381970472 0x35400f80d10b0a 0x2c421881f50a4a) (w 0x28c0698153016e 0x15d413184a90056 0x134c042804105ae 0x1ac1218499015a)) (q (w 0x10340c0402b8ae2 0xae431b84b3096a 0x10624c821b0bf2 0x1294253818907c9) (w 0x17e415c80410916 0x134c14d817903b6 0x18c08b80950492 0xd3a020c02b0436))))) (q (q (q (q (w 0x59426a857b06aa 0x90c056821306ba 0x91c2ba830100de 0x9a42bc81170026) (w 0x99412e84990436 0xae0158041051e 0x10624c80c507bd 0x941bb80af0191)) (q (w 0x13ac27b8505019e 0x56c066402589e2 0x92035c37d05f6 0x141403586cd0026) (w 0xa7404a804309ee 0x18c14c826704ca 0x9610d802b022e 0x10e13f839f0ae1))) (q (q (w 0x10a035c1d907cd 0x10e113802504ba 0x1b3204ac1bd0ae5 0x52c0d340a38056) (w 0x2be0ae81a302fa 0x2404885ab0d61 0xe05780230006 0x4a42f3828109b5)) (q (w 0x111c248832f0d62 0x12c400182e505f6 0x13b424c80c50a8e 0xe01985610a2a) (w 0x14ac001808d08bd 0xebc269830b024a 0x1264015821b015a 0x9941338227004a)))) (q (q (q (w 0x10c0518293023e 0x15cc02f80da8007 0x15c40ea81e10082 0xa5c02380ad075e) (w 0xa640878117020e 0xac24c821b0006 0xc13185748007 0x80432882328013)) (q (w 0x49403284dd0a06 0x12d40dd80410616 0xebc2ba84a90966 0xa5c0238003015a) (w 0x2414c810f022e 0xe01584990436 0x66a004c1b90539 0x94c1cf40238832))) (q (q (w 0xae121839e804b 0x1061c1802900b1 0x130c26083a50d55 0xe0c2c540438992) (w 0x7d423e40478b0a 0x3c407a871e80b3 0x28e073870e8123 0x2b635b85bb0af5)) (q (w 0x18dc388800904d9 0x262be80030246 0x2403180250ae1 0x974056857504ba) (w 0x45c0de862a8013 0x9611e8255020e 0x9412982450ae1 0x9742bd83a3098e)))))) (q (q (q (q (q (w 0x2b438c857c815b 0x179a004c5750012 0x1184358801708be 0xa4c09284f10a7a) (w 0x16ec35b8255023e 0x15f41d184c7086a 0x542056c25d0af6 0xb40ab83d70872)) (q (w 0x594047850f0402 0x156404086b10426 0x7ac0f0803309e6 0x15ec130825f04ba) (w 0x9840568123053a 0x2b4091825504be 0x26004826104be 0xce2b883830af9))) (q (q (w 0x2b60aa81690c51 0xcea057c15d02f9 0xb042bc40b18662 0x15fa062c2df0afe) (w 0x32621a84510c92 0x9b415784ab0a85 0xa741ba81b90b4a 0x15f409182f7076a)) (q (w 0x13041c386b70212 0x59429280c9098e 0xc03780f10426 0x160424e832f04ba) (w 0x130c1c384b8819b 0x4406240cf893a 0x11bc23a8451057e 0x48c263862f0126)))) (q (q (q (w 0x1c7c2be835f070e 0x160406680cf0d6e 0x12741a1825d010a 0x7b432f8254818b) (w 0x336037821302ca 0x962ba82530049 0xd9c24b814f046d 0x1544100839d095a)) (q (w 0x13cc27d85470a1e 0x47c0f8829c819f 0xc12f80ce81a3 0x33c01284c6819f) (w 0xe1c2b8825d0afa 0xc0438f871901a2 0x12740628091019a 0x26004832f04ba))) (q (q (w 0x14ac28e82c30409 0x5c18e85410a7e 0xed41db837502ce 0xbc424d803d05e6) (w 0x1154227857f0076 0x16ec2be858108a2 0x130c1d483a7070e 0x9742bd84c1086a)) (q (w 0x8f4323862a804b 0x110c01b86b8818b 0x9840e3814700a2 0x15d416b801f04be) (w 0xdcc1ba841d018a 0x941da83b708ca 0xa3c121828d010a 0xe1c2dd857d0522))))) (q (q (q (q (w 0x130421a84c30752 0x16c2012c25d0af6 0x23c049833702ea 0xed40b2821300de) (w 0x11442bf849b0192 0x94004405184ba 0x1284079824a804b 0x5418e853f09f2)) (q (w 0x9741138167002e 0xa441db82f7051e 0x5c00a8610818b 0x15d412f826102ce) (w 0x117417b83b7018a 0xe1c1d1857d09ae 0xa3c12e828d098e 0x15ec01280bb0522))) (q (q (w 0x8c10640c58012 0xe0c07081bd0406 0xec40e680bb0b0a 0x6fc06440238832) (w 0x15fc07a849b04da 0x15f426b845100a2 0xec01e80290046 0x172420c81cd0762)) (q (w 0xc1468227047a 0xbe41a6402384ba 0x1adc0b3846908ca 0x80c03f4029875e) (w 0x67401380830076 0x11b423b8455089e 0x97c130802909ae 0x10d4011857505ae)))) (q (q (q (w 0x9741468025018a 0x24148828f0486 0xe1c2d040258af6 0x9742dd84c30afa) (w 0xe8c2d0857c8053 0x195c1ae4051870e 0x1bc1fc835280ff 0x13242638459011e)) (q (w 0x66403182910746 0x90c12e823d032a 0x9242b982470aea 0x15ec01285710052) (w 0x114403f40838012 0x20c26b8051098e 0x91c03185750052 0x97414680250ae2))) (q (q (w 0x15ec00482910486 0x16140ae8094804b 0x84c0b281c902fa 0x2ec11e823f00b6) (w 0x59c00a82ae8053 0x125c1e9801309b2 0x8b4114825f0a86 0x97401480518aea)) (q (w 0xcbc148828f0486 0x18f2014c49d0122 0x160435b804303fa 0x4542bc826d0dd2) (w 0x8f4109817104d2 0x15d42b985ab00de 0x91c12480630602 0x97400180290ae2)))))))) (q (q (q (q (q (q (q (w 0x131a014c0910486 0x17241d584c30046 0x15c4028825d0172 0x244014857d0ce6) (w 0xa3c121825d093a 0xcbc1a180090522 0x1ac2004c21b004a 0x160a011c08f0cb2)) (q (w 0xf2a004c0030012 0xd1a012c71d06c2 0x242c64029870e 0xe0431c82f080a3) (w 0x20e28786a680b7 0x542021c2890085 0x24631183f10826 0x25625584ad0181))) (q (q (w 0x2e608b80090531 0xf32060c1d70529 0x15c409d804704e6 0xafc1a9806f0602) (w 0xcac24d83d307de 0x8bc2bf843508aa 0xe8c2a485350086 0x1442be40c58992)) (q (w 0x1a842c040c5818a 0x31600480c50193 0x78c0c1816b055d 0xd1c34383f0819b) (w 0x130c2608387086a 0x346062857a819f 0x6dc14a808b0199 0x150c0128029055e)))) (q (q (q (w 0x2e42b880950b0a 0x2142ba8043007a 0xa1c06280510012 0xcbc1e980cf0506) (w 0xaec30583730992 0x256068849d0b56 0xae41f881490b61 0x12ac256851d0892)) (q (w 0x13ec27985430ac6 0x12741978071055e 0x11c13940b987a6 0x1614264822f004a) (w 0x2e40db8294804b 0xf40128029010e 0x2142ba85710086 0x31422e80090006))) (q (q (w 0xf4c0678283050e 0x18c24e84c9065e 0x96068809500ca 0x17d415f83fb0af1) (w 0x12fc1c3849d0912 0x15ca01ec4c908a2 0x145c21885790476 0xa404380c108fa)) (q (w 0xe8424e80430656 0x11442608287097e 0x942bf803d0992 0x15f4068832f0012) (w 0x24064402580a2 0x160a012c21b004a 0x9601280038006 0xa601282830055))))) (q (q (q (q (w 0x16a015c0e50d61 0x7f4195801f0082 0x160435b80430276 0x22c0f186b4807b) (w 0x5ac0b4865c8083 0xafc164857f07e6 0x179c2bc83550696 0x1244198800f0082)) (q (w 0xd043108495090e 0xb1c0ef400f8676 0x7040b5846508c2 0x143c294853f09e6) (w 0x23437f81e30306 0x67c2bd83a3001e 0x47c08781ed075e 0x1cc2007c0090c7e))) (q (q (w 0x60c1f082b9056e 0x182c300808d0dfe 0xe04178840b001e 0x47c00f83730706) (w 0x18fc0f68107021e 0x2404283af007a 0x9416b80bb0486 0x1282007c0290aea)) (q (w 0x150429f84dd0dc6 0x1b041bc83b7063a 0x18fc075802301ca 0xa6c0ed80130d86) (w 0x48c04785ed0012 0x13ec18a85428047 0xcbc24e8071055e 0x4c361808f0046)))) (q (q (q (w 0x48c004829b03b6 0x10740a985928047 0x7641f1806b028e 0xdd419b80e3003e) (w 0xac358837306f2 0xf5c2db86848057 0x154c26d8201005a 0x1aa01ec4f109e6)) (q (w 0x1061bc8375066e 0x13740c6820102a1 0xc741f285410dee 0xce41c682f503b2) (w 0xf402083b50772 0x5e40bb80170c6a 0x154c36d842c807b 0x13c40ab802d0956))) (q (q (w 0x127408882af0a86 0xf4049802b065e 0x4c0eb81db0046 0x48c31f829b0d86) (w 0xa34042800f0afa 0xb5c0cf82430012 0x3e0148575004a 0x132426084510679)) (q (w 0xc8c01d40138506 0x3fc2af84310806 0x181c32785d30af2 0x1fc141857108a2) (w 0x4c2be829b03ae 0x16fc2e0863f0b02 0x18c12485730506 0x90c0048571022e)))))) (q (q (q (q (q (w 0x15c2004c025001e 0x3c0048575048e 0xe0018217004a 0x832004c0e70d49) (w 0x1af4029400f843e 0x8742b540138282 0x184c33240238432 0x79405740258b3e)) (q (w 0xbac17784328053 0xf6194847e8057 0x10e0f781dd0b49 0x149428480410cc1) (w 0x1460f78182808f 0x14e21e816b07e9 0xd1202dc0770bb5 0x1a43044065858a))) (q (q (w 0x1fe08683b480e3 0xacc15681f904e1 0x22e1ac8630810f 0x112a03fc37b00fd) (w 0xc074408d89fa 0x25611a84b28127 0xb3205cc3eb080d 0xfac22d40c187d6)) (q (w 0x3261f582ce818b 0x15fa066c4510afd 0xff42bf40cf87fe 0x34e200857e81a3) (w 0x15fa06ac4030afd 0xfdc2bf40d9889a 0x37e229857e81b7 0x15fa071c2c90afd)))) (q (q (q (w 0x17942bf40e582de 0x3a6344857e81cf 0x15fa075c24d0afd 0x14dc2bf40f185ce) (w 0x42629c857e81eb 0x15fa086c5df0afd 0x17142bf410f8b22 0x45e1f581708223)) (q (w 0x1b6208fc5ad0afd 0x794232412387d6 0xe4c35983b4824b 0x3e402a803a8253) (w 0x82a02ac2ad038a 0x88c044412b80f6 0xaac13a86bc8113 0x9c411f413b8112))) (q (q (w 0x9840858298828f 0xa6c34f82968217 0x4ec09685dc8293 0x4ee03d858e825b) (w 0x1ca0a5c2750cd1 0x18cc1b440318062 0x3f607e805c80e7 0xee41da804b0711)) (q (w 0x4f609e857c8097 0x15f20a7c4cd0af9 0x133c2be41518782 0x4de09b857c82ab) (w 0x15f20adc3210af9 0xe8c2be4167877a 0x5c61d0857c82df 0x15f20bac3a50af9))))) (q (q (q (q (w 0xefc2be41818776 0x62e192857c830f 0x15f20cbc3270af9 0xd6c2be41998656) (w 0x6761aa857c8337 0x15f20d1c3570af9 0xe042be41438286 0x4c6098857c834f)) (q (w 0x15f2097c12f0af9 0x5042be4145828a 0x6a61e8857c8283 0x15f20d7c3c70af9) (w 0xf342be41b18796 0x6e61e4857c836f 0xeaa0ddc3cf0af9 0xebc26b41bd875e))) (q (q (w 0x7061d784d0837f 0x1382009c0370025 0x91c08540fb81f6 0x4b6111812c8217) (w 0x7160cd81430351 0xec2ee80df08fd 0x177431982aa81bf 0x71e0778131028a)) (q (w 0xb6a03cc1a300f1 0x18720e4c0e3033a 0x72e15682b304ee 0xb720a4c32f0291) (w 0x4b40444197832e 0x18c10e85ee8113 0x7360a28632825b 0x176a0adc15b0351)))) (q (q (q (w 0x52e11182110296 0x37a0eac2f90859 0x37e0aa81450262 0x7240d483030579) (w 0x3540ce80e301be 0x18cc2f840e38316 0x88c0a1809f0036 0xd409d41c980fa)) (q (w 0x4c40a2803a8277 0xaac07d861c83b3 0x9bc128821f010e 0x6460c881ac810f) (w 0xee2076c0ed0309 0x1b4408741ad8cfe 0x170c07d85dc821f 0x3ee10f824f01de))) (q (q (w 0x161a0efc2c107dd 0x19c31a815982b2 0x78e19c83410662 0x41bb837d0a75) (w 0x12441eb800b0672 0xf8c2b283e90462 0x108c0ac400b856e 0x4c2d741598856)) (q (w 0x95a009c08b00fa 0x54028408b82aa 0x57e0af865280a3 0x19c15d833f0dad) (w 0x7e6225846683e3 0x7f60aa81430561 0x1261da80490765 0x6da101c18b08f1))))))) (q (q (q (q (w 0x62c0d440df81be 0x504097803a840b 0x4ae13b812a825f 0x83a104c1990351) (w 0x88403d806901fa 0x27c15f814c80d3 0xec35d8141032e 0x3f610c86a080f7)) (q (w 0x5060aa81d90561 0xb620a6c17308c9 0x17720b9c2fd05f2 0x3e401d41318262) (w 0x15602a82aa81f3 0x6c03d80210141 0x86197819b006e 0x55415681310555))) (q (q (w 0x4c610e86f880f7 0x6f2002c0050305 0x28207fc36f01fe 0x161a0c1c19b0286) (w 0x7a42ea41978d22 0xcc41bb8338837b 0x108c15b81e283d3 0xcc42c341e38856)) (q (w 0xdd419c420b8672 0x84e1c584568423 0x85e02481c308f5 0x15320fdc1fb0ae5) (w 0x8aa10dc3db02d2 0x14041ed81690a5a 0x13ca03ac0750bae 0x63a0e1c1c30092)))) (q (q (q (w 0x6c319418f836a 0x88c2ed86830026 0x4bc0dd401380fa 0x1f61c880968037) (w 0x712019c03305e1 0x69c01940978316 0x196c1b580528067 0xe3c1c9832d07b2)) (q (w 0x10ec18b83190622 0x147403e83ec80a7 0x1234252848307de 0x12dc258816b0916) (w 0xc441098053007e 0xfe21d83170632 0x186200dc18b0035 0x35408640538936))) (q (q (w 0x436213856880fb 0x50c112808b0ae5 0x2fe25280be8117 0x2f426e85430155) (w 0xed42718503001a 0x70c34882110092 0x12c421f86270252 0xcc41c584a70932)) (w 0x1b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447803908),(1,532505),(2,79791760677940109668188176),(4,283757564930498568),(5,7248355357),(6,572019281593335899),(7,12953567398),(9,968384433756512374),(13,633898146086073738915277381728),(15,120958762614936),(16,4077219940631305419997485093093463),(17,12886147129),(18,828732158612742247),(20,62126165434406),(21,15906594988),(22,884771),(24,84024845734510581396996119),(25,1053963819376443420),(30,77380144857964063338397841),(31,4686004481607575806033),(32,436900293561720836),(33,4169441591701983862814),(35,53331213189145),(36,53332622934033),(37,262472608174219037550970257440),(38,106115556016156),(40,508937546768785425),(41,7382818886),(42,77378373754336014710923415),(44,77380144857966262831390878),(45,12953567385),(48,252219173265154053),(50,292184680348129662029934116868),(52,1302681),(53,405365752468897796),(56,101165808427144),(57,12953264272),(58,35667112095259897207382020),(60,122060220342368),(61,8892199942722308997216),(62,1085498366510047334),(63,53332622434333),(65,216059538063385),(67,140750441898157),(68,1153054008711544985),(69,1085473623336812588),(70,10884146518071693852718),(72,19608283410697951581926482359030669316),(73,1040449),(74,38387896309777306076176420),(75,77380144776882227078439008),(78,1253479),(81,283757564930498580),(82,64986884103286065670234272),(83,572010485097390109),(86,56628808622115),(87,30789547171878),(88,6174760980),(92,15638003815),(95,572022031446270014),(96,13423403111),(98,1144045712696524903),(100,14362927207),(101,216061618896932),(102,140203907735654),(103,127556637737062),(104,130857454321766),(105,130855172620390),(106,132506789159014),(108,132507192090726),(109,131407277252710),(111,5192893615759652064746497064616032),(113,77380144754364228941168736),(114,11745419366),(115,50174590937578916465377328),(116,8781695070278148030500),(117,118761685852262),(118,534852968530387123710793744420),(119,1153054008711544992),(120,106113140916326),(121,876589),(122,1085496718383169638),(124,95668317380752),(125,140753663172795),(126,62126769553468),(127,122609909063777),(128,7379557918178389729428),(132,1085496717242605670),(133,292766415130451997),(134,7583957037),(135,72846451493264856336171044),(136,999917328266346598),(137,14899937495),(138,252217523729235985),(139,11476983911),(141,47833655025693),(143,869283249037426790),(144,436879951858417681),(145,855787295844270183),(146,62129789829165),(147,292766964886249489),(148,4686022498754461663263),(149,869295894293635225),(150,53331213131801),(151,95668317397088),(152,40134724845593),(155,88521223381088),(157,7969894260933808873625),(158,106113677893728),(160,72844901930778955745706080),(161,106113677860960),(162,106113677795424),(163,869298094726135952),(164,3210026236889860014109),(165,106113140965479),(166,508967238280470565),(167,141304358510688),(168,141302077005920),(170,141303418986592),(172,490941840426835972),(173,77380144776890474221011040),(175,30788875919365),(179,141302211256416),(183,140202699579488),(184,140202699612256),(185,59928551694344),(186,140202699120736),(189,7584145453),(192,122610379268192),(193,60755643707594021924831328),(195,122610378874976),(196,4132561623150479638572),(197,132505178546272),(199,10994736876432382058530),(200,591806674035692040015498813580),(203,3911146634574003601412),(204,132505178087520),(205,119310501748832),(206,119311441666144),(208,103366441345045),(209,119311441272928),(210,1260139123313728613648363378547371255183671300),(212,9445723876418527690848),(213,163845),(214,2271892348217161320030443539791888),(215,9445732885817342951520),(216,9445732885817342558304),(219,9445732885816805687392),(220,8191345279406278180960),(221,9445732883617782431840),(222,508966138030694417),(223,141303351869537),(224,141304291786849),(227,9445818439364976771168),(228,7969961824276282810464),(229,9445602263833815392416),(230,106115691192416),(234,13429734148749316988972),(236,106114550341728),(239,4353927053985891147849),(241,490942941817577501),(243,62129789476909),(244,6107463709),(248,6174253061),(250,132503030833310),(252,7423673909982550669264804961976366),(253,132504104607788),(254,72844901930778955745534048),(257,77380144857966264442232928),(258,77380144776890473952575584),(260,77380144776890471200989280),(261,3911124116578148564996),(265,572022031244861531),(267,172883715516374123246266430367280973545502),(269,572022031446237219),(282,61026653823012),(298,62126769537056),(325,14429962393),(337,141303418437728),(339,7248511044),(346,252219173265154070),(361,5503557661),(372,222658218901580),(385,8560284664479895593158),(420,69825498636310),(424,999917878962077849),(433,103364361879589),(436,1556633),(447,3911142140323983622172),(452,32040113316027771239383056),(494,2693391284442025328644),(520,4169256927623244914705),(528,10847144913292755320840),(532,572010485164728400),(536,132507057733805),(539,38387564236874176417480720),(546,14429659199),(578,314470925933356873232188555280),(583,12349284391),(604,64877494984726),(606,29017208385604197520900100),(621,26374062084),(622,26642497540),(623,10134143000),(625,217706389553168),(628,3252489),(631,436884902009831441),(633,215507366297616),(634,3186987),(639,3252503),(644,6174613540),(646,13422616612),(649,3219821),(658,204805),(664,118209849376921),(665,103366442254373),(669,224307486343244),(673,549504031228649507),(677,14610258206123582955552),(679,72845197015620544632070284),(690,7248355348),(707,477431043625074692),(708,12349391001),(711,65289373785569761890058384),(715,8560262142083645120710),(716,572010485164728352),(718,12348547095),(719,69826572509222),(722,3911115109377417396240),(725,5839028244),(727,101165875511440),(728,6912770084),(730,106115422945430),(732,1783461189653897245),(734,102258943959085),(736,104466155413658),(739,572019282331623504),(741,62127306285092),(743,7449960516),(747,387328261664989188),(748,7248601124),(750,132504104607902),(753,106115422945446),(755,40133852315668),(761,6174613524),(762,5839069204),(764,4563697684),(766,7248355364),(767,7248601161),(768,6174728260),(769,1144036915731415198),(770,14429913254),(771,436889299787685913),(773,6174728212),(774,3578961117264539418653),(775,185270796533776),(782,106114751766686),(784,8255143956),(788,3800295016303744548899),(790,75320304910372),(793,12953575568),(794,5570330645),(797,121510666272797),(800,9445818464106203160752),(801,1058450378654703789),(802,14429962424),(806,50031738724372),(810,6936768500368374071394),(813,38387305919409498479771664),(816,4899242004),(819,314470926117824321664925941790),(820,11678310503),(821,6912811044),(824,572010484828979259),(826,7248601133),(829,130307833036845),(830,33853465088905122666381316),(831,33853834064321745101848592),(834,225203073663139875),(837,459392453376753668),(838,572022027821768727),(840,6510305300),(841,7584178212),(843,572024230469492830),(844,12953559084),(845,1220636),(852,572022031445876783),(854,549504029684949013),(855,572022030372134943),(857,572024230804463647),(861,905319193217540233),(862,106114550341785),(866,38387748470109038172119060),(868,292766965087797295),(870,35738154803232),(875,802821),(877,5839101988),(880,35737148063773),(882,972895729361297556),(885,26374086660),(891,4132561623150479679532),(896,3578961116714783604765),(899,3578961118364252438557),(909,252227969827938321),(911,6308945942),(912,252226320560431112),(922,508966687316656132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2272157,get4 s2272157 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2272157 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c82055c1950ae5 0x96c2b940bd802a 0x69e2178572832b 0x15ca0b1c19f02c5) (w 0x9c2b941b583e6 0x70e3218572804f 0x15ca0e2c1f50ae5 0x2942b941f38c3a)) (q (w 0x7d62e08572814b 0x15ca108c6550ae5 0x67c01542278862 0x67e0e585728057) (w 0x15ca043c0870ae5 0x1642b941918322 0x1041eb820a80b3 0xfa42fc83e7084a))) (q (q (w 0xc2b640418d26 0x8a612780888397 0x109424280090b49 0x171c0f78177083e) (w 0xfc109816b08d2 0x87424d843b0b3e 0x18a404881888013 0x55c19885f905fa)) (q (w 0x1ab4016820102d2 0xfe1e986d70a86 0x82048c155012d 0x8401d4097806a) (w 0x1c611080708043 0x5de2fe81a10ac9 0x5b20c4c1570b0d 0x8d4079802d011a)))) (q (q (q (w 0xa6213815d0052 0x6ea046c13d0ae1 0x15c209ec1a90c06 0x11bc09e4137826e) (w 0x78c005413d819a 0x6862ee81fc82db 0xca0dcc1a30371 0x18c32640338176)) (q (w 0xf5421183e48177 0x84e031860a83c7 0x19aa115c1650c59 0x5840ac422d82ba) (w 0x83c07280f882b3 0x72c2bb40e5841a 0xce019857081f3 0x58610f8155038d))) (q (q (w 0x18cc14f81990901 0x38e0aa80e2838f 0x32070c0e10ae1 0x5bc2c1400d86ea) (w 0xbd417c83e882df 0x8be14185828397 0x87c0078055041d 0x5c60b8858280ab)) (q (w 0x76e0ed825f0529 0x722095c2230255 0x127c10d41c98336 0x6e0cd801a8437) (w 0x37a0efc4a303bd 0xa840e340df82aa 0x4f6238813c838f 0x160a010c12f0041))))) (q (q (q (q (w 0x3342c142318996 0x8ce2278582819b 0x160a11ac4550b05 0xa1c2c1423784f2) (w 0x8ee13d85828473 0x160a11fc27d0b05 0x53c2c14241850a 0x5d60ba8582829f)) (q (w 0x160a122c4c50b05 0x130c2c1424b8982 0x93e25f8582849b 0x312128c4af0759) (w 0x12bc0e040c5895e 0x2d605a85708383 0x15c205bc0b70ae1 0x1b42b840b38166))) (q (q (w 0x94e12c857080db 0x15c209ac1350ae1 0x4e42b841338266 0x35e06b85708273) (w 0x15c2013c0270ae1 0x3742b84195832a 0x3341e981de81bb 0x1b404d41df886a)) (q (w 0x95e0d380588137 0x92a07fc0ff0499 0x3541014259845e 0x1aa400686668407) (w 0x1264357842703ca 0xb40e584bc84b7 0x149421385cb021a 0x72e0ae821d017a)))) (q (q (q (w 0x17e201ec0d50079 0x40212fc2b702ba 0x406082801b00da 0x9860c580d505c1) (w 0x8c131c25302c1 0x932132c3070c76 0xac34c4267846e 0x8e132802302c2)) (q (w 0xacc0fb81010bb9 0x1ee0a1825300f6 0x18ea080c2190aed 0xc1c045807b0056) (w 0x18ec06b407b82aa 0x6ec1b682510dca 0x8dc31982770332 0x2260aa80890286))) (q (q (w 0x8c080821500f5 0x61c11a82448047 0x55411b82b10282 0x8fc11d803a80f7) (w 0x6c2ff857881af 0x8d4066822706da 0x3e4236841d0126 0x1a640b041878aee)) (q (w 0x19ea0c3c18703ef 0x61e0c38307082e 0xbc211dc0930aed 0x8940fe423f860e) (w 0x99631d826283fb 0x9a6183867b03ed 0xc1c13482ef04c9 0x9a60b7824e84cb)))))) (q (q (q (q (q (w 0x9b62bc82b7054d 0x9b2127c36d049d 0x352138c373083a 0x69c138841d0cea) (w 0x8c0574273847e 0x75c0688165034e 0x9c40c582a308fe 0x9cc0d3841d0cea)) (q (w 0x61c151824f047e 0x8c132823a8047 0x28611080a0815f 0x9a42bd40d18022) (w 0x15e415b81878c02 0x2bc1b982a30406 0xcc40ac8634834f 0x9b415b83390682))) (q (q (w 0x15dc0aa82030af2 0x2bc1b981a70126 0x614008818282b3 0x17c031856d044a) (w 0x15ec0eb815d0c16 0x62c06a80e30902 0x554019816d0af2 0x33406c80930aee)) (q (w 0x366057837302b2 0x3140e881d3001d 0x15d2062c0930aee 0x3ec2c3856d0176) (w 0x5f40b281690256 0x31423e81d70bba 0x16c4211842b0576 0x57404985770cea)))) (q (q (q (w 0x2bc049857702aa 0x316019818b01b2 0x14c0cd82bf01d9 0x157403184490ada) (w 0x5ac2c384db0162 0x3cc0be842b02d2 0x75c0ae867503e2 0x62c1e9845d08fa)) (q (w 0x31401980d90546 0x165a0acc373015e 0x84c2bd41698606 0x5ae0cd819d0ada) (w 0x7842bb821f00f5 0x5a4239815d01da 0x10d402982bf02d6 0xdcc01980c502b2))) (q (q (w 0x14e0c580d907a6 0x3b2062c2630aed 0x3140ae818b03c2 0x5bc0dd40c587a6) (w 0x3e404981370546 0x31406482630aee 0xbbc31d80d90316 0x3e2062c05305da)) (q (w 0x18ec062819b04c6 0x14e02982ed05de 0x364062c22d0af1 0x874029856d043a) (w 0x14c06241598ada 0x14c409e40c581b2 0x71c32080b901b6 0x4ec2ee81a10112))))) (q (q (q (q (w 0x2260a18155015e 0x68c2bd82b70c01 0x5841b985790112 0x2260ac80c5042a) (w 0xdb42ee825100f5 0x75c008817e80f7 0x4ac0fe809f02ca 0x6ec03d81050206)) (q (w 0x2240c5819b0392 0x5640a180c5042a 0x3b203dc15502ba 0x51a044c3d30192) (w 0x27e0268027016a 0x16a055c0ab0479 0x13c078405b846e 0x88c036809901c2))) (q (q (w 0x67c04d8151023e 0x13e08f8223009a 0x26606682310495 0x26e0ff82310561) (w 0x262057c06d040d 0x4642cc409981ae 0x2e60948216816b 0xda2055c2410155)) (q (w 0x8cc12b40c5845e 0xec11c80e48193 0x58c10340d78266 0xab40da81d881b7) (w 0x8dc02a40ed8556 0x1d603a811080ab 0x3b60cf81cd01d9 0x262081c1750035)))) (q (q (q (w 0x96201ec231007a 0x6e204cc0cd0546 0xdcc165830f02de 0x59419c80cf01ce) (w 0x19ac2fc817d0c6a 0x109410540cf856e 0xdcc019826d0816 0x33a073c579056e)) (q (w 0x4dc204857906c6 0x33e0ca806d03da 0x4dc0f680d10309 0x33c0cd836300da) (w 0x15dc2c0806d032a 0x3461b98186819f 0x13fc27a818f0061 0x155c2a9817d0e3e))) (q (q (w 0xdfc216816506ca 0x122c1ea83d701a6 0x17f417f83e70926 0x68c2bd82cb0c02) (w 0x384013801d0142 0x33404c857501a2 0x117409b80850cd6 0xadc0ca806d0546)) (q (w 0x65403683630af2 0xcc0ba80c8803b 0x66c0c581a90376 0x4dc06782a3003a) (w 0x176401481e6803b 0x5742bb8581084e 0x43c1784029803a 0x56c0b781710596))))))) (q (q (q (q (q (q (w 0x34a018c2a30362 0x68c165817d02ca 0x8b406c80cd0062 0x6a2018c15d0af2) (w 0xc40cd818b00a6 0xa42bb81e10546 0x19200ec01d026e 0xa624e85d9005a)) (q (w 0x3a200ec01d01f1 0x66c102403183ae 0x76080801c80a7 0x95a01cc0390205) (w 0x21611981750302 0x64017804503f1 0x1c26d84e70aba 0x61407983e9005a))) (q (q (w 0x109c0ae85fd0cea 0x80c182867a800f 0x33406a826101ea 0xbe0b780788033) (w 0xadc2fa80c70c01 0x1e62bc857b008b 0x1e412a811b0af5 0xe1c12240798af2)) (q (w 0x8403781d10e3e 0x884034820f041a 0x15ec24e814904ba 0x92a03cc07903da) (w 0x8bc126409984ba 0x286123816f0aea 0x1e4050844501f9 0x15c18482f080f3)))) (q (q (q (w 0xec0e28171010a 0xe435d801b00a6 0x4bc02285790316 0x92412385750156) (w 0xc7c16c40538486 0x26414a81eb02f2 0x1ac0ab84dd0a82 0x18040f480670186)) (q (w 0xb4c15b85f503be 0x6ba029c053065e 0x8e011822702e2 0x127411a82210041) (w 0x8e011805880af 0x59400880890031 0x5740f0817d030a 0x62c01c80570046))) (q (q (w 0x15ec02985790336 0xd4400d80c08023 0x68c0b78235019a 0x1e42c0801104d2) (w 0x82008c577003a 0x2ac00cc22100d2 0x91c02285750af2 0xc003849d0486)) (q (w 0x1e2c0857b03da 0x5942dc84e90009 0x88400c820d0366 0x52412e849d0006) (w 0x104408d857903da 0x16042bd800704aa 0x7400882a3005e 0x15b42bb82190aee))))) (q (q (q (q (w 0x2ba001c5770006 0x94c02a4005832a 0x4634c8054800f 0x12e200cc6690255) (w 0x8dc10f820f00de 0xe1c0b7857b093a 0xc0a782670006 0xa2c07f81f48007)) (q (w 0x123c0be401b845e 0x1200ec22102a6 0x6c2ba801d0e02 0x8842c081bf03da) (w 0x8ac2c4401b81f2 0x76110815300e2 0x1a1436d840f0095 0x5940ab802d0402))) (q (q (w 0xa2c10684db0af6 0x97414e84ef09e6 0x1c1c123810b03b6 0x4740f880c50aea) (w 0x88400e800506f6 0x8bc2de82968047 0x5f40b2820d04ba 0x88401181e102ba)) (q (w 0x8642bb800301f2 0x27406b40238aee 0x6340ea402f8442 0x55c01682010d0a) (w 0x83426e851302ca 0x1b2412e854b09e6 0x49c08583b90c1a 0xdec123870703e2)))) (q (q (q (w 0x11740628575005e 0x1a411081070036 0x974091401b81f2 0xa6c12185bd01ae) (w 0x6c0f086cd0dc2 0xc07c822100d2 0x8642bb8023020e 0x78c0d6401b8aee)) (q (w 0x181c08c81150d22 0x18c2fc82b906f6 0xae4153402382ba 0x26c00c803a805f) (w 0x8d411182370d7a 0x160411882370496 0x65a00cc17b0036 0x8c4003403980c6))) (q (q (w 0xee0bd8580800f 0x2b401c4007800e 0x18433a84230856 0x15d201cc21d0232) (w 0x1c2b6803901f6 0xc00c803b0462 0x16c00d40078036 0x354018803c8033)) (q (w 0x4c2018c21d019a 0x15e411b800f02ca 0x642b6815d0062 0x1e2c080070036) (w 0x5942b6821d02f9 0x6c11b800f00b6 0x1e00381e502ba 0x6600d805b0ad9)))))) (q (q (q (q (q (w 0xae40ee83890e3d 0x104349817d0af6 0x1a6c10381530c8a 0x48411885810d32) (w 0x57c10f820f00de 0x8dc00781650022 0x46415a400f843a 0x8dc107806f001e)) (q (w 0xc00c821d043e 0xba001c0070036 0xa003c3790856 0xd2426f400f8476) (w 0x87c06d401180de 0x6634d800f04a6 0x19fa00dc37b02d9 0x10a405c8049094e))) (q (q (w 0x3cc009857b071e 0x126400d8579000e 0x3c00c837b0006 0x874011401b8ada) (w 0x163a00cc0190036 0x15ec26f81a30412 0x10d425d401b8ada 0xe1c128802b08fa)) (q (w 0xd0c0a081b704ba 0xdc01a819903fe 0x57428680f10036 0x50c24c807b0122) (w 0x8a42ba84a9044a 0x24c2bb81550ada 0x161a00dc0030032 0x15d4254803f0176)))) (q (q (q (w 0x176421580fb04c6 0x574049857702aa 0xc24c80f30a4a 0x83a011c0190036) (w 0x107410f8161038e 0xcbc38f802900de 0x35406f857b070e 0x1ec168818b01c6)) (q (w 0x14940ae80930aee 0x8c00d80190006 0xf5c041853e8047 0xf9c31a842b063e) (w 0xadc12f85fd05b2 0x2f40118579002e 0x640ae801b043a 0x1fc0d240198b02))) (q (q (w 0x10fc21b865b0326 0x6f408682bb0a32 0x3cc1f482e9024a 0x34003825b005a) (w 0x7940ae8003084e 0xd401040078032 0x4c078857b006e 0x1c24c82250af2)) (q (w 0x3c00c800302f6 0x6c0e5856c8037 0x172a003c019000e 0x1e00c800702ba) (w 0x10ec2ec814d0b3d 0x2fc2c340198006 0x6e03184990146 0x1aa010c0670355))))) (q (q (q (q (w 0x8e02f820702a6 0xdf401181890cc1 0x18d2011c2b706ee 0xd0419c805f0a66) (w 0x5dc010841f0046 0x25c0394023856e 0x8c2bc80130af6 0x89434c81430932)) (q (w 0x3c003808b0b02 0x77430740238006 0x10dc23184650636 0x1cd2014c02d0036) (w 0x15e4330800b02ae 0x15b4031852506ee 0x5cc0ab867d0046 0x19842f9856505b2))) (q (q (w 0x14942bc82b7002e 0x15b4031821d022a 0xa9400f40178046 0x86c00d402b84de) (w 0x5140d980e50b4a 0x18c10e811503b2 0x16aa00dc37d06ee 0x15ec0b2817d07c2)) (q (w 0xaa405285e303ae 0x3b4015801b003e 0x3c0038699083e 0x15b4031821d0a4a) (w 0x6e1b980030046 0x87408a85250051 0xb44011856d00c6 0xdf41bb8003002e)))) (q (q (q (w 0xa410f801a8053 0x94075401b801e 0x87c001816b0af6 0x3c00d86210c16) (w 0x5c011856d00c6 0x5c0fb8580802f 0x17ca00bc00f000e 0x12642bc80e70d5a)) (q (w 0x12a400b83730a4a 0xf8438d401b8006 0xd0405885a50086 0xc24c86a90d8a) (w 0x1a5c0324023884a 0x44c19a857b072a 0x8c356820b0b0e 0x12a42928499084a))) (q (q (w 0x2a407b40238006 0x9ac35983970d1a 0xae4028853b09e6 0xa9c34584db0002) (w 0xb440118019005a 0x3b40b381510036 0x102c10f84a90d52 0x7c1b980330aea)) (q (w 0x234003804d0932 0xc2b68525002e 0x7cc05980dc8003 0xcc10f82a9013e) (w 0x234026826f0386 0x600b80070002 0x1c112801d0009 0x60008017011a)))))))) (q (q (q (q (w 0x1342c0815501dd 0x400b808d000e 0x1dc0a5804e8003 0x1c00b821d0ada) (w 0x642000c00f0002 0x18cc03e8109004e 0x19140e7866904de 0x3e0fd804d0c0a)) (q (w 0x1a640cf813f0b5d 0x117400381c10022 0x5e11180030002 0x15da00cc6eb0195) (w 0x15b40018093002e 0x540f78420802f 0x1abc00c850b09e6 0x34292821d0d52))) (q (q (w 0x126400080170012 0x21c2ba40098006 0x400380030382 0x24c2bb845d0012) (w 0xdcc28440098006 0x1b400280e102a6 0x18cc013854f0af2 0x13409a82230552)) (q (w 0x1c004858103f6 0xf4c08b8210800b 0x178c154813901ca 0x7ec026826f013e) (w 0x3600380090b02 0x41a4859d0ce1 0x97404a40158006 0x54c322812109c6)))) (q (q (q (w 0x1ab410385d709ba 0x87c292821d00be 0x126400086af0952 0x89a00bc57b0006) (w 0x20402e800f016e 0x179a007c21f0d36 0x3c2bc804707ba 0x13400a857b002e)) (q (w 0x1abc2928581000e 0x15b410f800d0aea 0x12640008009000a 0x173c37b40058006) (w 0xafc15b800b05aa 0xe1c00983530af2 0x5425984b50af6 0x15d412e84a9014e))) (q (q (w 0x15b400885b5041e 0x87c0018499000e 0x1e0008009000a 0xe1c1c9806f00e9) (w 0x15e41da808f0af6 0x4b408c8063016a 0x841bd8007043a 0xc24c8001000a)) (w 0x180930aee 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h62 h64 h73 h84 h90 h91 h122 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u20 := (R (R (R Z3997 u62 62) u84 84) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u42 := (R (R (R Z4138 u62 62) u106 106) u126 126)
  have u50 := (R (R (R Z4156 u62 62) u114 114) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have u52 := (R u60 (R u50 (R u20 Z2662 20) 50) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2272157 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R u57 Z1253 57),(R (R Z2646 u113 113) u123 123),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u91 (R u73 Z535 73) 91),(R u91 Z1591 91),Z2911,(R u91 (R u73 Z535 73) 91)⟩,⟨(R u71 Z748 71),(R u101 Z1933 101),Z3427,(R u71 Z748 71)⟩,⟨(R (R (R u20 Z994 20) u52 52) u148 148),Z2359,(R (R Z4163 u62 62) u126 126),(R (R (R u20 Z994 20) u52 52) u148 148)⟩⟩,⟨⟨Z264,(R u91 (R u90 Z1423 90) 91),Z2757,Z264⟩,⟨Z598,Z1636,(R u57 Z3011 57),Z598⟩,⟨Z776,Z2051,Z3602,Z776⟩,⟨Z1087,Z2411,Z1087,Z1087⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1498 u89 89) u125 125),Z2817,(R u7 Z339 7)⟩,⟨Z664,Z1773,(R (R Z3259 u123 123) u125 125),Z664⟩,⟨Z802,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3691,Z802⟩,⟨(R u7 Z1148 7),Z2473,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨Z451,Z1556,Z2875,Z451⟩,⟨Z704,Z1870,Z3324,Z704⟩,⟨(R u50 Z883 50),(R (R Z2273 u106 106) u124 124),Z3824,(R u50 Z883 50)⟩,⟨(R u20 Z1193 20),(R u50 Z2560 50),(R u20 Z1193 20),(R u20 Z1193 20)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u91 Z1373 91),(R (R (R Z2699 u84 84) u114 114) u124 124),(R u1 Z42 1)⟩,⟨Z548,(R u91 Z1598 91),(R u57 Z2922 57),Z548⟩,⟨Z759,(R u101 Z1940 101),Z3475,Z759⟩,⟨Z1025,Z2383,Z1025,Z1025⟩⟩,⟨⟨Z288,Z1448,Z2769,Z288⟩,⟨Z615,Z1653,(R u57 Z3118 57),Z615⟩,⟨Z782,Z2056,Z3644,Z782⟩,⟨Z1123,Z2427,Z1123,Z1123⟩⟩,⟨⟨(R u7 Z343 7),Z1514,(R Z2830 u39 39),(R u7 Z343 7)⟩,⟨(R Z673 u142 142),Z1799,Z3298,(R Z673 u142 142)⟩,⟨(R u1 Z814 1),(R (R Z2194 u44 44) u171 171),Z3746,(R u1 Z814 1)⟩,⟨(R u71 Z1167 71),Z2483,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1568,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u90 (R u73 Z469 73) 90)⟩,⟨(R u7 Z714 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3353,(R u7 Z714 7)⟩,⟨(R u20 Z921 20),(R u37 Z2294 37),Z3868,(R u20 Z921 20)⟩,⟨Z1198,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z1198,Z1198⟩⟩⟩,⟨⟨⟨Z141,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u37 Z2712 37),Z141⟩,⟨(R (R Z570 u44 44) u140 140),Z1609,(R u57 Z2926 57),(R (R Z570 u44 44) u140 140)⟩,⟨Z765,Z2025,Z3506,Z765⟩,⟨(R Z1047 u5 5),Z2389,(R Z1047 u5 5),(R Z1047 u5 5)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1469 u157 157),Z2795,(R u7 Z314 7)⟩,⟨(R u73 Z626 73),Z1657,(R (R Z3232 u64 64) u191 191),(R u73 Z626 73)⟩,⟨Z794,(R u57 (R u42 Z2070 42) 57),Z3661,Z794⟩,⟨Z1128,Z2437,Z1128,Z1128⟩⟩,⟨⟨(R u71 Z362 71),(R u90 Z1531 90),Z2837,(R u71 Z362 71)⟩,⟨Z680,Z1818,(R (R Z3311 u124 124) u126 126),Z680⟩,⟨(R Z833 u145 145),(R Z2221 u123 123),Z3757,(R Z833 u145 145)⟩,⟨(R u71 Z1174 71),Z2487,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z500,Z1581,Z2891,Z500⟩,⟨(R u7 Z722 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3382,(R u7 Z722 7)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z2325 u105 105) u125 125),(R (R Z3978 u62 62) u126 126),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1202,(R (R Z2616 u52 52) u179 179),Z1202,Z1202⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R u60 (R u20 Z1412 20) 60),(R u101 Z2742 101),(R Z163 u3 3)⟩,⟨Z593,(R (R Z1629 u64 64) u160 160),(R u60 (R u57 Z3000 57) 60),Z593⟩,⟨Z771,Z2031,Z3524,Z771⟩,⟨Z1058,Z2401,Z1058,Z1058⟩⟩,⟨⟨(R u71 Z330 71),(R Z1473 u157 157),Z2810,(R u71 Z330 71)⟩,⟨Z635,(R u50 (R u42 Z1729 42) 50),(R (R Z3236 u64 64) u191 191),Z635⟩,⟨Z798,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3668,Z798⟩,⟨(R u7 Z1137 7),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),(R u90 Z1538 90),(R Z2855 u103 103),(R u73 (R u65 Z418 65) 73)⟩,⟨Z699,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3318,Z699⟩,⟨(R u50 Z871 50),Z2258,Z3816,(R u50 Z871 50)⟩,⟨(R u20 Z1183 20),(R u57 Z2499 57),(R u20 Z1183 20),(R u20 Z1183 20)⟩⟩,⟨⟨(R u73 Z523 73),(R u91 Z1586 91),Z2906,(R u73 Z523 73)⟩,⟨(R u71 Z736 71),(R u37 Z1908 37),Z3388,(R u71 Z736 71)⟩,⟨(R u20 Z982 20),(R u42 Z2340 42),(R (R Z4112 u62 62) u126 126),(R u20 Z982 20)⟩,⟨Z1222,Z2639,Z1222,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u122 (R u90 Z1330 90) 122),Z2679,(R u1 Z36 1)⟩,⟨(R u91 Z538 91),(R u91 Z1592 91),(R u57 Z2919 57),(R u91 Z538 91)⟩,⟨(R u71 Z749 71),(R u101 Z1936 101),Z3443,(R u71 Z749 71)⟩,⟨(R (R (R u20 Z995 20) u52 52) u148 148),Z2370,(R (R Z4167 u62 62) u126 126),(R (R (R u20 Z995 20) u52 52) u148 148)⟩⟩,⟨⟨(R Z269 u5 5),(R u91 Z1426 91),(R u50 Z2760 50),(R Z269 u5 5)⟩,⟨Z599,Z1639,(R u57 Z3013 57),Z599⟩,⟨Z777,Z2053,Z3604,Z777⟩,⟨(R Z1097 u150 150),Z2414,(R Z1097 u150 150),(R Z1097 u150 150)⟩⟩,⟨⟨(R u7 Z340 7),Z1500,Z2821,(R u7 Z340 7)⟩,⟨Z665,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z3260 u123 123) u125 125),Z665⟩,⟨Z803,Z2170,Z3692,Z803⟩,⟨(R u7 Z1149 7),Z2476,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R u42 Z453 42),Z1557,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u42 Z453 42)⟩,⟨Z705,(R u37 Z1875 37),Z3327,Z705⟩,⟨(R (R (R (R Z913 u66 66) u81 81) u84 84) u114 114),Z2276,Z3825,(R (R (R (R Z913 u66 66) u81 81) u84 84) u114 114)⟩,⟨(R u20 Z1194 20),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R u20 Z1194 20),(R u20 Z1194 20)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u91 (R Z1388 u89 89) 91),Z2700,(R u1 Z43 1)⟩,⟨Z551,Z1603,(R u57 Z2923 57),Z551⟩,⟨Z761,(R u101 Z1941 101),Z3500,Z761⟩,⟨Z1028,Z2385,Z1028,Z1028⟩⟩,⟨⟨Z293,Z1449,(R u50 Z2772 50),Z293⟩,⟨(R (R Z620 u5 5) u9 9),Z1654,(R u57 Z3123 57),(R (R Z620 u5 5) u9 9)⟩,⟨Z788,Z2057,Z3645,Z788⟩,⟨Z1124,(R Z2430 u103 103),Z1124,Z1124⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1525 u26 26) u62 62),(R Z2832 u39 39),(R u7 Z344 7)⟩,⟨(R Z674 u142 142),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3299,(R Z674 u142 142)⟩,⟨(R u1 Z823 1),(R (R Z2217 u105 105) u123 123),Z3752,(R u1 Z823 1)⟩,⟨(R u71 Z1169 71),Z2484,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1569,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u90 (R u73 Z472 73) 90)⟩,⟨(R u7 Z716 7),(R u101 Z1891 101),Z3372,(R u7 Z716 7)⟩,⟨(R u20 Z924 20),(R Z2299 u173 173),Z3945,(R u20 Z924 20)⟩,⟨(R u20 Z1199 20),Z2594,(R u20 Z1199 20),(R u20 Z1199 20)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u37 Z2716 37),(R u20 Z155 20)⟩,⟨(R (R Z571 u44 44) u140 140),Z1614,(R u57 Z2927 57),(R (R Z571 u44 44) u140 140)⟩,⟨Z768,Z2026,Z3517,Z768⟩,⟨(R Z1049 u5 5),Z2392,(R Z1049 u5 5),(R Z1049 u5 5)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1470 u157 157),(R (R Z2804 u114 114) u126 126),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z628,Z1658,(R (R Z3233 u64 64) u191 191),Z628⟩,⟨Z795,(R u42 Z2124 42),Z3663,Z795⟩,⟨Z1129,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1129,Z1129⟩⟩,⟨⟨(R u71 Z365 71),(R u90 Z1532 90),Z2839,(R u71 Z365 71)⟩,⟨Z687,Z1831,(R (R Z3312 u124 124) u126 126),Z687⟩,⟨Z864,(R (R Z2222 u105 105) u123 123),Z3810,Z864⟩,⟨(R u71 Z1175 71),(R u57 (R u50 Z2490 50) 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u27 27),Z1582,Z2892,(R (R (R Z514 u3 3) u9 9) u27 27)⟩,⟨(R u7 Z723 7),Z1905,Z3384,(R u7 Z723 7)⟩,⟨(R u20 Z971 20),Z2329,(R (R Z4015 u62 62) u126 126),(R u20 Z971 20)⟩,⟨Z1210,(R (R Z2618 u52 52) u179 179),Z1210,Z1210⟩⟩⟩,⟨⟨⟨Z185,(R u60 Z1413 60),(R (R Z2748 u113 113) u125 125),Z185⟩,⟨Z595,(R (R Z1631 u64 64) u160 160),(R u60 (R u57 Z3001 57) 60),Z595⟩,⟨Z772,(R Z2033 u39 39),Z3598,Z772⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2404 u39 39),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1487,Z2811,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z652,(R u50 (R u42 Z1732 42) 50),(R Z3237 u191 191),Z652⟩,⟨Z799,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3670,Z799⟩,⟨(R u7 Z1139 7),Z2463,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u90 Z1543 90),(R Z2858 u103 103),(R u73 (R u65 Z424 65) 73)⟩,⟨Z701,Z1865,Z3319,Z701⟩,⟨(R u20 Z876 20),Z2267,Z3817,(R u20 Z876 20)⟩,⟨(R u20 Z1187 20),(R u57 Z2503 57),(R u20 Z1187 20),(R u20 Z1187 20)⟩⟩,⟨⟨(R u91 Z525 91),Z1588,Z2908,(R u91 Z525 91)⟩,⟨(R u71 Z739 71),(R u37 Z1910 37),Z3390,(R u71 Z739 71)⟩,⟨(R (R u20 Z991 20) u148 148),(R u42 Z2342 42),(R (R Z4145 u62 62) u126 126),(R (R u20 Z991 20) u148 148)⟩,⟨Z1223,(R (R Z2641 u113 113) u123 123),Z1223,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u122 (R u90 Z1334 90) 122),(R (R (R Z2695 u84 84) u114 114) u124 124),(R u1 Z38 1)⟩,⟨Z546,Z1594,(R u57 Z2920 57),Z546⟩,⟨(R u71 Z751 71),(R u101 Z1937 101),Z3446,(R u71 Z751 71)⟩,⟨(R (R (R u20 Z996 20) u52 52) u148 148),(R (R Z2380 u106 106) u126 126),(R (R (R u20 Z996 20) u52 52) u148 148),(R (R (R u20 Z996 20) u52 52) u148 148)⟩⟩,⟨⟨(R Z270 u5 5),(R u90 Z1432 90),(R u50 Z2765 50),(R Z270 u5 5)⟩,⟨Z602,Z1642,(R u57 Z3116 57),Z602⟩,⟨Z778,Z2054,Z3610,Z778⟩,⟨(R Z1099 u150 150),Z2418,(R Z1099 u150 150),(R Z1099 u150 150)⟩⟩,⟨⟨(R u7 Z341 7),Z1502,Z2824,(R u7 Z341 7)⟩,⟨Z668,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z3262 u123 123),Z668⟩,⟨Z804,(R (R Z2191 u44 44) u171 171),Z3696,Z804⟩,⟨(R u71 Z1161 71),Z2477,(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u42 Z455 42),Z1562,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u42 Z455 42)⟩,⟨(R u7 Z710 7),(R u37 Z1876 37),Z3328,(R u7 Z710 7)⟩,⟨Z917,(R u37 Z2278 37),Z3854,Z917⟩,⟨(R u20 Z1195 20),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R u20 Z1195 20),(R u20 Z1195 20)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u37 Z2703 37),(R u1 Z44 1)⟩,⟨Z557,Z1606,(R u57 Z2924 57),Z557⟩,⟨Z762,Z1957,Z3501,Z762⟩,⟨Z1041,Z2386,Z1041,Z1041⟩⟩,⟨⟨(R u7 Z304 7),Z1451,(R Z2777 u62 62),(R u7 Z304 7)⟩,⟨(R (R Z621 u5 5) u9 9),Z1655,(R u57 Z3124 57),(R (R Z621 u5 5) u9 9)⟩,⟨Z790,(R Z2060 u103 103),Z3647,Z790⟩,⟨Z1126,(R Z2434 u103 103),Z1126,Z1126⟩⟩,⟨⟨(R Z360 u136 136),(R (R Z1526 u26 26) u62 62),Z2833,(R Z360 u136 136)⟩,⟨(R Z675 u142 142),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3300,(R Z675 u142 142)⟩,⟨(R u1 Z825 1),(R (R Z2219 u105 105) u123 123),Z3754,(R u1 Z825 1)⟩,⟨(R u71 Z1171 71),Z2485,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u90 Z478 90),(R Z1579 u27 27),Z2887,(R u90 Z478 90)⟩,⟨(R u7 Z719 7),(R u101 Z1892 101),Z3373,(R u7 Z719 7)⟩,⟨(R (R Z943 u3 3) u27 27),(R u101 Z2304 101),(R (R Z3958 u62 62) u126 126),(R (R Z943 u3 3) u27 27)⟩,⟨(R u20 Z1200 20),Z2606,(R u20 Z1200 20),(R u20 Z1200 20)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z1394,(R u37 Z2719 37),(R u20 Z158 20)⟩,⟨(R (R Z572 u44 44) u140 140),(R Z1627 u160 160),(R u57 Z2928 57),(R (R Z572 u44 44) u140 140)⟩,⟨Z769,Z2027,Z3519,Z769⟩,⟨Z1051,Z2394,Z1051,Z1051⟩⟩,⟨⟨(R u71 Z320 71),(R Z1471 u157 157),Z2806,(R u71 Z320 71)⟩,⟨(R u73 Z631 73),Z1712,(R (R Z3234 u64 64) u191 191),(R u73 Z631 73)⟩,⟨Z796,(R u42 Z2126 42),Z3665,Z796⟩,⟨(R u7 Z1132 7),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1534,Z2841,(R u71 Z368 71)⟩,⟨Z688,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z3313 u124 124) u126 126),Z688⟩,⟨(R u20 Z865 20),Z2254,Z3811,(R u20 Z865 20)⟩,⟨Z1177,(R u57 (R u50 Z2493 50) 57),Z1177,Z1177⟩⟩,⟨⟨(R (R (R Z519 u3 3) u9 9) u27 27),(R u91 Z1584 91),Z2893,(R (R (R Z519 u3 3) u9 9) u27 27)⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),Z3385,(R u7 Z725 7)⟩,⟨(R u20 Z973 20),(R u42 Z2330 42),(R (R Z4063 u62 62) u126 126),(R u20 Z973 20)⟩,⟨Z1212,(R (R Z2619 u52 52) u179 179),Z1212,Z1212⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u60 (R u20 Z1414 20) 60),Z2753,(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z596,(R (R Z1632 u64 64) u160 160),(R u60 (R u57 Z3002 57) 60),Z596⟩,⟨Z774,(R Z2034 u39 39),Z3599,Z774⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2406 u39 39),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨Z334,(R (R Z1495 u89 89) u125 125),Z2813,Z334⟩,⟨Z653,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z3247,Z653⟩,⟨Z800,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3689,Z800⟩,⟨(R u7 Z1145 7),Z2464,(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),Z1553,Z2859,(R (R (R u73 Z436 73) u89 89) u105 105)⟩,⟨Z702,Z1866,Z3321,Z702⟩,⟨(R u50 (R u20 Z877 20) 50),(R (R Z2270 u106 106) u124 124),Z3820,(R u50 (R u20 Z877 20) 50)⟩,⟨(R u20 Z1189 20),(R u57 Z2506 57),(R u20 Z1189 20),(R u20 Z1189 20)⟩⟩,⟨⟨(R u91 Z529 91),Z1589,Z2909,(R u91 Z529 91)⟩,⟨(R u71 Z745 71),(R u37 Z1911 37),Z3424,(R u71 Z745 71)⟩,⟨(R (R (R u20 Z992 20) u52 52) u148 148),(R u42 Z2347 42),(R (R Z4151 u62 62) u126 126),(R (R (R u20 Z992 20) u52 52) u148 148)⟩,⟨Z1224,(R (R Z2642 u113 113) u123 123),Z1224,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u90 (R Z1335 u89 89) 90),(R (R (R Z2697 u84 84) u114 114) u124 124),(R u1 Z39 1)⟩,⟨Z547,(R u91 Z1597 91),(R u57 Z2921 57),Z547⟩,⟨Z758,(R u101 Z1939 101),Z3469,Z758⟩,⟨Z1023,Z2382,Z1023,Z1023⟩⟩,⟨⟨Z287,Z1447,(R u50 Z2766 50),Z287⟩,⟨Z609,Z1650,(R u57 Z3117 57),Z609⟩,⟨Z780,Z2055,Z3613,Z780⟩,⟨(R Z1102 u150 150),Z2420,(R Z1102 u150 150),(R Z1102 u150 150)⟩⟩,⟨⟨(R u7 Z342 7),Z1503,(R Z2829 u39 39),(R u7 Z342 7)⟩,⟨Z671,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z3263 u123 123) u125 125),Z671⟩,⟨Z809,(R (R Z2193 u44 44) u171 171),Z3742,Z809⟩,⟨(R u71 Z1165 71),Z2482,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u42 Z458 42),Z1563,(R (R Z2882 u52 52) u184 184),(R u42 Z458 42)⟩,⟨(R u7 Z713 7),(R u37 Z1885 37),Z3352,(R u7 Z713 7)⟩,⟨(R u20 Z918 20),(R u37 Z2291 37),Z3866,(R u20 Z918 20)⟩,⟨Z1197,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z1197,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u37 Z2710 37),(R u1 Z45 1)⟩,⟨(R (R Z569 u44 44) u140 140),Z1608,(R u57 Z2925 57),(R (R Z569 u44 44) u140 140)⟩,⟨Z764,Z2011,Z3505,Z764⟩,⟨(R Z1046 u5 5),Z2388,(R Z1046 u5 5),(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z305 7),Z1456,Z2783,(R u7 Z305 7)⟩,⟨(R (R Z625 u5 5) u9 9),Z1656,Z3211,(R (R Z625 u5 5) u9 9)⟩,⟨Z791,(R u57 (R u42 Z2067 42) 57),Z3651,Z791⟩,⟨Z1127,Z2435,Z1127,Z1127⟩⟩,⟨⟨(R u71 Z361 71),(R u90 Z1527 90),Z2834,(R u71 Z361 71)⟩,⟨(R Z678 u142 142),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3310,(R Z678 u142 142)⟩,⟨(R u1 Z830 1),(R (R Z2220 u105 105) u123 123),Z3756,(R u1 Z830 1)⟩,⟨(R u71 Z1172 71),Z2486,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z493,(R u91 Z1580 91),Z2890,Z493⟩,⟨(R u7 Z720 7),(R u101 Z1901 101),Z3375,(R u7 Z720 7)⟩,⟨(R u91 Z961 91),(R u101 Z2317 101),Z3961,(R u91 Z961 91)⟩,⟨(R u20 Z1201 20),(R (R Z2615 u52 52) u179 179),(R u20 Z1201 20),(R u20 Z1201 20)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R u20 Z1411 20),(R u101 Z2729 101),(R u20 Z161 20)⟩,⟨Z579,(R (R Z1628 u64 64) u160 160),(R (R (R u57 Z2929 57) u58 58) u185 185),Z579⟩,⟨Z770,Z2028,Z3521,Z770⟩,⟨Z1053,Z2398,Z1053,Z1053⟩⟩,⟨⟨(R u71 Z321 71),(R Z1472 u157 157),Z2808,(R u71 Z321 71)⟩,⟨(R u73 Z632 73),(R u50 (R u42 Z1726 42) 50),(R (R Z3235 u64 64) u191 191),(R u73 Z632 73)⟩,⟨Z797,(R u42 Z2135 42),Z3666,Z797⟩,⟨(R u7 Z1135 7),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨Z386,(R u90 Z1537 90),Z2843,Z386⟩,⟨Z697,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z3316 u124 124) u126 126),Z697⟩,⟨(R u50 (R u20 Z868 20) 50),Z2256,Z3813,(R u50 (R u20 Z868 20) 50)⟩,⟨Z1182,(R u57 (R u50 Z2497 50) 57),Z1182,Z1182⟩⟩,⟨⟨(R u91 (R u73 Z522 73) 91),(R u91 Z1585 91),Z2894,(R u91 (R u73 Z522 73) 91)⟩,⟨(R Z728 u143 143),(R u37 Z1907 37),Z3386,(R Z728 u143 143)⟩,⟨(R u20 Z976 20),(R u42 Z2336 42),(R (R Z4077 u62 62) u126 126),(R u20 Z976 20)⟩,⟨Z1217,Z2627,Z1217,Z1217⟩⟩⟩,⟨⟨⟨Z247,(R u91 (R u90 Z1421 90) 91),(R u50 Z2754 50),Z247⟩,⟨Z597,Z1634,(R u57 Z3010 57),Z597⟩,⟨Z775,(R Z2035 u39 39),Z3601,Z775⟩,⟨Z1076,(R Z2408 u39 39),Z1076,Z1076⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1496 u89 89) u125 125),Z2815,(R u7 Z335 7)⟩,⟨Z654,Z1765,(R (R Z3258 u123 123) u125 125),Z654⟩,⟨Z801,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3690,Z801⟩,⟨(R u7 Z1146 7),Z2465,(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨Z440,Z1555,Z2869,Z440⟩,⟨Z703,Z1869,Z3322,Z703⟩,⟨(R u50 (R u20 Z880 20) 50),(R (R Z2272 u106 106) u124 124),Z3823,(R u50 (R u20 Z880 20) 50)⟩,⟨Z1191,(R u50 Z2547 50),Z1191,Z1191⟩⟩,⟨⟨(R u91 (R u73 Z531 73) 91),(R u91 Z1590 91),Z2910,(R u91 (R u73 Z531 73) 91)⟩,⟨(R u71 Z746 71),(R u37 Z1913 37),Z3425,(R u71 Z746 71)⟩,⟨(R (R (R u20 Z993 20) u52 52) u148 148),(R Z2353 u62 62),(R (R Z4160 u62 62) u126 126),(R (R (R u20 Z993 20) u52 52) u148 148)⟩,⟨Z1228,(R (R Z2644 u113 113) u123 123),Z1228,Z1228⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
