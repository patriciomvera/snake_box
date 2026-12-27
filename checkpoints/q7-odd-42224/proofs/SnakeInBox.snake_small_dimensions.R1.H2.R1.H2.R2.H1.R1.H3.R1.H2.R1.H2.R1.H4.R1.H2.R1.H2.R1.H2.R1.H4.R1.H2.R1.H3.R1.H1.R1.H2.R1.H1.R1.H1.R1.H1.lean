import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885426183) (lf 155653) (lf 155653)) (lf 1053937981860438178) (lf 123709085556937) (lf 62129856929895)) (node (node (lf 2214731785) (lf 100066832859176) (lf 2214731785) (lf 2214731785)) (lf 12550824083) (lf 123709622509781) (lf 16980599003)) (node (node (lf 10805813403) (lf 12885549120) (lf 10805813403) (lf 10805813403)) (lf 35738356244535) (lf 140202699612319) (lf 3162383)) (node (node (lf 55528088969221) (lf 126458065109076) (lf 55528088969221) (lf 55528088969221)) (lf 127008023060679) (lf 57731273498665) (lf 3359063))) (node (node (node (lf 1122437) (lf 15436144742) (lf 1122437) (lf 1122437)) (lf 8707709976289488486540) (lf 14698569875) (lf 974965)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 136904298930329) (lf 2089087)) (node (node (lf 12819112095) (lf 14362001475) (lf 12819112095) (lf 12819112095)) (lf 140200551866527) (lf 1013431976446263456) (lf 3178789)) (node (node (lf 15369347237) (lf 138553498501216) (lf 15369347237) (lf 15369347237)) (lf 128107668906183) (lf 66527500509225) (lf 3375461))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 16040583343) (lf 103367511405016791359471638) (lf 1859763)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 9224227824150620029098) (lf 14698569883) (lf 8523817025)) (node (node (lf 123705863954585) (lf 13422420040) (lf 123705863954585) (lf 123705863954585)) (lf 869299194305052832) (lf 107598678076773038304280612) (lf 3424567)) (node (node (lf 127005875314855) (lf 139654889193596) (lf 127005875314855) (lf 127005875314855)) (lf 1794255) (lf 7315742763) (lf 3408241))) (node (node (node (lf 647199) (lf 12886179904) (lf 647199) (lf 647199)) (lf 864788446912544936) (lf 66526426882133) (lf 7986798679)) (node (node (lf 31338296188937) (lf 13087752250) (lf 31338296188937) (lf 31338296188937)) (lf 16980091067) (lf 123709890863261) (lf 3195139)) (node (node (lf 87650737709102135901454371) (lf 15034081376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55531042086981) (lf 108203214755541699262988326) (lf 3375433)) (node (lf 128104984289447) (lf 15906480325) (lf 68727060930605) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 1335429) (lf 1335429)) (lf 59926403964965) (lf 941365585509941392) (lf 140203773485287)) (node (node (lf 11879456909) (lf 109962437656616) (lf 11879456909) (lf 11879456909)) (lf 1499191) (lf 136904298930391) (lf 17114816699)) (node (node (lf 12684861581) (lf 123158187999296) (lf 12684861581) (lf 12684861581)) (lf 96114251527134608856825886) (lf 9371950412022486253726) (lf 3293455)) (node (node (lf 11342749859) (lf 139652204838996) (lf 11342749859) (lf 11342749859)) (lf 1646665) (lf 66527500755017) (lf 3539287))) (node (node (node (lf 1613957) (lf 16644104312) (lf 1613957) (lf 1613957)) (lf 7449485359) (lf 102762974726248130400632900) (lf 974947)) (node (node (lf 1253523) (lf 13087637548) (lf 1253523) (lf 1253523)) (lf 31339772715033) (lf 1794139) (lf 140204578824415)) (node (node (lf 14966579355) (lf 15301640259) (lf 14966579355) (lf 14966579355)) (lf 9371810785588751483038) (lf 7181475939) (lf 3375401)) (node (node (lf 30239321546787) (lf 136354743648356) (lf 30239321546787) (lf 30239321546787)) (lf 8560226109437932765320) (lf 136904835915977) (lf 3506533))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605737) (lf 119311441748119) (lf 8121131109)) (node (node (lf 84023517546408279781031942) (lf 12214460470) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1548349) (lf 68725718605909) (lf 8389599345)) (node (node (lf 123705863938193) (lf 123158724870216) (lf 123705863938193) (lf 123705863938193)) (lf 581699) (lf 130307766132963) (lf 3391803)) (node (lf 6715398561535624495238) (lf 1925339) (lf 15906726115) (lf 3391859))) (node (node (node (lf 1302673) (lf 1278031) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 66526426882121) (lf 113643491687329514818043960)) (node (node (lf 10330573028833030774792) (lf 116560715481146) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 12953559213) (lf 139103053652125) (lf 3285391)) (node (node (lf 15235063971) (lf 15436734566) (lf 15235063971) (lf 15235063971)) (lf 125908377215173) (lf 131407277777095) (lf 3490121)) (node (lf 1044928033423917192) (lf 647239) (lf 139104127639781) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 97318390292645) (lf 6107603027) (lf 7584211053)) (node (node (lf 11879587985) (lf 117659019165736) (lf 11879587985) (lf 11879587985)) (lf 93696104730989123407855654) (lf 136903762043033) (lf 114852565098911132447113276)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (lf 140200686117051) (lf 123710025212121) (lf 3375385)) (node (node (lf 15369281699) (lf 14362214486) (lf 15369281699) (lf 15369281699)) (lf 99135164195684672269221896) (lf 62129454227529) (lf 3244383))) (node (node (node (lf 188423) (lf 17046757502) (lf 188423) (lf 188423)) (lf 11879702695) (lf 12544308438262711230532) (lf 811091)) (node (node (lf 1253509) (lf 117659287601196) (lf 1253509) (lf 1253509)) (lf 66524816023593) (lf 6376087579) (lf 140204511576254)) (node (node (lf 1318945) (lf 917571) (lf 1318945) (lf 1318945)) (lf 35738356162593) (lf 15504023779) (lf 3506473)) (node (node (lf 56628540137507) (lf 136354877866086) (lf 56628540137507) (lf 56628540137507)) (lf 647245) (lf 136904835899561) (lf 3457383))) (node (node (node (lf 110512261243017) (lf 10201464856) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 999917878962176198) (lf 7852564565)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311917) (lf 123709890978005) (lf 8389533761)) (node (node (lf 123708011454617) (lf 136352864600136) (lf 123708011454617) (lf 123708011454617)) (lf 1630403) (lf 1062977070778040484) (lf 3277119)) (node (lf 57728185999399) (lf 6241755205) (lf 16040943787) (lf 3375481))) (node (node (node (lf 1433735) (lf 15033663584) (lf 1433735) (lf 1433735)) (lf 1499315) (lf 66526963769429) (lf 16712007896)) (node (node (lf 14563942553) (lf 126456320278586) (lf 14563942553) (lf 14563942553)) (lf 139101174472877) (lf 69825498701911) (lf 3416479)) (node (node (lf 15235113123) (lf 16644694136) (lf 15235113123) (lf 15235113123)) (lf 7822338331541218279556) (lf 1071984270166999206) (lf 3244363)) (node (lf 32438747504683) (lf 1695943) (lf 139104127590573) (lf 1278087)))) (node (node (node (node (lf 1089541) (lf 15033491552) (lf 1089541) (lf 1089541)) (lf 130304007577765) (lf 14430150867) (lf 7584210993)) (node (node (lf 10109185075051814371347) (lf 11275206696) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 104465887019174) (lf 136903762026697) (lf 139105000063164)) (node (node (lf 4228112407) (lf 1597519) (lf 4228112407) (lf 4228112407)) (lf 140200686117039) (lf 123709890961569) (lf 3490073)) (node (node (lf 11342749829) (lf 125359358771296) (lf 11342749829) (lf 11342749829)) (lf 114912455614661) (lf 57731139051561) (lf 3408225))) (node (node (node (lf 1237127) (lf 100065759117336) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 1761367) (lf 2056419)) (node (node (lf 1745029) (lf 11543642156) (lf 1745029) (lf 1745029)) (lf 94905178124558541550665770) (lf 14832853147) (lf 8523849825)) (node (node (lf 53330676293657) (lf 16912449603) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421873) (lf 15504007331) (lf 3522861)) (node (node (lf 100616656707747) (lf 16912449648) (lf 100616656707747) (lf 100616656707747)) (lf 1695949) (lf 1049465172316979368) (lf 3441003))) (node (node (node (lf 1207006482650996740) (lf 11275567144) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 106114751783081) (lf 999917328870719638) (lf 8121147447)) (node (node (lf 7895918115861830975622) (lf 136351656640566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557187741) (lf 139103053766813) (lf 8120967233)) (node (node (lf 8265006124671624773776) (lf 14228774996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 55530505183301) (lf 1892455) (lf 3547567)) (node (lf 89464347826474012186542088) (lf 14832771277) (lf 68726792478821) (lf 3506553))) (node (node (node (lf 927837191354318982) (lf 16644276344) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550856883) (lf 66526426865689) (lf 8389615675)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (lf 16980091037) (lf 140202833862875) (lf 3547567)) (node (node (lf 55528088969251) (lf 17047347326) (lf 55528088969251) (lf 55528088969251)) (lf 56630687899719) (lf 1908841) (lf 3424597)) (node (lf 102816082665643) (lf 62127843418185) (lf 1067481769849749676) (lf 12214255623))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12886007872) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 123709085556881) (lf 69826572574823)) (node (node (lf 3288473609) (lf 102265856147496) (lf 3288473609) (lf 3288473609)) (lf 1466533) (lf 119311441764553) (lf 16980598971)) (node (node (lf 14832345243) (lf 13893107776) (lf 14832345243) (lf 14832345243)) (lf 34638576148527) (lf 140202699579551) (lf 3211535)) (node (node (lf 55528357404677) (lf 14227996756) (lf 55528357404677) (lf 55528357404677)) (lf 7896134315035445444742) (lf 66528037642343) (lf 3408215))) (node (node (node (lf 13221568645) (lf 917511) (lf 13221568645) (lf 13221568645)) (lf 8707709974640019669132) (lf 8043744303020015894674) (lf 958563)) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (lf 35737953558569) (lf 136903761928345) (lf 8523833455)) (node (node (lf 14966595743) (lf 14362894422) (lf 14966595743) (lf 14966595743)) (lf 140200551833775) (lf 1013430876934635680) (lf 3309861)) (node (node (lf 15369281669) (lf 139653010145376) (lf 15369281669) (lf 15369281669)) (lf 128107668971721) (lf 136904835916005) (lf 3391845))) (node (node (node (lf 22541666230281) (lf 10201194520) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 103367511432038939215052822) (lf 1728691)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 9224227824150620029082) (lf 16846119067) (lf 8523751521)) (node (node (lf 123708011454623) (lf 13893173320) (lf 123708011454623) (lf 123708011454623)) (lf 106115624206496) (lf 107598382910851810972958756) (lf 3473719)) (node (lf 100617059360931) (lf 1925327) (lf 7181459499) (lf 3441009))) (node (node (node (lf 647215) (lf 1278019) (lf 647215) (lf 647215)) (lf 797232803100295312) (lf 48934106603545) (lf 7986798647)) (node (node (lf 10330573028833030774806) (lf 109963645616186) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 103916399599773) (lf 139103322218653) (lf 3219847)) (node (node (lf 11208532131) (lf 15301640271) (lf 11208532131) (lf 11208532131)) (lf 55531042021381) (lf 108203214782563847118569510) (lf 3408201)) (node (lf 128104447402121) (lf 15906611405) (lf 68726792429645) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 1105999) (lf 1597573) (lf 1597573)) (lf 90671650296583557193433100) (lf 1008921229322190992) (lf 140203773452463)) (node (node (lf 14026940557) (lf 11274936360) (lf 14026940557) (lf 14026940557)) (lf 34638441930791) (lf 123709622509721) (lf 16846250171)) (node (node (lf 14832345229) (lf 125357211287616) (lf 14832345229) (lf 14832345229)) (lf 106115691405495) (lf 1843297) (lf 3326223)) (node (node (lf 125905424130211) (lf 123159664394326) (lf 125905424130211) (lf 125905424130211)) (lf 44535120453701) (lf 66527500754985) (lf 3277149))) (node (node (node (lf 13221798021) (lf 16912449543) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 12544200349672429731908) (lf 974931)) (node (node (lf 1286291) (lf 109962706092076) (lf 1286291) (lf 1286291)) (lf 66524279136297) (lf 6376104027) (lf 140204578824383)) (node (node (lf 12819095703) (lf 15302418532) (lf 12819095703) (lf 12819095703)) (lf 9371806279240076607646) (lf 6778806307) (lf 3408169)) (node (node (lf 56627600613411) (lf 138553766936676) (lf 56627600613411) (lf 56627600613411)) (lf 8560262138234951729288) (lf 136904835915945) (lf 3539301))) (node (node (node (lf 110512261111941) (lf 123155503644696) (lf 110512261111941) (lf 110512261111941)) (lf 26941055115281) (lf 122610110881991) (lf 8121131093)) (node (node (lf 100615582834835) (lf 13893025846) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026797) (lf 68725987057749) (lf 8389599329)) (node (node (lf 123708011454621) (lf 125357748158536) (lf 123708011454621) (lf 123708011454621)) (lf 680003) (lf 128108474425509) (lf 3522875)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 15906726059) (lf 3506547))) (node (node (node (lf 1433745) (lf 1695900) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 48934106505241) (lf 16712007896)) (node (node (lf 10805780631) (lf 117660227125306) (lf 10805780631) (lf 10805780631)) (lf 12953559197) (lf 8265136760400524181660) (lf 3293443)) (node (node (lf 11476983971) (lf 917583) (lf 11476983971) (lf 11476983971)) (lf 125907571875973) (lf 131407277777063) (lf 3539273)) (node (lf 1044931881915957384) (lf 778319) (lf 130307900350637) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 14362001415) (lf 1597587) (lf 1597587)) (lf 130304007577771) (lf 5704933395) (lf 62129856946257)) (node (node (lf 14027202705) (lf 123156577386536) (lf 14027202705) (lf 14027202705)) (lf 93696104730989123407855638) (lf 123709622493385) (lf 139105067180253)) (node (node (lf 4228128799) (lf 138551351017536) (lf 4228128799) (lf 4228128799)) (lf 106115691372719) (lf 123710025212065) (lf 3408153)) (node (node (lf 11611218085) (lf 136353804124246) (lf 11611218085) (lf 11611218085)) (lf 99135754527523827993837576) (lf 62129454227497) (lf 3318163))) (node (node (node (lf 319495) (lf 10470227992) (lf 319495) (lf 319495)) (lf 12819243183) (lf 14832836821) (lf 811059)) (node (node (lf 1745049) (lf 123156845821996) (lf 1745049) (lf 1745049)) (lf 66524816023577) (lf 14967087323) (lf 140203706269886)) (node (node (lf 35736342749209) (lf 1597552) (lf 35736342749209) (lf 35736342749209)) (lf 4362592305) (lf 15772459235) (lf 3522857)) (node (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 745551) (lf 128108474212521) (lf 3506535))) (node (node (node (lf 6198790635083801870468) (lf 136349643374616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695639569) (lf 999917878962176150) (lf 8523817079)) (node (node (lf 118209782145171) (lf 125356540198966) (lf 118209782145171) (lf 118209782145171)) (lf 1423205656265465914) (lf 139103322218715) (lf 8389402689)) (node (node (lf 123708011454609) (lf 138551887888456) (lf 123708011454609) (lf 123708011454609)) (lf 1728707) (lf 1044961022799544484) (lf 3375425)) (node (lf 57727112241161) (lf 5167947789) (lf 9224444023324234498218) (lf 3408249))) (node (node (node (lf 1433759) (lf 15302099044) (lf 1433759) (lf 1433759)) (lf 1532083) (lf 53332287332377) (lf 16712007896)) (node (node (lf 972865490711134344) (lf 12483166266) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472861) (lf 52232909938719) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 16912449615) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8412634141899923931268) (lf 1044962122311188646) (lf 3260747)) (node (lf 32438613270563) (lf 1827023) (lf 130307497500845) (lf 11275395112)))) (node (node (node (node (lf 2483101701) (lf 15301640199) (lf 2483101701) (lf 2483101701)) (lf 130304812916909) (lf 14698586323) (lf 7584194641)) (node (node (lf 1237139) (lf 136350717116456) (lf 1237139) (lf 1237139)) (lf 104465887019158) (lf 136903762026649) (lf 139104999932092)) (node (node (lf 6375596055) (lf 1695939) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 1013431976714764496) (lf 3522841)) (node (node (lf 15369314469) (lf 126458870415456) (lf 15369314469) (lf 15369314469)) (lf 119310502125765) (lf 66528037642313) (lf 3440993))) (node (node (node (lf 1368199) (lf 102264782405656) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 48934106488855) (lf 2056403)) (node (node (lf 954848893111255172) (lf 136350985551916) (lf 954848893111255172) (lf 954848893111255172)) (lf 94905178124558541550665754) (lf 14967070931) (lf 8523849793)) (node (node (lf 10625756967207516225552) (lf 16913031292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 106115691421857) (lf 8634112179769926238370) (lf 3309873)) (node (node (lf 127004935774371) (lf 17046683760) (lf 127004935774371) (lf 127004935774371)) (lf 1679555) (lf 1117020816129196200) (lf 3211631))) (node (node (node (lf 95118293082253) (lf 11544002604) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766697) (lf 1777753) (lf 8523800679)) (node (node (lf 7896026205551422750854) (lf 138550679928886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139101174472891) (lf 123709890928845) (lf 7584096321)) (node (node (lf 8265006124671490523280) (lf 14362001487) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 55531042054213) (lf 61029808136231) (lf 3211591)) (node (lf 89464347826477860678582280) (lf 15906513101) (lf 59930565189677) (lf 3539321))) (node (node (node (lf 1187857) (lf 16912711804) (lf 1187857) (lf 1187857)) (lf 12282388643) (lf 53332287234073) (lf 8255266875)) (node (node (lf 120409073885339) (lf 12885450816) (lf 120409073885339) (lf 120409073885339)) (lf 139100905906333) (lf 140202833862871) (lf 3383707)) (node (node (lf 55528357404707) (lf 117661971955796) (lf 55528357404707) (lf 55528357404707)) (lf 98530627489893313900199942) (lf 62129454243941) (lf 3473749)) (node (lf 102815948431523) (lf 62128917192777) (lf 1135037413930401964) (lf 12214919222))))) (node (node (node (node (node (lf 1106053) (lf 1105987) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 123709085524113) (lf 62129856897071)) (node (node (lf 3288604689) (lf 105564391079976) (lf 3288604689) (lf 3288604689)) (lf 1548453) (lf 136903762043093) (lf 17114816747)) (node (node (lf 12684894365) (lf 116561118134336) (lf 12684894365) (lf 12684894365)) (lf 34638576148511) (lf 8265145767599913156766) (lf 3244303)) (node (node (lf 10773096719422698307588) (lf 136353669906516) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 8486430125394151096454) (lf 62129454243913) (lf 3473751))) (node (node (node (lf 1155205) (lf 1106032) (lf 1155205) (lf 1155205)) (lf 8707709976289488437388) (lf 1744981) (lf 958547)) (node (node (lf 14161207443) (lf 105564659515436) (lf 14161207443) (lf 14161207443)) (lf 35737953558553) (lf 8265118743802991411352) (lf 8523833439)) (node (node (lf 10671579287) (lf 15033172035) (lf 10671579287) (lf 10671579287)) (lf 140200551833759) (lf 1859683) (lf 3162407)) (node (node (lf 8412490009117514285188) (lf 126459138850916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8560262142083443769540) (lf 128108608659657) (lf 3424613))) (node (node (node (lf 40133852274697) (lf 13892780056) (lf 40133852274697) (lf 40133852274697)) (lf 26941189365801) (lf 122610110882003) (lf 137454121795762)) (node (node (lf 47830836387863) (lf 13087719478) (lf 47830836387863) (lf 47830836387863)) (lf 9224227824150619963546) (lf 1810525) (lf 8523751489)) (node (node (lf 123705863938201) (lf 116561655005256) (lf 123705863938201) (lf 123705863938201)) (lf 106115489988768) (lf 107598678058756990325784612) (lf 3506487)) (node (lf 127005875298467) (lf 1794243) (lf 109412288176133265261609002) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 1597596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 864788446778294416) (lf 66526963769431) (lf 7986667575)) (node (node (lf 10330573028832560988168) (lf 12482895930) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 139100906021037) (lf 139103053717709) (lf 3227907)) (node (node (lf 11476967587) (lf 15302516836) (lf 11476967587) (lf 11476967587)) (lf 117111747322053) (lf 131407277777123) (lf 3424585)) (node (lf 128104984289445) (lf 15906480269) (lf 68726792429613) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 1695879) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 1728595) (lf 1076488969238724782)) (node (node (lf 10805715081) (lf 13892911144) (lf 10805715081) (lf 10805715081)) (lf 30239992635415) (lf 136903762043081) (lf 16846119099)) (node (node (lf 14832607389) (lf 126456722931776) (lf 14832607389) (lf 14832607389)) (lf 106115691405487) (lf 6510338141) (lf 3358995)) (node (node (lf 11611185315) (lf 125358687682646) (lf 11611185315) (lf 11611185315)) (lf 48933703852103) (lf 57731273269289) (lf 3162463))) (node (node (node (lf 1105927) (lf 16912539772) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 12544308438262711230546) (lf 974899)) (node (node (lf 1745043) (lf 13892943916) (lf 1745043) (lf 1745043)) (lf 66524279136281) (lf 6241869851) (lf 140204511707358)) (node (node (lf 14966579351) (lf 15435874371) (lf 14966579351) (lf 14966579351)) (lf 1581121) (lf 7181492323) (lf 3424553)) (node (node (lf 30239724216359) (lf 139653278580836) (lf 30239724216359) (lf 30239724216359)) (lf 8560262142083443769480) (lf 128108608430249) (lf 3359079))) (node (node (node (lf 110511187435657) (lf 125354526933016) (lf 110511187435657) (lf 110511187435657)) (lf 62125695672361) (lf 122610110881943) (lf 8389566565)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311931) (lf 68725718556749) (lf 8389599297)) (node (node (lf 106113677861009) (lf 126457259802696) (lf 106113677861009) (lf 106113677861009)) (lf 811075) (lf 130307766132901) (lf 3244349)) (node (lf 8486322024707295297670) (lf 1679437) (lf 16040943843) (lf 3539315))) (node (node (node (lf 1695889) (lf 14228357204) (lf 1695889) (lf 1695889)) (lf 3691405331) (lf 66526426882073) (lf 2040040)) (node (node (lf 14563877015) (lf 123157785346106) (lf 14563877015) (lf 14563877015)) (lf 16980123837) (lf 9298154428528259072156) (lf 3326211)) (node (node (lf 12013854883) (lf 1695856) (lf 12013854883) (lf 12013854883)) (lf 125908377247941) (lf 128108608413863) (lf 3162443)) (node (lf 1044931881915941000) (lf 909391) (lf 139104127639725) (lf 10201653272)))) (node (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (lf 130303739125925) (lf 6107619411) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 125355600674856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93696104703966975552176150) (lf 136904298930389) (lf 139105067180221)) (node (node (lf 6375612447) (lf 139650862661696) (lf 6375612447) (lf 6375612447)) (lf 106115691372703) (lf 123710025179345) (lf 3424537)) (node (node (lf 95119098552453) (lf 138552827412566) (lf 95119098552453) (lf 95119098552453)) (lf 99135754527527676485877768) (lf 66527500738633) (lf 3342687))) (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (lf 16040468655) (lf 14832804037) (lf 679987)) (node (node (lf 1286277) (lf 125355869110316) (lf 1286277) (lf 1286277)) (lf 66524279021593) (lf 14832853203) (lf 8523849849)) (node (node (lf 35736342700049) (lf 16643981379) (lf 35736342700049) (lf 35736342700049)) (lf 4362592289) (lf 15369789603) (lf 3244331)) (node (node (lf 88858040197222780681601030) (lf 139653412798566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 876623) (lf 136904835670185) (lf 3539303))) (node (node (node (lf 7379382255801213173892) (lf 138548666662936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 91882494649641645491191824) (lf 972895731106496662) (lf 8121147495)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 12953559227) (lf 123709890977949) (lf 8121098337)) (node (node (lf 8264866511433774596240) (lf 139651399532616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1859779) (lf 1062975421309026468) (lf 3408193)) (node (lf 89464347826477860678582308) (lf 7315496973) (lf 1941613) (lf 3449251))) (node (node (node (lf 1695903) (lf 15436316774) (lf 1695903) (lf 1695903)) (lf 1466531) (lf 66526426865737) (lf 2056315)) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (lf 12684992669) (lf 105785658228184424664121374) (lf 3482023)) (node (node (lf 1351717) (lf 16913129596) (lf 1351717) (lf 1351717)) (lf 8412670172895966150788) (lf 1071984270166769830) (lf 3375445)) (node (lf 58827831877675) (lf 1958095) (lf 139104127393965) (lf 11543085063)))) (node (node (node (node (lf 4630618117) (lf 15301927012) (lf 4630618117) (lf 4630618117)) (lf 6936768500368374268044) (lf 14698602707) (lf 7583965233)) (node (node (lf 1269907) (lf 138549740404776) (lf 1269907) (lf 1269907)) (lf 100617260679318) (lf 136904298930377) (lf 1139548160517701820)) (node (node (lf 6375858207) (lf 14227767363) (lf 6375858207) (lf 6375858207)) (lf 140200551866551) (lf 1013431976714764448) (lf 3178785)) (node (node (lf 125905424130181) (lf 15033303136) (lf 125905424130181) (lf 125905424130181)) (lf 110514274869385) (lf 66528037642281) (lf 3490145))) (node (node (node (lf 1630343) (lf 105563317338136) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 103367511432038939215151174) (lf 2056371)) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (lf 105016045559979) (lf 16846151899) (lf 8523817073)) (node (node (lf 106113677910173) (lf 17046683715) (lf 106113677910173) (lf 106113677910173)) (lf 106115624304816) (lf 1876069) (lf 3359031)) (node (node (lf 100617059377319) (lf 138555109113976) (lf 100617059377319) (lf 100617059377319)) (lf 1794253) (lf 1117020815994978472) (lf 3244399))) (node (node (node (lf 112711552966797) (lf 12215091254) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766673) (lf 53332287348821) (lf 8523800663)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 12685107373) (lf 139103322218709) (lf 3162371)) (node (node (lf 1335331) (lf 14362992726) (lf 1335331) (lf 1335331)) (lf 46734143692805) (lf 108203214782563847118798918) (lf 3227975)) (node (lf 89464347826477860678565896) (lf 14027432077) (lf 68727060930661) (lf 3187075))) (node (node (node (lf 1140957193) (lf 17046929534) (lf 1140957193) (lf 1140957193)) (lf 12282388627) (lf 66526963769369) (lf 17114833147)) (node (node (lf 981871590655615122) (lf 13087801408) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401632412) (lf 140202833862815) (lf 3178765)) (node (node (lf 24741763391493) (lf 123159530176596) (lf 24741763391493) (lf 24741763391493)) (lf 98531217785703672605851654) (lf 66527500755045) (lf 3490133)) (node (lf 129204227498147) (lf 53331750363153) (lf 1135037413527748780) (lf 12482723847))))) (node (node (node (node (node (lf 1204357) (lf 1597575) (lf 1204357) (lf 1204357)) (lf 59926672416811) (lf 1008921229322191048) (lf 110621361574202983892762670)) (node (node (lf 10805715085) (lf 13087604776) (lf 10805715085) (lf 10805715085)) (lf 12617924772) (lf 123709622509769) (lf 17114816731)) (node (node (lf 14832378013) (lf 117660629778496) (lf 14832378013) (lf 14832378013)) (lf 69823216705591) (lf 9371954918371161129118) (lf 3260687)) (node (node (lf 10773348923200854310916) (lf 138552693194836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8486466157489704943750) (lf 62129454243881) (lf 3490135))) (node (node (node (lf 1351813) (lf 16643981319) (lf 1351813) (lf 1351813)) (lf 4228259887) (lf 51132995625029) (lf 958515)) (node (node (lf 14161240211) (lf 11543273516) (lf 14161240211) (lf 14161240211)) (lf 66524816023607) (lf 9150562459341049888920) (lf 69826438225983)) (node (node (lf 12819095707) (lf 15033983072) (lf 12819095707) (lf 12819095707)) (lf 7084410014100092207262) (lf 6913040483) (lf 3227943)) (node (node (lf 1368103) (lf 15301738596) (lf 1368103) (lf 1368103)) (lf 7969930299079227113608) (lf 128108608659625) (lf 3457381))) (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 119311441748167) (lf 8389599349)) (node (node (lf 47832447000599) (lf 109963377180726) (lf 47832447000599) (lf 47832447000599)) (lf 9224218816401005428890) (lf 53332555817045) (lf 8523620417)) (node (node (lf 106113677893777) (lf 117661166649416) (lf 106113677893777) (lf 106113677893777)) (lf 565315) (lf 107598678076773038304034852) (lf 3522871)) (node (lf 127005875364007) (lf 1925315) (lf 16040960235) (lf 3359091))) (node (node (node (lf 1187975) (lf 13423050824) (lf 1187975) (lf 1187975)) (lf 1466419) (lf 53332287348761) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 13893058618) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100906021021) (lf 139103053717661) (lf 3252619)) (node (node (lf 12013838499) (lf 15435874383) (lf 12013838499) (lf 12013838499)) (lf 125907840344261) (lf 128108608643239) (lf 3457353)) (node (lf 792726454291169416) (lf 663631) (lf 59930162339885) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 14227767303) (lf 1335431) (lf 1335431)) (lf 90673421238059478307602444) (lf 5839167571) (lf 1144045712696787118)) (node (node (lf 14026940553) (lf 116559507521576) (lf 14026940553) (lf 14026940553)) (lf 93694038668630720082395158) (lf 119311441666201) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 12885819456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691405471) (lf 106389051217826615441096736) (lf 3277079)) (node (node (lf 125905692565667) (lf 126458199326806) (lf 125905692565667) (lf 125905692565667)) (lf 99135754527527676485877828) (lf 66528037642341) (lf 3211615))) (node (node (node (lf 73735) (lf 17046683655) (lf 73735) (lf 73735)) (lf 11879702699) (lf 12544308436063486623812) (lf 1007715)) (node (node (lf 1286297) (lf 116559775957036) (lf 1286297) (lf 1286297)) (lf 35737953443865) (lf 6376087635) (lf 140204511707326)) (node (node (lf 14966841503) (lf 15436636262) (lf 14966841503) (lf 14966841503)) (lf 4362592313) (lf 6913024035) (lf 3457321)) (node (node (lf 56628540153895) (lf 15435956326) (lf 56628540153895) (lf 56628540153895)) (lf 8560262142083443753096) (lf 136904835899593) (lf 3408231))) (node (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 119311441649815) (lf 8389566549)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860077) (lf 12839492374438441861196) (lf 8389533793)) (node (node (lf 123705863905425) (lf 13422690376) (lf 123705863905425) (lf 123705863905425)) (lf 1614019) (lf 1062977070778040516) (lf 3211583)) (node (lf 1384489) (lf 6241787981) (lf 16846282987) (lf 3252619))) (node (node (node (lf 1302663) (lf 14362574934) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 53332287332425) (lf 2040024)) (node (node (lf 10805780617) (lf 125356808634426) (lf 10805780617) (lf 10805780617)) (lf 106115557073053) (lf 1826911) (lf 3350935)) (node (node (lf 15235080355) (lf 16643981391) (lf 15235080355) (lf 15235080355)) (lf 125908377182341) (lf 1071984270166999238) (lf 3195211)) (node (lf 1400875) (lf 1712335) (lf 139104127590605) (lf 1277959)))) (node (node (node (node (lf 873787397950718084) (lf 15033171975) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125901) (lf 5839151123) (lf 7584211025)) (node (node (lf 1204243) (lf 126455112319016) (lf 1204243) (lf 1204243)) (lf 93696104730989123407757334) (lf 123709622493337) (lf 139105000063196)) (node (node (lf 6375596059) (lf 13423370312) (lf 6375596059) (lf 6375596059)) (lf 140200686117047) (lf 123710025179297) (lf 3473689)) (node (node (lf 125905692598437) (lf 139652339056726) (lf 125905692598437) (lf 125905692598437)) (lf 99135754527527676485861384) (lf 66527500738601) (lf 3375457))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 990910679573217476) (lf 111830139851395718072385586)) (node (node (lf 1745053) (lf 126455380754476) (lf 1745053) (lf 1745053)) (lf 1531963) (lf 16846135515) (lf 8523849841)) (node (node (lf 53328528744465) (lf 16644595832) (lf 53328528744465) (lf 53328528744465)) (lf 96716463925156082222497824) (lf 15772475619) (lf 3391789)) (node (node (lf 88859811120685952352403462) (lf 16643981424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12175328519692063703106) (lf 1117020816129425576) (lf 3359083))) (node (node (node (lf 7379454317793297612932) (lf 139648178307096) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751783085) (lf 999917878962077846) (lf 8121147479)) (node (node (lf 6715326495144419672198) (lf 12214730806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115557187757) (lf 139103053766869) (lf 8121098305)) (node (node (lf 8265006124671624773784) (lf 14227767375) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1613893) (lf 1062977070777794724) (lf 3440961)) (node (lf 89464347790445215167578120) (lf 14027432133) (lf 62129722712109) (lf 3473785))) (node (node (node (lf 1695919) (lf 1278064) (lf 1695919) (lf 1695919)) (lf 1466515) (lf 48933972287513) (lf 8523849851)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 16980091053) (lf 123710025195735) (lf 3514795)) (node (node (lf 24741763391523) (lf 17046683727) (lf 24741763391523) (lf 24741763391523)) (lf 1630279) (lf 1071983720075411622) (lf 3391829)) (node (lf 10994736881380318601250) (lf 1712209) (lf 1135037413930598572) (lf 11543830572)))) (node (node (node (node (lf 4630814725) (lf 15435874311) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486564) (lf 14430134419) (lf 111225344864161882050265136)) (node (node (lf 1728659) (lf 139649252048936) (lf 1728659) (lf 1728659)) (lf 104465886920854) (lf 123709622395033) (lf 139104060407996)) (node (node (lf 10805829783) (lf 14228676692) (lf 10805829783) (lf 10805829783)) (lf 140200551866543) (lf 1013431976714698912) (lf 3359011)) (node (node (lf 11611185285) (lf 136354475212896) (lf 11611185285) (lf 11611185285)) (lf 128107132035271) (lf 62129453998121) (lf 3514795))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 103367511432038939215151126) (lf 1859795)) (node (node (lf 30238247673875) (lf 139649520484396) (lf 30238247673875) (lf 30238247673875)) (lf 7010609527555859234970) (lf 14967070875) (lf 8523817057)) (node (node (lf 106113677910169) (lf 17047249022) (lf 106113677910169) (lf 106113677910169)) (lf 106115624304800) (lf 107598678076773038304280644) (lf 3408183)) (node (node (lf 127005338443943) (lf 139654620758136) (lf 127005338443943) (lf 127005338443943)) (lf 1925325) (lf 1925227) (lf 3285391))) (node (node (node (lf 647185) (lf 12483526714) (lf 647185) (lf 647185)) (lf 106114751733905) (lf 48934106603593) (lf 8523800631)) (node (node (lf 48929945346057) (lf 105565599039546) (lf 48929945346057) (lf 48929945346057)) (lf 12685107357) (lf 139103322218701) (lf 3187075)) (node (node (lf 2617548835) (lf 15033172047) (lf 2617548835) (lf 2617548835)) (lf 55530236715013) (lf 108203214782563847118798886) (lf 3342663)) (node (lf 128104447402149) (lf 14832738501) (lf 62129722662957) (lf 3219847))) (node (node (node (lf 5435957261) (lf 94569274638376) (lf 5435957261) (lf 5435957261)) (lf 12550824099) (lf 66526426767385) (lf 16980599019)) (node (node (lf 981886983952621714) (lf 109964048269376) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 140202699612375) (lf 3244301)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (lf 98531217821735768159698950) (lf 57731273498697) (lf 3539285)) (node (lf 837765199746654370) (lf 62127843385361) (lf 1957999) (lf 12483354682))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10aa575c9cd05e61a7a574c4910cdd2b9e1ab842a95cb103c4cb4ae3893a2902570c47715bf011c0744add894219ba56dc2f10d3d278623c89a313c2215a56cc5a70aa12b5e32a8475151b162433449e193c2054424f8a8c955f19f449f8979151619fc31d8aae95ab06e414c477382fa0772374c3b70dd21dca569c1a70ac11b8e13480bf0186196400186e10dc61c0c0328ad1835a0c0c1484acf8c760d942418436959b08dc0b5820293a31e7c38c462f86d6154a0cec6910c5e1502011c9d1033a07a42a8855307c2008c1b84acb8b3e0fec1ca40d185560ad446e885704e2034414e4a1185da2b24508868109a61a6a564c69f0d3219fc4f04ac78a620e042d28572958b198c0d78290958700c40198294958316040d781d48f031fac3c04ab1813a12e407e4a1d85aa284e13982868ea31c1c3df875093cf06740f444358246024403c41bf90ca1fc40df86490c9621cc4368a1d037e192c436864910e6191c43d886b10ca279c1b68a8b086a2ac443b4435837e192c436843513cf06fc325886d0c9221cc43287f113ce284c2aa49e7837e192c436864910e6191c43d886b10ca279a558c6d715612afe1768a2293cf17a42f788770796279c36b868115632ad44304a378a620da42d2855293a306741b78552837f27440df88670b3621da0dfcabf13a22ac443881bf090e15e443588650fe228dc561839b070e14dc43b858f10e617a42a74a37956221c4435886513c22b044e88a3710e6163c43b4a378cfa2744558887110d621943f8869b146e21dc2c186d710ea218435686b10c160c6c19d8079080a147a0dfc9d1156221c42bc886b10ca21dc2c7859d0b0621cc42c88750dae1b2435e886110f621f433e81bf13c21a6c51b851d06761ac20dfc67d0a6218242f485710d5e174c2a881bb037e0c440cb81fe9587274456188750b0621da561c9d10af214dc2b7860915812ae635e887c956702cc4364aaf93ce2ae24e8cab313a22abc43b49d193a22b0643e8ab78d7a21da556c2f10d312746334845b10d62194556886f08ca11a4230887110ce21b44e88ab6957f21ec55ec6c910ed2aee36b887693a318ec4e884db15730d9421b4ab78cd22ab4437846510e2118443688770dae1b24430887b09ba2ad6176869a955b2ab4559c87115631b5443b4aad88b621ac3f884fb10ee1b5c364886110f619f435686b104820c6c03c81530a42147420284dd15592abe35e887d0cae1964437885d09f61b5c364886110f62a6e18b8a9a955b21b423a88669557024411a807882b71924293854082af055c034815a9553103c21f4aa78fce1de63ea8778954b197c183829295470da42a74aa1816e20ca54fc5350aa11dbe3b783b6953b0be45474a9b8cfa1ac254cc31f064201e254bc4fb0d612a5634186891381298e1868a6285cf0b9c34d4a93863a0a6a548c5b51501170642c80af1069082e105820f0b8207da547c2870156273a546c4010a452a2e33f868107952a2627382f30d352a1e36c86d713392a1619f8a8386320c6c03c4a81894619ca53fc5310a9d29f62f8855094f7063453a4a79864a0a6a53bc3e107be1a5a53ac2f7050d29ce33e869694e31bd43eb4a6f870211523f4c7c50fd129b61b4855294d7149c2be854494d3054425080f294cf0c5c3574a65869e0d441d54a63861e01e2530c42d14bf1e9c3e2877a94bb06f452dc313053d1e663cc850e94b308cc090807893ab27543d14a5784b201e252ac7e50f45294e0c4828694a30c441614a4f84ea0a1a1d6c3ad07560f5c1ba4a4d88c2292e207842e94930a1c0548a14948f1f9439b47998f321dda522c25b0326079a521c5f10d3129062d78670947f16d4339491f923e005a51ec81112b201e23d2c7d50f49238647087ff002d28ee311855c947316cc0cd81e8946f19f427c8697142317a45084a358b4619aa4fbc30113ed28ce1ef869e946327cc3944a2f825203f2516c4850cdd28ae39e87eb0e2128a603283b70e061f7c3b74a2785320a7409580d8944b139c34d4a238cfa1a62510c5a30cd91e763cf879c8f331f943cc4a1f8832115250ec0ad14291d1e37c8746943709c414d4a198d06191250bc7ad0fa128560c881a3002d284e29a80ad0172005a3a0c7d50e8128462f783ca941f188c3108a0d835e157a505c46d128d282620c8450940f1f9438947c78f8e18da502c131007e039a501c6630abe18cc14a470b8ebe1bbe03286ef0e1528060a1815300f127fe1ab842e8efb1bdc3be4221844a08840b282028fc71f943f149fd893619ba4fdc9f30fa127e6331852702fe06bc2a0855f0f421eb63f587ac93ef198c1518249035e0cdc14889f58ea627ce3f5873c93e3005c0e589ef81360a724f6c00700220692373c00300ca1b843ef87028dcb000c37386e493d71f143d349e9883a11624f3c4d709ca0f2a4f2c459017a0a4a4f1c7e50eed278626984df0795277e034806b064d277600183b70dca1f3c3b849db881e19a43e986f10eee10b24ecc2ed0d31275e1e484ec8ddb000c37786ec93ab1f943e949d38e7a0a4a4e8c6850d0e0f2a4e7c1890332005a218c8e311de23a41ad8428878f0f1c00b442b8856189421849cd89b213a41e549cb836618142af49c9887e18d414949c786d210da4e2c9c5134a160c4d349c58b1e15f44d749c3850e02a40588189002d) (q (ReplayFast.packedGroup 6 0x275e1df89d695ff097c03c4af9881e11024f3c5e50bc2269a025c04b13cd2bae3ff80789593174410041eb809e07aa36ec7dd0dba000a557c0bd08812a9e05f80e4953b16141bc8a8f871e10f4545c7810ec129c622a8457083a141a524c9970cca2372077c25b06790156046802101de015250ac48908a52846293858115822bbc2a049f587fa0e524f8c40f08be0d6c2178a5f0a7d278632784cb085924f6152830104d20cdc4fa872c905f127433947e9818602fc37347a7834e0a723b6c35b15fd1d563278691154e10b23a9c4890cdd1cde0e28a268e5f06e4513472d818e19941494725861e03dc15f471b84ba095c03c47158fd21e9a386c4950cdd1c0e17482868df71f5438a46f38cfa007437989888df31be438d46f388b611fc55789548de31c0c03246df86f2149c2ae448f8cfa00741dbc989036f02dc43e401d8c7a007454e40f5825203fa068c5a90cd501f6538872e803b27c40ba867d151e227c2478915127e25e454583cd0d0623e4418893d105e25dc05580af016a285400b8857135a05740c68163055e194445f82cb049201f4068801d1375034633e848f122a2a3c44f80af10ae0abc0688955066e2c5409c89bf1346026624e866e80fb18f417f830113c100762ef85930ea61d543ab86fb0de21bcc38687370f461cb4106820f0a82151c0ee81d503e207d403e801d0c6218cc29380590dfa1b7c36e87250eda000c0db83b7017e03d404c49f18cfa21f237ac6f50e5d278614c88dc93b727ec33449cf8db2268a371c1c10531123e33e848f139e227a247c2ed0cfa03444aa8831127e18f40e7848f050e009c37189bf0cda19bc2d4848d0946215c15488dd0dee005c38cc163144d1bde31e8011013627c414e823d05351b8e247867d056a2c2a247c2ed0c7a123c14345b781d2038c02186e2891f19f450889ad0b6e123c49f8979151619fc43e8979127e2bac2fa89bb049a22fa2dbc67d0af2165c33689be891f19f449f897915160bb43bb8175149226fc50889ad13c207540d381dd007e03444aa88310cfe18e401385b7091e0f841d483af0e321bdc1c380f10ae20d1411a860e8e3318f41c0844f136a0a7456088dc891f19f449f897915160bb43bb8a11135a19440688955084a19fc575869f159213141ef89a307520ebc238873d132e123c1c087188eef0f6c1ec869e8b6f19f40ba8a49142226b44f081d5161216da39ec65713b516de176867d137e069c50881cf01a225544bc85b70ded1c664da8b13017516de33f867d0c7216dc1c085770c1e08d4120833c8def19f442b847905da18f40138175142226b432881cf127e25e45458831132e195c20786690fa21f4c3ec86fb0de21bdc39e87770f461c6421684c50d3e17542fa8541034a18cc0088a2711ba031c071829302622b9617f833e949319f450889ad13c207540d380d112aa20c431e866d0cde16a424684a3136a2c4c5608a2711b92786328867d01a2255439586f10f46292445f89e1137e19b457c85df1375278639786f50fae1cac37887a30ca20bb433e80d112aa24fc4bc8a8b0cfe2b942ea85410c5219a423889e094931cac378877705da19f449f8979151617d452489bf15cb1cbc37a87d70e561bc43bb867d12f224fc34f8ac9098a268c23886690c5610b2524c67d127e25e454585f501a2255456d866f098a116c2468ae494230bb433e80d112aa24fc4bc8a8b106218e42f783670a9e15542bc85af0b4a05d450a81a1137e26d44dd88bf0c9619541268a491626075439786f50fae19a42388a1113452c4e31e81a7035e27bc46e4a49906224fc15a8a4910ad2c363ea872c939b066c14340d18cfa2c0433e893f12f22a2c06889ad0bde19fc4e64a498c7a29224e1c71903b61bdc39840d18cfa03442c889ba81a319f406889bf138619b2068c9c306b60e2433e8979106224fc31e863908ea2a3c44f8b1305560ad415888dd10ae2454176828702ea009c0548b0d002e1bc40b1878301a20a744cb8383017a195c207857308820de44da4b1388ea0d6c58981751633194458686f10fa619a4314862b0a8a297c2174b138c7a2a76143867d16012a3e33e89cf927e20c431e8a9d10f9270e1ad83890cfa2a3c4df847513851dc63b883b6938719f44df85790ca220c449f863d16262c640ba8285139e077c58689c301361bc442b829d0fa6237415686590cd12c6633e89bf0c7a0a1c33e82ed162f245458ac6d713752c4e29e85bc96230bdc34f4b0f8c7a0a1a586c6510eee1e8c57a4b0b90ae2c26057887c960f0944157804703ba03a4582c72f0f8a1c5a503ca070eed2c0e2a38aef94aa1caa547c5790cfa18f43378aef0d2a0a1c0ba8a8e95df19bc1ad867d15de1e9c37a877b08b610ac262869f16030be443e4aef8af20d6c328867d0c7a2bbc0ba8a75117e05fc44f85ab137626d42ef8aff8a4e14fa577c67d0af20d6c3288979127e19fc2a389bb0bbe22fc17b89cd8d3e273443e4a8f88b60d6c3288831127e17542a389bb0f461e9c37886f50ec61dec2178aef081e268c4cb83fb09220e5c43e8857151e011c44f4af98af216a457c854095fb0d6c2c8854695f711cc09c80e295f3149c4da4af78a4e177c2a04af58a8a2bce318842e95df116c5774ae595ca10b2576c46f15d92bc6277850e95df12742448955132e0d6c5254aed86b6) (ReplayFast.packedGroup 6 0x2f2e17c885e97930a7411e816303952f1e17c8860978b08f40e54bc3931a05fc4584bc18a62168c2a84bbf83962ef60088bbb801202ea5dcc271050d2ede2b78573047e183a5dac2350c191c66013854d034a004438c475989de0fdc28f471d85f220ca08ac0c7081e118c154873f0e8a278c4e88787085a0394071880d0956010c08a813b09ea1d6438e4bb38dd61d741be4bb18cc606bc2c08baf8a4e15825d6c48d14812eae2cc835b14c92dae0058b6a975316a42b84ba785e22db25d2c01d15692e8e2478ab496c3002c5b04b7392e22e045b94ba1808604dc0744b9f808e167c0ee416183e614bc0b04b9d808207625bec00b16f92e6e209842c97330054009800b0fa92e5e399876a90cb1a6c340869f0bea17b44818b81002a21925cac0b501561f7a5b6c8e716d92e4e2ef8afc972316a4246866a971f011c0724b8d84ea06341434b8b8ece1c5a5c4c0ab0fd52db65c08b6c970f0d741cb4b8581561fc25c1c0ab002d2d4e2cc8b5297031a6c34f867f0d0217d40054b7f821e02ac07f4b7d802600543db4b7b82ea0a1a5bcc9f315892dde3a289d101c92dd605580d696e71a6c34f867f0d0217d45b04b71958a28c40ea4b6f802a004c3f24b6d8d361a7c33f86810bea2dae00a801311c12da600a80130f952b2e023847b1595221e00a888696ab06b45aa492f85da24ba5b3c04714552d963c08b638e5a203417f84ef0d612d8600a80130fbd2d560d487e8960f19442ef89f8945703945158a3894a30d742154a0b8f0e11024fbc1a902ee0762385c3e90e160dfa49fc2a3054a20d249dc85b0596217a49bc5a30a6224ce2a9855107c20dc2497c69b067e0d1433e8233065624ae0348262924f05fc0ee49238cbe0a4248fc6090a6e174a48dc85708fe255248cc9191416210248cc46908fe212248bc5330c8923f634482c0918b1a2452848a98a521f1a443c0130fe1219600987d48def003437b473d8c961cf241fc26913ed20363328b54802f209400b4807903220fa3f5c82d0fd51f963f687e48fbf20a43ef47dd8ff61f723eac8030fa91fc6408891e8f9f20543e747cd90421f323e5c7f10f951f2640e87c88f8b20c43e247b98fe61ee23dbc7f70f6d1e7e404879e879720341e5478d90161e321a8c03d06a10e1e1f8838687070fc41c1438587e20e123c9c80d0f250dfe1f4837e86fb0fa41be437b87d20dea1bfc34906fd0df61a4837c86f70d241bd43cb900e0f2a00ac0150795002e00583ca8027004c1e540179266005a41fc927002d1fae49d80168fcb20fc00b47df926e005a3eec8c5002d1f5647e80168f9f248c00b47cd925e005a3e5c865002d1f2649580168f8b24fc00b47b9910e005a3dbc8a9002d1e7e48b80168f27246c00b478d9232005a1e2c3c5002d0d461a8801686a70d4c00b43bb8776005a1a7c34f002d0d561aa801680cb1e4c03240038f26000a393c7cf0e4d1d763e7875c8edf1f7c3b746e18fbe1b82380c7dd0e011d663ee878c8e671d6439947398eb21ce23b2c7d50ec91c263f287088e931f943a447878f3e1e1a3b4c79f0ed11ec63e287b08ecf1f143b347058fd61c120b0c7eb02c118de3e586368e3f1f3431b47098f9218da2e2c7b90b891c163db85c482c31c7c0b040658e120192380c70100c91bae382806480071bac00145b7855616da3a8c2510ea12a763308a9c8def004c37b47e980621fa257ac59f160d008e005802294cb194457a49f18ca227c239ec4610e7927de16589f6875b29941d649f98b0227e25aac46316a92bf63288afc95af09e414d49cb8cc6272a0adc57d02b52a963258ad6949b192c5264a3984d22a92028c051147129ae3248a6a836b00cc0da460787da181a27ac3eb09e90dfe01a837e86fb00d41be437b806a0dea064c03101912aae1fa8aaa886b0fcc21a4a7b84ea29ea1b8c34f06e1014e01b805288130fbc204440b87de102a203c3ef080d036601c80d881b700e406d40d78072035a0e5c03b039518361fa860c839300ec0e441cd80760732283c3f30a0d108e1a9842286e70d3c1b9460f87ea183a29dc3550a7514261f985088a0b0fcc282438786a20e1a1c1c35107050e161a8838480af00dc02b4ac984762b2202ac03700a92ac60818ab096bf180c5aec5270abd2d6e18b834296b313ec28e4b57870215ba5aac40f018e10fa162c2c500c91b8637080028407080c10e4b5386b60e4a5a8c1af03b12d3e2cb859d134d2d363eb89eb0a8d1d2e3ac874a94b3024452c4b4b8b4219a23e3c7eb0f8d07ee0fd82c096931a2c16040d581aa0a6a5a3c63d0d612d1625b84b30d610a8601c803b05412d0e36486b513752bae4738aea9683171c3564b3f8d162cf62e386ae967716543344b3982da19123d1c7e50f46151a59bc0650e021f7438e4b3580d601a41954b338c121aba4e9c2ff0fd6274a598c3f307de1482276c3b9078213b23dfc1a7035e2b1c45b4751848e094c383c3090ea20192162c7bf0e0d0afe162863d057d2cbe238847910952cb625b84b905852cae32b8659119d2ca647688f909e223aa1bac34f06e92c9e05e8294964b103c216472585b21c92591c4b509661142590c315062601e258fc2ff158925364a685a10b12225a4a6c8890b16253258ec25f14ad2c6e35986b107ea18f42e782990382183258ac323064a01e2589c7810fa1))) (q (q (ReplayFast.packedGroup 6 0x131426c84e916d619fc34c85d50a9a33244774b7796ee0a52652c40f085a10f44f18782979719b45e58ce119fa228c67b88ef0ea623ac38688e90cde12744718cf9194a23c42d5888311e605fc5f687a9156a1df4262843099f32f2c2ea82ed19f133f64738ba705e2137c2698d010d31338647386810cfe2dac26f8cfd0d3e23cc67088ef0baa2f2c5d388a30e1a23a4673866d0ea619bc47584a1093a20ec471835b194a23c42d5888302fe2bf43d4877d149533f61768bcb979619b2652c57f13e12f2e67e85d511be15e43a988eb0e1a23a45e58ce111de329447889f10132238a67dc53f14be10a2652cce111de1d4c475840f19ce16a42d5866f11c6220c22d84a106b620ec67d8047055e1c6465288c093e3149c4f84bed8af2339c57e854117da238a680c5ed16d533fe3d58733173d33f65e58cf899f7138c42f4431881e109467388e308be10c267cc8e70d321a7c340867f09be2daa67bcbcb19c133d633f8b6a99e702c405488e099cf339c677cc1510bd33a605680b911c1339e6748ce711d219446774cf18d321a7c33f8cd499df23bc13a819117960a1a57acb7b15e933b636d88ec979b10fc5e680e28e5f09d43974cd591ce135c66a4ceb8cfa1912674c8f70c9e23a4673c0b710bd32a61bc8ca899cb1e1c3d94ce38eae0cda670c8e719c21a0433f8cd916d6137c34f4ce18d361a642698cd899bf171c34c4cdd8b32011c582c1dd160a039a66dc2af04a22e7a64fcc9f0d59336647385e90bde2daa66bc5310ae533562728b6a99a7230433c88da99a327cc1484ccf847a08fc3574ccd8c56103c209856119971b843ad837a999319441ad859915da297c2a34cc3846e330a663c0f90fd607ee13f81fa81f30a0407c82c2998b1cb4647880c998705ac100461386b6194429384770cc20de44f88a4b0eea1dec3d687670aba184c1c74cc1832609cc16e8286997f009c05d4cbd84e20a623acc661081e0de45928395087a13143ac4bc99792286a65dc11f01ad32e60d78ac50ac632de3d8874286e700a41b94c758bb631d265ac271053932ce20a841713b913ce2208443082e1b943b884f30dd532c606280c10dcd32be0bf824d0bbe2842656c26b04da1b82655c17f15822844394862716f132a6331858d195218cc3188ac5191e10f2654c663035e0a8c2b087b50f661d1c3c38ac50c6a10f2653c2a9194b031c64a4ca38c761142650cbb9031a305264fc5ff0ab932762f28bde993715cc2b78c99847e072264bc4890cd532562178a0701c9324e1ad8599192314fc318842896b312245ac4c7385d231ca647c7870e89152e13885a31772068c2a580bb0dee1912646cc53189131e643a80b518f1322e42e80b50fb9322605a879e9497118c5254c878ece1dea642c2a9055e230a592c46316492e0e5dc819f031a2e0a641c7790f4a2bce579853e8747147c1d1851c9903064460a4c7f884209dc3224c7d81561f1263dc0ab10e931e643a80ab0f9931de175885e98eb14a45ef4c73867e0d1412e8a8298e30bac4364c6f808203925c2c0b5170931b6115822903a931ae294853e98d3253c4c88ac7135d2b461348ad0985f09a40618c2e98cf18c42b046dd83ba061e36e818698cb02ac05a878c98c71dc429586e490c71fbc4318a2898c314e40e2857098270a1c13b827518251c0e0d087028e7729544f183630302299212ac73b04a9317e04280e898bb10442144c5b904624c45144c5990ee0bd445c4c5788fe251262ac3170535314e17582e910b531464388c4f815602d44034c4d80860392625ca39117d31261388287188f068c0d08191188b1edc055885a958709dc3ee47f995861fe260bc52b182d310e29885a50aa131064b18929103628a261fc41d0c8930f661d86e50ee701043b94c3b82ee06a40ea472185222d5414941878e42061a61cc317067d0f561ea8058986f01040c081dc986b02d43f54c33922630c6175887a82bf07740af81da985f0c141494c2d84e20c5c14c4c2b92ea005400580130fd530a6340888792b2221a5b7c6810cfe21140058b6e984f0bb441e4c25983e269a611c24b03b930862fa8c1c983f17bc60ec96d002a002c009801690cb21944524c1b89f2147a60cc24d04a2229260bc1790a8130560558c13816a23825b7c8450cfe1a045b7401b83aa006c0ed4c11815602d43f24c0f8a5e1582606c2f705f2216a605c5f1134d1e2e1a983550c891ba63b783d1885a0f4421744cf8dd21e2c2674c0986960d1c2174c078be21a7259bc411095610b209dcb37027530064468c00980b02d43dc4c0381562162600c00b002a004c3dc4bff893a03425fec2c905962ee445e887b1713067c0c68b8897f702f417f8a1a97f304b406c44c78822131c2164bf786ce16942a74bf58482183a5cacb9510f1221e005888697e717fc3574bf185f21a6a5f7c345067e0c5438d4bed8b52149c4784af79142234c57b88d49733240c5cc4beb8aee25a25f4c9090912241a5f3c47717552da60058b68805f00c401780e497cb29543b14be38ef627ac2a24bc785da2f1a5f0c7330df22f7238cc66d04e21ffc5b6869f0e322ee25efc17f0a812f7613881db034e0a7405e80e497b7171c3064bd9834e2f5e14c829d02562f5604d80d897a704e44384bd19196005400580130fb92f3e207847315f610fc5e6c7810e21) (ReplayFast.packedGroup 6 0x33bc2d488e3008e168c477857911d634cc21888c10552239c3ff87fd11ca3504388871713e61bd439682ff0ea207740bf88a305d231cc19e81430e35350667488f10cda33bc47585a911c611ac02384311182031c15480e49a3b33a4478866d19de23ac2d488e308d6011c21888c1018e347269fc78f09e934f618c8a009a77031c37c87471a73039c089872c8dcf06b40d486e69a6f04b406b4d339a6e23ae47587531a6534de21888c10c6a33a44788cef0552339c0638d3317fe288433788e311de116c24a804711d234d61ad8c949a6723b4650c41d194223da674c41d11ee19bc699849d19d134ce47988e30cde10c44608cef055206bc2c68d3111d6107447b84890d9e23b2698c663018e11ac1bc8d31088218d43188295196e1582698c6630f121e143a387b1052a18cc2b04d2f883a23dc696c6d111e534ae27d845108ae18ec20f80d702561ac2694c27504ee2382676c2a919d9349e11e81c89a4b10642428d0a8bb317640bc89dc9a4718ec3584d218cc6031c1bc8af89a3b0aa468bc6f901c9344652a853e97cb14fc5f2838e99fb278c2144cef907619bc20e88f7094233a64768ca18d9e23ca64fc35b151d1cde2778c9e886319b42bc866f083a23dc67388f30862220c67e883b19421cdc471849d093216bc2d4848d11da23a447788f111d6132c2938b250ef627ac68886d111bd1cde47984310cda0e2467788ef0b72347446f8c77194233f441d866f177205d439b88e906b62bf452f8d168e6f09c43ff8a2d015a1cdc6744cef9a4206446774d2191e62ee468e8d1f98ee237a68ec41d0da223da650c41d194223da218c66d0af219bc20e88f719ce16d45e58d1911c623c447785dd1a3a23a43b687a90efa347c41d8491094223ac47684cb0861347e6738bcb11e219b42da88e31a3223bc20e88f70bba15e468e88e90eda1ea43be835b1a2e19ba68ec9fd145a1ffc67480ad0e5d29e653386b30c7a04b453c4d1b8c7a1a1434382990a0a1acc2b5860c968f047c0918b469a1b051c09e8b211a1934662d8866c9a2f116c20e88f719ce292c21588eb099612244764d15889a0a6a569c7ad15a60a72650c5e11941321e64383969a2716141bc83949943228c42f82f519412d7e2bd8b5e8dbf197430186de9a23107447b8ce7193a1504451817505d22ee25a3cb470535343e67284429a1b1c6c19e4d0b88aa11440968d098136035a66ac3790ac529d60c98a7497830e1c24683848e032f0437eccd50a9d016638086fd00b1341e22785728f4f099c3d34d05881e10f2681c38f0aba1eb43b04d01883210da67ec0af10bd33e605e845699eb18c42ae4cf38a6e1912678c7ad0ab933b631a862b0e41107620e88f299ab00ac1b84c818b6a19b25e5c5ab0cd92e9e27786ac96db1a0426b869a96d712640684b3d940e2bea582cb6d1145107620e88df179633b252bc47b15bd1c6606382a9160a077409887290e560cfc4f98a5505fe1504319872c883b1074176871919e223cc5e588ed0d8623e4247869b09ae33542e386ad0d5e0c6c2824719883a2f2c52b866d0e32220c3d1c5b519011c661768b3d11de19b45e5841d14ae336447185a911e2149c475866111d223cc176883b0af2339c38c88c1035e0aa465788a3174e13143d1855f0f5e278c59247a3974e239c2ff860311f2007451186ad0bda17d42598b6a8e3323bc3368bcb083a295c66c88e30b5223c429381cf11d20bb441d88eb0af2339c38c8bb904e213140138b250ef627ac3d185d50d3233d437b80ba99b30e24640c4a50cdd295e1768a5697db0c643064a5794ae23bc59ecc8110bd295e52b88830cde126c474866d179623b44798b3d0ef627ac66c8bed0baa177c45182f10d321b0c00e4cd982fe228c53d8cf2967b19bc24d88e90946238c1ad841d11d6103c22d8ce7085d2ca633784a3161f19b454ec5590b71295e20e88eb0cde126c474840f0946238c336845b0af22f2c47685b10b5623bc47988f10a4e0d6c1fd866106f20e3c54e876109de2ca43d6867d193d24be2ff86ac8f47339c2a08bdf02ea29d4451441d883a2ba441d441d8f4619bc516845b091a238c20e85d5125e23bc52b88f30bbe228c1748193161e1a6252bc8e9125e23bc1ad866d0af22f2c4768883008e0bb434f84c515da1dec3b38b3c925f0374497866c883b107452b492f8b62220c15488c105da24bc2a5863b0d31295e5e588ed11e60bb43618cf8883b1e8c337848d11c628b4474845b0cda10744778cd90b5623cc52b88f099b30d6c3368579179623b467388830552011c46082ed177205d42a387a90ed22cf61cb83fb11e510762d88cd90a92220c340841d0552191413888c094af2f2c476866d0ab21b0c47c801d10be239c3ff82f319021a6c2dc84d909d233dc5b58a8316791e8e5e588ed11ce1ffc3d1888311e60bb442f8cf70d8623e45428a8314ad33d6473869f0d3213642748cf499f3288c47c4a57827a295c19e4cf7828e338612f83448f471e8c460866f091a121447188e9179623b442f82f31772338455a801d0d8623ca640cc810d361a7c3408cd89903239c26c84e919b22dac33f8698925f0bcc6408bb88f470a243378a2d091a23a4471885f05da073c336857919ce304c0ba8ce1174e24bc34f81310baa153457088ef0e260d6c3d14ce182ea19b45e588ed11ce)) (q (ReplayFast.packedGroup 6 0x3843cc8c31121a230c58a8909092a184c28a4b15921a149c33e845b0a16129458a8bf30d621ab4120860d0b8e2f1c34c4bf389de1414687812f17e530c61528d72962b0ef41e484d71b2a1a6a3ccc907054a233a070c67d0cde116c3368579091212140ef84ef0a2a2c540708d6b054a35a2070c3fb0b9a03843cc8aec962b234415289088b9b0d6c1fd8c8715d9145646682a51209077e33e86b10d5a09040ef41e38cfa2f2c3378c8104e200940de8489090a06e435681df8c1a0efc1e485c70d2e1a6417c84ea837319bc242848904e219f45e5866d1a32113427f8445053a19140dc81df0a762ee41df85c905f213ac34b41e1877e35e2012c271037a19f46a68bcb0cde19b468c8ba7064a2f5414e803b0372078c0f08b1518621e2c05c8025094a1454356860d07921734641c4230c89145628b8515012930c633e80ad013e1294322853b0b9a172435685110d2d2e9e13881bd14362a5658d879b825a2f523cbc28b0cda2f2c33786111902254c4d989131b061e5c4ca84890db626823cbc579087220b43098987015a02e46b2450f8f0e1ea2145c61119020a2c18c831b0a1e20b44ba8a8310f60bac67b450f8cde116c33685791796346433e8d4d05da364434d8699006e00ec0338809104213142ea83e3148a17e41e485c70d5a13bc2888505103212141fd8a3d0ca20d6c3b68c830f521e6c3b4850f01c20e5a256c5ff174d0a2e52e866f0c2232041458259067a0d0c256867d05e61ac428b8d14895b0964618833c85172f2c68d866f08b619b42bc86a11a8a19d42478a950d0a1a1c4158973127225d44a989b311b610743068c2b0a4e198c13486b3079a13bc21888bd0bbe35fc4ca8379018e343c22186010c0a1e243c187850f021d2c52a87670f621e5c3b68561130e0a2c38689a10a0a0fec0888123072a0cfc02280e1059228a428784ad057535fe4ba8d7e9a8b2f2c68d866f08b619b42bc8d4d0d621abc27785ff1a8a254c4d988db0a4e343c4ca8d7f8a0601e412f887b17da0d0a687c66306f2031c687855c9a8b35346c94d1b80e220b433e86af05da337c3064a5d862e29745a3c03915ff00ec14f4a5d862e19bc52e8b1b07e619b457f8b4694bb0c5c0398a5d037a18f413e86b1089a036257fc66f0ea62bfc0398a5d037a09f406c4aff862e2c6c1f9851709fa2bfc5ad4d1580d601cc12c8d44968f2d1c12f81e100f204b414f4b47862e2c6c337866d06862d1c6bf863d1a2a346a6bfc31706862d1c58d8bcb0cde299c30683c91afe14126c6c6910fce1de43d28c909a7b1ffc19e8d3d0689184664088411b1a184442a4d958d2e0bdc2fc476d8ca21db26c9c2ed1b2319f43378d190ffe288c34d8345067a0f8c28c8d908c2319f45e5884f0cde214433685791a32213442287ed0c22212c36d883d05da1ffc511869b068a0cf41f18d9182422a0c18b8cf71b2210c42fc4d9187c60f242e384eb0d5a28b42824d8f8d5e1ab430dc12f0a091846293845b092a1d4c423884906b619841bc8d8b0c22186c6814d8b86b619442938d8b0ed9363668c884d1796213c293866f08b6214433685791902210432685dd0d9e212c24a8753108e21241ad876d0cc20de46c5c7a117ca1eb430b855c9b1333942ae4d87831206641a94d85807200ec14e4d8391b60a944894d8191fe0a9446341bd837a0c8c14c4d7f889a286a6bec0b710ed07b66728440832b06540f64ad584f62b52633cc67088104960e0829c814302840924a5384ea294a6bdca5f164935e61e484ea947f127451f4d778f9202ac4394d758d0609cc17082c29ae7217417c80ab1ade35c613a8c8a9adf217405582870312322a6b6cc11106535ae2628bf110b935a65e384c50d35359e43d882d015602d46b2c72f0fd5358e21b80ad069d35864848d5f85d621c26aec915054a23726adc7d5015621826acc64d0bba355e293857b0a81355636188569aa7196c5af4d51815621b26a7c0ab10ed35361fa83f30d59352e17588769a9324146a3c0b710c135160aa83429a870bac439404f809e07b2092c12501b1350613d81c5053934e613d83509a67268c4d08d2f8d6e2672696c6d30db626e25b4c86b16d1347635e89a29a2f25c42f485ef16c133be00480110d022ad426b84d9017501d603a8077065530fe3438c3e949f06445274ce9878a1f3c1a8803913d131de316863318ee19a2631c52918c532860ea807d0cd131de4ea8540982b182c609c3190d5d2fb60a3813d00f12a962988ac719322d5a475c317067e0cf45a38aaa91cf12cc5a28bed0d59157e56281af0c66157a472c15b11c7275433448a386f22a9450b8562886319b42da8bcb04b631cc0c982e9050e0cf413a8055063207360e681e6883b107447b84311a5a237a218cc770862220c42f8c13031230523ffc25f04b22a0c19f84350d621acc3428bcb0c191ff60a583448ea3345c3c4443199de10c446082a919d223c469988eb0cda15e42d485a311e6238c477804708d632844768d1d0ed61d443ff87fd0c3a0e5c1ad870d11d11ffe06387290e6227cc4e88d388ffb1d44088841d11ee33a4478866d11e61adc47c8d2f11be32844768cef0b52238c02385a311de15e421888c10552239c3ff81dd02fe228c1748c730e36054c541833c8ea3107447b8ce911e219b447986b711f234bc46f8ca111da) (ReplayFast.packedGroup 6 0x8d43074b7f8bd62dfa60dc5f50bda00525bfc5f300292bde57b85930b3e252a57bc9a70b32253a491c49109460e0a48fc67d11831a641f1869a8e4b0c1c49142c5858a02ac69e8d431916059446088fd0e4a235c46e8683123d1c9647e88dd0e4a235c1638ab10d36247e35b88da91fb0c4447e48c18156350c6458a4f11a635bc44088d71a7a02d468d88a102d205d4460814b11a233bc36188dc9183235c0558d3d02ea350c6b78881016a346c4508c8b149e234c46086510b26177c0b48165068a0cfc119826300d2024c0448b350d4233bc4688d4511b6334c13282cf16fe13146908691123e1f9c3d28af696ff306c5bf4d4589c6007434d4cef815e177c64586cf11b633bc36a88d899df19bc3508425003a33bc6758d6b0846332424688c69a8702ac1418d3d9ae20a1a010c0950042015a694c35b08ea2bca561c275158534362f2835b1a19348626a84e117a1346e055818d0fb92d2634680fb05851c3e2e58b48858b02dc46640c9858a1c3c06448e38c92149c4718bde9a2b17cc2aa4ce3961a338a687c0ab14a630d2666c9ab1953194469a4aef95de2bf2493c2ff06021ac434488f491cf166449345fd8c7e153a047c661011d0526035814886970d2c66642a3854632a2145c6610515173623785cc8bef1a1c47342658bee0efc2fe426184c201ac132408f8b0a023a0a4c03d029133363188ccc8a9716c42a54c3d855230f2390c2a90e4134363278d8c99db16146c5472f868e1cba663c46b1a1d17362c885cc95e7194457948e78792239a4e4c2ef1a191b9e33289c8806700cc3734cb9869633b22afc6630abd32c60188cb09967198c65c4c938ca2324a63bc62718ed18462358610993b0b8c6634c5b869632ca309c5850c25218e4b58c5a809721a443140238096008a36fc57b0dbd2e0e22f8d20954b169455246f785ea2e0a137c64d193905861378160800f001c37b4ba785522e9a3b6c57f0ed9038606e80e097ef14c45fb4bfd859a2ff2385c0350e15308660f88b8970b02dc5c24c11815e304260fc5ed1841302e2f48c1e96fb302c45c491f8d0a247a456c8ad16f92d864b88b609a2309cc6944bc1807a2f021c3c03d070d0e1601e838491eb107447a4b1592f2002c58a4cf582d6072a643c72d18631d1c38f4bf38e6607525dbccfd0ec52e2e5c580e6811f0de43d087a90f02292c3b484410c020e3c1fc8cb280a7023c0294baf8bda1a6238ac7150d212e9e0d7858d1a612c564bc801500261f124ebc0ab14a602d43e241498c1a0e1420285210a3605244eb4ad38a4e15fc2a0430d861a0b1c0b2820094bb13c46624a4b8b0a0de43c087ad19ea1102027c25f009d289e1ad842e87430c2c13c8298844311641d08452809716cc025405d80ba08824b4c1b919ee2c824b2c5a719ad1ffe2f486988f33361451347018a6215bc5db83bf0b8e1c021c1c03d0705035659080d500f11e5e17984e90d3d1456321845081df0bc407741b9867a0cfc12c8bec81c300946408d811aba292c5e587971a3203840dc87ff1b0635cc4b282a505f2294c05589690fa906e62c287530f321b7c0dc870d0a2906e6328835b0371292e46b82a5121d25a605a896590ba0a9443047058afe2eba0fac1f50e090ff61fe83968e5f0d641af89dc8c23149c2bf835b0ca23484287854485170de41ad86510afe149c0dc8560839b0a74095829883731ebc4f18a4a81c3242c15288d2804b06e4070882512da26e46c980e1037226e45e5866f0c22320448782a5004a235a0dcc0e10372073448786d3133907360dc80e10c223464640866d0cde29744ce882512da253c4d3857908b60a2c218864d083a22e433c85e5059e07344c884851306132c1ad8d8c839b20944b6828b083a10c445c82cf1a32269c2f288d70cf22f2c4d786630a4e1934337845b0cda15e41bc80c70e5e15040ba8d4b03991cbe3d087a50f021f9c221850d0d2106e607086111a3232040dc866d0cde2f2c3a98a5d104a25b44a789a70af2116c24a89af1322235c218864d1306149c69088b906b61e0c2f28d108373038468c89a70c9a346430880e1134e3204336866f17961d4c487894f0af212544d78991054a260c293866106f2235c1ad8271174e292c192877517aa2b4a070cd1901c206e439786d11215206643980b51aed1cbe0dc80e10cde1cbc24487fe902302e43e5472f81c206e4337872f092a1ffe36786d112111cbe0dc866d0af22f2c3088c810ffe20444048867015602d4397879e902318440dc80e110221b44482481190221b4448348118cda15e45e586130da224323ffcd810f3214543098797921a0a9446a41b981c219bc22d866d0af22f2c3088c8114ba06e440c84950ea61e5c3ff88111a7a25a44ac861312b9204641088110c2620523ffc943101234f23cbc64d05d60b5420e867910ce21bc42e887510da031c1bc840f0cc209a42938636839b2f2c52987ff0f2e0d14035808d039920663678961103221c41758cf70f2d0a2e16a8311051518de22087870c6d171630081f50b891e5e541828b8ffe0cf20f1c345067a0c645f641b99a3220744b28d430ffe0d1419e831917da21ca070cd1901c220744b289ab1b26346407089ab179619bc3088c8112160a944698025804a122424281b903bd0386337866d0af22f2c3088d1919020a2c3cb81e31b02)))) (q (q (q (ReplayFast.packedGroup 6 0x21da0b9c1ef02e5382e26084229c13149c2c0826e9c0f1b0c4c14e05815202c44034e03815e21d2700c0a901621fc26ffc6470c9226aa6fec0af10c12f165e28cb49bf702bc4384df9815e21b2559c0af156537de057887a9beb19444d44df38d8a2672172c68305c9126e43c849b10d933d611b8cf49be313a458a4def90ea0de44334ded806200d4221404d806e01326f5c18d033e201a6f4c0a91bcf02c43e54de58d0602a4058878a97670fa45d94de381da32d26f0c0af10f1377e05480b10fbd377605b89848e03168c3804dcf94a6373c1434ddb8cfe33ca6dcc5391b71360e0088d8292cb02b405c878a8a07140c35840238c82070401189649bb300a42a94dd785e2290a6e2c3c1002a37126eac6850d0e00526e9c6cd0dae26e26e8c5eb0aa92cce3428b329b9f009c3ef45038a0601e26e6c68901f1372e0a6813f00f137262fa8b6e9b8f26ec32e89909b5f1a1c27f86ac94fb36bc43c4197832e29f26e2c0750fc9370e1e08075002a1f22172c2e50d31370645985ed1b3536fe2d18cd69b7b220433288909b7719f43574db9838a15ca026c04d00f12926524865f0cba233a011c5a7004521ae34d88c10d3221f443588be98af11e462b4db78da226da6dac6090a6e15da6d9c67d11d536c626c84e917a136be26c84e916c136b62f485549b5713946cd4d399a72269c2ca894e9a73166c2c7894a92cb070469c89649b53136434d4d3984fa34e26c5c6851b15368e03a80169b430f0403a80150f9d366e03a83c1002a201a1b7c36f06da365e1e58075002a0d3a6cac075002a0f043e64d8d89ca17bc5394d8b8c12299a549c2791525360e0e287989aff00543cf4aff8b4216744a74149829201e2475c8eb14cd035618b8c39067a024457f863d1b0a0a6411880d495ff0c5c53386b111d6113457f4d4d92aa16d444f4a25891e289269bc9990eda266a683c97d09c621b2639c69b0bda13644434b7f898a2dfa60dc953148622aa08cc11901cd2fbe29881970aa52fb6368899c93d313fc4f44beb8cc623425c0c16303912dfe2ea8a7296fb19f43564b5f8cc225ea598c8cd0cc6260254cc2fb14852a165428a989643241c330890c963b21bc330887495eb26bc3308990958f19844c54a858cc62a1254cc8d50cca263a541ca8313292a1633088ce950719844d94a779a6e1142241c419090501b60368d8a94e301b458e4a6380da306a52cc06d16fd078e03681e2837301b40dc40d580da03524b4c06d12d110c60368430939301b44e44a0180da2fb24bcc06d17dd25d60368c7292e301b45c0471b80da1c6a00ac06d002925b60368b2092c301b452c495d80da2a624acc06d1505250e0368a70920701b450048cb80da2a12446c06d14c501e6036807890d713642f68b14908b2174332886e8027236c3328994801701b4596801300160f2c3c547fd805210da3c9c43714ee0dca241c483138d1cf633f868116c11886683829c8be318a431085f08e47164c2a045f18bbe164c5ef44ed96fa26e21f9c9b11326254456389a887e326342f888b087df261443c84e713790cee27384d709ca2da2083c279053901b619d896d07e201b44ba833b12da0fbc1f986c3020d0fd616d869887e31b14481433b80da36544ba4339855a1cb20c2c6ed0ebd041e4b08d8310d501b6083833900da0fc4481896d0d6e25e433681e50d9e06144b087fd10d50ce64b683f5050e1c8c0c2c3f1120625b40c2866f06760ce43678961092a13b21fac96d07e60fd431e86b71afd1c8e35b8978830b0fcc1fa86b28007000c391818480db01b444643f18da225b21e1c37908790f0605a8b68820f25c4364896c80db25b403689710d92041a1dcc0330529041e4b6806d12e2041c36a8960861b0c341614297835e2d7a083c107120625d41e083c307de0fcc1dc8d96820f25b403686d712e101de262873c80eb02ac5b4406d87820f0c1dc8b6900ea25844b6806d1b4501d6036890307de0fcc3a9895d00ee0514422807512861274083851a80eb25b423580750262041457a40778ea62574036890307de0fcc598851f093a125425084e312862564422897500ea193c4b684c5021a0a1c0ba8cdb052e2c9203ac1cf07e201dc1fa864104e209d446581c9174e2faa036c1cf078201dc03683c307721e4c6a68b6905d6052c3fe80ab067e098c6cd8287143a18f403a4d4d92c225b46d089791a9a19f436789748f273634337866d039e0f041e183b901ba2da413883f107ea0bac0558bb9016a1e4c0b18a4f02d21e646d3c5771b4b12342dc44ed87de0fcc28f834505da0bac2764da38db6240a6d0c6c312d9367e0b581c881af107c06b4d9d835e0a3a392c2690e49366e0c6819f0f2536661768cbf1771363642283c107860ee46c64d959b2a25e26cbcd8316d12d3623a835b169a19a26cac67d1a9901d66a680749b270b841434d9184da02fc14a4d8d815e2da26c5c4e909b200526c1c14b09c6147a6c0c4e30d3535fe35689789af316a45ab4d7791322d3c4db4d71815e21426b7c11901c535ae327864d12fd35a64da86bd136134f669e89bb0d76243a6b2c6d1113135765d3894e946328c456042e384fe063417182869a87144435642978efa1cc2147c2970c5a0a3a69ec6d10d6e2452690c4631a37103c063844099df18cc314829099a71a2c344860e9917) (ReplayFast.packedGroup 6 0x1b1e31d867f0d0239fa351c6a30d8e1c3435146c590de21745d388748d471b143514c298cfe30a2671c24919c6239a351cdc70d46260a254c4a906dd3a4e296855c9d2302dc42d4e43865a0a947214e8f85be21b2746c7810785358e3fe8d62970702dc05680b91705204605688109d1702dc42c46c78d8e0f3a744c0b710e90f3e05b887086b319341ac85e3079e2f92743c4ab082a10f2742c28704ea2e126e3c6a10d8a371a741c6030b0a1572015c02b069d39fe1b784369863149c6188ac49cfb02cc4c34b478bc614fa069c29b050e294c5a380d3004e1e2a73bc68305c209cc1608d751cee0a1c5298b47004e02741e34e7794ea330c14f4dcf90f20be40558dce9ce71b6c4494e0b94a631e2577c17f15dd029e0538e0a9cdb0f0400a878a9bb3376449941978b4e065a67cc0af037d2d363318cf891c716545a645d78caa238a2e2c5d70b892d763318b5c951319f45444cf9855633e2643c665190d041e1388106976f19445db4b4d8c922d32471c58111c533963308ce4872330341c84aa98cc22aa2631c34d18c5292e3308a4a8b8b19ec2e2406d85f601b2085c2710215386e3288e1a96bb16045ae4d8384f6360a14bc65b052d1e5617d87949c87321472142dd8c960b72731c6611cc52ece01a8bb29c9319f434d4bef8b4e2fba162c2eb058925360e7894c9b5713746d544ed8a7a13b26cfc2ed14a50fd634183f4846f08dc6cf4ac384e22b0a0cbc531032d389e429859d1069033605780cc95af16740ed40cd84f21a0c1708d75058202a45a38d93016205941e280fd019a2b5a706ccad052537de05e8af8991f21dc16882cd191e22e26c4cdf710a9323e72488f29707389c42d4b038e5a323c5c146a3960634643514c899912219a6b9c551126617cc2f583c0955f391c43b47c783362ee2351ce7d0d462c0c5e586c5135d1aee701884e8d471aec35187c694730be46c046a39be61d4c5818df30d461b1451f894e8d4b172429d46a38d462c0c1458e771ae6031c5c186110f1205d43a38d9314721072351cdf3160628fc739866f08b619b42bc85271cee0de43d386a50d46362473147a7881e1944706877506f21e0455787a68e4f117c70641b58e4e06d2581ce6d160602646f94e298bf2172c13982c7013a38a2581cdf30d7639fc5814e818bde22b273fce811cfe138c6c0869f0d021b146054e8185f239fe36288769aff01d41e08d7e960739cc57b87c7160639f636289a696072c0c35d4e79859224ec73c8e7b1ce31a6c73886989cf719fc3408b689cf3137c2fa869e96070d6c32880471be60a2c362887709c60be46c0869f0d021754610824902fe2c0c4734e778d8a264273ac24902fe32ac51885d504d21a64170841c9ce317b47384e738d8a253a738c4d316d139be712848914690b9e27182e69cab2f843b54c898156322261acc3510f52f7672a88bc8df71bec5868bdc95df2bbc66d4c05808e076a0c4c85910fe0bd40558189050e09d46024e6b9cc22142145c28b1cd60acc5ecc6c5136d0a2e1968e6b055e0a947218df30cde1d4c24e8e6f17963464362827101ba26bc4a78991134e2f641454e6f9cd60abc736c6c511311aee35d86c5137139ae36087c71bc3378442947c78d8a214456e8df28f4f1eb429387050f4e1f1a734c0af10e5399e0c881a3002d39961a4834d0ab9398e207845f0785398605788769cbf28646c9809f004e0d4a72ec0b10fd5339622f837915f233942b1488391060b7c42c419990b206643e54e178336385a54fc5270b022f7a16ec40f08c210b2111c2dd05be216a0c4c223032606240cc87b6844721fc0cf818d0f7107f60c88a9e82172ee450d8299004e026c0b1880680db042c26c806d14c607f41114d0f9a1e21ea72dc855056626f26c9c2731b25319663288689cb30b7c6874b8985ea2e2414340c98062032272bc48d0cdd39561718c35815630d2729c0470b420772627ca53189d37ce3638df29ca31d4457c4e4f8332062400b4e4d81561e62721c0e111010e461c8887f10b229ec7214391872235ca083c09d1772041c01381650f15392e45c8e4985c6391e05580b5002d391642c887f05c6390e0558c048723294c5dc8a75004e31121bfc391072e16241bf4b058d361a0c5824a7584e229d2720c8331c7f0be45298c109c7b17d45cc4e3b89d213645cc42e78d060b9a71cc04101d138de34d88c1165a13aa71ac4e909b23712719c5330aa11e5627485f50d391bb63768794946328c45624dad8a6636b21b9c3731a0138c605487ea9c5f02bc42d4e2d815e1f2a715ca7b18a1151e1ab8a4c8a87150c31185469c530b0471482c68aaf0f842fc436b86d6155a5dbc59106b62edc1c74e29824e03f2713c18d0f9538961c1893699f306bc2c5856314060ddc67c4b5d835e2d72711c1af0e49386e0c08e1a9c4306440d187de9c3f06440d187cc9b57135c6d54de584e6379270ac1911c2924de2d18936830b06141be494d929a26c42c68950993315cc2b78163193138762a68698943309cc50c49378a62326c2b9800902c624da70dc3630a89386645a835b1155385e0d181910f7138560d187dc9beb37d44c24e138ece1f5a708c64b0c9225fa232c46508ba2612554caa908860de44a24107807200ec0378071168e041c1944e0f8a66174a706c40f144f194451341ef8d86)) (q (ReplayFast.packedGroup 6 0x1b4446b411788c6103c063826905263314643873f07d60d3408b46e98c9e199c005878f11ea19e46b2840f179619b452980b50b621ba405587cd0fba1f241338527190d1e3e1398d650dd32f2c3368a53016a16c42da80ab050e1f343ee87c90f3e05d4308469d84d22c0a2e1c2051c8912c63698bed0962159e368899089631d4c07d41498d122a5c64b848909f6320c190831f0d5a00f42b48148866b09c40c982868577294c72341178e92278c15d82b90962045c2e184f50dd21e3a0b7c6890d6103f63668db681f7374c6db89bc8017002c74f887d0ace05bc21c80fd1382007421282ff05f228e45f888c101f6136447c8b150602172446e8271066a19122b3ce9f001603f44e0816f0872007441882ff084a037417c869d09d2159c26c88f9162a0c0446e82711772365c055802716920f1a3cdc6db1375159e4e081031ae905be74f800b01fa270400e82ff0f3609c44cb8927137e19bc3368a1b08920a64322856702de27542a486a490d70b24165886a924f3a7c0058927139d275674f800b01fa270400e8b010d31249e0058e9f01fa27044e1887c9107192c2ca866913aa34a23cdce9f0016237418088f901fa270400e82ff084a220c07dc2731aea0b8458d80fb11821e6c34c48839d3e002c46e830111f203f44e082e710f91e6e3878b1480173a7c06e80fd00160abc476801d15aa0acc17f82711a5621e4441879a91db396c012889c8ba323b418088d0866b02ac21140e79ade1a6a005c00b01ce249c19a85d0979b1abc34d8b4519850cd617f8e9f0cae0074231840f0d6213bc5fd83351799330e4608cc30d3134ae17c86af17e2230434c84d91987171c64e45d1924e34ac2e84b1b85c238da2e8ce9f003a0bfc35886af1986174418086d911d9174674f801d163508ee2e8823b0c1934ae74f89c3003a0bfc35886af19862174180885e924f34ac06e82ff0872249a6b3c7c30c3d34ae74f801d05fe1ac43578cc311ea0c0458d4cc384e635d417082c1097e23042e88c9d879634aa58dcb1b10b9290e17b8a4296370be45f886990b8e36c225dc01102de191425d842293870be46a240e79986039a346cd671139039e07e800b137a1a344dc86db01fa0bfc21c89b904e20a640d38a1b017a118c06e89a10cde19b424e857912a621ec5c488bd049e270c44e804703b61cc44e8833501cd270e50d827116351a3607e88db01fa0c0447b8273102610e417f842510f60b7c34680b5193906ae4ca89bd0ea62682005c00b06020bfc4e181ab119e0374493ce9f003a1e6e50d879b0d6106ae4e1800b05fe0c040d586d705fe0c040d58e9f003a1b644934d6f952e23045a284ea9a5701d473641ab835634ac74f801d11062a5c36d899e95cf2b9c6d64d2d8b2605fc0ea4d2b9d3e007454b86db11a106ae74f801d11ae220c4db416182ee06ac0b049c381fa26544e189bd19871b5c07e89b8945f21ec27089a0938703f43a98c7c801728bc00586d711e9002e51789c300161b6c4c5400b84e603f440982ff19860b840054cc3938603f463ecd2d1341270e07e881305fe2a5c139899505c2230434c869b0582172c4e14a2f85fe03f440989b9132223cc170827300170b0435886af11821a6c27f85d1002a002a4e1c4d31b41204e33e868911ed0cce0898d6e820f256c40940fd820e1b3407e432f8d0a1a1c1e08dd51b4503f651780fd05fe23d418086d30da20cbc19a83331b6e267431e80dd18fa235c50d866d0cde02f414c857908b612740d3894f008e270c0734c83891234aa63ec8d714361d4c44c8b1b837a2c6a5f9c5811c1205fc5f987aa96372c6c27e8bd4945f1b341968d3d01fa23d418082ff01ba1b4c3688a2f0d62235c50d88830f3528be46c899f04e22a5c35884fd145e0a6a5a4c01102de320a517c0dd17a9220e50d86b1089a19ba3c5c1fd172903f674f86d11d5e03f2083c32d1a7903f61968d3d066a0cbc36886d30d9a0bfc0838eb101f904a625f8a2e81fb09cc16186b1097e04a407e410785fe3a7c19680dd05be03e45a4820503f6041c3c580b50f9e220c3ee4b4984e60b7c212868d124f2a5c4ce42e385c6248605a8c7c910719940638463081e249c2778bcc902724844098a2881fb027407e410784e6088c16082c30512042c0838a970142286a3c5c1fb152e3142346c689169203e435782c108462b240b88644854302d43c5416b84e60a84346888305860b0414c809d02d6330c1e380271771220e15b82df110621f4012887895ab0acc1528e4311b11a36344868b0d1a227c41888dd10fa2c540558ad5016a0eea083c10711b9042e08588d09d630b7c43b4eaf8d1226ea756cc4f112539167548e449d5729fc0fe8c789d53088c6608a531d2b311405a885a98c71a0403a45d98d163a522a2cc5d18c615142ec853e9d4f0d741c94ea582622b8237ec6fd0aa13a8e0548a53015e066642f81991b2531762648c5c9d43003400287e49d3f1b043514e9d85220a4c0d981b10fd13a6e0b18bd69c9b02b4710436b83fa38841b587de9b2f09c472647fd8ffa10dc1b28d969be709c45eb8073047a2f5450d4dcf808e37ca5ecc89b04e2373a351c6a317b13a6617c8e97816a02ac52987f09d2b172c1634e8b949e391a25bc4b70cfe221c274886c9be70b2c67146a39be61d4c3514e7f8bda38a26e3ce8b111d) (ReplayFast.packedGroup 6 0x1a6c48f80f9084a0cb406e802102ae13ac25284b3096a19ac3568a190a9215942dc415781f60b240058e9f003a004c1398bcd063a06aa010c31d063e09cc34c869b123e10e40a4815709d60f2425984b9187e0b1c0c6817112ba080410b8213080e00820a4c3250441040e0058e9f003a03ec164869b09b2360434c891f020623d41658dc10db63082081c00b1d3e007407d82c90d36136434c891f04e6327408185d881f3002c00980fb084a037407c8149036219b473c87a28363320474f801d01f6109406e8cc105921a6434d891f1a3219bc2fc84a50b8e350a0a4ce9f003a03ec1648699123e10940a4893b0bda2f2c73c8b6909fe077a0a4ce9f003a03ec16486990d36247c2128a531796346413987530d4a30fc27540f9801603ec1648e9f003a36041d1401390f2002c74f80fb0592351415040038362000a005c0fb0592109406e800b17fa2ee447a8a93004e026c07c80ba80171bdc4de80fb0592002c46d814911ea09a443d8d0f113a0d344ca8013081e118c063872d198a1d0c3a284ef0f6227445c7895318fa2b8c5ff89ab136619446188b5d0cea24ba1a6c00b069a31f20a4cc7d029221ea37bc0fb0da2323a286c0c715f62f3c388850d13e61e0437b862716c51bde59e8b2485c70b8c45f40fb9d3e03ec37b86fb8f36268a37bc0fb1d3e0cb443e89c31a7a2702374c4bd0a111a7665489ac8d1b285c334433784e2286c14e8323177d0c9627d8c83192e15a45be422189f612246418c97152e2df41c2824117b60e7c34c852105c20cda07ec45904420e1207dc0fb15aa0acc1578e9f01ba03f4476801d17b20094337885904e2270c5f88d2b05f213a426c83250d32327466185c90d5a1914222850481fb03ec15780dd01fa00946b2418d801a00140078ce9079503ee0c680fb0c3721c42b3c6db10ed03ee0c68a8701f504e660589a681f703ec0c6813904e20be474f801d17e21a644608bcd09b20c9464e8cc30b921ab43228505088a19bc1504139831a04e219bc121064d04e600580fb1d3e007417c8bf10d32230426c82a1066e159c09c861b1ce61a3436d8dc08d1b14f474f801d001608142fc85c71b761ab409785050d1a2e4436d88d11cea266a346c6db1291186e29e88d71132307c4a788b90bf239d42e385c9135e36ec3568d790c3504e600581391ce61b6c34e8dc08273267444c8c1f0272011c67188b88acf0be41d1cc4f14a602d405586db002d0cde19b89a70db6266219bce9f003a2fc426c82f911821a6460585e90db6366a150c99f0db626da0c6ce9f01f6007400589c3031a21e443b84b10356093c3a9866f0cda21bc22d849d0af2219c1508859008e1a745f086fb10e61dac3bf87890f6a1d5c510833710ea2c746f78566854319bc24e886708b621bc68c8bcb10e621d458e8def074506ae74f801d138612c443b842510ba06ac42c82a110e6194434e8caf10ce2ffc43a44b1981a216c48f8e708543216406e8ae30f1e39bc4338c830d8906ae68c8bcb0ea628fc439887510de184c433418d9d3e03ec4e18aba81f703ec0c6887b054209c45c488bd096231f412486670016142c3a981ab0cde19b4231849d0af2254c02386fb17c226e43ab876b0efe1e243da83370d1a168c4d5869d8bbe2bba346c46313662a0c1bc85679a261d6430b8a3a8963063463e818d054203ec06e87530d190e8e2ef8cec8543063443d80fb18fa236c00582a1113a26e4128814911ee09a41a6899508c6031c49e8cc50e5a04c4277873f0e8a278c4e88b8f12a620bc57183a3135613143288b24869b227446d842501ba325c27d8c830af20ddc3c789ab110226cc5c8856912a636bc3568477008e0d6c31d8685142a30ac05e84e10f4e04c45ac41498016236c15089b9113a109406e8149132a0d344178ae30b5226ac4d98651195e2f721a6c8db018e118c207889d084a254c5d38047136639bc66642a19cb21d4c51f8bcb11ee26544a9869d1365063607d84b1069a1ba40c689ce81f309c46c28689063a0b7c16080f917720594150418d8ea619bc336845b093a15e40c68a210da21bdc4a788b9134e011c12489e706b605fc5f087ab0a8506362b3866d0af219bc24e845b039e03742dc818d150a1d5c58086fb008e2c0a580c24904a231646244a858c9e002c368894f135e22e4023824917c20cdc3b5877f0f121d660988758831b0bd45dc8d97031a249e6f981ca869b1ba44e78927096203ec1a6850b00163a7c08b841d150a2ffc0e784251cde2c04581c6d1129d2c060638463081e193c02386d115eb34d44d341178cca193c08b4a85818e2a145d38d9d0e7e29543688e4b129e382457189a6950b1b444d749d58ea22032493c6e9124e273e3698bec924f159c07d84b1039e199c005842501ba05242448c9709f6320c47a83770f1e1b4446b89a704d222044d785690d5a1acc31d845302562dd2440cac5196e2ec23d3cb8b07251e3e5718e6f070912c625886e98da221da08bc679022d12c607d84b10da62fb4374843908c603743c7866f093a359433382df11ea19e45e58d190da210e44d3894f135e2bd43d3478f977202ac6cb80b502c61ee43688e4e8dd31b4c5f687530acd12c632780fb0cce002c74f84b108721ba416f88f50cf21b4c3c788811b7a045a3c7c00b0cf21b4c21c864f1d3e2f2c5428117069b))) (q (q (ReplayFast.packedGroup 6 0x213e4278875905a1b24412484f801e00140068875109e1f5243ac8250d7a2e8a435c2f91449213e36b882487bb0f742044845801e0014006882f8f96003c60840839942020c0ec481f801610b44f08803098a2e9441647fb902a00f40078005007200343e2801d19d21164356864319851f360238b508f4706842998dd0826f202c0168707026e038a3cdc00f001a001471647958f2a1a6c35d84d907951e3e3fd8005158636123abc7d5001e001400687cb001e02bc750800b17091d2e05b800f000a00343e5472f90a222644c88d5d11ad1c7e481871b06891c2604e80f485030b6c0a6833f04be2232094c6890d5e1ac43848ac905820afc14081288e13004413f812905851aee1788bae8cef30bc5d08ad10e162b2a2ecc2f1180d09761a2833f04ba22322dcc68305b61a6a281c9590a0503ae43a80eb0e5d14ae1268772885f0bac13983110475109e13988fc861f19242cb834c81d71e6c0754101893219ba075c0eb0201049e14386411bb103ae29e8127136203ac4cd866d0cde127470585b885430a845c940eb935e0c3c4d9850b024e26c429e80eb1c1621d42138e570d8626d4512831b1c92077c2fb8504884f16e4336430f8d9e26ba093c1270daa26ba173c2731b260c3c55885d90619049e213899b10ea26cc075875702960b9c2718345156a1a7c11986810cfe19f41958d95024e0f9408744278f4614f44e286bb08f21d5c46a82ad0c92196407586690fa6278c52a871f085e109c57985dd135d10be26484cd0c920ab423c86590cd21f4c4f187d113e619dc17f8967125a207c3a58709052614ac29480bf13ba0d8c217474b84d223c4188878e8e3f1d5c46a86bb10ea03ac32482ad08f2196433487d313c62084216842b06c61c7c44b86b5136a33dc4ac471f8fa227cc17f8967104232e403d89590f1d19de33c867711e20c444da41b984e62732075c82101d606e443a40eb81d61c7c45b40eb867e03ac417899a81d7081419f80eb135e0cf40488263046a1b0c35789b483cb19241924101934a21d43a580ab1c3d03ae19f875711aa040447882690c7a0a1c31d80eb067a07943e689b3091e19f434083071c06213c43a80b7027a052c4c08507133629744d7898f08b2114c5e08d688f9b26bc3e6882f829621d23e6c6cf1335079641087cd112e29c40f2813f0cda213c15689b08f9b0aac15489b1109e03c4337410198f618f414380270f9a059415f887502020cfa010c271019a1a0c160802119ea0a623d3c345067e0c54538478f8d6a26d23abcc790f1e26c47018e890eae004400480bb05d61d2c0b38317136a1af44d747a39d122602065c2710022032c5e2829a8f1f1d5c3d1866f0f1e19b41388287104221d463c89690156293c0b18da50f311e8e3ab879b85d621d23abc75712191e3e13882870152009c07687cd14a61bda3acc31d01991d5e43a80b7015e2604005884e8e970a1c13a8c788e5f1cbc057884e8e5f243400580b713011c7e5c68c78887f0b541604185887e10f40608184833b29543f1819c81931c2c0d780c8897f14c456c40f5897e03d238ac64d0e2a38220a6c345067a053444647158bca1c522f3c417082a316c3978b4681d703ac04d8cba86a70f2c00a83c100ea0d3c1a9843687a7179c10783d30a851bee12981da8c03149c0d786008def09c45e446ed8bda38f2352c44b07051a2e063840f0fa21e04220880d0fb61be44f982950e5a06bc0d6811d189a2eca1dcc269185e0ee230dca5513c62eaa30ac58d1809180638f87470529170e5f187268a1b027416140e181c2321444242df85be218225ccdb51a4e2cca11dc689058208ec35744b1974e25ea255c68b0c8905ce134874b0e8e0a4415c81a702e5101e3008e92874709c44938bd6872337f441e42bd8d462624005885683ff0af411c81fe869b11f4334432588fe2cea17dc61515810b8e34f869b0d02298a168c48f0d350b362428382858f0ef41e485f885671a0c34d42a5890a3402150ca5f0e4d08861268d2c842f1eb44f986030b0e06bc50140ff8d061a0407f4213921622940bf88848403068c0c88352836328dc0c881a306a106ae3428cf282cf058c0b382988233195c1bc85890ac1044e0898118831b12ac21f416b90da0bec3ca8c730d31055e2f58e3281f703ec0ab816b0db6002c0b8c86d0e1a21c20b5c0fb10ed055e07d887882931b444c140fb801603ec33e8bf109ce3a6444740fb81f6002c36980b7130d03ee07d814917da26820a4c00b02921c344c3414980161b444c1870d1339040e05b898281f7002c6ee40d3924221f2005c00b01f63a7c06988f9059a270400e886a81a7002c74f887d1d3e002c069801d14721bea069c00b1d3e03ec4e082d105c5002e07d8e9f01ba002c15282af05662b5406988f5059a0b2c1c888ec81a70c742e1816a814302d4622402184f20b0c06980a11ced002e0108abb0015008674f8021001603ec1648d45150d03e633489fb067100866e9800a80271bb427a400b8026040c74f800b003a03ec47a82cb0962186a009c1031d3e002c00e80fb0592004c34d891f084a0cb406e8273179a0c7401080f9029221c4081800b1d3e007442e886f108a14320a4c2730d321a6c48f8ae309a638a42f68c9c81f32e440a484eb0966077a010c0fb05923a7c005801d002609cc5e681030d32) (ReplayFast.packedGroup 6 0x156458e4809966603aa402cd8b01d5200e5f780ea8fef36e407547f3975203aa310c62101d51fb660a80ea83bf15640ef45f78ab217da3abcb5701d51d4e5c880ea8e232a94075470d96d603aa306cbcb01d5182e64d80ea8c132fdc07545bb988603aa2d6cc6101d5001e2ac80068b5728dc07545a994de03aa2d3ca3501d5071e0e380ea8adb15b407541bb837603aa0e2c1c501d50e061c080ea8ad715ac07545a58c1603aa2d1c60901d514e629c80ea8383070407545698ad203aa2bbc5a301d515d62d380ea8ae716ac07545718b5a03aa2b7c5a901d515962d280ea839715640e5453b8ab2183229bc57701d514c62ba80ea885f15c407543ad8ae603aa1d4c56f01d50e1e2b280ea870b156429d436d8a6e03aa177c53101d50a962ac8386813315641c2405d8ab216ea01dca2101d500e601c803b109e20a40078005001a20942fe845b094212542448ea10fe2205402e802d0fe50176007803b109e20a42508ea1001a001424a87f109122054207878f018e116c01c88090552011c3088ca9103900e601d803907b60f844278829007a00dc24e83a6807700e41ed83e1077e0ef442788290f1e01c4037803d006e003c002800d100e211401d8809074e0ea424c848d0b6a16a42d787f1102a14143f98825013203ac306881d081e0aa429386510d861f2c3e2842f0d5a1acc470867505fe09a4643403b908a003c002800d100e00e41f083e3077e0ef442788290f1e01c403780670e1a28f415288150a0a20941d682ef0bea16e4470826900761fcc5e5805d0c1a2df201dc825075a00ec40e847b06d90eb60078005001a0eb2177c00f000a003440382ef104900ee42788290f1e00ec0758ba70fe616c444b403b909e20a401e803b1b7d1c3641288450016200c0078005001a201c01c83e30d9e20b43618ba48c230e2442788290f1e0a2401e81cf174e24dc410408f82fe0a8201cc00f000a00344128039100e023c1d6c6db0fa90d9633e866f0922363a0acc00f000a003442786a301f61f12047c00f000a00344128039100e1f2c3cb82ee80bb209436188308073213c414875300ba1fcc41288150072213c38688288073213c414800f000a00343f8803908b612742508ea1005b002c401878f018e20244278829007600dc402880b005a2f2c68c8a4501d620743fb861106b6177c0c1817b011e1db201cc00f001a00143f8884f105200dc01c8159100629a451f86731d4220242d585b101d6184c40e4159801e003400287f1109e20a400588808133213c414800f001a00143ea81590fda128c0378067006e00e404c4159909e20a40078005001a2094038806f00ce00f401b800b147a0d9424c83a708021b6c403405d801e0034002805d0ead02660798c1102b10176422884f10520eb41df83bd00e201744048099103a2fdc57185af06ce2eb4306854f0c72363a04cc05d1012213c414807100de019c04c81011479026602e8809109e20a404c83bf075a1e3c154805d101219443888815081e031c332884f10520ef4038800f000a003433685a901d618343e58d8f085e19d447082690c011c464278e571051017606e884f10520eb4412878f051200f40078005001a017464188070d9e2afc416405d80ba20742fe845b008e1e3c154800f000a003440a80c70e2223143f84711902a17f422d83ad077a213c414878f00e201bc033800f000a003424a88070a0a1c441348aeb02df0c440b74711904a1e3c0638665008e0aa4072871113e60a4c17f86b10cfa0bba1b6c78f018e199402388250b3e0aa40e7807100ce1fdc131817f049a33740ee81310e52274c1a1405d8712073c42788290f1e0a2402e8815174e208471285a306da29fa02ec5fd07121e3c15480dd109e20a41d681cf104a0efc1448071007a003c002800d19061214403893701d618343d788e104d2017456282ff1b760bbe367882c80bb1e3c0d782a9104a0efc038800f000a00343a186f50c2a090c12687cb0f6e0bbc02e47af86221a2435745fd909e19bc41443ad904a213c41483ad0cde213c41485fd104216a4404800f0b4620744788ea1008e1e3c1548005001a116c3d787530e1a20543f880c7118b19441ad840f19291ebe0078831000a003446a45fd9062213c4148037001e001401c800d0bfa23b43f645fd9062213c414878f001e001400682a90f5e20742d78809174e20542fe848911a917f642788290f1e2e9c40a806f007a00e43a98942875b209403883bf0c1e231441883bd109e20a43c7803d0076003c2ba80eb075a20244788ea105521ebc40e866b109e20a43c78ba7102a011c154806f007a003c0028039001a116c24488070a0e0fec22c863f0bfa15441ab8175072e2e5c3e648f19062213c4148037001e001401c800d11db29a446a43ad80e20efc307803d007615d40758831104a213c414878f006e0014476881d0f5e0aa43f680b309460eb23d7c78f035e354c3d78a550f6a1ccc3a3807100de019c0078005001a088439287b715d60fd416b882d1ab205d4688828691db00f44188825006e003c002800d06ce0ea420088d58d86201a462c03d007615e42c38575104122de2bc803d007616342cc882119ae207244bc84f0cda20a2440cadd0fd921d613982d51189213e002800d001e1f2c0078005001a213c40386d51049213e42784e310e9)) (q (ReplayFast.packedGroup 6 0x171c4cc865103c223440fb8caf13f20aa4301884b06ca268a0fbc1e111a22684273897d09d213646cd806d133e0bb433f86990bd2266432885d51c5622cc756899d049a131441781750cda19bc2b7845b12920d6c57e87ab0f521ccc3be8429081e262c248884b05522e7a0f0c9a109d213646cd806d133e0bb433f86990b92139c41780ab189e19bc138864518a2108c22486f7108901b64ce8871134223ac48482ed00da23443cd8d1c80db23f44d084e909b2366c2df88e3112601b412681e110960ad41e7897d165e13142ce864b11d6205c492895f0cb200e43e887db0fa627cc39c873313c630ec3b98b9b0dca1bfc39a874d03ee05d40bf8ae7133107de15a87731876196465081dd035a010c5aa83b905a607dc10583d5041901b643880ab116637ac45981e111fa0f3c4d08927100e01b405d4927816a21c20f0c9a103c222cc476ca7b1c090786475890911da268417688fd079e25f410286bd1346007451188c10bf202bc0f0490d949e3142476c9a105da23b2481c681156923f635e83cf12fa23ac4848ba5134123e66fd884a91e3268417088ed949e3812475c871015e23aa471c8e301ba21c471f89a091d7212c00580b712f9238e47189091096002c1e7897c91c726846cf8c508ffb36ac3fe414d85b60532465c5e914e522de20586b0912f0ffc385488d86ce16bc2a7484f8e1a2522417c28704ea3142287c3790cc22be4287876c905317544f38abf1371209602289f4903f1e043d68c66823f0cfc118811f012201e23fdc377070234844c84005921e00144ce471f816202a400b44e58b62043a038c4e509ae307201ec8f300e200f2002c0050e3d1e9e00287a685030014140425d800a0972281c0050a050806002820080570014015414d800a05323f5c0051ac51f2e0028e5e8f3b00146f2479b800a36ca3cac0051b951e3e00288ea8e9700144b2471b800a29c20f1c00503c518460028d868863001421845fd800a27222d8c005140115ce00289788ab700144ba4559800a1c6a1a7c005069d0d560028354878b00141e243c7800a0f1a1ddc00507751406002896c88ab00144b04435800a2572205c00512b10f2e0028aaa86eb001421a4265800a232a11dc005111901e60028078842b08c40e4403d921e0c443448375136e1abc59f83cb08160f8413988fd047600f410a8286807b099456481650079102e0028311167e0f2c34486b10bf63074280871b06790f2e724891f168a30721bac90f06221a24139870f06ea2ad41f18b2d18390dd6188842706ea0f2c117833c87970014481833e86eb267436589b882b30f8c26c8c1c80e323cc16a890e80df11a45464067855605fc471403d85de15dc2a940398c9611e4334403786f6303a016c2e10565003e53b8454801b0bb41a240058ab219bc007800d000a00b440388250d86003c0068005006e073c3cd87e502b21f540168807104a1f1401c803d0d9e1fac54487ca807300e43428687079500f62ac8897001e00340028037039e1e6c3f281590faa16c43e48825007a17542ee85df0fd62ab43db403d801e001400687c506ea00dc2ac88970b6a00b43cd84a50872019c038806f147a073c3f281590faa201c3cf847b104a0fec2d887c90af200f43b686cf0f521e943f5879d0f86187c3e5824305e60d1434d87fb026213145784375801e001400680370ab2225c2da879f0b621f24033807100de28f41ad8651005a1e6c2528025039e1f940ac87d5100e11ec41283fb007a149c2bc878f0cc600e442785ff1b5e1ebc1e588f50d0a09a435782ff06ea1db45f287a10ab633421bac559112e003c0068005006e073c3cd87e502b21f542d887c9104a17742ef87eb0d761eda01ec0370ab215cc44b40378e96003c0068005105e0014007800d0f7200f43e78559006e2eb43cf8047007616343c781af01ba005c033807100de28f400587d505520dd43db8263049a076c39889d10f960bac752834486eb003c002800d005a201c00b87030c7a02ec54c86cf0fd500de007800d000a019c038806f147a00e43e48375006e1e7c00b8005001a003c01688070f96002c3ea82eb06b6011c45b847307f61b3c1cb87eb0ec6186c0ba817f050e1edc31e8794806f15642468036807b003c002800d0bfa1e7c2ac803d026f16bc336403d801e001400685fd0f3e019c038806f147a1ee42ac87c90cda15640068005001e00b4403878f0ca2103c0638665001611cc15485790ade005c0d785270d86207c3ba877f13e61eb437c8295051e272c1348333026d00de016803900ce00f401b840b074d17f621c80dd005a33642ac402d8ab21e3c038806f00ce003c002800d0bfa116c2448495093a12843e78a3d0f3e1f94063840f005a1ee43088047055232a43e4402d8ab2003c00680050bfa12843f2806700e201bc24a8a3d093a12243e7845b005a20922acc84f105112e62ac8bb48043156401040cb8ab2032a075c4b901d51bde2ac86f6897f12fc07543a38ab20e8a11dc559047506c60d880ea835706ac07548e18ab22f6a07ec55901f90cde2ac83368d8b156436240d181a203aa092c12501d51b8e37180ea832f065c07548d58ab22532462cc9901d5220671280ea8e031c0407548459a8203aa418cddb01d520b66c180ea904315645904023804603aa40ec5591a6d20562ac8b309017) (ReplayFast.packedGroup 6 0x19841f583e9097a131426e89570c96118465246e992b61ba442186f7894219ba374c04b0cc20ed41d983b100c6018402f866f08b6127424a894112ae10f42bf866b91163464620465d8f1a25bc33784a1092a1c12169c65d0d361ba409182d28cbb134c28982d30a1116fe33e82ed157e17a4412438f87d60fa41f386f680970ed402f806300c20ec41d9838f05f2012a1c7c5bf071e25ba2dfc65d12ee19f42df8941076a0ecc1d8806300c2017c72484c50c1a1a6444585d50cd6255c4b5859f10e2213c01d8c4090e3116c337484f8ca20d6c1f483e7176e18c45f2466b876a0ecc1d8806300c2017c273804a871f19744bb867d0b7e25041f483e70d321a6c2ea84c50cd6255c23a864b109e258c2ca835b071e2f943b1863119f9213e32e89770cfa1a642f4896b0daa2092335c77109b9197633585bf128220fc4b7866f0cda15e44b586c308b60fac1f483e7092a12244ab895b081e0d6c32e8a8e905f1af44b7466b876a017c03183b107660184620896b0d7a00ec4b745bf905e24043c6882f120225bc2b78a810cd6210c24c85be905f20bc4b7884b8ade19b2417c2ed0ee214844ab882f107f1af44b5482f876a0ecc1d8806300c2017c00e8ab509c6012a412c69b1182134c3b9481d89f61ab225ec2ed156a148c28e84bd0cfe1ddc3b945218a42205e26e869a8a8b19342a245e78c9a179a345c2a90d150ee615483b8900f198c74e46018cc61802064c3e901911ff61578dce8b0319842c047cd8b1a1f320cec64d03391e6623d8824878719841e1406f8cc201ba3a6c1cf1d45196e32d8e828a43124c3a6450b89ba341a0aac50b02a913ae28584ea894b142c25245078a16141a282c50b0a0901b6290806c8a3f147c036451d8a3a01b228dc51b00d9148e291806c829f053c036415382a601b20a0c14100d9050e0a1806c89ef13dc03644d589aa01b2269c4d300d91346268806c8a331464036415182a201b228bc51700d91206240806c8917122c0364487890e01b224fc49f00d9100e201806c880b101403645138a2601b227ec4fd00d913e627c806c89f713ec03644db89b601b2270c4e100d9137e26f806c880310040364145828a01b2271c4e300d91446288806c892f125c03644dd89ba01b2250c4a100d91226244806c892b1254036414b829601b2249c49300d91e3636b896a8ee7005403a83c10f191dc636a896a8e9b18ec33f86810ff91cd61c083ac8e0b16fc42143958b4211fc02383951c2619a224ec49d00d91bfe2b582988def103c64f461d894201b42f1c6cf12d517462b18cb7052915fe1f683e907ce149c2bf835b1a0510f61f583e907ce011c2c683950ec21e043d6843d0c620b322dfc00b12ad16062c08b1300dd160623483c2859b0fa41f6855c84571c34166866a81ff03fc03c8091021d042e2358d1280db042c03641b58a4e161420387050aba1dc411581b489cb096c174833c892330f40ed80430dd5109e0e582988217042c4cf86c913390f3e1188b80875f0f7c1ec83ae83c30bbc322410b91f2042c1e7897d00163582085c10b121a2662085c06d1a5e042a0efc2a91c45042e1e7897d001624246af806d079e25f4005890913460f54337845b03be07842c0864f102e24944af8211083a042c17f831711a22fac154826918622b1420784130e7e262c4f18a550e76395c4a4835b0eda178c2a2410b80da042c19e833f055206bc1218bf31166095c1ba86b10d661a1425c421194260c44213868904210f5633386750cf223d416a8a130622109c108c33d0d5e05941088ac883c30f3c4be800b121201b44ce85dd10e20bac417817503be164c06e866f0cda116c2b78949094a0d6c0238afd0f561ea43998769072e01b43478d330c3a03540ee82a911a1077e1e7897d00162424449887105d6313a07ecd2301f906c605681b080db078448489a100da1a8c0ef884b001625f4435887083bf0f54036899f03c2242435189a3134223c45748d1913fa19bc01d898b1126116c25181df129213bc24888d10ba20a8a248c06d133e078448486a313420f544d189fd0076077c3378d1915d2123c13880b10196201c25d8de287ab2664036899f03c2242435189a3134226741ea88b3049e12444fe884b01f6224c0bf82af10d62f4c27282e1083a16fc337845b093225246e78bfb19b916fe036899f083a078448486a313fa212c4d0886b17a6268c07d8893055e23442e8883f1b9e213a272c06d133e078448486a3092226844d1848f1c921a646d584d70b8e28b46c740fb839e03ea248c999133a0f5445985df00da267c0f089090d46268c4d0897d0016212c574866f1316116c251840f12921244449860d158e077c40e84ef1d1a1e82248c06d133e0784484800b109619bc251894915d2262c4ce83d5011e22ca1eac06d03c2242435189a1091e268c10282f71c92247c34c8dc109ae25f400588ed10950d960bf8b9285a704bc19f41e183c221c2105c2ed050e009c4f681a51b32058c516879883c301b44cf89a105da3ab4055882f1c5605d445981e117e21a7c31e86810cfe19b405785d5016e366c2a6884b18a225f44ce83e51332058c10588d10216073418980ff09c9082e328824d055232bc2b7894903ef33fc57e41e180da267c4d08e2b11660bb475684e709d213644be8d9b0cfe267434c85d50bd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127452041b58002363426e808191963272003c081027500061b7819b0002199c24786a30b7e0dbc19d867d0d0219fc31d81a3032206840da8007110a3004337803b0132141a003c36f032206d40d080010cce123c35185bf02ea0cec33e863d0c721dcc3c3890f1bfa23fc60c859f107a011c23b80070aee1c042a7837707060d5c1c9876b0e662e7c0eb8c85034e188433840078002199c24786a306de06440da878711fe37f441e890f0b3e068460c81a30faa1a0c20e81750cd6001c461478786de06440da81a1034600042df833b091e19f4340867f0c760bb401d866f0d3e02642838075183a1e1c27584a101751e1e36184e28a0f0bb41dd83ed0152026c25284590a0e04bc21e812306851dce0008667091e1a8c2df833b0d0219fc443890505da381c1f641b5800216fc1b786810cfe18e42d781b50a9e01d4015477189be1bdc5b741b5800216fc31c888c800306d40008911091e1af448741b59d3e123a025c04b0369124602584908bcf012c2f343b980960ee2267c04b099d151602585448edf012c4ee47218096201a019c04b00650166025805889e7012c279470780961c1a382c04b196104ee025813a8de3012c39046ef809628a2375c04b0edd1ba602586ee8cbb012c37840658096019230ec04b0dd517f602587e88b6f012c2db409788ea19a2000c36f033600046018e168003123c374868300021af447940018096187432e86e908ea123c32985fd0af20dbc0d08191034605d438288a70f6e025c0548837056a011c01c87d10fb61f644f987330ed2394c0ec81a70ee222841348307052630bc39688b904a6000401947058c3a1974374848f0ca617f42bc836f02ea1a0433f87050ee602a435e8851056a394c03e80388ee706440d183bb0d7a3072382c4750c96123c329857905da0dbc121824d0f0e1c1437a87d70cd20aac15a86bf0ee60cf41a281530a011e1e1b78191008e1c7c4284773907202a470a470584960914126836f091e1c143b980a91ccd1dce2bc885106de05d415a81d9034e399c46b87718c7a27ba382c04b08ea192c329857902ea0aac13483070cd207643e887d91cce24c44f98769012e02a41498851018e030c5aa80c91d4d1ba61b786c783222e5232ec61d0bfa15e41b781a1033605d424786830cba23d4710889b11762544054856510a626dc126866b000e2362335c269060e06bc1548b708cbb0dbc0cd848f0cba1af444c465d86de123c341865d01521af4733465d8c9615e40cd86bd1cce253c42888f30aca11e4261800711ad187619d848f130a1af44c145fd85da0dbc0c885bf0d0219fc31c854f005628cc03a45e3834e32f22dfc67f0d0214f4612848f06de15342f780750d7a19b4710457f85da2ee2261c6530556276c260c2ab1c4510f6039892a86df123c31e82871d3e2f1a19dc6810cfe18f431c836f0676155434a82868677009c19d8191087912f6176869e867719fc3408027097a15342478075002a3a7c3ea82ed06761a7a25ec67f0d020dbc24786390a7a153c612866d0d7a345a21ec0ad07750fae74f8b98851b18cc146856087d310141d34001916200040d680c90f7e3a9c45543e7916a164c70c88ab008e0fec30d8763072d0ed635b89b6876717f42b94107815602d4057806305ea041c5c687d487631b2448743ab8d9e244a1d2c9130d9e243a1c7c4c109861912162c10f01ea147a083c0af00c602bc00580b501561f9417a8b8c80c720dc00588a480c30b1442e405f880a054c036404b80be25bc02589730d9225aa02fc04b12e60ed41d983b100c6018402f866f0cda116c2bc83ab12c60e944a0838f07d6041a1d2c66f009625cc2f1849c871f012c4b983a512ae193c1f483e7071e0d6c3148be50bba25aa1d5c66d0b5e15dc21e894112b619841d5443d809625cc33783eb8bc612221d5c3a512ae21c41da83b30762018c030805f07d615fc1d5866a87d70e944ab88710cda00ec2bc838f12c50eae438804b12e610f4421861d0cdd0e9605b8868872b0ad41ca42cd856a2b7a029c565092606c41b485ab07560e940cd81a30166014a025c04b059a19bc4b742cd897a25aa025c3eb1202012c166848b09021c1225ec3eb0dae2402171c69b0d3e0b8c33f86c70aad0fae02582cd07d625ac417845d891219ba1f6c4df0d3d0fae02582ed059a25dc2478abf09f62d04412404b80960fac4808d9f18c90fae02586d9059a25bc351897701f62ba4421404b92d61b54166804b12de25ac1f5890105da19b472b8a9d0d8625dc247877087d71b6c4b542cd8f1a256c0258661097a1ba43b989630a4e0b343d9878708ba255c32e896b0b7e25bc1f583ed0b6a250436189770cfa27f442186db198e240446482ed0f1d1e3602587730cba2a744ad804b0cc212f4374877312c6149c16687b30f0e11744ab85bf020225ba3b9c96b097a012c3618977091e1b6c48082ed0ee32afc55a88c10bd217dc3b9445d87d60fa422e8d048dd315e432ec5bf0cda25ba2dfc771097b012c4ad866107d60fa432e89010dd225bc25e884308da1e344ab8d050f0a1ec44b5804b076a0ecc1d8806300c2017c2c186bd059a25dc29385bf18811e3626e8ab5107e123a25ec65d1202012c33083b507660ec4031806100be12f422d849f092e25044ab857f188216fc41f8976897b012c32e890102a2) (ReplayFast.packedGroup 6 0xcf419f82bf08b208bc1ba40fd819623340bd888f0552260c0128985007606bc0a488af049a20541348137128a2e9c30a897b0e5211744f9866d1c460a4414a898905fe02f407e84ff0d9e261c00082ed118236ec55f85c7110d04de4c28137004905ee4c28d19004904d60128c71149d032e0658133920a03a601280e910d903c618b8231047e2d6c28b86b281db15dc5dc8a4f0a96068c1d1841f017503a61758a4f1709032e4c280250cda16bc4a28149115e260c68c866f0aee15e419686a31312032c22d888f049a211c157804717c21ed43b582710db612244bd8b5f17ae0de408581a70c2e158a065c0250cda15dc3378d1904e2052405880cb15d21fc452780af01da2a4c50d8cb505fa0c8c0008b4909760f241d940c185da0fb2048c07b0e41016628e83d900d9012e26f8696804b25fc0a489830e02261402c8905004a261c176804b111e0304474809105fe03a414389ed004e06940b181690cde19b422d80f1108e02ec099856f128a04d4466879b105a2114280844f0892051c29b883119160d1209ac149115e09340bf826905522e7c394872b0e6227cc52a89d10ed21cb42f8897b0cee1172099c04b029201644828025130e0bb4380898501d20a1c4f6802701e202ec42380910cda06940b182ff115e260c447824d12fe177c54e8e571b2e23341548caa81e31c044c28059120a00944c380af05da260c33784a10d86210a074c09105fe012c4478059120a00944c382ed0e0226144c1897f02921904133863d04ee09c413a866f0d32230446687f10bf200642e380e9108e2ca44918d270a6d03a63368593029222bc126817f123a0aa4518856f128a2e7c394872b0e6227cc52a87690e5a17c44bd86f1052211743cc81a706ee14da048c9830096052402c8905004a261c1768701130a0cf419f843d079636ec4c480910c7a19bc55a86c30a31024601289870e02261402c890505da0cf40a4804b087a0cfc1e58dbb13120244131823102620304474897f1306223c2c988af049a05fc14389ed004e06940b4866f197a116c07888cd108e02ec33580e9029614dc3f9871706ee25143b38aca818301644828025130e0bb40a4827307ea1a0c42788c10e1e17e203fc5b5093a19ca025c059120a00944c382ed111500964c180250d6e2622012c059120a009447482d50421009638089850cde260c41789830d9e0092022c2eb03c500964a28149115e1c044c28059120a19b42bc8d6b12fe260c2ef845d12f6012c126888f0c1a149c5af8379004a2b4c3d0861919e1009622e860d16be19bc250802512f6211c336857908b60f54350898302920114457404b80b22414380898508ba25ec33784a1108e2514336857908b60f543508d6b130625fc0a488af101e247403f888f0c1a00945af804b008b05d40c1817b008a233413881bd18aa0c5c54a4045928a0de4293880f123a09a469880c70366069c31b8415082e1b943c880450182187427a83ff15522a2c08540c184d2149c6178d3b0e821eac2e285e6808b00fc02281e70c3a044438d404b86f2149c16785df15a61e843d587a90f4a27cc3c087ad0e721da43f385c50aba083434886170c0a07cc1ac8e870216012c3758045185e197203fc9450af21a846b5898312fe203c48e81cf02fe011c54e807f173e075c154878680ff05fc16785df0e521cac5868781148e29540ce87c3041a083c1e985f10a8609bc63a8c1703e20d7c318807f0c3e181c3de87bb0dca1bac060818c80ff01fc1c5870509e501664c1888d1126211c38086a31312261407d888f12fe260c2c98149115e05fc28588e90596093c2ef880f0db622cc4a28cdb0e56291c52a820d041e0f4c2a181f106be1bfc3fe81350266016237fc9830e02261428588e90d462624449884701f61b6c45982ff060236ec46682710cda2a7437f48b3893a19ba449c701130a260c33786db0941142e74786a31312260c344850a911b1b444c3450b8da21b6c2858986909f05244c3868307ea0b9c55a47018e02260c638884e91173a5c43648718a02054c3d3470193061c0435e86c9130e123c2854869867a0cfc0a1871a909f1b5c48248439312052442189868e031b544c145b198720c5c38085b09087123c1b78abf118220fe2fc83c909d512de0d085ba82d713f4358414982d6052448282e9130612dc4c482250ab6261c36788258286054c2ac840b067912de35b86c3130e0fb46148698886313ec2284149896e1a8c0b58989044a05244c3423985d20cd4218422585ee288a10fc225043e021c11c44b7930612dc36489868473048411c44b785ee05ac34c84b70d3d05ae41289870bea17b40b588868407156c18c8455040520be367849c904b052448282e9171a35443f8819f1d0a21b2074c2a901c603a4063804712f6395c4a24807870216f21d9c53b0d590bd617a83b282d71a040b547e99c02211a3dfc14302a601e2286c2730a191e3e2478a42896306bc02387cd0c2a27dc0be8245049617f213dc49d091212c20e5c29f04f6072a3c6c3e30a3d12c625889448f0f069c61688cc847308e403c42d789f61ac211dc2d704ba0cf40a9823a8ee7127424483828a17142c34d43eb89a6137c1f54701838e32f2338c41b09a2271a310c0b71311108600085e90c8a108464e45bf84e21912283c685122d0dbe33e8ab48677)) (q (ReplayFast.packedGroup 6 0x3082007c28500070284457847903d622841568063114a0bb432586590be222d433885d5000622ac19287d313c6220a001c063114a0bb433885d50be222d40f588a1014222bc1c48003001e02f406388b1090e0e0422b88b909f61af445f400f80c6229417685f1116a0284007887f0b2e07ac4508659055a00e43e889f30aae018c45282ed03d622841b78c4b1609003e03188a505da17c445a86710baa0e2400181eb1142028443482ff001e06342c788b8831b11e4156865900721f444f9829304ce2dec63b400f81ba07ac45080bd018e22c424383810b52003c20f8611050d000e0f588a101420ab43258063114a196445387f50afa149c0c6803910fe1f443e9886913e6295417f815b0a7e05d400f828704ce0a4c14880bf000519c61f6869f0d32134c33f88ac8be317c432ec0010d31063605081eb11421964156858b00721f6c39987d10f5a1e044f987d308f2229c3fa873b16ba06342ff80c7101a367427782ff0d4e1acc45f463785da137433f869a831b165c32482ad0cb206bc5ae8bb11b220dec3ad818d0dc232b41168179052a020c01b461986d2159475546078daa205a17ec7bf0a3a148c27e82fc857f101415f4435892619c216fc2df086917c630c84d308d516062718bf08ae3066c2d5406380c6216a2abc4e310b5018e05b832d115e02bc031437389c61a6a142c0a10d7e1b642ab88be82e710641f3848106e61fac3c983e104ea18e433a848f0d3e0c1c164828502e509fe29a827f0c89155e1b788a4886f205c34f863b0cfe155c21b454d89de1602209c63108262d1c2a2447b88f622e22a5c24303b513ce32c858b0d1a12ae32c858b141911ee36480a088d7000434d41eb83d611ac23d829f02c63a5223dc1eb08d6059c013809b0f6d053e00081e080d7103c24f806b13fe053a08fc11f067911ae5dc8c5308d507ae2358317117e028435e88b8838307042b881ea87cf1204680433186620b32060c36d0955028645c80a1117a1b3c06040a189fe028445286a301ba018c457886b10b5028642d82ed09e6030427f80ab014221fc2a588ab08f602dc05a88af0f6e09d4143817507ce22e2050cd9f0141152e45d8e5701820bb445c86c3117e123c2a544f390b6000417986990d36136430c40d180020bb470e857e818322ec2a6803b018222ec31b8495115e1224458845b0c0e22f4235854d09e621fc27f80d11156011c06e88b51c32194455a85f109c62284105c2710415030645d8637092a1224060846b0c0e22f42a684f309fe037431e867d000219fc34a86810d2622b41ed828705a6009c4f6851f029602ea060c46b0c0e22f4060865c8a9b181c45e846b0a9a276430388bd08d61534060c67f0d020304456454d8baa22ec31b848911621254457849d115619b42bc854d13e222d22a6c8bb0ce622842358607117a19b42a6857e8ce7175445d8637092a22bc24e88ab091222c422d84ff018e2e9c287887f1a3222d2335c4d31569197630388bd13b211aa31bc66f117518662f48e808c0f22ec33788bb08d613fc244849d116222ac303803b0c3221fc5d38c8d1141186645d8d190c0f22e445a860710fe22ec24488b1092a22bc24e88ab09fe184c3064607917612744558495115e386432784891162116c27f80dd039e011c2f888a10cda2a744168e948be3103c65345e7839e10e41c48ba70b4e125444045b5892a19ba235c4ff01ba018c74888ae818b11ac1bc8e8708820f0c37580c51a7d152e724891f0d32136445685c71b7604be356812f076d142e724891f107e288a11fc3170d621acc31e86850a7608fc14c44ff9c5e20da27acb7f17c913ce30688ba81a3127406844bb862e299c35986870a09113e3df83428863120450f441585d621e20f5c3150a021c6c0f543e987ee359a0a7c079009a053c1f480f306ee37da1e8c5ff19c906561e88b370dd634fa092c27102490126024819487a7137c269807487771af44aa43b7896614121d9c38b137e1adc4de438b8d7a0dd65a189c086bf26a435e89ac86670ccc36a83598d8626fa199c9b70d7e26ea191c481083210c20a0c14f028201e217ec40500f10b7e0a7840500d90b2e2028522857f10d416b427b84822382137c0a910b2367c6f342599a3e0b5416f424f84b21e52118c2ef0aa108be4f1872681731d3472040ad815a02e41dd4217971a2042107c8590f3621f435f80e38f4e21c40a1871b0679001e071800701c908362078379176d07ce0e083a0806f031c061861d0bfa1d7401b41f1949e24820c6ccad1c1a0a4405f81a90dc104064e082ed1382123c1c481f10d321a6c2ea84c5031a22fc08089890cda395c2d7856f132e26b43288d7b153d07c66a6866c831b2704247869b0d76063443e41bd83022e720d9c0a901622e343e2419d80861bea007c64304ee003a0c6c4d91be105ee0bd83b6830700041768699156a23042f484d3162905ee58488570016245443e82eb13ad05264f18a55192104de27d848908a104d6199870681fb1c0401240cb89b22fc2012c0fd120a032c4668025130a34644478983007619bc6fc88470db609ea07ec1350fd2260c0128985007605ec4478587019623340d78149115e093409a8815055203f447482d5143a05d40d181d50fe21ca404f809b013a27cc3d688751312180c10b85630abe031c1bb82ff12f6) (ReplayFast.packedGroup 6 0x123c42b866d0cde09c419b848907e61a5c269836b0a0e029421143f384e215242f7842117760e8a047c851077a20f474f848f10ae21342c885df08ba21241cd860d011e20d21cdc52707350ef61de884d05da0e9a1dec3bd07e6000c1788adb1b921a6a1f9c3bd0cde12544238489109212744208851156a18f4176828702ea0a821dec66f092a211c24e884106b619442448849081e116c42884c506d61dc421486bb08f61dec00189eb06ca1db43068834874f11ac0f5836a87371db427a87a086e738d4419436b89a6137c6e241fd844a000a0f0c4c517e220ca0dbc1b70fc9074e176879a83a30dcc41941a38346159431741b7801235b20d8c493138d04a653d8002809b0db42e38537100e10ba015c04d03621b34026859d034e06bc2bc81b115fe0bbc5a183ad085e1b2c48785a50f7e168c01586a9065e18241ed878c80570bbc0158129183a0f842a98d4f1ccd04a60948c7f0736399c2a9402b85de07f41188eab0c1200ac63f8c1c8363013457f81af036201342ce81d303a215e44dc81e1130606dc735436785da0a0e527871e83c300041778aa314da302c20d828303c106de0db800b121e000455a41b7898a06da1acc4d50ab906de16e8a0701c906c60d381af009a167420e40e5818e118c072418f857a1a8c0db413393761a8c487404d8ad201344d48593136d014e26984df16c101360e981d10af206bc0d381cf0a7a014c1de83c9009a1a3c4db859f07e6254409982050bf61e2a099c9b7000621e417785790342154c2d580af06ae26141b38e26809b14f44de8053009a26fc351891103a607440d781a7039e26dc2cf83f3026626140c784f108ca0e9c71380c713a9063e4de80010d4619ac4884133937e1a8c212813310f1014e4db8053009a0d62029c04d03a607440d781cf00a626144db859f0af2069c29e83f312a2063c5b089bf0d4624440d8841512a215e41b58eab06ae069c29e83f30152389c1b3865d13790d9e23180c7081e193c64a41b1937e197c2bc81a70b8e14c41bb8879015e389c0638598831f0bbc1b386c70aa5014e0d789b70b3e014c4a8404d835e15e40d3857b05de063c4db859f12a201341d681b1130a0f8e0058de0845712dc001418f835e15ec0d3857905de0eb40c7804d0b4e08ac07e892300160d4636d8850831f1dcc2d34075831e000a026c5690099005600a83c100ea0d42026c1af0af2069c2bd82ef085e26dc488859f12a20f8c429804d05fa26f41d3c2ed149e377a17ec6cf136d01362d287950b46127c17e812916c210041d3806d09fa0132094c68709f204a21f1c1a70af614f40d789b70b3e0fcc3328951122215e4177842f0b4a168c1d6837703a60744063846707c616644c243e38c32124c21a82fd07c62d82233c1a70af614f40d789b70b3e0fcc063866512a215e417783ad06ee119c2d08af9130a393453645a1834e15ec29e81af136e167c1f98467018e074c0e887508af715ec2c98569136d16662318e508af726a42b4c5790cd91466005884c883b16846348b4e87bf14e41aa40258cce0aa406e828905da19b433785790ade26444a38383008e009431c863d0cfe1a0c143841d02ea19f41ef8a4908b60aa4394872b0e6227cc4f18a5513a21da433b8be7092a25ea1efc1d903ba069c121853717ea0cf2012c94708b60bb429e869b11821a642628433004a12941ad84d30a3210ac6d083450efe17b4121873317860772097ce491b7604bc40b43af8d6e21f21d3c3df075e15a41d3455d8aba137c517455d9856138c5b445578a5a1712172c44f05ca1ac2011c0230dc5143e26e8d0109f628241cc851a87fb136c56740c986b6197c2cc873f0ec61c945688b5307fa0322209c59908ee0d6c4f18a550e76104c21444ff877e0f240f588cb05e613aa27ac66106f21e043d687371cc5072e1fb851e81470c5c11f86a9025a14141e4853b199e296c14c80a301b104b618b8073025a072c62a44e9835e198c4f987ad141a280c29785fc8987011c2c8847716a6225c1cb42e589fa1c6a16fc5d50bbe0b94001426f85be1ac2107c75d0c3904a602f88b681df0c44077812881c70bb40a8833e801b0adc439820f10f2003443d85dd01c601fc22e860d10ce21bc40583790b6a21b422f8cec81c70adc107800d0d9e21ea006c879065a367c5e38811004a003455f869f0d3221f473d86c309bd00360e7826f106618341968bc710e61754006807f08ba038c433886f10ba11dc063850e801b0cb45e3800d1c921b0c43e400d9b3e20441f1869309d60b1c1968bc711822ad40e7826f04b629d407786bb047200340908b3516d20554269447b8baa177c34c82f1000508361bc857b0a4e0d6c27a820c841f083c20fc6c910f5083e1968bc7039e083c42e8325037e1f444f982690cb21af443e867d1b3e0dbc55f88c11022107c23d833d05fe102c1488153011a069c2758a45058d11ee12d871b058e13ac0a1441f867e0d1418d871a864b0ab41378832841f0cb40e78bc7041d0a16185802103e50a062408a0880430b84010424f8b16130a0f6c6230c4a07b42ae4133816e04ca0f5c67f0ffd063635686af06361412050c63906da1a6446085f880c7093c140400f890e13ec16b805f0815000e001847b1179000e74884ff10b6000c0508063114a0bb400784d909d222b433f86990daa))) (q (q (ReplayFast.packedGroup 6 0x55411380c30df202041bd875b0ebe1b84374804118bd020611380c300621ccc37c858b055612c403283310069019604282cc806b019412a401f814a007c23c819f02e600d407e800109ba06d448c86bd086a06c44cb86431b1a02020dac4dd0906026419186bd123500d6052801f08f211fc0cf8173035e162c1558659132a254c4c38369086a120c20c84db185600d40da87b50ac60e2c1bb8322836b14cc3a38733052a037c0ed81d9049a05d46e88002806b099c283838a803f067c05281af0b160aac32c81b5127220ac4ca801f0cd207441c58627141e106424084fb0f6a114c3a38b26803f0aac2c580a5035e080c0ce8173039e199c3e887d913e61eb401a87690956280c1c480470c2a1f34292852d018612c402e824702ea187400184e90eba006400f837f07f224cc2a9815709521bba0dac2ab0b1602940d78203033a05cc0e786590cce06d40e887d10f5a00d473284ab071218543e6852500ba091c0ba8933003213a20e8c03901f900d6155858b035e067432c89f30f5a364473284ab0ac6280c297803502aa0dec0618247041d06d626e81d1049e10d424989c70906190c35e81b5132d093e04c894706460eea0e8c001035e0aac30a824d04a2000c2ec8d46833f05cc14481d1033e0e2404c89910832120468541d18b1606bc052817303a2080c1558659049e24e44158987001600e432589130fa2039c4f987ad0a5e36442af856305fe0554121887b02960bac1a0424f814a05cc0e8824f040605cc05281af0b160aac0e786590cce260c4a7893100ba00e432587cd0fa2039c0ba89f30f5a14945018551096213b2127c173000214f4052858b055619644c18991001600e43258487121e1f444f987ad001e2d344dd84f7049e04e41fa88f28407162c15586590e521bd43d687d7141e19a20e8c47f08f2260c0cfc9b909ba067a0dec4db1855067e4c88483129d05ce052858b055619640cf87d1007203f40cf87d103a202940de820302e611b44d387a1132226e429386490b1613741f3835714d614fc0bf85d51622000a0cfc0a503a21eb40de819f095505ce0d7858b0556196401c86690c4e37fc3248a0f12fe1ed410c84dd0e8e26340168ac50902339c18381730a1e26b2101c1bd0b160aac32c8203069a00e41878dff12fe1b6435f8297921626b41b78abf09ae04e2101c1bd0fa21eb45ae89a6837b1b5436b81af0b160aac32c82030c92149c5ae8caf01ce1ed410c800308b611fc23c87470e6636440de819d0d7a0a5c49c8953130e2654489838b0832003c27d881308a602f41dc429788f211fc22d8297120e245447f850f12090a5e379847905e2205c4bd8989001e315a101c1af0b160aac32c89ab1216080c25587ad0fa200e44bf84dd0432263420c848107ce0bb417187ea84331eb43e887b50e8e1964063846d052a189c3344203835e162c15586590c66080c35e8563196626b424787b505fe1d1c16b8295018e2632101c6230b160aac32c866706ee080c4f987d1007219a44bf835f08da0c8c4c6420386ee14bc319881b125206bc2c582ab0cb2199c6c88295018e263410181550dea1f5c01c897f06460d7a101c1af055633bc17f8243049a000c178820283a3074405242038682052c43941e189b60cbc00741d18c8e1b24366819f01ce243c5a1847901fa11b423f86cb0d9226444a7800f07fa0cba0cfc527134d055630a801b199502960aa883d0242029442a415581962154090c6c910a1039e15584f28197032c0e08ab48197039c429866f0866032a073c29f10a1032e0e082ed11822ad4047866d03a2032c2bb84ff0bee3712065c2ed03a20844337808f033e1294336885108b60704423884d02aa1fb428181210602142c07383c914f6032c2ad808704050486306883503820bb434c85d5156a023c0f08e350d76000c0bf812083a30744428419f8cda21442b785af109a055629e82ed011e055441a8e3f054635520aac66d108e194429e80d71072070417686990baa2ad404781cf153a395c0aa81751aae1e843d6829716ba215c2ff85f703190556423866d0a7a073c54e8e571092103c337845b0ca2035c41c81c1156a023c0f082ed050e09d4608842d06021dd42fb87ad052e215a090c6511992210472b856f1092355c2078a60819729ec33680d703822ad425980cb0d320f24047819f04321f9419e834518fe04841c2838702aa1ab459a4301956a230427542a38472142a14fc6d5011d07060e0885083a3215c361808e8383023c33e8d5481af023c06b885303a20704428866f0cda355414cc67d15360c5c533856b05320a7c13e844d17f1070642881c1107907460e8884d0e3a11ac0f5837283a3035c429866f0cda2144720853d153a12340e881fb84e20a1c74d83a283a3309c0e0c6db011d04de36a885080430c2c34181fb0afe00843e5819f0a1a0f7a06bc0a5107a0bb441e80d70f36215a06bc6bf011d029636c808f8e3a023c24781d0811f023c42986bd10a1008e0e08022811f023c00183bd107a3a7c42b822505ee39242f6836a811f023c2da8846811f023c4598840811f10941de883d1d3e123c42b88510712023c1d38d1905c220d441d859f007602640528839127e09a418082a31092122427d82d7026e115c09580d68547117c1bc82a3095a32ca052c03b074e0be41de883d1d3e) (ReplayFast.packedGroup 6 0x11c5538aff0fb21da43e98a5513c61ccc3e889f30016243c17586cb029613ec0a6835d14a20e5c26281ca829b002c48784fb029a039c44c80470cb20ad423c8931104605ac03d840b0d660b5c1a085a5065e090c13183cd1ca6057c102818706b615120b5c6f105fe044c1a080330a950536134816f11e5003e005890f0cb2039c44c82b508f224c44118389007a2644365800e807b1f6c37c87d10f02031c3458af904d609b41be875b01ca0104370402b8d42002c48788770cb2039c44c82b508f2192c5a580390d96253c2bc8b4f00560bbc0078991018e05ac1188553029a00f41f0877504d20cbc08a8b6482d70bbc005890f05d60a2407388c51cce1fec3c48747052a0a3c13482ff1b9a23ca0a6c5470aa5003e27d84870702328c0074145863a1b8a095c7ed05c9040e120853a81e72ad417685f70601039e43b80af10a2039c17582ba81d30bcc06f8c21019d039e487800b0205037e3408da881b700046eb40cf85e61e5c34c867f0d02307204bc1f90005018e031814c80d30874001403f8c06007a018c10710c1007e00f8031007e122c2c582ab0cb201a427d80df019e2d743da874701b609a440982d70d5a0bfc1208d9d028202f403684570132025c00782bf11bd036e27d81af01b62b1431d82ff05ad033e018803f00d213ec00f848b035e162c155865901ce09a406d863b05ae033c58f40e781be00c401f806909f6007c24582ab10260b5c35682ff048205040368097019e367405e845308ae238431f8099073e0e64007854f1215033e018801f007e122c03484fb05ae1ab412081410a3a01b41ec81af0b160aac0e786590cce1d0c4f987b10fa2283c25585630cd214941bb832308ae145459180fd019e327423a80790b8e101402e86fd1295025e018801f007e122c03484fb01be204c16b86ad0482050403682ff035e162c155865905120cb436b80e70e8627cc3d887d10ac60ddc191845701fa033c193826f129e283c04b40e789f6367405e845701320afc47940db88a6114405e83770ba10296167867904d206bc562873f0e861d243f186f505721a44104820703a901a603480a50d7a1b0448740a5962e01a600f82ab00d227cc3e88cf880d300c400f866700d202941d986bd03060d7a052c9a706ce01da034c2ab035e007c5ae87b50e66036c0348077091e1a0c26088f280d30aac0d7801f16ba1ed439980db0062054401f848b014a147403b84d300d1036e333822107661af400182ed03650296018803f09ee007c155806900ef2d0c4dc406982a2038c176869905fe0d142ea8c21048632aa01fc0a50dae007c018803f02a20514430403f836a029435e819f091e05cc36b8031003e06bc2c582ab0cb20a2407381e103b600fc034891500ee03cc24b849f120a228c47f407781b604ac0b5406982e6162c0d782ab01ce07840ed803f036a067c00f81cf051201a403b80f301b604ac1a1833f05e210f203bc0a50d7a00c400f81af0b160aac32c8497093e03a4451895480d305cc2c581af0556039c0f081db007e06d40cf8031003e073c144806901b603cc24b80e900ee0dba073c1b5033e05cc05286bd0dae00c400f81af0b160aac0e78289120e265c10781db007e01a406d80f308b6125c073864b12f501a603481b105e20992073c0a50dae241c0cf8031003e06bc2c582ab0cb2039c33487d113e6080c677420f803e00c405286d7120e067c2c582ab0e5227cc3d6855f04070bfc07141e1835e162c15586590e52080c4f987ad0ac610ec50141b58152007a0cfc0a50d7a1b5c06f8031003e073c14489131382067c0d881b50152036a0dac6590556162c0d7801f0062037c4ca81b5014a1b5c489815102e603cc059803f130e076c2308202836b125c24f89871146254a0d8c073063610f4227419f803e00c405286d701be244c0a886bd0ab627020b9c0a50d7a1b5c06f8031003e090c126800302e6244c4e081510ab505ce001848f033e05cc48a419f82a20bc41a2417385ee089434d84d30dd904fe0018995131a241c1f880011559037e36480a59cc2007a040c5eb0be63072018c03108e22acc00f40318db200c43658bc7186500c636580310daa243a018c0310fa21eb405289f30556162c2af82ff003e199c0548a4f1cba020419940a580621f443d68b5d1cd2007a040c67d05da0cfc19e8795027e0f2c6094031803e162c15586590d9619a432586490db21b5435f803113560a5c4bf403180620d9c48740318c9639f200fc1af0b160aac32c8289014a05cc018801f08fa080c040834d0d9607443138a0f0db21b543da87b30df21d1c3b487f9158a0a5406f89b91322243c4a7848305da07ac03840df818606bc0238615044e037c2588349068e0e4a06fcba10069020615587d10f5a06bc2c589f31406029432c8e650062007c23e85630fb63644255852f0abe1b540404031835e162c1558659018e11b410c8a03141e276a00fc173014a162c1558659003e1b240188b4300721b344c1890f01be026415281e10905037e19189908063029400f86c902e606bc2c582ab0cb21f443ed89f30f5a1ccc6c88a031cca12ac2b1855f006202f4292852f06ee020423f80df06f607643ad81750dc205f4001819f036a0da468a81b0836b10c448c41b186d210d43d18c1c833f11e44c140818556162c0d787330062)) (q (ReplayFast.packedGroup 6 0x19fc096869881070d6c2614037833e1542014c425001e26dc4dc80e7113200a44dd801d1cc22144005890f05da288c337879b06de175446b82a9010602fc01b81e301be05644d382430b8e19440bf818d0d5a2844225844501d609d40d540838016020c48740bf9c92247c34c84eb043a12cc5a2803b04f61ab2014c9b910ee35c443b8e47084a003c4db866d0d4204cc3378877019e235c073889901d200dc4d3817f05da037c0558275050e058c0b480290c76108c2238cc31b4d00a6212800f136e1a8409982ed04ea0a1c0b4866f01ce22641548473134e19443228a190cea23cc1348307005229742b7894f008e186c5b380bf01860322067c2ed0156033c13880af0cde2ee4723816702c605a42808313062a0a746cb814708920d1432280890d2603fa001c0db000506c610281b08043008400140498092000a10fc205086d087610282c681430814050421b904a000a10cc2390005085e3c78002842708ec001420f842e000a0d9c1b30005082e10f80028413081421e4207840a082a101c4e5000507fe401800283f32e3400141e1840a0b9a0efc6bb0005076612e8002839708140ff41c7840a27b20dac2050425069619a800282af055c00141a19ae6000a0cbc1970005067e52c8002832708141864187840a09820c1c573000505f62ad800282ef1c0c0014173840a30620b7c971000505ae2ac800282cb2dcc001415f840a2b220aecadb00050556522800280b7016c001414f84ae000a0a6c2050bf504ee10d8002825b17b4001411d8bd6000a089c2050bf103b612d800281cb08140d240a5840a098a042c5f3000502062fa800280cb064c001403d9372001400b86b9137500de1758e8a802f260c4dc80050996003c4db803d0cde19b41ea845b002e269c01b800300ca0b24167821111e900de17480368053039c44c82a9134e2a742468991081e031c3004017800a003c4c18d4b136e19b42d7894f007602640738899010a235c0d786630af219bc22d84cb0c9e24c41088283149e23d4428872f04d20aa40238b77017a27a405280030e060684040864104ee15540148016814b0aa405284b105fe1cc419f89d10262295a042c66d0af219bc22d83d50996039c1388317185a31540d380bd023e0b24174800300ca269c01d85af047e253c096844d13220f4425d40658af2039c44c87151a1a15bc4a7403d921e21dc4c1800b1ae1001600789b71306001446b864f01ce2264337845d08b6128424e899110a2253c20780c70552011c2f38af4800b003c4db89830dee2144005890f1a96003c4db866f094209c4336845d01ce2ee40138bd702c6005c72383a3013603b40e3829b13da0c54002403593c62954216863117bd003e73589830016243c00789b905da00f40428065006a269a032c0e71132002c48789311046019446b80410105019629380e711320ad432a858b00721f4c52a800b121e0bb4325857f02ea0192042c0e711320ad44c1803d0caa162c01c87d314aa1f444f9800b121e003c4dc82ed0c96199c33e8683003a000433f868111e6269c60e81df0a4e235c2bf81750a82175419983ec810703a443b40658a82175434c403d9306003c4dc800b121e0bb401a8aaf01ce22645a78983134e11e415a800f1372019446b865900721f4c39d8a5513c61f6c39986f90fa227cc005890f05da192c498882302ba09d429c8a7b050e000c0ba816302ca31d458c8361008600f404188f315a230bc2db813b098e218a041c683058100f60738899056a2d3c03288d70cb200e43ed873300861f443c087d313c611e452a89a71756253c3fd8823126200f44c885370e7627cc005890f05da0bfc12086f118ee20a404240438086308a032c00b121e0bb40738899056a11e406e82710afe1e6c0ba89bb0ca6019404185390322058c4168167134e0c4c0428b4f0071021607388990fa6278c52a8bab129e0e0429b860f0b9e337a041c02701ce005c0d2809f029d0196005890f05da00de5c68aae8037071c3df400f9306003c46b801b10ee002c48782eb0b622d0a00dc9830016243c0738899056a162c32a80390fa6295400d8e09134e352c01aca4f155d006e001800f11ae260c005890f05ea21da007c9830016039c44c82b508f224c44118659001e162c0d7801f00721f443ed89f30df21ccc020801b008e18541148065006a030c0898d9c8037208c49880e71132010415a8659035e162c01c87d113e636443ed87330df21eb400f8479006e2b14677828f04d6158406380c306f605543ad822900361b8201bc8231262039c44c8041056a19640d7858b00721f444f987db0e661be43d68781003e11e411680770186006c01b804318be076a00dc00b1c72006c042803480ef06bc6c8829504d601dc63786e080830ad432c81af0b1600e43e889f31b221f6c39986f90f5a1e0400f84790c9600ac07281d9010631b402080371b3a0a54656807681cb06bc6c8817d02ee1b843ad80e519de0a3c2b080c706f503960bb81af1b2205f4370822d00ee0a5406185fd0496124203bc22d0e9e1d6c005863304d215841bd880d0d4e0474184402b835e011c3e684b10c2a27dc0be8d9d0496091437281130c39003e34780771306039c44c82b500561f6c37c800f129e011c0a680e5132105364c1847901ce226415a802b0fb61be443b800f129e) (ReplayFast.packedGroup 6 0x21dc439801110f200fc42c800d10be018c14286831066217415681bf0fa6295403f801110f211ec0ad407f90be05d46c9403f90e6149c00888790afa192c3f7807f10ba06bc155803f195e06fc43e87d10fb61f4c3d6873313c6295470d80a302f207f41b785d5010204b4262876d16d20d2c26984710859028e00f82ab05f6056a03fc01110f21af40e9887c802321dc051887d0d860042015c04705522a9c01540118dee004443d8667014621f4351886108ba035403f88590cda19bc24e8a9d01a2036a051c0d5002221ec03f88590cda19bc05185b5093a1284244886d153a20cc06d800b01a22182051c01110f619bc35080d50146219c2518499106621b400580d8814719bc22d887700fe216406a85870cce0e241fd80ef10da126c516883310de028c06d804710c2042c12882af1ca903be008887b01aa1a84212856701b303cc43040d5802221ec06a886d01b2007443e8877003603bc37b80bf0db62f1a077c87700fe216401d8873003605fc06a886d002221ec336856f10ce2e4c3d58733049a036443e866f1066002c5cf886105520a6403040d9807621cc06a886d0ca2004443d866d0ade219c2bc866f08b601fc42c88770cce1a8c430801b178e09340bf85df0d86117437b886f1066081c023871910b9035651685b50076004443d88770036035443e848f0db621845e38abf123e04bc2d1811281ab07bc2da401181aa21cc01d80d510e6006c03f885910ee1b4436786b710c221f4336845d036219bc37b85b50b5e036c19b8c2d062e0364078801081ab0354433866f002e127206ac07f01aa14f41c48b0e81ab01fc42c801b02fe21dc2c9824d0cda15bc43380d51066011c07781d719b6239c0d388610552018461683ae81df01fc42c887700361cac52a83650d9e05c206ac8770d9e1bda051c83300fe216436280a301a901fe306807f10c2199c351887d01f620cc0598d1910e601fc43080ef0cce1a8c43e80fb106621b40958a9110cd04ae328887707f61b3c237887b15d2083443740ef80fe218433386a310fa03ec37b883280ff183468c887310ee003442f80ef02d204ac03f886710ee177c2da886d0eda1e843d686df08ba21ba0b4c0ed042504ae68c887310ee03bc03f88670b22003442f887d0d120c44172812b05ae16d43d7823510de21b410985df073503be68c8877001a217c0b4887b05b607bc077887c82d31b3c43b415d9c7621820acc8dd113e2e9c4aa413f81762272094c2cf0035041e6c981c7197d03e642a800b130d0046008827d084d005e35c86cf0d1e26ec00b86cf1af9035618b8a790975034e07388988193196415680f881531a6c46081eb09a62e6200dc0a918a607e400d8c111bd202a462981f91ada006e069801b019203f435c86c30051034e06980a90cda314c0fc80d50aee206206ac01b019202a462981f90cda041c06980d5153a085c094413185fe2de206ac5af1031034e069801b019203f40548c5303f204c408380d48263131426582d11869034e0548c5303f2032400d80d302fa04c40f1813d02d504c606e866f094a034c336856f01e604a601e86cf186903ce24780f2820f02a410c817a81ab02a472b8c5303f232240c480c901fa006c576877f0df202a43378c53008e173408382a91376035403041078152314c0fc80c901fa2b84098817d01a502a606480fd020e218406480fd0016041c41986670d46006c05486d310f502a660681b3015202c4064801b181a04a448f8e49078a13aa099c36314c903265c184250192314c742820e819303246a340bb91b602ec42a40db90ce1b1441940c980361b4c33386a300361b6c4dc8c0d091e1a6c34c812d00e1030e00580fc817726545d3895280ab0ffc382402586b6011c23b864f0e561cc44f18a5508261cec4e88c5d182e31ac2668aa70edd006e33784a10b6a006c07e8107004a20ca018c5191215009600588608037006c629821b02f9006e33784950942127400d80c308ba036c29e866d00aa032405d8031109222444ca8a9d004902ee061849d0192314c0fc895301d202ec3cf816f09a6137c1e040bb818603a4250849501560f4c05d40c981921254067c6b70009032645980ce803719bc22e8495093a128400d88cf0062231a00dc0c318a611740d2801a8187032406140db8192036c061c915018634f448940db9166117406780550266263444a894b0dee16d406d866e8267033c629845d0192000c0bb863d0b6a19bc01e84a1026600c435b8c1a82671adc09f403181fa032401880cf01b6062402acc5300ca21a407683450f7e015411e81e681d319fc0ef40bb98a605bc0ae8ab5017602040968c6281b7314c0fc8d6d0912073c00d845b0cce011c06d827311ea03fc03040db98a60a1c0ba817701fa19b42bc80e9174e234c29380da81d319b42bc8c53050e009c0ba8177008e073c0fc877308b603f433380e903b20d1447a83cf01fe234c3ee80db013e149432285370b9e322a07fc2a9018e28aa074c66d0af2314c143817502ee1dcc07e814b0f7e053c19e823d048214dc292887301b719441ad85c28037314c0fc801a819f03240bd8915113e25542da866f08ba314c4c4845b0942265c0fc8857019e006e13881830746006c5eb40cf808e103c46e85e70552031c34e40c98cce16d433784a10579030e606886507d6)))) (q (q (q (ReplayFast.packedGroup 6 0x243a02ac33b07221f9c3bc87e10f5a1e04327890f11fe11dc2c286b70cde12244838821081e0de41e18441080e046c017400980aa193c0e781870156037448788fb0d6e0cec47f812f008e00ec10280e10cde09c45dc8489120e20841d18bd7081e00240e1805704b20414084810d0cf21a4426680c50ec2042c1fb80950a3e071403c40c586f21e043d684070189015606e890f0e521cc43c087ad0ed21adc19d88ff025e11dc023803b021e081c2ff80cd003a063c46f861702c20e5c1ae8054819b13bc0578e63120d015648786b70e521eb406e88fb067600ec47f812f0132043c23b8047040e17fc3028055120e122405784510c76007202ac7310ed21ca408580550199081e22e890710423352102c047071204bc06e81db0076043e0d381af118609c40e6829d0cde12245ea40778cc601da006c10f00190806270800c80b7016c006410982120032082c10500190436086800c828f051c00641fd89ce00320fac2d9001907ce179800c81ef03dc00641f18d420ca20f7c6a10655078e350860e83c31a84284401d8d5a00720efc6b100390766357801c83a71acc00e41c589fa00720dfc5a3003906e618f801c83670c8400e41b1863600720d5c319003906962d2801c83470c4400e419f862e00720ccc6ab00390656343801c83271a1400e418f8d120072015c477005500961548024818b198406241859bda0612017cc090329001e0178006831b199434541158016045201ac6510069062616d81e08307194467d417d88d6087a0bdc2890bcd032623680c88153000405440cd8cc20332026c5e9009905b6330881e828b05b45a440758cf6051201bc075006d05e6316828c82ef0ad4187417581ce1cba034c06500d105ce17781a282e3115410541598cfe05620b7c4d3120505a616a81b882b7039c6bb40e195aa0382045c08b07b9038646180e1055a24420acc5e91c1d055627c801c823f09c465e811f053502de1f0814c815f13ec00e4031865a003405b80af006104e609c8698816f02dc4bf414b9c2237d2034cc5301da01a20a2c5db03e904f609e800c825f243c2cf88fe825b08dc2e9412b859e23d2083c4d50019040626c800c81f70d6400640f382aa03b4566806881e3027c62b40ef8a3610041a9888681d7027c07e40df81f2244a06dc2d5067d035629485db0a8103062be86550c92239205fc4e3001902e626984df1b4102ae1248173121d02263518910808b1b2c44e4021813e223c06986670042221436d80c08043027c00d80b900420074337866d008a22742478abf123e0dbc3cd8089017e037c60085e90b92171c0c686ad088a395c3528ceb153a09d4075408989a614445a08c00808b199c05c8021003a084447a866f08b6027c447801b01aa034c16786790d9e1174448840f001a02ac022814b067e102c04480930eaa1314162402181a6008435b889c80431a840088021013e02e45de8a4f01a6006c361845d05a61604271814b0cfe1a7c28f83db0225008606d802101b2385a010c0db0042006a06dc0b9050e09dc3dc80b5816a003206cc0ab0019035606985d50bc2177c44e865d112903361bc881e817302e46e340c19136002c37b883481730204442800b0b810206175800c807f02041f6401d807e00741ba40a385f2003200ec00d0c4200fc333801d06661602031c14b001900fe58589bf01ba018c05189ad031e05ec48a845d0cde19b401d8997093a0564068803f1381028e03189bf003605ec44f89bb02fe117433785b5132e12744c482a112a9018e06e8063031e245204fc0b70019018e4df801b02f6227c4dd800d05d607c44d6817f0bbe02dc4c48063002e2702031c68f05a204042628cc912a900fe0bd80170cde19b437b845d093a003417581f11b2e248454e81c4802302bc006c01110f221dc20f803f10fa00344368877002221e406c832d178e19f4303403f80222adc43c4021804e0392006c063007e027c42e800d05c200840358861001620cc527879c804300fc04f885d001a1094051886103e60082051c09f10ba00340058e9f10661d6443e402185c20c2c01080cd020d027e43b80b9013e004443c865901aa06fc3e98a5513c61f444f9800d0d061a3c01f864b084a0b84139802d05be230405184c509d611c464984b509662cb443382ff05ba10b443786350702279205cc00d007e21cc1778a1905c21a0c01681eb118212d45b4409f801a0adc42c80b9001a00fc43082db10b21a0c15b82731b26367c7548199013e0274060819281ab004443c80d510ba0a9c155832510c10356006801110f2035442c82b1056a2184419830b019903560068279007e0a140a28861051621f2006c00d002221e455d8bc680cf19ec454400d90ee0354430885f001a019a035c2ef000215fc2df809f0401019e0088ab910f1003633e8a230d3621dc2ea803f0cfa1fb4347801110f2192c06d84d30aba07ac2e38805025a2024439800d103a217417f831b0b1e21644378b2b04d20aac0338461019206fc433806b1065036e00886d510f102e600580b8807f00fc06cc86101ab004455d887881730b8405c40a390f60b8401686991182134c2ae81eb1cfd01fe200852280d71f4c4f187d10f0201ac03c403f807e018e43d8011157a21e201fc03f00020cb40088879178e11ac0f588c110ee2da436a84d2807f) (ReplayFast.packedGroup 6 0x182003c0dd000a00c407e8021113600444298025035a26dc07e899308c6103c06382a9137a17940bf8827126a19441968593195e036c47a80c50cf2045c1818305005e03542a183610eaa001c26487170dde1bd4021402f84d2118c20786650ca21e843d4878100ce1df4017880c81b702040c781a304e607a40c1815f0a720252012c2a9006226f42f2817f104e24d44a88af7008e00940ee824d136d008607e808100c60084008845d007a036c19f817f0cde177c12688f505fe127407b808f12a6052e15481f681ef09342ef817f059e03dc15481f7022e251a07bc8490542210206ec09f000a314c06e801b030e236206ec217000a006c07e80f711ea09a406e81ad029626da0d6c0af00c6121c02f806d0a3a040c200810703be053e0c98b608297006c44d80310b2626f42ee8217000a03f407b88f504d2037405784390552209c49a8c5300c62544023802502960d040ef81d3048605ac0a78195032617fc29d81db02222d840d682010106147c3b283e8829700140d8816b0199037644d814b000a018c0188993042203744db421198a6018c10882ff068205ac0e281df032a064c5b082010802147a108c2a9022a1cb207bc1a301ed03762c9899308c603744a884a7008e0d6c11787830ec620341cb84ef0421085e00d8de08027110422184af082e004a03cc48f03be07640e28078842703f4005808f0da2214203cc49f034a06fc0a0807900a60b2a108c3f700d9083e010889a81f30044047400581f2004400286cd014e023a07cc0f9041a244a07cc3b1000b0044102820d000a027c07c4005840a03ac21286d10009023e0478854830b195c2cb86490182305c0c2420d891e082e05f820781461a6a02bc19300ad0816004891083e306940a040db80c6068c06d41e9834610fa0f2c1c502d504e65b68138839b17242e387568307068c0ec417b8206077a0b1c1a303bd00fe05f84bc806305ec0c189ab0062242c0b1816f05da03a401f8dc282f7060c4d580311216058c17681cd0d3600b434f867f02261ddc0bd41cd830626ac0b180be8387123c0dec0bf15690626341802d03120fd20b1c16313521b544d341bb98a6018c1a041b9831e077a028c27300a103de040827300a203dc0b58079028e0d020d9c19d04a606a436e4199855a196423680c70cd227ec14a4187833e047a0c1c163030626a20a9c15319c1060e36489a682c7006c0c1819908ba0044337866d093a2a740c38163177220b401381c70f91058e0c38031121606640b189ab0036060c44a89a7002221342da897f0cde11744c688d305521adc0d9833d067e082428b83cb03a506d60318081067d06ce17f81a311de0b3c08b419982c6005c4d541838062242c0408182830f00c4040890a8307294c40c4167803a19bc3228445076d058e018890b05da058c0b781670d3600b434f867f1b860f6c0bdc3e500c603d606c851f01ea00320b3c0bf02c700c448582ed134e006c361848f0cde2ad434c88c1043a370c2e485c7003a07640d883b7088a191413a881881ef063c0d980f680a3063c0dc805081ef088c07b82c282b702bc0ef414989a206f209acd3902b626a42c88950825f06fc0c9812d0a6d04961778231029a06fc0c983a9021e0e0a03ec047056a079403e88e6812f067c040811e80a3025c1604023913a254c4d5812500a20bbc44e89530b661cd44ca8657025621542368571130e037c01188db055a031c0e887d10f022be41bb83ac8257166c4a9859d113a163c4d5858305de15e4095819b0aa607a41ce83ac8257160c2ce8125913a06ec61a411b9bfe254c4d589870b2a11d41ad81490fa619a4314862b0305043e057801c821b02bc140410b84d20322084cc5708ea2102082c89d003e236a081c1b1035601e2072c0b5078d03860cf81de819b018c0408344818b04ac4de40ab8a722ce2053c00b01d5026e20c8481015e114a02dc05b001900260048d48812b191405382c280af0db40df801d0a6e02bc1c14055939604d2004c09500aa015c0048391178e026c07080c5121e006c48585df00120e443068885036a02ac0fb409b922600246fe890f105a1b3c22e405780120e4400d8dfd121e015c1388bb9019a242c04d8a530a72059c0b1882d110a07343a9859311fe11dc023836506b61ea43b4877d0726289c1bb840d0a6e16fc120819919a607c204dc02701ca1f5404d8124819b015c5dc819100a9015e02b801b110a02540da8009121e0e44070801b0156242c2ef81f7018b212c47f40958076002604a8009110a015e5298055816a356a004c0950722015c23980090712006c6fe890f11f620040e780ab0b0e031448381fb118603840d780c700ee075402a81b480ef06bc394873113e61e043d689d1051e01dc50140c59cae002204ac057121e028c1d540579166002602b80c500120252062c05500ad02a600e810303bd015605483a48013015c05481cf00ae23fc1c8801b1bfa243c48985e108ba241c0bd88c30746293c0c882c900aa0022054c001178e11ac46081eb02022e6204acd191109015e02b839111fe11dc00d890f1216177c1ad876d0c261ea4483877d08ba10ac36784c512262f1c168405791fe006c02b890b012a19ba02bcd1900ad025648785df0eda1e843d686df0d862fa202bc90f00ae1adc3368913153a2f1c05440578d86)) (q (ReplayFast.packedGroup 6 0x17a013c007000a1adc4c2808d000a1a8c10289bd00ea021c0e785bd05da024446c8bb9023e071c01380590b5a1f7a048c007049a00c40468951000a1b0c0bf81cf0d4608142ef82890122052c4294091812206240714075806202344a8898506b6001c09a8935000a1a8c10285df0c06149c3b687a10f521e943d6877d0f86196c6a986c3034e021c1268b070c3e23641fc838d074223d403a8a27085610442674059800a0164120867f03c50246176815101c60d14104823303dd0236003808d0d6e0012046c07d11660014351820500fa018c4de81f3017e00fc103802d0e7a100402fc3e500bd021e00286a3006a081203ec0070d86001201ac081014e083a003c045006a00140188e9f121e001c33380d301ce003c4dc84dd0c6e0bb40b7817d156a0acc60e869f0a42116c2408497038223cc2ea80ad129e16f44c88383056a175c02387f701fe235a003c035000a3a7c48789b9136e117401a80e702de0bb40028063017e033455a82090cfe07840034035806a0116347809f007900d601480ea800b001401a86cb008900d601a80450d9e0012036c195029d00d601a801b136d011601a8005008a26e400d86d5137901a60588c5303f238c2032c06501da314c10183450346040c0b88087011a01a42e580f2808b00d40028045091e1b5403e4045891e01b401a801b0089020e1b681bf085d01c625980a8809b0bfc0488102808b314c0748a7d0d3500d600280710daa01c400286cf01d600d40368081030e0184008804500e2093401885df02fe01344a9814b10a9013601a806d0102061c0308011008a01c412680310bbe05fc0e7809b000a123c4ec80a10196016455a821d0552076400e81f703622544282866f02ce112c05e8275042a14da01ac06d013600d4212870d07de2e8c4de403580da0204008809b030e03f40308035109626f201ac06d008a01c412680310b26177c0bf81cf0136001424789d9156a032c4608059043a131423982a90226076400e81b10a0a1d4c02681a703aa00d43954071800a020c36580830cce01140e7809b00da00144dc800f091e276455a82ed16da0164038818703b200740d881ab0a0a106402680ab0391020e018804502fe026c036801110a2020c347864d0bca26dc01e866f0cda1c34516845b0af2253c4c88047010202f40c382430e32235a041c06d000a26e424789d905da01640ec801d043a26dc01481b10cde03f42428504808b02cc00280c101060112060c0c900d902ce06a806c814f294c5ca4083800a0304041409b800a026c05386cb0daa26e2053c031000a01b4008809b01aa073c059824d0102061c03081af01b60aa46578bf30ca226f40538986816702cc01e40db802e215206ac20f0193020405e825f0e36040c09e833e817b020419e80bd0689026e008806d000a00c424789d90baa026c324865501922a7c52a87d302ee04da064c0050136030636a80d2817b051c081409b80da0bb40c3848f0022001401880cb0136020a059c9b7014f19b433784991539026e55a868f03fa03f4328802900c20aa46574083891e01b410782ed118227640898d9f01b2039203fc18f034607d40c181df067e0cf409183ca80db0014036807f0daa029c487407f840a029c036c06d000a01fc247868f040e07f401480fc80ff0e4436d800480fb303434c869b02023082036c06d014e01f2036c06d154202cc036407d874a0012036c005074a1b4c033c01101bd004e0a98103091e0cfc00981d30a261a6a02fc0bf01e9016634c88c10b8e044a003c0bf007e147c3bb8112800b00140e18006805f1c2402d4013867e0cf40a183ca800f001c0da8004800f001c00281b10e360332003c0db13720014003807f01b600bc018801300be03840ca819300ce30ac0cf81d30bfe22740bf82b50b2e192412685df018206943df805900da265432b85e3194101b601885df049a165c036848709021f044a9898714aa0d92033cc2b08f2019c26d898680bf227446d865900be074c2ff8105137201440d2824d03be1efc03e819512a630ac20080fb0a3d00be009807f000e036c44e8031127213bc05789951372192432b8597056a11b433487d314aa1f6c39987d10f0205fc12685df0a5601f439186310309004e002802f0025019e22d80ef01e1004e03f800701b6227415a80310b2e192400288db0cb203dc02f81d30bfe041402881a503be1efc31c818f032a035447b8c2b048605ac134811100ce19a43e887db13e61ccc5688c3700b200c400386490cb2036c44e859700fe0ad433487d90ed21f443c089391056199c4dc8083018e06640d381a900260ddc1d685bd0712124c0c6898681072654243848112a6020c4c3406d8c3e0fdc036851f090e1204262811a80cf116c23c8067130d017e32c82b50b2e24e432482ff0346040c47b807b00be09a433480c90fa21f4c4ca89f313c629543788293030204cc05e809b130d03de46d8659113a0ad427781c5015e05ac4ca846d018e19a43e889f30f021b9c17f81ba81b7001c06d80dd813e003a06dc6c9000d017e22d805f01e10356629834080ff03e400380110241019e03381490a39019e0578155132a11a44a98c2b09b601fa028c193037e0762021c6c9001d00be6298186804b314c0d180510f7e0d040f281b88043063c0b14007813e00140038081030e) (ReplayFast.packedGroup 6 0x11401480f905da26e2014c005008a005404c804b02ea26dc22e80291a4a03f2025c045009326e400780010239011635b8044806b00d4055820e805700142c6873f0e261cac0154043802a254c000801503e61a6c07688c1020235fa01dc00512a6292c4ca4039800a06bc00f85ff03a602bc4a78991000a162432a806f06f211a43e8816d13e61eb40bc829102320bfc318854d03a500be0028099123204340788109108d00560178014806f00141e48070806300040f9869b0d3204040534015802a008c00a8133024a005417680010daa046a00ac015005f00c4336402d800a03040fd401d816a1f3a00ac011000a00541c4809f003a26144138935001626f4429803500c2193c33182a9035e26dc2c386b7035a264c063846300ee067401788f504d200b2017c00508c6031c2c381af0552198c19682b7034606e4277880d022a1e243c282951b3a1be43d8863300a900b608a8294803b020401b800c802b02dc04086cb001b02c461a400781b2016405a8354800b00ec003809f130a04840028007001702040978bb8800f004404f8005000e01ac06b80c3014600040918206800f004404f8005000e025c02180de800f004404f80070d6a037a003c08101621ad461a4005813e036c0038985009e0014012805b005a24440058853001a00540568b6101ce012a00ac0250002134c0aa81df003a277c0d284090282147a006c0db000a013c0128001000e037424f8079009202b45b0869901c206fc01c808d0226072c07f4005800e027c4c281210022001c42980db009e001404f8067002a0034100806d16c206fc02b8051021e05140d581c8801b036c0278081005e018c04f8065015e129c291808b0e120032032c0e501b6013c033808100c6001c28f8065011601b400683db07ae0274059805e802b036c0278007010200bc47a8063000a226c46c82a9137a027c4c281ad002a264c0628ae5022d019e031819502aa041c0ef851f0206024c0664065809e036c003801d03be147c0df810308062d82027c00701b60224011804e80b700040b780ad13b1013e00383b51379001e06d8007025a0832025c09b00ae15b401c40498002134c0aa851d03e2007201cc1bf010608dc08940338002082a012c00100fa012a011c0010379001e06d809f025a00dc00380671b12027c007812b0046227446d82ab130e196401c87db0e6614ac37c87d113e611e4126864b127203940318081004a254c0238aa715ae069c01788f7185e00cc03d83ff02060e541a08377014a069429b402f813e03940c782730346056c04a4025813e261c46d889d05561964007812b00721f4c4f187d10f0211e407280dd00ea021c462899506ee346a011c09f000a019a003c09f006e019c01b88db01b604b4011889d0556196401288f7013e261c007812b00d2023c01c87d113e62b4461787d90ed21f6c39986f90c9603dc23c80a1127220ac03180fb002a147c017895307ee129c023839508722a9c1cb870b06ba001a011c105013e003c0e780e901ce001407a8023010a037c1c48371009204ec0714037813e010a00ac0dd0102018c072801504ea00dc1c7819502aa041c02d817a802b03ac04280dd01ca041404880d501e6047c1a78015032a31fa002c0e701d2039401f809107c20194002804f024e0532096c09f0d7a003a093c10300a1028607281bf03260284093402f80c614746298063038a00bc0b581030375049e096805681b7036c093809f130a0484099c0a300022ad40768a7c82430f8c48840db824e02de17e89bc810f037407280db0eae048404381bf016e0242097c0871729049e04f81258daa003a03ac0dd01ca01d4048835707c2053452681cd1329048e076815c81cf00fc073412181ca03741c088c501c1026e072809b025d015e02b80dd0105047e072860a823b0bb408d4007800e06ca011c0070045046e0038138800b0494002411382b20012088c169000901ae0358004820b311c00240ff832e0012001c003000900de01b800481f30a0c00240f583fe0012079c17300090346068800481df09fc00240ed83d60012000c001000903ae1158004807700ec00240e98aea0012073c4bf00090396177800481c7049c00240e18b76001206ec5650009036e388800481ab055c00240c18f8e001205fc1a1000902ce71080048163293c00240ad9a2e0012055cd190009029e605800481430474002409b8bd20012048c553000902360c58004810f06440024085810a001203ec5ef000901d62a8800480bf155400240598a6a0012029c533000900fe0cd8004806316bc00240078a7a001600280070d7e00c2003c007003600c400286c3136d00c60028031013e033a018c0070062001474f82050036314c4de80e900a60592018c0dd0d7a0012013c2b5055620e2003c007000a1af4013402d817e00b2013c007000a1adc003803100ea164c126817f004e01f402c845d002219bc047849501fa017c02383650f561ccc0eb81a7007e236c1388bd6807f01f401f4059804e01f40038075049a00c40bf808d0bbe0044337808f092a0aa407e81f700b101d600280070d6e009c03e85b50062001c013820f00fa1834008808f08ba03f402f8613007e265202fc07d011a01664a9803f800a1a8c1028063017e07cc01f85b90d3619fc02c8112804f027c01340598eee))) (q (q (ReplayFast.packedGroup 4 0x3c00d80031379007e01889b88033003c01480ab002726f400089d9156a00dc056400f8022003c00988db00020bb455a80ed118204045e84013804e008c00280150026073c3338029001e009c047805d003e17fc04c882b127202ec086810f01fa18e40ca8041020a02fa009c029004e004c00082ed01da23040b780391801004e0028029001e009c00980d30b06023c1568015005e195404c8939113a00fc08888f704d200ec08680af03a21f444f980490096056c054804d00a60efc2e3801906e2017a025c0050052005404c863b0326116429d80731a1101260028029015e005404c810f03a618ec0d88d0908b100ee002811111ee160c1568655002a26541bc80c71a62069c02582ff009217fc01d87d103da01ba025c005018e09a432a833902161d143128a0a809300fc0e984ef038a110c38d878903ce0d0c37c8a04807321a40a98102802700544a9888905da004a013c00f0daa0122007c6c911ae1b2400286470caa00a400a80d3004e162c365802f0cd21f444f9800f04d22b1417f8038801f0014014801502ea003c479841904e6063c077874a805300440258029008a013c0e786c3004601460028015137a117409f4025802a254c176802502de03b46bf404f80960114107804f0156016c4de404f8d8600a2025c6bd0053) (ReplayFast.packedGroup 3 0x4c012820f00a211745d3800105da2ad407680b8800f00a4001800f0102018c01a800708ba16d406c807f01620cfc07e88f505fe04a40db82a9022e0072003c0050006003c01a81af00520324031868f0cc6005404c885312a2209c49a88d50552011c5d38993021a02bc07e80210c9e11dc47a8679136e017400380c50056178412687e30d22185426284c9099a1ca43988b0d0a3e27cc0b087690aae0fdc6c88b870edd001e00a8105000e019c05f4003802e000a009c00f0052004a001c0050006003c00c820f035e00a4040801f0086093405e807f11ea09a40068001019603b4154861509721ca409881d88007)) (q (ReplayFast.packedGroup 2 0x1b54001c90f000300440038001013e000c00282ed0059001600580048007002c001845d001a00f435e89bc801b000c011400b8002025c001800b0b6a033a005c0010d6a002a001c003000f025c00040038002000c022866d01a20016040800c8007000435f800a800300440308005001e000c003808f0032) (ReplayFast.packedGroup 1 0x880010006027c10940038002027c06183508003000400280091222000c01986c91225001600080091222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h14 h64 h74 h90 h92 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3909,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1072 u69 69),Z2048,Z2807⟩,⟨⟨(R u7 Z339 7),Z3982,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1280 121),Z2250,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z679 74),Z4068,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1554,Z2424,Z3382⟩,⟨⟨Z880,Z4135,Z880,Z880⟩,Z1799,Z2651,Z3716⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3930,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1126,(R u121 Z2109 121),(R u57 Z2914 57)⟩,⟨⟨(R u65 Z424 65),Z4000,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1393 u123 123),Z2268,Z3211⟩,⟨⟨(R u71 Z739 71),Z4087,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1595,(R Z2486 u128 128),Z3488⟩,⟨⟨(R u90 Z908 90),Z4151,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1852,Z2667,Z3775⟩⟩,⟨⟨⟨Z155,Z3948,Z155,Z155⟩,(R u71 Z1175 71),Z2194,(R u121 Z2943 121)⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,Z1495,(R u101 Z2320 101),(R u64 Z3271 64)⟩,⟨⟨Z791,Z4103,Z791,Z791⟩,(R Z1656 u128 128),Z2563,Z3575⟩,⟨⟨Z952,Z4167,Z952,Z952⟩,(R u101 Z1895 101),(R u37 Z2710 37),Z3827⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3965 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1230 u120 120),Z2226,(R u57 Z3013 57)⟩,⟨⟨Z563,Z4052,Z563,Z563⟩,(R u90 Z1533 90),Z2370,Z3319⟩,⟨⟨Z833,Z4119,Z833,Z833⟩,Z1729,Z2618,Z3652⟩,⟨Z1003,(R u101 Z1937 101),Z2768,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1083,(R Z2060 u120 120),Z2843⟩,⟨⟨(R u71 Z363 71),Z3987,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1341,Z2255,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z695 74),Z4072,(R u74 Z695 74),(R u74 Z695 74)⟩,Z1577,Z2434,Z3388⟩,⟨⟨(R u90 Z892 90),Z4139,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1818,Z2655,Z3724⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3934,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u7 Z1139 7),Z2138,(R u57 Z2920 57)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4004,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1402,Z2276,Z3251⟩,⟨⟨(R u71 Z746 71),Z4091,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1603,(R u57 Z2493 57),Z3508⟩,⟨⟨Z919,Z4155,Z919,Z919⟩,Z1867,Z2681,Z3782⟩⟩,⟨⟨⟨Z181,Z3952,Z181,Z181⟩,Z1193,Z2200,(R u57 Z2948 57)⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,Z1500,Z2335,(R u64 Z3275 64)⟩,⟨⟨Z799,Z4107,Z799,Z799⟩,(R u37 (R u1 Z1672 1) 37),Z2568,Z3591⟩,⟨Z964,(R u101 Z1901 101),(R u101 Z2732 101),Z3835⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3969 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1248 57),Z2231,Z3076⟩,⟨⟨(R Z572 u10 10),Z4056,(R Z572 u10 10),(R Z572 u10 10)⟩,(R u90 Z1537 90),Z2375,Z3324⟩,⟨⟨(R u65 Z847 65),Z4123,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1752,Z2626,Z3658⟩,⟨(R Z1020 u92 92),(R u37 (R u7 Z1971 7) 37),Z2784,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1103,(R u57 Z2070 57),(R u64 Z2861 64)⟩,⟨⟨(R u71 Z368 71),Z3991,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1363,Z2259,Z3183⟩,⟨⟨Z705,Z4076,Z705,Z705⟩,Z1583,Z2462,Z3432⟩,⟨⟨(R u90 Z899 90),(R Z4143 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,Z1840,Z2659,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3938,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1161 71),(R Z2143 u10 10),(R u57 Z2926 57)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4009,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1412,(R u37 Z2291 37),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z758,(R Z4095 u120 120),Z758,Z758⟩,Z1614,(R u121 Z2516 121),Z3514⟩,⟨⟨Z932,Z4159,Z932,Z932⟩,(R u37 Z1873 37),Z2688,Z3789⟩⟩,⟨⟨⟨Z187,(R Z3956 u120 120),Z187,Z187⟩,Z1200,(R Z2217 u123 123),(R u57 Z2954 57)⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,Z1515,Z2356,(R u64 Z3279 64)⟩,⟨⟨Z803,Z4111,Z803,Z803⟩,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3610⟩,⟨Z979,(R u37 Z1910 37),(R u101 Z2742 101),Z3858⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3973 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2235,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u74 Z585 74),Z4060,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1541,Z2388,Z3331⟩,⟨⟨(R u65 Z856 65),Z4127,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1760,(R Z2642 u123 123),Z3665⟩,⟨Z1025,(R u101 (R u71 Z1997 71) 101),Z2797,(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3926,Z35,Z35⟩,Z1115,(R u121 Z2093 121),(R u64 Z2868 64)⟩,⟨⟨(R Z410 u10 10),(R Z3995 u120 120),(R Z410 u10 10),(R Z410 u10 10)⟩,(R (R Z1389 u92 92) u123 123),Z2263,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4083,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1588,Z2474,Z3437⟩,⟨⟨(R u90 Z904 90),Z4147,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1845,Z2663,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3943,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),Z2170,(R u121 Z2939 121)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4013 u120 120),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1469,(R u101 Z2311 101),(R u64 Z3267 64)⟩,⟨⟨Z777,Z4099,Z777,Z777⟩,Z1634,(R u121 Z2529 121),Z3534⟩,⟨⟨Z945,(R Z4163 u120 120),Z945,Z945⟩,(R u101 Z1889 101),(R Z2696 u120 120),Z3805⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3960 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1213,(R Z2222 u123 123),(R u57 Z3003 57)⟩,⟨⟨Z541,Z4047,Z541,Z541⟩,Z1529,Z2365,(R u64 Z3283 64)⟩,⟨⟨Z808,Z4115,Z808,Z808⟩,Z1724,Z2594,Z3620⟩,⟨Z994,(R u101 Z1933 101),Z2758,Z3863⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3977 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1274 121),Z2239,(R u57 Z3112 57)⟩,⟨⟨Z631,Z4064,Z631,Z631⟩,(R u90 Z1545 90),Z2411,Z3339⟩,⟨⟨Z868,Z4131,Z868,Z868⟩,Z1773,Z2647,Z3710⟩,⟨Z1051,Z2023,(R Z2802 u120 120),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1075 u69 69),Z2052,Z2811⟩,⟨⟨(R u7 Z340 7),Z3983,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 (R u74 Z1322 74) 90),Z2251,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z685 74),Z4069,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1564,Z2427,Z3384⟩,⟨⟨Z883,(R Z4136 u120 120),Z883,Z883⟩,Z1813,Z2652,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3931 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1127,Z2112,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z427 65),Z4001,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1399,Z2269,(R u64 Z3213 64)⟩,⟨⟨(R u71 Z740 71),Z4088,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1597,(R Z2487 u128 128),Z3495⟩,⟨⟨(R u90 Z910 90),Z4152,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1861,Z2675,Z3776⟩⟩,⟨⟨⟨Z158,Z3949,Z158,Z158⟩,Z1182,Z2195,(R u121 Z2944 121)⟩,⟨⟨Z499,Z4035,Z499,Z499⟩,Z1496,(R u101 Z2322 101),(R u64 Z3272 64)⟩,⟨⟨Z794,Z4104,Z794,Z794⟩,(R (R Z1657 u92 92) u128 128),Z2564,Z3577⟩,⟨Z954,(R u101 Z1896 101),(R u37 Z2719 37),Z3828⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3966 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1231 u120 120),Z2227,(R u57 Z3014 57)⟩,⟨⟨(R Z569 u10 10),Z4053,(R Z569 u10 10),(R Z569 u10 10)⟩,Z1534,Z2371,Z3320⟩,⟨⟨(R u65 Z840 65),Z4120,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1732,Z2619,Z3653⟩,⟨Z1006,(R u101 Z1939 101),Z2770,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1097,(R Z2061 u120 120),Z2850⟩,⟨⟨(R u71 Z364 71),Z3988,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1346,Z2256,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z696 74),Z4073,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1580,Z2435,Z3390⟩,⟨⟨Z894,Z4140,Z894,Z894⟩,Z1819,Z2656,Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),(R Z2139 u10 10),(R u57 Z2921 57)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4005,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1403,(R u37 Z2278 37),Z3252⟩,⟨⟨(R u71 Z748 71),Z4092,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1605,(R u57 Z2497 57),Z3509⟩,⟨⟨Z921,Z4156,Z921,Z921⟩,Z1868,Z2682,Z3783⟩⟩,⟨⟨⟨Z183,Z3953,Z183,Z183⟩,Z1194,Z2201,(R u57 Z2949 57)⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,Z1502,Z2341,(R u64 Z3276 64)⟩,⟨⟨Z800,Z4108,Z800,Z800⟩,(R u37 (R u1 Z1677 1) 37),Z2571,Z3596⟩,⟨Z966,(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101),Z3840⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3970 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1250 57),Z2232,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u74 Z573 74),Z4057,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u90 Z1538 90),Z2377,Z3325⟩,⟨⟨(R u65 Z849 65),(R Z4124 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1754,Z2627,Z3660⟩,⟨(R Z1021 u92 92),(R u37 (R u7 Z1973 7) 37),Z2786,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1106,(R u57 Z2074 57),Z2862⟩,⟨⟨(R u71 Z370 71),Z3992,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1364,Z2260,Z3192⟩,⟨⟨(R u7 Z713 7),Z4077,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1584,Z2465,Z3433⟩,⟨⟨(R u90 Z901 90),Z4144,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1842,Z2660,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3939 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R u74 Z2156 74),(R u57 Z2927 57)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4010,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1413,(R u101 Z2304 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z764,(R Z4096 u120 120),Z764,Z764⟩,(R u64 Z1615 64),(R u121 Z2519 121),Z3515⟩,⟨⟨Z935,Z4160,Z935,Z935⟩,(R u37 Z1879 37),Z2689,Z3791⟩⟩,⟨⟨⟨Z188,Z3957,Z188,Z188⟩,Z1201,(R Z2219 u123 123),(R u57 Z3000 57)⟩,⟨⟨Z535,Z4044,Z535,Z535⟩,(R (R Z1523 u14 14) u26 26),Z2358,(R u64 Z3280 64)⟩,⟨⟨Z804,Z4112,Z804,Z804⟩,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3614⟩,⟨Z980,(R u37 Z1912 37),Z2748,Z3859⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3974 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2236,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z597 u92 92),(R Z4061 u120 120),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1542,Z2395,Z3333⟩,⟨⟨Z859,Z4128,Z859,Z859⟩,Z1761,(R Z2644 u123 123),Z3666⟩,⟨Z1028,(R u101 (R u71 Z1999 71) 101),Z2798,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1117,(R u121 Z2096 121),(R u64 Z2873 64)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3996,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R Z1390 u92 92) u123 123),Z2265,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4084,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1589,(R Z2482 u128 128),Z3439⟩,⟨⟨(R u90 Z905 90),Z4148,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1846,Z2664,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3944,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),Z2179,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z488 74),Z4014,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1470,(R u101 Z2313 101),(R u64 Z3268 64)⟩,⟨⟨(R Z782 u14 14),Z4100,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1635,Z2537,Z3550⟩,⟨⟨Z947,(R Z4164 u120 120),Z947,Z947⟩,(R u101 Z1890 101),(R Z2698 u120 120),Z3820⟩⟩,⟨⟨⟨Z287,(R Z3961 u14 14),Z287,Z287⟩,Z1219,Z2223,(R u57 Z3010 57)⟩,⟨⟨Z545,Z4048,Z545,Z545⟩,Z1530,Z2366,(R u64 Z3284 64)⟩,⟨⟨Z810,Z4116,Z810,Z810⟩,Z1726,Z2613,Z3644⟩,⟨Z995,(R u101 Z1934 101),Z2760,Z3864⟩⟩,⟨⟨⟨Z334,(R Z3978 u14 14),Z334,Z334⟩,(R u121 Z1276 121),Z2241,(R u57 Z3123 57)⟩,⟨⟨Z635,Z4065,Z635,Z635⟩,Z1546,Z2414,Z3341⟩,⟨⟨Z871,Z4132,Z871,Z871⟩,Z1787,Z2648,Z3712⟩,⟨Z1054,Z2028,(R Z2803 u120 120),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2055,Z2813⟩,⟨⟨(R u7 Z342 7),Z3984,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u90 (R u74 Z1331 74) 90),Z2252,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z690 74),Z4070,(R u74 Z690 74),(R u74 Z690 74)⟩,Z1565,Z2430,Z3385⟩,⟨⟨(R Z885 u26 26),Z4137,(R Z885 u26 26),(R Z885 u26 26)⟩,Z1814,Z2653,Z3721⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3932 u120 120),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1128,Z2117,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z428 65),Z4002,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1400,Z2271,(R u64 Z3214 64)⟩,⟨⟨(R u71 Z742 71),Z4089,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1598,Z2488,Z3498⟩,⟨⟨Z913,Z4153,Z913,Z913⟩,Z1865,Z2676,Z3778⟩⟩,⟨⟨⟨Z159,Z3950,Z159,Z159⟩,Z1183,Z2197,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z500,Z4037,Z500,Z500⟩,Z1497,Z2329,(R u64 Z3273 64)⟩,⟨⟨Z797,Z4105,Z797,Z797⟩,(R (R Z1658 u92 92) u128 128),Z2565,Z3578⟩,⟨Z958,(R u101 Z1898 101),Z2722,Z3830⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3967 u14 14),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1234 u120 120),Z2229,(R u57 Z3015 57)⟩,⟨⟨(R Z570 u10 10),Z4054,(R Z570 u10 10),(R Z570 u10 10)⟩,Z1535,Z2372,Z3321⟩,⟨⟨(R u65 Z843 65),Z4121,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1749,Z2621,Z3654⟩,⟨Z1009,(R u101 Z1941 101),Z2771,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1098,Z2064,(R Z2855 u120 120)⟩,⟨⟨(R u71 Z365 71),Z3989,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1355,Z2257,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z697 74),Z4074,(R u74 Z697 74),(R u74 Z697 74)⟩,Z1581,(R u64 Z2438 64),Z3401⟩,⟨⟨(R u90 Z895 90),Z4141,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1823,Z2657,Z3750⟩⟩,⟨⟨⟨Z88,Z3936,Z88,Z88⟩,(R u7 Z1149 7),(R Z2140 u10 10),(R u57 Z2922 57)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4007,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1404,(R u37 Z2285 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4093,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1606,(R u57 Z2499 57),Z3510⟩,⟨⟨Z922,Z4157,Z922,Z922⟩,Z1869,Z2683,Z3784⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,Z1195,Z2203,(R u57 Z2951 57)⟩,⟨⟨Z525,Z4041,Z525,Z525⟩,Z1504,Z2346,(R u64 Z3277 64)⟩,⟨⟨Z801,Z4109,Z801,Z801⟩,(R u37 (R u1 Z1678 1) 37),Z2580,Z3601⟩,⟨Z969,Z1905,(R u101 Z2738 101),Z3841⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z3971 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1251 57),Z2233,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u74 Z576 74),Z4058,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u90 Z1539 90),Z2380,Z3327⟩,⟨⟨(R u65 Z851 65),(R Z4125 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1755,Z2630,Z3661⟩,⟨(R Z1022 u92 92),(R u37 (R u7 Z1974 7) 37),Z2788,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3924,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1109,(R u57 Z2076 57),Z2863⟩,⟨⟨Z386,Z3993,Z386,Z386⟩,Z1365,Z2261,Z3193⟩,⟨⟨(R u7 Z714 7),Z4078,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1585,Z2466,Z3434⟩,⟨⟨Z902,Z4145,Z902,Z902⟩,Z1843,Z2661,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3940,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R u74 Z2161 74),(R u57 Z2928 57)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4011,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1414,(R u101 Z2307 101),(R u64 Z3265 64)⟩,⟨⟨Z775,Z4097,Z775,Z775⟩,(R u64 Z1616 64),(R u121 Z2523 121),Z3521⟩,⟨⟨Z938,Z4161,Z938,Z938⟩,(R u37 Z1880 37),Z2693,Z3792⟩⟩,⟨⟨⟨Z189,Z3958,Z189,Z189⟩,Z1206,(R Z2220 u123 123),(R u57 Z3001 57)⟩,⟨⟨Z538,Z4045,Z538,Z538⟩,(R u90 Z1527 90),Z2359,(R u64 Z3281 64)⟩,⟨⟨Z806,Z4113,Z806,Z806⟩,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3615⟩,⟨Z992,(R u37 Z1915 37),Z2753,Z3861⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3975 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2237,Z3105⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,(R u90 Z1543 90),Z2406,Z3335⟩,⟨⟨Z864,Z4129,Z864,Z864⟩,Z1763,(R Z2645 u123 123),Z3707⟩,⟨Z1032,(R u101 (R u71 Z2000 71) 101),Z2799,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3928,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1123,(R u121 Z2102 121),(R u64 Z2879 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3997,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1391 u92 92) u123 123),Z2266,(R Z3209 u122 122)⟩,⟨⟨(R u7 Z725 7),Z4085,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1592,(R Z2484 u128 128),Z3469⟩,⟨⟨Z906,(R Z4149 u120 120),Z906,Z906⟩,Z1848,Z2665,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3945,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),Z2191,(R u121 Z2941 121)⟩,⟨⟨Z493,Z4015,Z493,Z493⟩,Z1475,(R u101 Z2316 101),(R u64 Z3269 64)⟩,⟨⟨Z787,Z4101,Z787,Z787⟩,(R (R Z1654 u92 92) u128 128),Z2541,Z3572⟩,⟨⟨Z948,Z4165,Z948,Z948⟩,(R u101 Z1891 101),(R Z2699 u120 120),Z3821⟩⟩,⟨⟨⟨Z293,(R Z3963 u14 14),Z293,Z293⟩,Z1222,Z2224,(R u57 Z3011 57)⟩,⟨⟨Z546,Z4049,Z546,Z546⟩,(R u90 Z1531 90),Z2367,Z3317⟩,⟨⟨Z811,Z4117,Z811,Z811⟩,Z1727,Z2615,Z3645⟩,⟨Z996,(R u101 Z1935 101),Z2764,Z3866⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z3979 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1277 121),Z2242,(R u121 Z3132 121)⟩,⟨⟨(R Z647 u69 69),Z4066,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1550,Z2418,Z3372⟩,⟨⟨Z876,Z4133,Z876,Z876⟩,Z1788,Z2649,Z3713⟩,⟨Z1056,Z2029,(R Z2805 u120 120),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1080,(R Z2058 u120 120),Z2832⟩,⟨⟨(R u71 Z362 71),Z3986,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2254,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z691 74),Z4071,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1566,Z2432,Z3386⟩,⟨⟨(R Z889 u26 26),Z4138,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1817,Z2654,Z3722⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3933,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u7 Z1137 7),Z2122,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z431 65),Z4003,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1401,Z2273,Z3231⟩,⟨⟨(R u71 Z745 71),Z4090,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1600,(R u57 Z2490 57),Z3501⟩,⟨⟨Z917,(R Z4154 u120 120),Z917,Z917⟩,Z1866,Z2677,Z3780⟩⟩,⟨⟨⟨Z161,Z3951,Z161,Z161⟩,Z1189,Z2198,(R u57 Z2947 57)⟩,⟨⟨Z503,Z4038,Z503,Z503⟩,Z1498,Z2330,(R u64 Z3274 64)⟩,⟨⟨Z798,Z4106,Z798,Z798⟩,(R u37 (R u1 Z1666 1) 37),Z2567,Z3579⟩,⟨Z961,(R u101 Z1899 101),(R u101 Z2729 101),Z3833⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3968 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1235,Z2230,Z3052⟩,⟨⟨Z571,Z4055,Z571,Z571⟩,Z1536,Z2374,Z3322⟩,⟨⟨(R u65 Z845 65),Z4122,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1750,Z2624,Z3656⟩,⟨(R Z1017 u92 92),(R u37 (R u7 Z1962 7) 37),Z2772,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1102,(R u57 Z2067 57),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z367 71),Z3990,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1362,Z2258,Z3158⟩,⟨⟨Z702,(R Z4075 u120 120),Z702,Z702⟩,Z1582,Z2457,Z3427⟩,⟨⟨Z897,Z4142,Z897,Z897⟩,Z1839,Z2658,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3937,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1158 71),(R Z2141 u10 10),(R u57 Z2923 57)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4008,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1411,(R u37 Z2287 37),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4094,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u64 Z1613 64),(R u57 Z2503 57),Z3512⟩,⟨⟨Z926,(R Z4158 u120 120),Z926,Z926⟩,Z1870,Z2687,Z3786⟩⟩,⟨⟨⟨Z186,Z3955,Z186,Z186⟩,Z1197,Z2205,(R u57 Z2952 57)⟩,⟨⟨Z526,Z4042,Z526,Z526⟩,Z1509,(R Z2353 u14 14),(R u64 Z3278 64)⟩,⟨⟨Z802,(R Z4110 u120 120),Z802,Z802⟩,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3608⟩,⟨Z970,(R u37 Z1907 37),(R u101 Z2740 101),Z3854⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3972 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1253 57),Z2234,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u74 Z583 74),Z4059,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1540,Z2382,Z3328⟩,⟨⟨(R u65 Z853 65),Z4126,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1758,(R Z2641 u123 123),Z3663⟩,⟨Z1023,(R u101 (R u71 Z1988 71) 101),Z2796,(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3925,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1112,(R u57 Z2080 57),(R u64 Z2867 64)⟩,⟨⟨Z387,Z3994,Z387,Z387⟩,Z1366,Z2262,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4080,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1586,Z2468,Z3436⟩,⟨⟨Z903,Z4146,Z903,Z903⟩,Z1844,Z2662,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),(R Z2164 u122 122),(R u57 Z2929 57)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4012,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1447,(R u101 Z2310 101),(R u64 Z3266 64)⟩,⟨⟨Z776,Z4098,Z776,Z776⟩,Z1627,(R u121 Z2525 121),Z3528⟩,⟨⟨Z943,(R Z4162 u120 120),Z943,Z943⟩,(R u37 (R Z1888 u5 5) 37),(R Z2695 u120 120),Z3801⟩⟩,⟨⟨⟨Z191,Z3959,Z191,Z191⟩,Z1210,(R Z2221 u123 123),(R u57 Z3002 57)⟩,⟨⟨Z540,(R Z4046 u120 120),Z540,Z540⟩,Z1528,Z2361,(R u64 Z3282 64)⟩,⟨⟨Z807,Z4114,Z807,Z807⟩,Z1712,(R Z2593 u122 122),Z3616⟩,⟨Z993,(R u101 Z1932 101),Z2757,Z3862⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z3976 u14 14) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2238,(R u57 Z3106 57)⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,(R u90 Z1544 90),Z2409,Z3337⟩,⟨⟨Z865,Z4130,Z865,Z865⟩,Z1765,(R Z2646 u123 123),Z3708⟩,⟨(R Z1049 u5 5),Z2011,(R Z2801 u120 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3929,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1124,(R u121 Z2106 121),Z2882⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3998,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R (R Z1392 u92 92) u123 123),Z2267,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4086,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1594,(R Z2485 u128 128),Z3477⟩,⟨⟨(R u90 Z907 90),Z4150,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1850,Z2666,Z3763⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,(R u71 Z1174 71),Z2193,(R u121 Z2942 121)⟩,⟨⟨Z496,Z4016,Z496,Z496⟩,Z1494,(R u101 Z2317 101),(R u64 Z3270 64)⟩,⟨⟨Z790,Z4102,Z790,Z790⟩,(R (R Z1655 u92 92) u128 128),Z2562,Z3574⟩,⟨⟨Z950,Z4166,Z950,Z950⟩,(R u101 Z1892 101),Z2700,Z3823⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3964 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1225,Z2225,(R u57 Z3012 57)⟩,⟨⟨Z555,Z4050,Z555,Z555⟩,(R u90 Z1532 90),Z2369,Z3318⟩,⟨⟨(R u1 Z814 1),Z4118,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1728,Z2616,Z3651⟩,⟨Z1000,(R u101 Z1936 101),Z2766,Z3868⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3980,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1279 121),Z2243,(R u121 Z3136 121)⟩,⟨⟨(R Z651 u69 69),Z4067,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1553,Z2420,Z3375⟩,⟨⟨Z877,Z4134,Z877,Z877⟩,Z1791,Z2650,Z3715⟩,⟨(R Z1070 u69 69),Z2030,Z2806,Z3908⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
