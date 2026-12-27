import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2185368 : Store4 := (node (node (node (node (node (lf 286725) (lf 12819243183) (lf 1013431976714764496) (lf 123155503644696)) (node (lf 1220629) (lf 4362543159) (lf 132507057627309) (lf 1220629)) (node (lf 6936696433977169445004) (lf 1613893) (lf 3227907) (lf 6936696433977169445004)) (node (lf 2751766533) (lf 103367511432038939215151126) (lf 3506497) (lf 2751766533))) (node (node (lf 22541666164741) (lf 35737416605713) (lf 108203214782563847118798886) (lf 1490998)) (node (lf 47832447000599) (lf 104466222637226) (lf 70926084186161) (lf 47832447000599)) (node (lf 12819095707) (lf 48933703852101) (lf 3293455) (lf 12819095707)) (node (lf 56628540137507) (lf 15101272279) (lf 3473751) (lf 56628540137507))) (node (node (lf 9887797121270329483268) (lf 132503030833321) (lf 7584161833) (lf 126458199326806)) (node (lf 48930482233365) (lf 34638576148511) (lf 1007699) (lf 48930482233365)) (node (lf 53330676293649) (lf 1925339) (lf 3375401) (lf 53330676293649)) (node (lf 97318121824393) (lf 122060556427418) (lf 3457383) (lf 97318121824393))) (node (node (lf 3288473609) (lf 169328549183508) (lf 130857723322538) (lf 3288473609)) (node (lf 32437673631771) (lf 12819325087) (lf 208915800211564) (lf 32437673631771)) (node (lf 2617548835) (lf 62127843385361) (lf 3506485) (lf 2617548835)) (node (lf 11068532859376786243596) (lf 15101321435) (lf 3252619) (lf 11068532859376786243596)))) (node (node (node (lf 1335429) (lf 16040452267) (lf 1013430876934635680) (lf 94569274638376)) (node (lf 1946361877) (lf 35737953558553) (lf 62129856929895) (lf 1946361877)) (node (lf 8117414155484147122316) (lf 13691846853) (lf 3326211) (lf 8117414155484147122316)) (node (lf 303109) (lf 122610110881943) (lf 3408201) (lf 303109))) (node (node (lf 40133852274697) (lf 62125695639569) (lf 131407277777063) (lf 1523770)) (node (lf 100615985504407) (lf 106115557187757) (lf 111225898279994892218925104) (lf 100615985504407)) (node (lf 14966841503) (lf 119311039013063) (lf 3375385) (lf 14966841503)) (node (lf 100617059377319) (lf 123709622395033) (lf 3211615) (lf 100617059377319))) (node (node (lf 95118293049477) (lf 106114751733905) (lf 132506789404873) (lf 95118293049477)) (node (lf 84628054252196339615170568) (lf 106115691405487) (lf 679987) (lf 84628054252196339615170568)) (node (lf 106113677910169) (lf 7315529805) (lf 3522857) (lf 106113677910169)) (node (lf 8560081976655523119240) (lf 6510321741) (lf 3309935) (lf 8560081976655523119240))) (node (node (lf 14026940553) (lf 34638307581975) (lf 893035) (lf 14026940553)) (node (lf 102815008792731) (lf 1581121) (lf 16040845503) (lf 102815008792731)) (node (lf 6644129827) (lf 132506252353741) (lf 3473719) (lf 6644129827)) (node (lf 130303739125925) (lf 14967070879) (lf 3375485) (lf 130303739125925)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 7181492323) (lf 1376296)) (node (lf 86321931657363) (lf 3825541145) (lf 132507192090855) (lf 86321931657363)) (node (lf 4228128799) (lf 56630687899719) (lf 3514795) (lf 4228128799)) (node (lf 92370051022980) (lf 118761685827734) (lf 3195211) (lf 92370051022980))) (node (node (lf 92918464454789) (lf 97318524526761) (lf 127558852591782) (lf 131954281152576)) (node (lf 118209782210711) (lf 103916332482716) (lf 1085498367919587504) (lf 118209782210711)) (node (lf 35736342749209) (lf 7969930299079227113608) (lf 3522841) (lf 35736342749209)) (node (lf 819750800968704162) (lf 6376104027) (lf 3514795) (lf 819750800968704162))) (node (node (lf 1302673) (lf 7084346957107568115856) (lf 16175145129) (lf 1302673)) (node (lf 119307817394327) (lf 106115691372703) (lf 7986667575) (lf 119307817394327)) (node (lf 106113677893785) (lf 7315628109) (lf 3457325) (lf 106113677893785)) (node (lf 10994736874783114616866) (lf 123709890977949) (lf 3457393) (lf 10994736874783114616866))) (node (node (lf 7674638256168252833928) (lf 93696104730989123407855638) (lf 7584194605) (lf 7674638256168252833928)) (node (lf 102815008776339) (lf 11806492703664705568816) (lf 15973728446) (lf 102815008776339)) (node (lf 1351717) (lf 132505178546321) (lf 3391803) (lf 1351717)) (node (lf 8707709974640019669132) (lf 70925010329693) (lf 3473789) (lf 8707709974640019669132)))) (node (node (node (lf 11074183301) (lf 62126769446959) (lf 1603340847549022244) (lf 1409068)) (node (lf 30238247673875) (lf 11585104751532957909018) (lf 16040943847) (lf 30238247673875)) (node (lf 10805829783) (lf 15436792007) (lf 3162383) (lf 10805829783)) (node (lf 56627600613411) (lf 53332287348761) (lf 3244369) (lf 56627600613411))) (node (node (lf 110512261177481) (lf 132503030849705) (lf 7047274537) (lf 1753174)) (node (lf 1253401) (lf 35738356244511) (lf 1007735) (lf 1253401)) (node (lf 35736342732817) (lf 876635) (lf 3490077) (lf 35736342732817)) (node (lf 1384489) (lf 6376087579) (lf 3457381) (lf 1384489))) (node (node (lf 1187857) (lf 417827) (lf 7449976939) (lf 1187857)) (node (lf 972861642219094152) (lf 105015911309487) (lf 1007723) (lf 972861642219094152)) (node (lf 106113677861009) (lf 8707854109071898083468) (lf 3375413) (lf 106113677861009)) (node (lf 129205167038635) (lf 53332690034775) (lf 3391859) (lf 129205167038635))) (node (node (lf 82814444134824463330082835) (lf 12752183462) (lf 893005) (lf 82814444134824463330082835)) (node (lf 10478164982626875818004) (lf 106115624304800) (lf 8657838145) (lf 10478164982626875818004)) (node (lf 303139) (lf 5839151123) (lf 3375425) (lf 303139)) (node (lf 7449485359) (lf 106390194929471083827036192) (lf 92369177608216) (lf 7449485359))))) (node (node (node (node (lf 286739) (lf 16040468655) (lf 1013431976714764448) (lf 131951596797976)) (node (lf 15944596496403) (lf 3825655849) (lf 131957302051020) (lf 15944596496403)) (node (lf 8117288054694580748428) (lf 5167980613) (lf 3252619) (lf 8117288054694580748428)) (node (lf 335909) (lf 103367511405016791359471638) (lf 3522881) (lf 335909))) (node (node (lf 40133852209157) (lf 62126769446957) (lf 108203214755541699262988326) (lf 117659958689846)) (node (lf 47830836371475) (lf 104466222637210) (lf 111225898279995991999184976) (lf 47830836371475)) (node (lf 14966579355) (lf 48933166948361) (lf 3326223) (lf 14966579355)) (node (lf 10847144907794660253730) (lf 14564384969) (lf 3490135) (lf 10847144907794660253730))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 7047028777) (lf 131955757547606)) (node (lf 84626873552489231146975240) (lf 11732417495893935505438) (lf 1007667) (lf 84626873552489231146975240)) (node (lf 87046200935750735069642768) (lf 15705260236) (lf 3408169) (lf 87046200935750735069642768)) (node (lf 128104984289447) (lf 1810525) (lf 3506535) (lf 128104984289447))) (node (node (lf 11879456909) (lf 169328146415636) (lf 1941613) (lf 11879456909)) (node (lf 32437539397651) (lf 12819292335) (lf 208915800211548) (lf 32437539397651)) (node (lf 2885984291) (lf 62128917192721) (lf 3522869) (lf 2885984291)) (node (lf 97318390292645) (lf 15101321431) (lf 3449251) (lf 97318390292645)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 843875) (lf 100066832859176)) (node (lf 1677893637) (lf 31339772715033) (lf 62129856897071) (lf 1677893637)) (node (lf 8117414157133615890572) (lf 13423386756) (lf 3350935) (lf 8117414157133615890572)) (node (lf 95119098552483) (lf 119311441649815) (lf 3424585) (lf 95119098552483))) (node (node (lf 40134926016521) (lf 62126769446929) (lf 128108608413863) (lf 1572928)) (node (lf 118209782161559) (lf 106115557187741) (lf 132507192107217) (lf 118209782161559)) (node (lf 1318945) (lf 128107132035271) (lf 3408153) (lf 1318945)) (node (lf 127005338443943) (lf 15101272217) (lf 3318163) (lf 127005338443943))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 15638257865) (lf 112711552966797)) (node (lf 84628054252200188107210760) (lf 106115691405471) (lf 13651140118577370775602) (lf 84628054252200188107210760)) (node (lf 123705863954585) (lf 5436448781) (lf 3195179) (lf 123705863954585)) (node (lf 1044928033423917192) (lf 6510321693) (lf 3375473) (lf 1044928033423917192))) (node (node (lf 11879587985) (lf 65425170161703) (lf 7315742765) (lf 11879587985)) (node (lf 120407194837147) (lf 35738356162593) (lf 1949918) (lf 120407194837147)) (node (lf 11208532131) (lf 132505178579089) (lf 3506487) (lf 11208532131)) (node (lf 130304812884133) (lf 14967038111) (lf 3391869) (lf 130304812884133)))) (node (node (node (lf 1409392645) (lf 35737416622125) (lf 1603340847951921220) (lf 117659019165736)) (node (lf 86321931657349) (lf 35737953443865) (lf 16175194347) (lf 86321931657349)) (node (lf 4228112411) (lf 127008023060679) (lf 3547567) (lf 4228112411)) (node (lf 94569074278532) (lf 122060220711062) (lf 3244363) (lf 94569074278532))) (node (node (lf 92919001325701) (lf 106114751783085) (lf 1908841) (lf 1638472)) (node (lf 819742003801809042) (lf 1564735) (lf 1085498367919390896) (lf 819742003801809042)) (node (lf 53330676293663) (lf 8560226109437932765320) (lf 3195163) (lf 53330676293663)) (node (lf 1035923583082487970) (lf 6241869907) (lf 3375461) (lf 1035923583082487970))) (node (node (lf 1433745) (lf 8855234388183685070992) (lf 132506789159081) (lf 1433745)) (node (lf 119307280507017) (lf 12953575607) (lf 1684411688424226870) (lf 119307280507017)) (node (lf 106113677893777) (lf 15906513101) (lf 3522861) (lf 106113677893777)) (node (lf 10994736881380318601250) (lf 123709890863261) (lf 3482023) (lf 10994736881380318601250))) (node (node (lf 1204243) (lf 93696104703966975552176150) (lf 7584194637) (lf 1204243)) (node (lf 981871590655615122) (lf 11806492703664705568800) (lf 15973728446) (lf 981871590655615122)) (node (lf 2751766563) (lf 132506252353681) (lf 3440955) (lf 2751766563)) (node (lf 8707709976289488437388) (lf 70925010313305) (lf 3506557) (lf 8707709976289488437388)))) (node (node (node (lf 13221798021) (lf 35737416605737) (lf 1603340847951675428) (lf 102266795671606)) (node (lf 47830433718291) (lf 11585104749883086422042) (lf 16040911023) (lf 47830433718291)) (node (lf 12819112095) (lf 1646665) (lf 3211535) (lf 12819112095)) (node (lf 30239724216359) (lf 48934106505241) (lf 3227987) (lf 30239724216359))) (node (node (lf 900812294652502148) (lf 132504104607919) (lf 62129454243881) (lf 1835104)) (node (lf 18143619768341) (lf 35738356211759) (lf 974947) (lf 18143619768341)) (node (lf 53330676293661) (lf 181426532859980) (lf 3522845) (lf 53330676293661)) (node (lf 89464347826477860678582308) (lf 6107586587) (lf 3539301) (lf 89464347826477860678582308))) (node (node (lf 1140957193) (lf 417811) (lf 7315742763) (lf 1140957193)) (node (lf 972865490711134344) (lf 105015911309471) (lf 1007707) (lf 972865490711134344)) (node (lf 123705863905425) (lf 62127843418185) (lf 3391797) (lf 123705863905425)) (node (lf 1053937981860438178) (lf 53332690001951) (lf 3424627) (lf 1053937981860438178))) (node (node (lf 10134659219) (lf 12752183446) (lf 892973) (lf 10134659219)) (node (lf 10478164982626875768844) (lf 869299194305052832) (lf 70926084087873) (lf 10478164982626875768844)) (node (lf 3020234789) (lf 1522266157846519826) (lf 3408193) (lf 3020234789)) (node (lf 3154468903) (lf 106390194929469984315408416) (lf 100065759117336) (lf 3154468903))))) (node (node (node (node (lf 141839281831940) (lf 11745452199) (lf 1013431976714698912) (lf 92369446043676)) (node (lf 1677893651) (lf 3825655833) (lf 130307833036972) (lf 1677893651)) (node (lf 8117414157133615939732) (lf 4899512325) (lf 3285391) (lf 8117414157133615939732)) (node (lf 3020201989) (lf 103367511432038939215052822) (lf 3547567) (lf 3020201989))) (node (node (lf 40134925950981) (lf 35737416572945) (lf 108203214782563847118569510) (lf 126456051843126)) (node (lf 47832446984211) (lf 103366643761306) (lf 111225898279995991999184944) (lf 47832446984211)) (node (lf 12819095703) (lf 99135754527527676485877828) (lf 3358995) (lf 12819095703)) (node (lf 100616656707747) (lf 14564384921) (lf 3539287) (lf 100616656707747))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 62129453998121) (lf 131956428636256)) (node (lf 84628054144109948558278664) (lf 11732412989545260630046) (lf 811091) (lf 84628054144109948558278664)) (node (lf 106113677910173) (lf 5436448837) (lf 3424553) (lf 106113677910173)) (node (lf 792726454291169416) (lf 6510321755) (lf 3539303) (lf 792726454291169416))) (node (node (lf 10805715081) (lf 169328549068820) (lf 7584194667) (lf 10805715081)) (node (lf 50031738724379) (lf 12819292319) (lf 208915397443676) (lf 50031738724379)) (node (lf 6644080675) (lf 12396644407632368042000) (lf 3359031) (lf 6644080675)) (node (lf 103915728511147) (lf 15101321375) (lf 3187075) (lf 103915728511147)))) (node (node (node (lf 10872832132) (lf 16040452263) (lf 876643) (lf 105564391079976)) (node (lf 1946329093) (lf 4362543145) (lf 1648379043718709294) (lf 1946329093)) (node (lf 1302559) (lf 13691822212) (lf 3449251) (lf 1302559)) (node (lf 95119098552453) (lf 122060287959238) (lf 3490121) (lf 95119098552453))) (node (node (lf 40134926082057) (lf 91880723694654925561987088) (lf 130857454854342) (lf 123158187999296)) (node (lf 100615985488019) (lf 103916399599773) (lf 132507192074417) (lf 100615985488019)) (node (lf 18144022470681) (lf 119310502125705) (lf 3424537) (lf 18144022470681)) (node (lf 127005875314855) (lf 14564270233) (lf 3408225) (lf 127005875314855))) (node (node (lf 253969) (lf 132503030800529) (lf 15638257833) (lf 253969)) (node (lf 84628054252200188107194376) (lf 12953575611) (lf 7986798679) (lf 84628054252200188107194376)) (node (lf 123708011454623) (lf 6241755205) (lf 3244331) (lf 123708011454623)) (node (lf 1044931881915957384) (lf 6241755165) (lf 3408241) (lf 1044931881915957384))) (node (node (lf 14027071633) (lf 65425170161687) (lf 7315742765) (lf 14027071633)) (node (lf 102814874558611) (lf 70922862583841) (lf 1949886) (lf 102814874558611)) (node (lf 11476983971) (lf 132506252353737) (lf 3522871) (lf 11476983971)) (node (lf 6936768500368374268044) (lf 1008928926708973726) (lf 3416479) (lf 6936768500368374268044)))) (node (node (node (lf 11074084997) (lf 35737416622121) (lf 1603340847951921188) (lf 126455112319016)) (node (lf 85771907383428) (lf 1531963) (lf 16175194343) (lf 85771907383428)) (node (lf 4228112407) (lf 14362935495) (lf 3178761) (lf 4228112407)) (node (lf 94569275629700) (lf 1777753) (lf 3260747) (lf 94569275629700))) (node (node (lf 92919001391241) (lf 132503030849709) (lf 7584161895) (lf 126457259802696)) (node (lf 963857191877664914) (lf 35738356244535) (lf 1085498367650955440) (lf 963857191877664914)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 3244315) (lf 35736342732825)) (node (lf 1035927981531660455) (lf 6241869851) (lf 3391845) (lf 1035927981531660455))) (node (node (lf 1433759) (lf 450611) (lf 15638012073) (lf 1433759)) (node (lf 720660063086346376) (lf 12953575599) (lf 1908953) (lf 720660063086346376)) (node (lf 123705863938193) (lf 15906480325) (lf 3178801) (lf 123705863938193)) (node (lf 102816082665643) (lf 121510666272924) (lf 3539313) (lf 102816082665643))) (node (node (lf 1812111379) (lf 105015642742935) (lf 7584194605) (lf 1812111379)) (node (lf 1286173) (lf 11806492703664302850080) (lf 8657969249) (lf 1286173)) (node (lf 2751766563) (lf 1008921229187940496) (lf 3277119) (lf 2751766563)) (node (lf 3288719403) (lf 106390194929471084095537184) (lf 3539325) (lf 3288719403)))) (node (node (node (lf 7231862348606289805445) (lf 26941055115281) (lf 1892455) (lf 105565330604086)) (node (lf 30238650343447) (lf 105015911211163) (lf 1080995317913796782) (lf 30238650343447)) (node (lf 14966595743) (lf 40136939708425) (lf 3244303) (lf 14966595743)) (node (lf 56628003282983) (lf 53332287234073) (lf 3359063) (lf 56628003282983))) (node (node (lf 42334217805837) (lf 106114751766697) (lf 57731273269289) (lf 1884262)) (node (lf 48929945346069) (lf 35738356211743) (lf 974899) (lf 48929945346069)) (node (lf 35736342700049) (lf 1794253) (lf 3178785) (lf 35736342700049)) (node (lf 89464347826474012186542088) (lf 14967087323) (lf 3359079) (lf 89464347826474012186542088))) (node (node (lf 3288473613) (lf 3959873587) (lf 16040960235) (lf 3288473613)) (node (lf 972865490711117960) (lf 12819325111) (lf 1007675) (lf 972865490711117960)) (node (lf 123708011454617) (lf 62128917192781) (lf 3424565) (lf 123708011454617)) (node (lf 1417261) (lf 52232909938719) (lf 3506547) (lf 1417261))) (node (node (lf 10403111059) (lf 12282282134) (lf 7315497005) (lf 10403111059)) (node (lf 121506840682651) (lf 106115624206496) (lf 3162371) (lf 121506840682651)) (node (lf 24741763391493) (lf 1761367) (lf 3440961) (lf 24741763391493)) (node (lf 4228243495) (lf 123710025179345) (lf 105563317338136) (lf 4228243495))))) (node (node (node (node (lf 1204357) (lf 12819226795) (lf 1013431976446263456) (lf 1277980)) (node (lf 1946329107) (lf 35737953558569) (lf 1957999) (lf 1946329107)) (node (lf 8117414157133615939724) (lf 1459208065542299652) (lf 3293443) (lf 8117414157133615939724)) (node (lf 368677) (lf 122610110881991) (lf 3227973) (lf 368677))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 131407277777095) (lf 131953610063926)) (node (lf 100615582834835) (lf 104466155389082) (lf 111225344864161882050265136) (lf 100615582834835)) (node (lf 14966579351) (lf 99135754527523827993837576) (lf 3227925) (lf 14966579351)) (node (lf 127004935774371) (lf 15101272265) (lf 3277149) (lf 127004935774371))) (node (node (lf 112710479126669) (lf 132503030833297) (lf 16175145191) (lf 131956831289446)) (node (lf 84628054252200188107210772) (lf 106115691405495) (lf 811059) (lf 84628054252200188107210772)) (node (lf 123705863954589) (lf 6241787981) (lf 3457321) (lf 123705863954589)) (node (lf 1044931881915957412) (lf 6241869853) (lf 3285391) (lf 1044931881915957412))) (node (node (lf 11879456905) (lf 1499191) (lf 7584194667) (lf 11879456905)) (node (lf 10404368998033204142098) (lf 7084410014100092207262) (lf 208915800096860) (lf 10404368998033204142098)) (node (lf 2886000675) (lf 132505178579145) (lf 3408183) (lf 2886000675)) (node (lf 103915460059301) (lf 14967070935) (lf 3219847) (lf 103915460059301)))) (node (node (node (lf 872488965) (lf 16040583343) (lf 811043) (lf 109962437656616)) (node (lf 10182728842672787832836) (lf 4362543129) (lf 1648378493627318318) (lf 10182728842672787832836)) (node (lf 2214846491) (lf 1630279) (lf 3482023) (lf 2214846491)) (node (lf 94569275629730) (lf 122060287959190) (lf 3162443) (lf 94569275629730))) (node (node (lf 9740205152083120300036) (lf 91882494582086001678942224) (lf 130857454854310) (lf 126456722931776)) (node (lf 118209782145171) (lf 106115557073053) (lf 1085498367919587536) (lf 118209782145171)) (node (lf 35736342749213) (lf 8560262142083443769540) (lf 3490073) (lf 35736342749213)) (node (lf 127005875298467) (lf 1008925627905540248) (lf 3490145) (lf 127005875298467))) (node (node (lf 148437157003280) (lf 132504104607889) (lf 16175145161) (lf 148437157003280)) (node (lf 119307280507029) (lf 106115691372719) (lf 7986798647) (lf 119307280507029)) (node (lf 88521223381137) (lf 7315497029) (lf 3309867) (lf 88521223381137)) (node (lf 1044931881915941000) (lf 12839366271999406604316) (lf 3441009) (lf 1044931881915941000))) (node (node (lf 14027202705) (lf 93696104730989123407855654) (lf 925805) (lf 14027202705)) (node (lf 120409073885339) (lf 11806208975238511067168) (lf 1818814) (lf 120409073885339)) (node (lf 93469629776035) (lf 123709085524113) (lf 3359035) (lf 93469629776035)) (node (lf 8707709976289488486540) (lf 1843297) (lf 3441021) (lf 8707709976289488486540)))) (node (node (node (lf 13221568645) (lf 62125695688745) (lf 1603338648525766692) (lf 131952670539816)) (node (lf 1237015) (lf 11585104751532957909034) (lf 16175194287) (lf 1237015)) (node (lf 6375858207) (lf 15436677319) (lf 3178765) (lf 6375858207)) (node (lf 1368103) (lf 53332287348809) (lf 3342667) (lf 1368103))) (node (node (lf 110511187435657) (lf 106114751783081) (lf 7047274569) (lf 131954818023496)) (node (lf 963870386419851410) (lf 35738356244527) (lf 1085497268139327664) (lf 963870386419851410)) (node (lf 53328528777241) (lf 8560262142083443753096) (lf 3277083) (lf 53328528777241)) (node (lf 1035927981531652258) (lf 8255168603) (lf 3424613) (lf 1035927981531652258))) (node (node (lf 11678236816) (lf 483379) (lf 1080992019110232232) (lf 11678236816)) (node (lf 972865490711134356) (lf 12953575583) (lf 1900760) (lf 972865490711134356)) (node (lf 123708011454621) (lf 15906611405) (lf 3211569) (lf 123708011454621)) (node (lf 102815948431523) (lf 1826911) (lf 3359091) (lf 102815948431523))) (node (node (lf 5570256915) (lf 104465886920854) (lf 62129722466349) (lf 5570256915)) (node (lf 51129237069845) (lf 106115624304816) (lf 8657969217) (lf 51129237069845)) (node (lf 3020202019) (lf 6107619411) (lf 3350935) (lf 3020202019)) (node (lf 3288719399) (lf 106390194929471084095471648) (lf 3383707) (lf 3288719399)))) (node (node (node (lf 1122313) (lf 62125695672361) (lf 108203214782563847118798918) (lf 109963377180726)) (node (lf 47830836387863) (lf 855787295844155546) (lf 1974385) (lf 47830836387863)) (node (lf 10671579287) (lf 44535120453641) (lf 3260687) (lf 10671579287)) (node (lf 56628540153895) (lf 123709622509769) (lf 3408215) (lf 56628540153895))) (node (node (lf 9887797112474236461060) (lf 97318390276241) (lf 7584161865) (lf 1966192)) (node (lf 18143619751945) (lf 34638576148527) (lf 1007715) (lf 18143619751945)) (node (lf 53330676293657) (lf 1925325) (lf 3309863) (lf 53330676293657)) (node (lf 89464347826477860678565896) (lf 14967070875) (lf 3408231) (lf 89464347826477860678565896))) (node (node (lf 2214731785) (lf 169328549183524) (lf 16040943787) (lf 2214731785)) (node (lf 1269787) (lf 12819325103) (lf 8255266875) (lf 1269787)) (node (lf 123708011454609) (lf 62128917192777) (lf 3473717) (lf 123708011454609)) (node (lf 11068532859376786292772) (lf 1576312102422495262) (lf 3228023) (lf 11068532859376786292772))) (node (node (lf 84672462880915) (lf 104465886920854) (lf 132507057873069) (lf 84672462880915)) (node (lf 121508719730837) (lf 106115489988768) (lf 3195139) (lf 121508719730837)) (node (lf 3020234789) (lf 103367511432038939215151174) (lf 3473729) (lf 3020234789)) (node (lf 7449468967) (lf 123710025179297) (lf 1245208) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51e0aa814700ad 0x192628c85e50aa9 0x12d2325c5ed0ab5 0x1382326c373049a) (w 0x14342ae464f89ba 0x73c0b581b68ca3 0xd041ea4653839a 0x14042f0859287ab)) (q (w 0x160a32ac0050676 0x95413045838a26 0x19662e985b88caf 0x197620a865b8abe) (w 0x14280c5030a01 0x13fc2f3851a8a07 0x15f232fc005009e 0x17dc2b246618bc6))) (q (q (w 0x16f2332c5790cc7 0x19a62d986678bee 0x5fc0cf84150842 0x17aa335c4cf0816) (w 0x19be2bd866d8bda 0x95c130467185e6 0x19d632885ee8ce7 0x19de12b84e504c2)) (q (w 0x97a33cc28f05e5 0x19f612b867b8306 0x73233fc25504dd 0x194a340c24d006a) (w 0xb5c1258057006a 0x5340af80568ca7 0x1a160a980568d07 0x97a343c18704bd)))) (q (q (q (w 0xf2c1fa468982f6 0x1a360ac80568d17 0x142e027850b0a45 0xa8a291c04503e5) (w 0x179428a468f81d2 0x1a46027802f0a32 0x1a4e125814905f9 0x194a2ebc5d70995)) (q (w 0x1a3417e465385a6 0x18d2329c6530d26 0x17dc2f446358872 0x156c2f6852a8d1b) (w 0x158e28985628ab7 0x15b2349c1ad0861 0x19b42e6456d8a26 0x17ac2f685ac8d2b))) (q (q (w 0x16be2d885ae8b5b 0x2d234bc66f05e9 0x1a6613c827d024a 0x164234dc12709dd) (w 0x13c19d851b0bce 0x122e24584890d3b 0x31c2b285f70a51 0x1a7e2fb85ca8acb)) (q (w 0x1502350c12301e5 0xf8c27546a38cc6 0x16de2f185b68d4b 0x152a353c36d0669) (w 0x192c2bd454b8bce 0x14ce2f385328d53 0x64a07dc3cb01f5 0x1aae0e781cd02d6))))) (q (q (q (q (w 0x1734356c5ed0b69 0x1ac611b80568d5f 0x14ea2a8c5d30aa1 0x143c2af453b8a26) (w 0x80408d80568d67 0xb2e16580568237 0x17c235ac2d309d9 0x137427146b78ba6)) (q (w 0x1aee24a84ec8d73 0x1af617a86a904c9 0x135a35fc6a905e9 0x6a402b46c1875a) (w 0x16f634f85bc8d87 0x5ae0e6816b039d 0x1a7e16a82d700ad 0x9ea362c4550d81))) (q (q (w 0x8c402b46c785ba 0xb2e16482ca8d93 0xb6e07482db0545 0x13ba365c1d70549) (w 0xb8402b46cd87c6 0x144429c46cf85be 0x14e616c82a08a23 0x1fa2c8c5910675)) (q (w 0x75429c407f81da 0x14e416d80568a73 0x14e626184e285b7 0x105c368c65b04bd) (w 0x1052369c4bf0986 0x95c12f46d58816 0x1ac10180568daf 0x93c11d80568db3)))) (q (q (q (w 0x8e611c80568477 0x15a346c68d0add 0x124421646db8152 0x47403580568923) (w 0x147c2e385748dbb 0xb1602782c50aeb 0x1b7e0ac824905f9 0x63e0c780090329)) (q (w 0x145a0cac5f70b39 0xcec01f858f0bca 0x138201fc35d06c6 0x163e27c813f0d2e) (w 0x167617e83e50475 0x1b860cf843d0379 0x1b8e21c819f0375 0x1b9620a84bf09c1))) (q (q (w 0xbc22dac5b50bd6 0x137415a84e10cde 0xbfc16b86848bd7 0x9ba337c2af05ee) (w 0x9f2342c4cf033e 0x95c34446e78156 0x139425f84148dd3 0x143c2f785b90dd7)) (q (w 0x14362ae855f0a1a 0x14ba2aec6610a59 0xafc137452f8b62 0x12c0f9419b8336) (w 0xcec28285948ddb 0x5f40df45058b4e 0x165622984b682fb 0x150a2d3c0ab0721)))))) (q (q (q (q (q (w 0x164c19d46ef8d5a 0x6fc33085448b27 0x19860d682788a8b 0x332287c50f0a8d) (w 0x146c02746f18ab6 0x144e28985308a37 0x1382296c5e30a59 0x1adc2dc453188de)) (q (w 0x1926324804e8b73 0x8cc02b422d845a 0xc4421146b78486 0xa7e074829e8de7) (w 0x1bd605084d104e1 0x12a20d2c1a50d31 0x1be627086f78d2a 0x9922a3c6b30a8d))) (q (q (w 0x65c13e46b3851e 0x1bf612a825e8df7 0x113c37fc3a709ad 0xbbc33286f48e03) (w 0xbbe14482b504ba 0x1394381c5b90829 0x9ca382c4c3098e 0x156c130470784aa)) (q (w 0x16d2385c0cd0e13 0x1bbc20a45b58bda 0x1bbe20584390dc6 0x1c360c18441037d) (w 0x30a387c66505e5 0xcea388c2610ab6 0xf2c271433b8b2e 0x135a389c4dd0b2f)))) (q (q (q (w 0x199c2a0471588a2 0x1c661d0838e8e2f 0x1c4612a80890e21 0x32238dc4950859) (w 0x17842c3471d8142 0x179427e80048b0f 0xddc1ec837e89fb 0x1c7e12b826287b3)) (q (w 0x62c0d381d702dd 0x62c0eb81ec8e43 0x1c9624a84ea8e47 0x6ae0d5849b085d) (w 0xf52393c24900ad 0xb9402b43d5867e 0x924358472985c6 0x1a7c1f284f08d63))) (q (q (w 0x1cb61f1838c8e57 0x97a397c2550d11 0x15a398c7050a1a 0x252167c2d1059e) (w 0x11741a140198032 0x117625a84b706ae 0x9ec13c80a90d85 0x112424a84b48d87)) (q (w 0x1cd616682fa8e67 0x1a1239bc0450201 0x171c28f473984aa 0xb0c2ba804e8a3f) (w 0x14642f2853c8587 0x1254258453d809e 0xaac347823a8aeb 0x171e1558735059a))))) (q (q (q (q (w 0x13b2347c1830bf1 0x76415047358926 0xef4277473b855a 0x9e40d486828e7b) (w 0x2c6058827a8e7f 0x39c00285010a69 0x14d60eb82a08a03 0x8d6123823500ad)) (q (w 0x10022ebc5f70bad 0x1d061f1836d073e 0x46a3a1c4c70829 0x17dc2b7406b80d6) (w 0x15be04b83908237 0x13a27fc4ff0009 0xf8c201451f8a3e 0x1d1e16982fc8e8b))) (q (q (w 0x19aa3a4c40b0841 0xa14388466b8872 0x142628480048e23 0x13a002c5070009) (w 0x146402745078a3a 0x13e290804e8a33 0xdea03cc52500f1 0x1764265437b8b36)) (q (w 0x14862ed84ca8a3b 0x134a265c5dd0995 0x17dc03c44d38bbe 0x14962e985c080f3) (w 0x16322cdc5d30ba1 0x16c42d1458d8b62 0x15c62f685708b47 0x162a28ec5ed0a39)))) (q (q (q (w 0x178c290458b8bc6 0x154e2c285528a43 0x14622a4c5850a91 0x179c27f45198bca) (w 0x16162f3859089ff 0xdea293c5e10a4d 0x1784269437b8bc2 0x162d5800489a7)) (q (w 0x1422027c5ab009d 0xab416d45098aee 0x15de23f834285b7 0x11e42c9459183de) (w 0x7641a145ab8a06 0x170612a82708b63 0x15a2e8c1830c09 0x175a14fc2cb053e))) (q (q (w 0x90c14f42cb881a 0x1c2119c2a90466 0xb7415042438062 0x96412d8502853f) (w 0x96e16e82a684b3 0x9842e9c64b0acd 0xa8a2ecc2550b82 0x126423045db81da)) (q (w 0x148e15685228933 0x177610c84670d39 0x177e156804503d9 0x94a2f0c17f037d) (w 0x157406645e380a2 0xa1c14485f88abb 0x179611184a88513 0x6fa2f3c3a10e89))))))) (q (q (q (q (q (q (w 0x108a222c02d088a 0xe1c27545ed8816 0x67c21c85ec870f 0x1abc25245ed899e) (w 0x14a60ca85288bef 0x1052302c17f0829 0x1ab42c446af8cb2 0x10522c4c327082e)) (q (w 0x157a3a2c40b0872 0x1afc339474b8a4a 0x1d362a381be8d7f 0x1ada3a7c38b04f9) (w 0xb4617f82f905a2 0x1d46159848709d9 0x10ba3a9c6a904bd 0x10523aac1bb032e))) (q (q (w 0x2d2232c465081a 0x59c14d47578016 0x85415b82f08eb3 0x5d60ba84148eb7) (w 0x10123aec2b309d9 0x8740df475f86d2 0xb061608270843b 0x5f23b0c13d0a0d)) (q (w 0x103c0ba40218042 0x5f6169827a82eb 0xbd21e7c505079d 0x1a12282c225027a) (w 0x124c275476384ba 0x1d9e26284228ecb 0xb0612e809d0581 0xa620cdc25d0335)))) (q (q (q (w 0x43e15c82f3021e 0x17ba3b4c40d0c09 0xd74245458b8b16 0xd7625484a506c6) (w 0xd8e070812d01f1 0x122e14582930c39 0x1dae1b683a70811 0x97a302c47b0c09)) (q (w 0x60c3b6c4e10cea 0x1a54251476f88de 0x13823b9c4e10ee3 0x12923bac6590be2) (w 0x1d7413746958d2a 0x133c0cf8421090e 0x1a5c27347778516 0xf8c34184068ef3))) (q (q (w 0x26c32f4683892e 0xf74283409f813e 0xde428183dd8b26 0x195232fc383070a) (w 0x1da23bdc37706f2 0xda4204476988d6 0x1df6292856886d3 0xbf2396c3a10e59)) (q (w 0x93411c473f8e7e 0x8140b681da8473 0xbd4008855c83b7 0x13b22aec08b0d7a) (w 0x25235ec20b041a 0x25606d80d9029e 0xaf406cc13305e5 0xa8415580f28eff))))) (q (q (q (q (w 0x151417a4781854e 0xa4c11384448a8b 0x1e162d185c28f07 0x14a61c08529018d) (w 0x11123c3c5d70ab1 0x87c22247898a8e 0x1e2e12482fe888b 0x19ea2dec5bd083d)) (q (w 0xc4420f478d84aa 0x1d160c187448f1f 0x1e461bf84c5083d 0xc5a3c9c30504b1) (w 0x17023cac3190746 0xd7c1fc45658aca 0x1e163c283848f2f 0x1be23ccc3db0589))) (q (q (w 0x13823cdc46f087e 0x177434e879d89b2 0x119c3ce479f8432 0x106c36987748f3b) (w 0x9ea369c28d0306 0xb4c1c4c4ef0712 0x13bc1ff859c8f43 0x1134349459d85a6)) (q (w 0x1bde37b84e68f47 0x1ad208cc11904f5 0x60c36a47a5895a 0x1d0c12f46d588de) (w 0x150c32586ad0e87 0x1c3623781830e1a 0x13fc12c808504c1 0x9623d3c51b0a0e)))) (q (q (q (w 0x1bc435947a98116 0x1eae1478089026a 0x9e23d6c21f0ded 0x1ebe16986b50852) (w 0xbd22cfc66d0b3d 0x1a723d8c2250282 0xbd43bf82bb0282 0xc7421147b385e2)) (q (w 0x1ed6267819f0dc2 0xf2426c85830f65 0x1bdc37c85d5078a 0x164a2eac4f70952) (w 0x138c2708351078a 0xf1426d84e28def 0x1ede22684d68f67 0x136c1ec859f09c5))) (q (q (w 0x167e1d284d687b3 0x1c6a3dcc44f09ad 0x131c21147bb888e 0x16842b6852504e6) (w 0x108a2d0c4cf0b4a 0x132426282730efa 0xe6c18885a10706 0x17723dec4cf0142)) (q (w 0x1776115847388e6 0x13ba3dfc5130195 0x8dc34f82f90dba 0x13e417a42378492) (w 0x11f411746dd827e 0x136426d84730d3a 0x14642aa84e309ce 0x136423684e088e7)))))) (q (q (q (q (q (w 0x1e7c19d822f0f83 0x155423983c50792 0xaec15e850b0a32 0x12b4395447389f2) (w 0xf02395c24f0476 0x4a427640eb81d6 0x1b623e1c49509d6 0xb4c17c82f70232)) (q (w 0x1f160a280568233 0x1f123e3c2410dd9 0x60c20d47c582a6 0x1f2e0bc85028f93) (w 0x1f3612f84c7082d 0x96427f808704c1 0x10823e7c1790312 0x13b20fbc1f903ee))) (q (q (w 0x13823e8c49b05aa 0xbda3e9c4d908d2 0x82c0b747d585a6 0xa341784207840e) (w 0xcb418a47d7844e 0x1f6604485fe865b 0x1c005823f0325 0xcb434c81cb039a)) (q (w 0x135c196c27d0716 0x83c13e812500ae 0x6b43498279085e 0x19c0e5438b889a) (w 0x6406e41cb838e 0xc540e683ad00d6 0xe2c05380ab006a 0x83c09280570396)))) (q (q (q (w 0x1a4c217827d04f2 0x64200cc44d035a 0xc320c8c0070016 0xa0c30e4017802e) (w 0xa0430541cb851a 0x17f2349c1cb0c1a 0x17e23edc28d0522 0x1f6e3ed860d051e)) (q (w 0x13ba215c42b062d 0x8c06647dd87c2 0x47c05a40238116 0x39c26f8298819b) (w 0x147e28f85370d3a 0x13ba29bc2850c4d 0x15c34f82fd023a 0x102c21a84148fbf))) (q (q (w 0x13b23f1c46f0fc3 0xb5616a87e5892e 0x9e417e81a90f89 0x97431447e785a6) (w 0x98e26182628fd3 0x18823f5c28f0c55 0x88c30c47ed850a 0x115437f47ef8c56)) (q (w 0x1fce1aa84b68fe3 0x15c34dc69b04f5 0x6b419647f58e52 0x1f603e80cc865b) (w 0xcca066c7ed0bfd 0xd04186849d06e2 0xfb401c8007067a 0x49c02b8319016a))))) (q (q (q (q (w 0x9ec27686bd035a 0x1fde22a84ef04f2 0x3343fb82d30fd5 0x1fe61d183ef0bfe) (w 0x135a3fdc4f509cd 0x1fda3fcc4550ff2 0x18b426b82d30746 0x115414787f90dfe)) (q (w 0x73a066c0cd0bfe 0x8fc018862d831a 0x11bc3ba87e28fef 0x138426083828eeb) (w 0x16fc2e1866d0b46 0x1334237840b0846 0x6a417182788ff3 0x16b62d684e68ffb))) (q (q (w 0xfee09b83cb07f6 0x128a1fbc3d707ed 0x12540db45bd8b7a 0x19425a81cd02d6) (w 0xb5417f87df00da 0x8de22882370faa 0x1c6c24a83870629 0x1f5621384ea870f)) (q (w 0xfea3ffc2b309dd 0x20061ce835f09ea 0x1cfc3f3863b0c0e 0x9ec09380570492) (w 0x1fb43fe82d309de 0x18cc23785ff0fd6 0x1c9c3a34249819a 0xb4c27783ff07ca)))) (q (q (q (w 0xffc1fe80708e4f 0xe0c2d184ca87fb 0x200e16e84ec8997 0x17fa402c669083d) (w 0x16743f648078fd6 0x135a2cec45109ae 0x9e439f87270386 0x167429b82d30ffa)) (q (w 0x14de40382490bfe 0x6da124c2490c7d 0x1b40e6816b0e8e 0xbf22cec24b00d2) (w 0x1941c9872789d2 0x144005816b0166 0x7ac00a81928167 0x2cc0db81c7039a))) (q (q (w 0x167425b84b50f42 0xe1c1d78237062e 0x92c16a84d70fbe 0x14dc066824908a2) (w 0xdd2059c5ff0fd6 0x12c425a835300da 0x6b43a7831482d7 0x49413c41938f46)) (q (w 0xc1432a423784fa 0x1f4c37b42498606 0x10dc20586f28a6f 0x69600581a48b3b) (w 0x1bce14282910c15 0x1cfe0c384710fc1 0x6a60d482d904f1 0x1e02163c2c704f1)))))))) (q (q (q (q (q (q (q (w 0x3ca08fc2a7023e 0xa8c038835901fa 0x540f381e303d2 0x5602180070036) (w 0x6e20584370829 0x101c200815507a9 0x10e24e831706de 0x3f61cd8709018d)) (q (w 0x105a0f1c43d0f79 0x36a0f3c3050312 0x14401a81e9816e 0xf5633a84e685b3) (w 0x19fa0f1c19f03c5 0x14943b344018e1e 0x9cc2d085690706 0x168615a85d88707))) (q (q (w 0x135a384c1d90549 0x151c12f470f8756 0x1d3e0b681b28a8f 0x78a3b3c0b90165) (w 0xa4c28241e38516 0x1ef624087c68a0b 0x168221dc43b0da9 0xa3c2ae45a18502)) (q (w 0x159614285648abb 0xe0a36ac43d0f69 0x8ac3cf438389a2 0x1e36141878c8f3f) (w 0x1fe2386c4410e19 0x14c02147b5886a 0x1e7e27b879e8087 0xf023e3c03501a9)))) (q (q (q (w 0xeac38a43c181de 0x42607781088fc3 0x105a2b6c56d0b75 0x1ab428785250daa) (w 0x67c13985670ad2 0x60c2058255099e 0x110c2f045258506 0x50e29e81428ad3)) (q (w 0x5ce0c081730a05 0x14da0c0c19309ad 0x19b4359825f0f52 0xdac00a41938c96) (w 0x3424086ed002b 0xa8407781d70b62 0xab415182db0bb6 0x18a41628607021a))) (q (q (w 0x1acc36b86210fb2 0xacc14980b90f1a 0x54006453d8306 0x3bc29181d70b62) (w 0xa8c16d85db0542 0xaf43148621055a 0x181c34e810d0572 0x118c23c83cb078a)) (q (w 0x17bc3e984e109c6 0x18fc30c853d0ca2 0x84410a82270436 0x64c2bd86dd0a0a) (w 0x60c27c82b30526 0x76400a83428a7b 0x3e200ac1d500ae 0x322f0c3cb0fb2))))) (q (q (q (q (w 0x560eb8191002a 0xd0c00a84810dd9 0x1cec15082a301de 0x44c2f08607055a) (w 0x139a00ac2b3021a 0x5434e84790792 0x89c10d863f0c32 0x1b742828211042a)) (q (w 0x1944288857d0bde 0x136c12f86290ac2 0x2e426184dd09b2 0x13e414981b9027e) (w 0x7200ac53d0306 0xa8a086c18f0612 0x7540f6411381de 0x1c7c33a84e4831f))) (q (q (w 0x13c2e4419189ba 0x12d41a984b083ab 0xc2616682a08527 0x3be15680ef0d95) (w 0x982282c08d04b1 0x1446325866d0a72 0x1e3229ec4b909c1 0xa1e14382f10d52)) (q (w 0x17861d283ad0629 0x18da354c46f0835 0x14d231bc4410886 0x15b434246b3855a) (w 0x10d430a456d84aa 0x110432346cb8c2e 0x1642365c6cb0872 0x1c322c8c1ef0902)))) (q (q (q (w 0x11436746d5805a 0x1ea612a86f48ddb 0x1bb407782350b21 0xab415082a50242) (w 0x112c18c412183ae 0x10ea198c3370662 0x18bc19bc61d0ada 0x16460c186168adb)) (q (w 0x1c8c364c23f0d91 0xab437685348fd7 0x1f5c2da857a8ddb 0x42a3fcc44109ee) (w 0x1ce2085c0810786 0x14d2351c6e30d46 0x12ec13746e38566 0xd5c083426f898e))) (q (q (w 0xacc3fc862a9013 0x7bc119846f0542 0xab40eb81710dda 0x3bc24c83429017) (w 0xe9c185449983ae 0x19141e9840906b2 0x1b3c143806f09f2 0x189c15082b300d6)) (q (w 0x2424c880b0c62 0x7bc11981210422 0xa1e0eb86ed055a 0xa7a185c6e30ff1) (w 0xa1e156828703ae 0xd660eb82ad053d 0x14d22adc55b018d 0xb2615687c50592)))))) (q (q (q (q (q (w 0x75c156823305fd 0xc3419842c98592 0x191639086108663 0x7c2390c2c90c55) (w 0x1bb40eb82ad050e 0x19642f786e4850f 0x1882405c55f0ca2 0x18fa406c80b0f1a)) (q (w 0x2036406880f89ee 0x118c40684410c7d 0x19140908721050e 0xa1e322818306b2) (w 0x14d415981830ff1 0x6d21acc463055a 0x75c0b78207053e 0x1a4c261825e840f))) (q (q (w 0x16ec14f85630eea 0x185410381710fc6 0x81e27b82e903ae 0x14d41ac8645850e) (w 0x75c15280e90fd6 0x16441acc2ad0dda 0xa9407487eb08fe 0x3bc0eb86ed0686)) (q (w 0xa7c4064721855a 0x1c8423182870d96 0xa9407487eb0c2e 0xd6415686ed03ae) (w 0xd66077834308fe 0xd0c23f82c90c61 0xcda390c35901de 0xa1c317829f0396)))) (q (q (q (w 0x14d415981d70592 0xb263908359055a 0xd6416483090c19 0x75c15280e90fd6) (w 0x185a164c2ad0dda 0x1fac29a860d0c8a 0xb240f782350466 0xab415280e90dda)) (q (w 0xb2424c433783ae 0x166c23784a486b3 0x126627b87d70afe 0x15fe32386a30c4d) (w 0x72c2bf84990ad9 0xcdc1ac86cb053e 0x8441198235090e 0x7c40f7846102e2))) (q (q (w 0xacc07487eb0592 0x1bb41a18535054a 0x3be15680ef03ae 0x14e2119c1cb0ad9) (w 0x19b412f82650216 0x13dc3eb857b0c96 0x72c159806b0466 0x42e15686ed0a6a)) (q (w 0x118c18586e30465 0x75c376810b03de 0x6d40b7410b855a 0x6e40f682a10402) (w 0x75c376810b02e2 0x4842bf410b855a 0xacc08581710396 0x164437741218422))))) (q (q (q (q (w 0x18c43238627051a 0x4840f884630902 0xab40eb86ed0422 0x48608581b901de) (w 0x5c4365880d0c61 0x7bc0f684630902 0x3bc15681d70dda 0x14d2085c10b0372)) (q (w 0x42e156810b0242 0x1204090c2070c2d 0x75c39181ef0c1a 0x1834156812082df) (w 0x48412386ce8243 0x1bb4077810b02de 0x2022090c6b3055a 0x62c3f581f101d2))) (q (q (w 0x1acc0b7806b0242 0xab40eb86ed0216 0xab40eb830901de 0xa1c15681d7053e) (w 0x954140825e80d7 0x1cfc21a85f681d3 0x61c36840ef88e2 0x954140810b8e7e)) (q (w 0x60c36887448243 0x1d1432d86d682df 0xa0c39741b58306 0x75e110869c8397) (w 0x1bba0f7c2830e71 0x5ec13241f18506 0x8ce053827c840f 0x5ce37b808502e5)))) (q (q (q (w 0x177214fc50504c9 0xc441bf42a5876a 0x50411582f48593 0xc2e0bc87a68613) (w 0xcde1fa834707f1 0xd6625e875305e9 0xfd625e8547037d 0x6f2230c4410829)) (q (w 0x18cc01684430a8e 0x126614884bd0306 0x97a1e0c3d10781 0x60c14884bd0ac6) (w 0x1134225860e8a0b 0x1a403781cc8a6b 0x1874267862e80d3 0x151e32e825e8a73))) (q (q (w 0x15b625c84f90b2d 0x9b423980290195 0x15f42f786dd05e6 0x4fc2b086510a5e) (w 0x5cc130426d873a 0x119c2bd864b0cda 0x89c2c786dd06b2 0x12e425e813f0c7e)) (q (w 0x17bc29841738c22 0x60c30444678972 0x1334311457f830e 0x189c26786468b2f) (w 0x189426886408bef 0x165e26785968c13 0x183630a84cd0c25 0x184e32384cd0c85))))))) (q (q (q (q (q (q (w 0x185230bc4430c69 0x185e30b860f086e 0xfd42af84a10d5d 0x12ec25e818304be) (w 0x18761f187d48943 0x1822250c02d0941 0x133c30545978b2e 0x1884267863c8c13)) (q (w 0x18cc250876e8c47 0x10ba250c4b9097a 0x13ec17a4625892a 0x133431c4627827e) (w 0x7ec14b462f8c7a 0x88c31346318a3e 0x12f427b876e8c4f 0x134c28346358972))) (q (q (w 0x190e03e82a28c83 0x19e43d381170f2d 0x17cc2c185630b5e 0x5e411582190bea) (w 0x1dd43cd853d0312 0x64c2bd411788de 0x184400a818305e6 0xd7c08b863c802b)) (q (w 0x45e09f828f0972 0x16ea08cc1190d69 0x12ec0c184150a0a 0x1dba282c63f08de) (w 0xe8c319464589ea 0xabc30c46478c5e 0x1dd430381870cbb 0x18fc23784f51002)))) (q (q (q (w 0x134431046a38c7a 0x13e40b944d18c72 0x12e425e864482e7 0x5ce0b9863a8c8b) (w 0x18fa357c44b0dfd 0x1212359c6110c6a 0x12bc19e8341046a 0xca41d383ed0e66)) (q (w 0x1f0c26b84eb062a 0x1b8e22384950e36 0x1bb631f86450c75 0x1abc31f86370941) (w 0x1abe30886e30dda 0x1bb625c84f70a61 0x135c3fa832d0f45 0x2e40d584d1089a))) (q (q (w 0x1842196c6af089a 0x2cc19686af8522 0x1cb2196c0b9065a 0x128431f461d8c3a) (w 0x10cc223844b0c22 0x18dc28244a189ae 0x13541d183870c22 0x135a250c32d0942)) (q (w 0x1bcc3ed87af0f42 0x128619680b90942 0x8c0bc877f0f4d 0x97c10c822b0b06) (w 0x9b42c785f50a5a 0x1bb409f8467073a 0x188431d863308de 0x18fc27b84b9097a))))) (q (q (q (q (w 0x1edc25040238c56 0xe840dc802284db 0x113419683a30302 0xe8c1c384a104da) (w 0x1284226832d04da 0x8e25080b90166 0x158c33786870c31 0x1be430385f50422)) (q (w 0x10fc1af880109c2 0x18ec319846f09ea 0x6ac25c84bd0c7e 0x135c19683a10746) (w 0xe1c2508023089a 0x128422684d70746 0x2e425080b3065a 0x183431a86128047))) (q (q (w 0x15a136c0230357 0x13ac092820f0086 0x1b3439683e30e32 0x18ac011817304da) (w 0x18ac0d581730742 0x8c31741258046 0x13e409f801482e7 0x6ae24b8056802b)) (q (w 0x5cc1d187b90249 0x12e400a863a824b 0xc5c0b9872d0c56 0x135a00ac023024a) (w 0x5cc1d1801508aa 0x45c38a863e824b 0x18ec27c8633073a 0x49400a862b0046)))) (q (q (q (w 0x45e396862e802b 0x8c0928317002a 0xed404285aa802b 0x14f43e984e302f2) (w 0x64c14c826103ce 0x46c32586ad0cda 0x19e431485790af6 0x10dc1c482b305ba)) (q (w 0x13e409f86230c7a 0x12f41d7863b0c8e 0x8c05c84bb0972 0x64c1d0862e8327) (w 0x49400a862b0046 0x18fa00ac0b9100e 0x184426b844f0c8a 0x1a0c02141258c76))) (q (q (w 0x1a7c1c684eb06de 0x4940b986cd07c6 0x18ba021c0150046 0x10e01180430746) (w 0xb4c13c81970931 0x5401186110c46 0x182430a40438086 0x135c1d18172824b)) (q (w 0xbda0c9c04308aa 0x188c31982d30d46 0x64c00a80230972 0x49c358804308a2) (w 0x10c1c8838d09ae 0x8c0c98317002a 0x188a021c63b02e6 0x8c0b980430f42)))))) (q (q (q (q (q (w 0x64c18b8117002a 0x2cc35780158046 0x1c6a00ac0b9002a 0x25c06540238892) (w 0x125422484ae8087 0x5ce405825e822f 0x8a0c9c4950d49 0xb7413f426d8626)) (q (w 0xcb61a683248627 0x252185c30b04bd 0x2e0058009006e 0x169a04ac3170b4d) (w 0xc5a1d7c6e70856 0x135c215c44d08aa 0xe461d280ab0722 0x17e43ed86350c05))) (q (q (w 0x1a542704449802a 0x126631a860e88cf 0x18ca250c03700ad 0x184225dc639072e) (w 0x1b8c26ac6b3051a 0x19d429b44e38c56 0x180434784f904be 0x5425c84bd0fb6)) (q (w 0x138c1be84d30b3e 0xeba269c267083a 0x111c2258449074a 0xebe31584e309a6) (w 0x6ca269c0150bfd 0x9ec17187290016 0x2e05583a50dce 0xc5a271c3a50b4d)))) (q (q (q (w 0x18bc26984e30016 0x111c37f400b875e 0xebc18a871a875f 0x18ac00584d5088e) (w 0x1f5426b43af8c5e 0x13561d083e309c6 0x1c9426a84490bf9 0xc5a26ac3e3002a)) (q (w 0x1354224872d0e02 0xf8c055838e8893 0x11242fe44d58742 0x5400583af09aa) (w 0x113436281808017 0x1b0a1c5c38b002b 0xe2c31743af8e52 0x15c39480b08717))) (q (q (w 0xe2c1c884d28893 0x1bc258400b8016 0x112c2cf438b895e 0xe4600584d109a6) (w 0x49431a87b90bed 0xe9434983910a72 0x49600584d309a2 0x1624780050b91)) (q (w 0x4ee09d86970ad9 0x44413581fd0c81 0x19442be835905e2 0x6ec27b84bd04be) (w 0xfd42af802b0a1e 0x13441be84bd04be 0x126424f8637044e 0x60c092800b0d26))))) (q (q (q (q (w 0x1aea088c611083a 0x15f4178863f0566 0x6c414382e6824b 0x10bc27687c30d7a) (w 0x16442e88495088e 0x494328825f0afe 0x49634984bd0276 0x118c24a84470961)) (q (w 0x4ee25c84e10c7e 0x4ec2fa85630cf5 0x1a4c25e81250422 0x1a9431d412589f2) (w 0x49431f84950277 0x2c088861109a2 0x44600586230c56 0x49615d821905e1))) (q (q (w 0x2c268859f09a5 0x2c3118111089a 0x4463d784d68017 0x3435b80630219) (w 0x34c1f682fd067a 0x1440ac80a7019e 0x1fd40d784ef04f6 0x1b0438782d3002a)) (q (w 0x135c2f084310fa2 0x134200ac4d309a2 0x40c15840d38222 0x1adc03183bd077e) (w 0x46417e805707da 0x9dc06780d10152 0x1ad42778429058e 0x13441d582d30fa2)))) (q (q (q (w 0x56269801501a6 0x18ec30882830c89 0x1134088863f0c42 0x541d284d7088e) (w 0xe9426b861d09a6 0xbf200ac4d3002a 0xd040ac849d0f4a 0x2a410683ed00ae)) (q (w 0x1ad413c84ef0156 0x135c31182d304f6 0x18ba031c4d3002a 0x18c00a84d3074a) (w 0xdc19840638016 0x15c1b7833f0012 0x2a422b849d0366 0x9e40e1872b0406))) (q (q (w 0x13543a3827b0d6a 0xeac0ae870f05a6 0x101c1958316806f 0xdc2cb83e30e5a) (w 0x18c1d5870f02ba 0x2e005801509a6 0x560ac814900ad 0x78201bc70309c1)) (q (w 0x15a01ec477007a 0xdc4399406387d6 0x18e03184ee8157 0x33e091811d0201) (w 0x34e04880930019 0x32086c29f04bd 0x8140d94111831a 0xa8208cc27f0542))))))))) (q (q (q (q (q (q (q (q (w 0x15a0d7c27f02da 0x4620d8c0ed0e6e 0x8143a74119835e 0x62c36481c4835f) (w 0x102c21c86048387 0x89e1e58510840b 0x1e1208ac1150701 0x9ae2ce83970622)) (q (w 0x151a047c527011d 0x18ca13bc4c3097e 0x73213fc3850622 0x19b435c42878472) (w 0xa1e2288286853f 0x1d22150c18704c9 0x1c241a142c7833e 0x8c40c7432b81da))) (q (q (w 0x11c41af85e4831f 0x5dc27f4231887e 0x141c3e7810c8663 0x4be097810d8a36) (w 0xcfe343847b07a9 0xd461a683510835 0xd6622681ad038d 0x6021c8c649045d)) (q (w 0x14442954181889a 0x75e3e081d6872f 0x182a1dec21b0ad1 0x11a420a43d58ece) (w 0x114e22986a687eb 0xf4c19544778632 0x3b4082848f87a2 0x41e0a381068933)))) (q (q (q (w 0x40225cc1310ec1 0xf4422e4101853a 0x8ac10c812e853b 0x160c2b182f105e6) (w 0x8ac09c82f4825f 0x1176005867e8273 0x1f1a25ec00b0b81 0xab4195415982b2)) (q (w 0x134e266859c8657 0x123a1eac48b07a9 0x10f4292448b855a 0x135600585a0891f) (w 0xc220f8c18303e1 0x10e4163430989f6 0x12661568498858f 0x1592271c00b0bb1))) (q (q (w 0xa340da45058016 0x6c615681b0836b 0x9fa135c4cd04d5 0x2c200427f899a) (w 0xf661e283d88803 0x1002163c4cf058d 0x84c0eb44018502 0x144623c841283af)) (q (w 0x7be3c685d303dd 0x110c18184790da5 0xec41bb837e8a4b 0x86e10d85448763) (w 0x107a293c481096d 0x162c270452d8822 0xc9e1818479064e 0x40602281010bbd))))) (q (q (q (q (w 0xcea025c04b020d 0x992083c47d08da 0x19f2236c0890de2 0x11f60c184430e9a) (w 0x140c12c817704bd 0x95c3c386728a6f 0x14f603083908a73 0xcda2a2c3730485)) (q (w 0xefc350433787be 0x13b41f281aa877f 0x114425b43df89de 0x2842ad42398472) (w 0x15962f7879e8a8f 0x1b1a2b4c7f10301 0x135a2b6c25b00fa 0x149a1c4c4510712))) (q (q (w 0x12721b5c36b048e 0xd0a104c45f0412 0xf4c3af445f8926 0x15fe33884e08a4f) (w 0x17b22c5c2dd04f1 0x1a922c8c6850efa 0x165e1f183c108be 0x186a29cc4dd0a71)) (q (w 0x19e22cec25504ae 0xf7a2d0c13f09f6 0xec03843df8e52 0xe3c3ca83928077) (w 0x15c36787e480e3 0xe4e04b8718871f 0xb1a00bc7f3002d 0x63400e45c1890e)))) (q (q (q (w 0xb7c02545c98062 0x3b424585db0656 0x10141f280568097 0x120c1a983d30486) (w 0x51c0f681f303b2 0x3b60c68049031e 0x15c0a3823f0201 0x3ae1f480ea8203)) (q (w 0x12f20f9c1890f95 0x195a121c2f30cca 0xd4e31c832b8a8e 0x18e41f1819300e1) (w 0x10641a681d68907 0x138415e84bf09b6 0x15f42f7867905ea 0xcfc2af86510cb2))) (q (q (w 0x186423d8687030e 0x1a1a0ebc62104aa 0x95417a857b0c96 0xd3617486190fde) (w 0x9fc00f87bf0b49 0xda43b583fd072a 0x55412683d3008e 0x28402b83430c7a)) (q (w 0x18e424b8493092a 0x13b43ee83d707ca 0x11e15987ff0d9a 0x9c437a80970905) (w 0x11c34385590cc6 0x13dc00582550c7e 0x184430c86210c76 0x84c25c404783ae)))))) (q (q (q (q (q (w 0x75e2bc853705e2 0x9fe37e81850f4d 0x77c3e0816703a5 0x198c2a885ef04e6) (w 0x1a1c2ac855f0ca2 0x2842a5847b030e 0x18e4268851b04aa 0xacc15d82eb0d9a)) (q (w 0x75a0b3c13d0262 0x198c042808b0c96 0x2843d484e30ace 0x179c1e1833e83a7) (w 0x4ac12a81d30c72 0x5dc13f416782ce 0x59c31d41d38dfa 0xf8c293859682cf))) (q (q (w 0x156433186f50c72 0x13dc12a863f0d0e 0x4ac0b382ed0c76 0x59e3108619052a) (w 0x139431c83c30bcd 0x194433185ef0dea 0xad423d86870ab2 0x18ec30c84dd04ba)) (q (w 0x4ac0b386290c42 0x19d40e94047808e 0xaf415d822108e6 0x19541e4877882cf) (w 0x142437b84db020e 0x5dc0c280850a06 0x19b437e86570f82 0x4fc36e857b0c96)))) (q (q (q (w 0x59e0b3810789f2 0x5dc110821304fd 0x12f437e8107013a 0x15e4331857b0c96) (w 0x59c27c813f05e6 0x11ca023c047020f 0x18620b3c6dd0612 0x21429b4047808e)) (q (w 0x13640c2c59304c2 0x192c1e483c50986 0x15ec3bc858f0aba 0x192c261868683a7) (w 0x189c111857b0b1e 0xf240c241d788f6 0x1f0427084e70986 0x11c310418589b6))) (q (q (w 0x22c0428330808f 0x43c33986d70a36 0x84c08d85830ac6 0x163c2f485f50442) (w 0x95c26e84f909c2 0xfe418f802e83bf 0x144c2d783850196 0x17a42fa85f3032a)) (q (w 0x614270402f8732 0x13f41ed8515005e 0x2140bb809f0f4e 0x2c130825f0116) (w 0x1e6408a82c4805f 0x17d40ca85830cf2 0x130c26484e10bd2 0xe6427c813f0016))))) (q (q (q (q (w 0xb1426081148197 0x17bc33c84e10f32 0x156432881950afa 0x88410980cb005e) (w 0xe6427c813f0016 0xbc0e986dc805f 0xbe1cc84f9027e 0x32e2c984db0ded)) (q (w 0x10dc18888050035 0x18cc24386390816 0xf7c32683a10c7a 0x114426b85690fe2) (w 0xe2431c41778016 0x77c314802f05ba 0x99c0c381770c76 0x61c13b8774805f))) (q (q (w 0x13dc2b4863d086a 0x75c31d41778c7e 0xbc023863f02ee 0x1864308847b008e) (w 0x5de228863e808f 0xc5c31d872d0c71 0x1ffc04b84e2830b 0x18ec31c83e300e2)) (q (w 0x18cc229863a83a7 0x31c07e801f072a 0xdf405083190e22 0x95409a841d03a6) (w 0x22432b85610a5e 0x64e0c9863883af 0x18f20e9c1d30c76 0x84e27681df892a)))) (q (q (q (w 0x75c0e986f50566 0x195c2ac866304aa 0x181c310863f0112 0x74c083862083a7) (w 0xd32083c619008e 0x181c31084f7026a 0x41e3088047020e 0x74e35c86750ce5)) (q (w 0x19643f1802f0c7d 0x2240c382650abe 0x18f4303861908f6 0x11c08386110032) (w 0xbe23788008033 0x11e1dd83b90701 0x95c35f853d0e15 0x16aa083c2b9056e))) (q (q (w 0x116c03a83b50116 0x1b5c35c84e102c6 0x19b414b82990ce6 0x15e42bd811b0c96) (w 0x75e12b84dd05e6 0x19441e483c50ac9 0x88633981d30d7e 0x14e414d816903a1)) (q (w 0x153c2ee8377076a 0x17bc027879d09c2 0x1564328822b0236 0x2c33981d30d7e) (w 0xadc15c825709ba 0xbc415284e082d3 0x46c2be85ef0532 0x19cc0e985590ca2))))))) (q (q (q (q (q (q (w 0x14820e9c25709ba 0x17743d3837702ca 0x1b5c17884e10432 0x46c32885790bd2) (w 0x95c26e800b0ae6 0x195a0b2c1d30116 0xe4c27141d38ab6 0x188431d83e30ffe)) (q (w 0x13b41f581aa8447 0x59c02c863f09de 0x1b7433c82b308e6 0x15f4111813f09f2) (w 0x188432b86510bde 0x14fc3f181a282cf 0xe4402780010022 0x30c1cd80610d22))) (q (q (w 0x14bc0ee82f506a6 0x15f42af86590ac2 0x1ea415e82bb0ca2 0x2c31c80a104e6) (w 0x195c2ac866304aa 0x8fc2a280ec8003 0x634024818f00ae 0xab403585db001a)) (q (w 0x4609581350c0e 0x18cc31f849508ed 0xe541cd801f09ee 0x441a980c30002) (w 0x18ec3ff84ed07ca 0x1ea415985610a5e 0x18a432b85590cc6 0x59c31c80a109aa)))) (q (q (q (w 0x600c86110c42 0x409f839906a5 0x631081670c72 0x15a439687f1062d) (w 0x764079825a8023 0x2bc1f3849d0e76 0x19841c480b109da 0xb740d486c709de)) (q (w 0xe24110863e809f 0x18a40eb82b30572 0x13e409f8019009e 0x13e30880110c76) (w 0xf5c07e84c90a51 0xb7436384ef012e 0x41a030c39b0016 0x134a057c1d702d2))) (q (q (w 0x156404b86670df6 0x18a412b867301fa 0x18cc2b4863d00c2 0x18e4308863b0fe2) (w 0xab43214061809e 0x1d62058c2dd0d8e 0x146c29984ff01ce 0x134c20f81e703fe)) (q (w 0xddc08d86670cb2 0x14e42ac855f06f2 0x18a426e82570ce6 0x4c409e86070162) (w 0xc442058061026a 0x1fc431e8633086e 0x2c05c863b0ad2 0x13c31c86110032))))) (q (q (q (q (w 0x31c1e5839680c3 0x1b1c05880970c0e 0x13e41cc80af0c52 0x13c31c8061027e) (w 0x640ee80b90002 0x40402581108003 0x1b341e082df05c2 0x12e156806b07c6)) (q (w 0x125c02b836b0685 0x13b41f383eb0926 0x3aa027c2b30ffe 0x16c436780570e7a) (w 0x7240c781ed0062 0x340c680490f7a 0x100404b819700fe 0x1144120804f0486))) (q (q (w 0x16c2018c2ad00d6 0x148c2e485df06aa 0x63c02b804f847e 0xfac006818d0092) (w 0xacc3ff85db07ce 0x1952030c2ad00d6 0x16a437b84db066e 0x1e740b084ff0a06)) (q (w 0x192c33685af01d2 0x15ec2c0809d017a 0x1842d082430802 0x22c1be80310c7e) (w 0x12c31d84f9010a 0x2e404087d90c0e 0x1240c6804e8063 0xc60188620809f)))) (q (q (q (w 0x6143a0836d0539 0x18fc22882410326 0xdf427c84f70c76 0xc409f863a80c3) (w 0x2043ec86070096 0xf0c14f40318172 0x18ec13885e70ace 0x75c095813f0176)) (q (w 0x1840188629056a 0x2c3ec82550c0e 0x430880190172 0x13c02b40318c42) (w 0x1240c787dd07ca 0xab42ed800d031a 0x1cf4084404b80d6 0x18406783ec80c3))) (q (q (w 0x176c00680490096 0xab403582b30ffe 0x12e02584ee80c3 0x12c16f82e10201) (w 0x192c31d80e902e2 0x1ea4121856709f2 0xab431c80a100c2 0x340c6810080c3)) (q (w 0x12c24c82df05c2 0x184095813f0c76 0x1402025c06b055a 0x7441178339009a) (w 0x75c17784f703ea 0x153427f85570532 0x15c414b81630a06 0x192c074825509ba)))))) (q (q (q (q (q (w 0x13615a87a90ace 0x4c406080470a01 0xa5c14c8163009a 0x192c2b885a301d2) (w 0xad43d485670ad6 0x181c025862909ba 0x1f64045808504aa 0xc431c84d10142)) (q (w 0x640ee80b90c42 0xc600080810c22 0x11242ed804f0019 0x2c403582ad0226) (w 0xc2a023c2dd0352 0x163c2fa822b0ac6 0xe2431f846f0a62 0x12e008863b09f2))) (q (q (w 0x13fc31e81790ee9 0x16411f851b06b2 0xae4025404d831a 0x13e40eb82b3056e) (w 0x1844008863b027e 0x18ea008c25709ba 0x18cc11787f10dba 0x19642be84d30fc6)) (q (w 0x15642af86510cce 0x13fc2aa817904be 0x15c02c851b0a32 0x9e431e80ad032e) (w 0x7743fe866104f6 0x18fa025c6110032 0x51c11f8545009a 0x13e02487fd00ae)))) (q (q (q (w 0x203a030c3e509dd 0x13c0a3823f0a8a 0x12403087fd00ae 0x1fdc0268176809f) (w 0x1fe3fe8056809b 0x18ec27c804d0d36 0x64025800d009e 0x18e412b84dd0c0e)) (q (w 0x2e43088011034a 0x12e31482b9056e 0x1fc1b5845f09d9 0x18fc3ee806108a2) (w 0x13627c84f70c76 0x134c1e1829f0b7d 0x9e403e81970206 0x18cc03f804504f6))) (q (q (w 0x15a43f880610c7a 0x75c095813f0c76 0x4431c804d0096 0x6430380470c52) (w 0xd0a025c0b90c22 0x13a4249840507a2 0x1144326837306d6 0x59431887b4809b)) (q (w 0xc9c1bb804d0c7e 0x102c18884370996 0x15a43f8863d0c66 0x2ec05f80c10c76) (w 0x75c0958131027e 0x18e412b84dd0016 0x181c02386290022 0xb8c02b80590566))))) (q (q (q (q (w 0x22c042804b05ca 0x2e400c86110fb2 0x51c02640118102 0x13e427b863b0c7e) (w 0xb8c17280570022 0x22c04286070096 0x404080310fb2 0x600c80b90c22)) (q (w 0x462d285c50f21 0x6fa00cc1d50919 0xad43b140318306 0x12e05b8158808f) (w 0x13619e83410909 0x13e3ba880b04c5 0x18612d81af0625 0x14b203ec2570d0d))) (q (q (w 0xf242c9407f8912 0x8640a1408589ce 0x78c31c408b8456 0x2be2c38598815b) (w 0x1a72058c47509cd 0x25205bc229042e 0xe9426b8447089e 0x13b4159845c812b)) (q (w 0x20143a240bb832e 0x2f6005840b0872 0xe3c27781230545 0x79415340bf8d9e) (w 0x1c5c0de40c18546 0x200a061c43d09a6 0x121c25340cf892a 0x3ae188838281cf)))) (q (q (q (w 0x5cc13b84c7006d 0x3b6016847c806f 0x4bc087808b05e5 0x17a42fa811b0b06) (w 0x22e26e85eb0a62 0x5aa079c59d04bd 0xbdc17f8015041e 0xb5424a865281fb)) (q (w 0x6a080c4510496 0x18f2081c4d30cd2 0x7ac24281030922 0xd40cb81cf02e2) (w 0x12c41ba846300d2 0x18e40808293096a 0x135c2cf80fd0bc2 0x92c22887e10c66))) (q (q (w 0x1442034c63f0d8a 0xde41bb877b0492 0x3f6356851d03ce 0x1642080c44f0d81) (w 0x15bc24741078622 0x135c223863d062e 0x4260808633074a 0x41c087c7bb0c79)) (q (w 0x9540848639062a 0x18cc30886210506 0x8ec17e41078202 0x135c13d80d10152) (w 0x1d1c16a80148153 0x41c16980a90f4a 0xbda034c0690c7e 0x13d405840d1859a)))))))) (q (q (q (q (q (q (q (w 0x19b437540b18796 0x2cc00041078d5a 0xa6434684e08213 0x14403381e88223) (w 0x27409680c68227 0x8610f8020813b 0x31e1ce802d08d9 0x1eb2031c69f00c5)) (q (w 0xb3417c412d88ea 0x1a740f984648263 0x60c01b41358a0e 0x50e01a83ae827b) (w 0x1a22053c0a7023d 0x47e23d850d0e0a 0x107a0a3c5b90a61 0xb34276415988b2))) (q (q (w 0x58e223863c82c3 0xc620b2c41d062d 0x10b431e4167883a 0x5ae218863c82d3) (w 0x6da0b9c42f0c79 0x10740d94177883a 0x63e225863c830b 0x18f20c9c44d0c79)) (q (w 0x107422b41a3884e 0x6a60d6863c834b 0x18f20d5c49b0c79 0x69c31e41ad8852) (w 0x6be399863c834f 0x18f20d9c7550c79 0x1f0c31e41b78aea 0x72620e8794837f)))) (q (q (q (w 0x1b2a0e8c3870c79 0x60431e41d5883a 0x75e29a863c8303 0x18f20ecc26d0c79) (w 0x45c31e40238046 0x2ae055863c822f 0x185a0f2c41d0c45 0x107408c41e9883a)) (q (w 0x7ae330863c8233 0x18f2038c41d00e1 0x107403041ed8c4a 0x33e067863c80c3) (w 0x195a0fac41d0411 0x11bc31f41ff8112 0x3440a486b68413 0x26c06441318262))) (q (q (w 0x52634f84ee8137 0x1b3c100872905cd 0x13ac258838b0252 0x77c275420f89da) (w 0x2e40dc8108842f 0x135c2f0816a8213 0x150c356820482d7 0xc1c05783648443)) (q (w 0x74426b40af868a 0x110409e41d182c6 0xaa4098413d88de 0x86e0bd821a8263) (w 0x88e0c18439006d 0x18fa042c7d30109 0x13dc09e42298fde 0x1e343a582c68457))))) (q (q (q (q (w 0x77c05d8172845f 0xa3411540bb82c6 0x8ae0c786c082e7 0x58c08785e109ad) (w 0x90e1d3863a847f 0x171c3e2849702c1 0x55e0ab863a84b7 0x18ea130c3a10c75)) (q (w 0x55431d42638756 0x9b61f1863a82ab 0x18ea139c3e10c75 0xdbc31d427787ca) (w 0xa4e1b9863a84ff 0x18ea14ac3a90c75 0xffc31d429d873e 0x5760ae863a853f))) (q (q (w 0x18ea152c3d10c75 0x52c31d414d829a 0x57e0af863a8297 0x18ea0adc15b0c75) (w 0x100c31d42a78812 0xaee202863a856f 0xfb2162c4070c75 0xa3433e42c787de)) (q (w 0xb9e14287a885c7 0xb22118c4fb0461 0x2c29c42c9899a 0x46266801085d7) (w 0x74a076c28f01d9 0x13743b741d3850a 0xbbe142832a85db 0x31a088c4dd0221)))) (q (q (q (w 0x5ec08f40c78522 0x9fc0af82c4823f 0x5ec3c4820684ff 0x178a178c291043e) (w 0xd2c020405580aa 0x161c2c9400f801e 0x2241784041860e 0x38c04180f885e3)) (q (w 0x90c130831485e7 0x34615480d085eb 0x302183c26309ad 0x1b2417084f30246) (w 0x50e0a181ce8613 0x15da185c26d09dd 0xa9415d43138902 0x2cc35742a582ae))) (q (q (w 0xbf415980690bfe 0x19da18bc245093e 0x344314431989ba 0x98c2ff80890632) (w 0xb142318317048a 0x2f218bc2bb0786 0xc2c24386390622 0x1d1a18fc2cd09da)) (q (w 0x18842ff87a502ba 0x18a437481cb0522 0x6c2dd8563063e 0x18440b1847b02fe) (w 0x6e227863308a2 0xaea056c0ad0c65 0xd0c255815f06ae 0x13bc3b284eb0d3e)))))) (q (q (q (q (q (w 0xa4c39384b48577 0x9dc11d805702be 0xb540ee804d0576 0xa4c39384b2863f) (w 0x9dc11d805702be 0x9840568610864f 0x12dc1628239089e 0x57c14986210bfe)) (q (w 0xb5c1698069049e 0x13bc10b82b30d3e 0x181a193c49f064e 0x1340af82a5062e) (w 0x13ac15d869f0956 0xa9616a832709de 0xc4c30c801b063d 0xb5419382a504e6))) (q (q (w 0x188415981ee8037 0x17fa152c74705fa 0xa940958015018e 0xb5433786070306) (w 0x18440b1801b048a 0x916227863308a2 0x4ac3e280c70c0d 0x18c127817f0e8e)) (q (w 0x113c31982450c32 0xb5400d84510c22 0x9740b0862880c7 0x199c2108777090e) (w 0xa2c37085410cc6 0x18c31081e5033e 0xb40bf840b0866 0x113c31982450c32)))) (q (q (q (w 0x18e0b184510c22 0x1ad423d84870179 0x18e418881e30c42 0x18440b185ff00c6) (w 0x1864227863308a2 0x12b42764063848a 0x5403482b305fa 0x5624f82d500c6)) (q (w 0x25c050817d0c41 0xfcc1878639070a 0x138408781d907e2 0x17bc23d820509ca) (w 0x157c32881950cb2 0x17fc14886e90ab2 0x1374005801b0202 0x6f40cb81ec80c7))) (q (q (w 0x143c32c82050886 0xa4401686e90abe 0x18c319817b002a 0x96c31482af0c32) (w 0x8440f8862080c7 0xacc17e80a908f6 0x17fc034823f02a2 0x186400a849f00c6)) (q (w 0xf2428f4063855e 0x2640fd80bd878a 0x9c422e829709ca 0x198c08d85ef0582) (w 0x2cc36b85590ca2 0x188415980690bfe 0x1f9c23d818705fa 0xb543ef87c500b2))))) (q (q (q (q (w 0x95c03186110496 0xabc314861909ba 0x6c24f80f504b6 0xf2c05e40638016) (w 0xa5c272809903f6 0x17bc160827108ba 0x156432886630236 0x18842ce80f309ba)) (q (w 0xacc16682d30c52 0x1c3c040998016 0xa1c355804d03b6 0x19424982b10472) (w 0xbf4276806300da 0x11ec0c3809905ee 0x16400a801b03ba 0x92c16a87df00a2))) (q (q (w 0xc62031c0b90166 0x1b4314823908c6 0x92c17b82fd0552 0x13a4038406580a2) (w 0x18e404b838b036e 0xc64177850508c6 0xb3416986290c42 0x22409b80650566)) (q (w 0x186433786070796 0x6c05c80b300c6 0xe5412582d50fbe 0x1b7a031c01509ae) (w 0x18c2ff80690566 0x127c12582d50fbe 0x1e342b1801080c7 0xf5c31084870622)))) (q (q (q (w 0x13bc05484ed0c72 0xacc21e8395074a 0x1a411f863309ae 0x184400a849f0d82) (w 0x1d5c0c2401180c6 0x9ec3d08279024e 0x13b4243822f0c42 0x135c27782d50426)) (q (w 0x440318611002a 0x118c0c1809880cb 0xa4400a801b0962 0x18c30880110bfe) (w 0x19434f824f00b2 0x121c11781de8023 0x19416986210022 0x3f2008c0630c22))) (q (q (w 0x5600586ad07ea 0x6e12182610159 0x18e0a6815f00ad 0x1652032c2350965) (w 0xae406c40698482 0x38c072865480db 0x26635882fc80e3 0x1154054c24309ad)) (q (w 0x6ec38b84d2815b 0x2f60b9862a8167 0xe3206cc4f50279 0x7ba071c26d04c2) (w 0x3ce310822f0ea2 0x11e02385d30dad 0x3f61e585ad0d15 0xda09ec00b0e0d))))))) (q (q (q (q (q (q (w 0x14343c6414d830e 0x74c02f82c282c7 0x1584297809d0192 0x9a40fe80890cae) (w 0x27623d814c80bf 0x97c3e687930195 0x11a432586ad0cda 0x89401840c9806e)) (q (w 0x53c0d8402b8056 0x176c36782df05c2 0x15a018c2ad0122 0xc92065c15b0296) (w 0x139a0a5c34f0692 0x18fc303846f0796 0xebc16986de829b 0x5f6019862c829f))) (q (q (w 0x11bc26e81470825 0x51e21a840b09ee 0x5fe01a815b01b5 0x1b9c0d486c502c9) (w 0xe9431c85a70c72 0xb7408c41a98c72 0x2162d580848233 0x4320d8c26d0629)) (q (w 0x4bc09c8125057a 0x372086c5630b06 0x106a092c29502ba 0x4431f412f830e) (w 0x12c411d820e8273 0x146a0dbc1bf03be 0xb22099c1330282 0x6541bb85d7076e)))) (q (q (q (w 0x6ee3fe80628283 0x13b20a4c27f0291 0x6f624b84b50402 0xdea0e9c72904f1) (w 0xf0c15b407780ee 0x76e154861883b3 0x13aa0f2c2210779 0x6c60ef810f0362)) (q (w 0x108c243875d04dd 0x133c3318667084a 0x7b606686f283bf 0x45634e877b0229) (w 0x1db20f8c0010bf1 0x7e425141fb88ea 0x196c15041f98952 0x80616782f683fb))) (q (q (w 0x15b4106816d0309 0x3720b6c58b1006 0x156203dc0db00f6 0x9c10e40db83be) (w 0x8361568618840b 0x1862107c2410c31 0x63430c418b8316 0x8762408618831b)) (q (w 0xac2110c47f0c31 0x774129423b83ba 0x9160ee82508483 0x186211ec23d0c31) (w 0x91c30c40498092 0x1160228618848f 0x1862125c1dd0d55 0x8d430c424f85b6))))) (q (q (q (q (w 0x94635b8618846b 0x1862035c06b0c31 0x77402641c38386 0x94e1688618809b) (w 0x8a212dc6c90c31 0x30430c422983ba 0x4c609886188183 0x186202ac1dd00a9)) (q (w 0x34430c406980d2 0xc6018861881a3 0x1862032c0650c31 0x5f430c41dd8612) (w 0x9761ea85fa82fb 0x972134c2430f71 0x12d212ec2e90512 0x113c1b880ab0b82))) (q (q (w 0x9be215838c8157 0x13d427c81390c55 0x9c6325878c8273 0x197a13fc2630bfd) (w 0x654333809f02b2 0x6d40768559044a 0x6640ce862905c6 0x30c0b68303060a)) (q (w 0xb418886210b12 0x18e4319801b0306 0x9fc084800103d2 0x984403810f0816) (w 0x18ac1ca826305ea 0xea00dc00b0022 0x1140aa8293048e 0x65c34c81d3000e)))) (q (q (q (w 0x1eac06186210c0e 0xb40f1839b03ca 0x431c86330306 0x3a201dc0b9051e) (w 0x116146819f01b6 0x96419183dd06fd 0x168c12f84170992 0x11a401285630d5a)) (q (w 0x170c112821508f2 0x40c06185c50b7e 0xa3400584d30166 0x9618881830816) (w 0x118c23d84e900c9 0x56c14981b5058a 0x9e40e982370c52 0x188401281970b16))) (q (q (w 0x18e40c18311008a 0x18ac01d85ff0866 0x135c228816501c6 0x18cc008801b0362) (w 0x6c26b84510c22 0x9621e878e8037 0x88a00dc2690035 0x7c201dc1f108f6)) (q (w 0x14402984a10072 0x5b40558620808b 0x6d42d986290cce 0x18ac40380450e8a) (w 0xeb403380390022 0x6bc25b84630746 0xe63dc844f00ce 0x2405a818504f9)))))) (q (q (q (q (w 0x8bc1868621000e 0x7240f884870666 0x1340db8239095e 0x144029844f067a) (w 0x201c31580390746 0x263dc83ad0022 0x13e4084803b042d 0x44403862b0036)) (q (w 0x14400482c70bfe 0x6c3dc83ad0746 0xe600085fe8013 0x12dc40384630446) (w 0x13e40048235035e 0x18ac028844f0036 0x263dc83ad0022 0x18a201dc089044d))) (q (q (w 0xec303824f0cfa 0x13e436e857b0c96 0x83407883be8077 0x1b3c05f80c109de) (w 0xec2ff4045846a 0x60c31480470c42 0x40440381f1008a 0x45c25b80690422)) (q (w 0x113c00d80110c56 0x6d401c403b8012 0x201c0de8057037e 0x113c008862b0202) (w 0x18a401d84630012 0x13bc1f48342808b 0x87402286cf071e 0xee004803b0442)))) (q (q (w 0x91419a8017065d 0xec00886c5075a 0xfac0b3844f037a 0x1b3c109838f09de) (w 0x4242ff40178012 0x6f401d8245008b 0x5c008862b089e 0x11431540478012)) (q (w 0x19ac0f840458022 0x114030825d0c42 0x5c02384b708c6 0x13bc24381270246) (w 0x1b3c1c7821309da 0x2422780110c56 0x98076 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35737886326809),(2,33551602663442039064117252),(4,132505111437499),(5,119),(7,9887819639268466335753),(8,1974465),(10,8458066893528019463245187898441762),(12,4132570630346781212688),(13,1974368),(16,732894659248524229666949767173),(17,132504641650790),(18,886400735498758529248056123433),(21,89464347903048401199374353),(23,508960089105997849),(24,842259452249923628),(27,576520132911104036),(28,83567246245928),(29,132505111437356),(30,90673605782061409068417053),(31,279806488991789448598548226052),(32,3911115109379162546180),(33,84630378686081858195890184),(34,16174620824),(36,86321126219820),(37,4340913555048982131126227812106385),(39,38689795678274733222428692),(42,1080961228623568941),(47,1785010520489097259457323330674713),(49,106114550341728),(53,102815277228076),(54,96718788372538105564430367),(56,32039338390617948640468996),(59,1787978535861379099),(60,124824616366432827151122451),(61,972865490711109768),(62,169328750559277),(63,108203214796076295335501894),(66,8032775076165455751202439019249668),(69,174243349399698896559207994824907660083224),(71,14646840908510499323908),(74,132505581052057),(76,869299193029853342),(77,693273021577830159935185510408),(78,70375723958317),(83,539800194809827227470369333399),(84,15570903136),(86,13490266208),(87,3542139693309100163076),(88,1711429987317686301),(91,34156065519222651804262430),(93,1396248382481563703),(94,12885827625),(99,29319144534956897160372249),(100,1032480682227594475681243136036),(101,95668317397088),(102,110512261234745),(103,132503702003814),(104,106115422879788),(105,89070979195029),(108,62128916987945),(113,14430027872),(115,111229993457179255739383856),(116,169329153204260),(117,17282053251296826214083571497975463958),(119,4722875450107590213677),(121,12214657065),(125,10478187500625012621324),(126,38689611161288901661032477),(128,16174882969),(129,3984960638516537376804),(131,1878060425221472292),(132,11341930521),(133,508963386500202541),(134,130870942848708973586472989),(136,4722852905718221520922),(137,534854781218045729352788885649),(138,31240913386210107012432263249171419635593263579140),(140,6936818045461699149927),(141,3383611),(143,468424942539874345),(144,508963387104223277),(146,7416460396481895006304),(150,38689795660253736099749929),(151,1603340847951675437),(152,106115422691372),(153,1765464384605634593),(154,7220817624784265233079837382557712),(156,1056865),(157,15973671008),(158,1396146674501730326),(160,8376927351290867061626189736648754),(161,8560113505701406736537),(163,508963387305631803),(164,999917878022512736),(165,99135939067030405934293062),(166,1711499810266153057),(167,106115154387097),(171,106113677893728),(173,88520954880096),(174,106113677860960),(175,106113677795424),(176,15973490875),(177,3984965144863735881764),(180,130857454583910),(181,127554490146918),(183,486445388363350057),(185,7583834153),(186,1603340847951454243),(187,819750800901554279),(190,8560081976654650449964),(191,7969754632302258954336),(192,109963445084262),(197,92919806844972),(198,92919806599212),(199,15638012006),(200,486439341250609172),(201,15637749862),(202,3383639),(205,93696104717478324525719593),(209,131407277514854),(210,1080992017096704103),(211,92919941062758),(212,100616656592982),(213,16040452198),(214,131407277252710),(217,6004182572261129206313013622415396),(218,486445388967403561),(221,869295344739164256),(225,6235747184072773926956),(229,169328482033705),(232,16174874726),(234,131952670482535),(235,128099950329896),(236,999917875270254685),(237,106115557187628),(238,1071959527531028524),(239,124825428261887042159829030),(243,1603338648525807621),(245,104465886945382),(246,905323590860611609),(247,56629010030633),(248,756688304644489256),(249,26642522130),(250,131957435752551),(251,108203214755541699262816303),(252,111225898279994892218925103),(253,38690127742159666295447588),(254,196266584023060),(255,1387139475246915609),(256,869298094457880720),(258,732891937394493123879929847825),(259,1387139474575925268),(260,1966189),(262,103916399468588),(263,132503030800428),(265,16174792806),(269,316944084526696286635855970312),(276,131954280636461),(277,13490135142),(278,19344621101943065130811408),(280,13577312598339336282157),(281,100616455266451),(285,103916332351533),(286,106114751733804),(287,16174489702),(288,8855234388183416438829),(289,14564270176),(292,3911115107729693491218),(293,8560081976653509591085),(296,106114751643692),(297,869298094457749548),(301,97318121750572),(304,14564384864),(305,14563876960),(309,31133418946813199529590806),(310,14967038048),(311,1049460773465284777),(312,27984846889),(313,14967070816),(315,14966579296),(334,119311441666144),(335,122610110439520),(339,990910679237263456),(347,999920078052130912),(352,93696104717478324525588505),(357,15237560108916996194354),(364,534854781218009700555769921681),(369,169329153237033),(371,1396163717401862169),(373,441397847418929172),(374,4722875422066889605161),(376,4169292948172920037401),(377,85837127659278206108901395),(387,15570509920),(389,14429962336),(396,486439341250773012),(406,812120101274010199155186147398),(413,224307486343244),(424,1603338648190296100),(430,61147084234342491280401618561539637278),(433,85837127659277656353087508),(471,100616656593040),(472,103367511427536988922372166),(487,3911142140323983622172),(492,38689980096168726585073734),(507,106393699950458326626205728),(509,38689611161285602589253657),(533,15637995689),(541,195720653889577),(546,732894658104826097096957657113),(560,13134590746619298521124),(562,1603343596932366372),(563,38690127742189357002194992),(605,117661166739545),(617,1612345297286537254),(638,213857293451268),(639,216056316706820),(643,217706389553168),(645,224853215133712),(647,3481897),(649,3547417),(653,215507366297616),(658,576503088400572457),(663,3514649),(669,3547421),(676,3547433),(680,3481901),(681,3547437),(689,3547445),(696,3416379),(703,38690127719646616766316576),(706,216061149134924),(708,257521150100895413826947940360),(709,12550856870),(710,3514697),(713,217710416576588),(717,3481969),(718,12483739699),(719,15571017881),(721,3514711),(727,3514721),(730,1878071420606283812),(731,3449189),(734,21270041536699583187071434083579592774),(745,2548021),(746,2292179711696774738699783877615664),(747,15237560108916392214578),(752,14564253849),(795,131954817966121),(805,3416373),(807,208915800096827),(808,3449141),(810,3911115109376611991556),(811,169328549224468),(812,3481957),(814,106115556941868),(815,3813588059839979251777158209390528901083693060),(817,3383607),(819,3383655),(822,3416445),(825,169328750559252),(832,8892375571561427706001),(835,169328549183533),(846,3911115109377417396240),(847,12953575568),(852,1603343596730744868),(854,3416421),(856,106114751733918),(858,15973490871),(860,208915799965755),(866,13490266265),(867,12550856854),(871,12819325072),(872,196266584064036),(874,4169292954220703850521),(875,169328750559268),(876,131403519107230),(877,824254399589310608),(882,14021128847862595911716),(889,100066832883737),(890,93694961032856553415655449),(892,38690127742188257221935152),(894,169328549224484),(902,508937547440005128),(905,1711438233655009309),(910,693273021577830176428195479560),(911,169328750395412),(916,12819292304),(920,486445940535132196),(922,16175161534),(927,195720653889581),(929,13135468948547038543908),(931,106115154444448),(941,96718788228419618752290857),(948,1603340298195673129),(952,115154907193743536816980048),(953,38690127742189357002195024),(954,576527830096863268),(957,3911101602428839280644),(961,89464679944441726964629529),(965,869298093518225553),(966,20669980713),(973,4722915984151960690736),(984,96718788372538105362980881),(985,208915800006747),(988,16175005897),(996,1603340847951675433),(1001,25502417003),(1004,10200784917),(1009,195720653889572),(1012,12482699315),(1014,12214280217),(1021,1711429988056309852),(1022,12282355881),(1025,15973441719),(1027,12886147129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2185368,get4 s2185368 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2185368 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x193c2fa856300f9 0x24314880708f6 0x18ac00d84f90076 0x1842004c1010022) (w 0xfa402b40178306 0x13b42778343092e 0x7bc01c403b8e6a 0x44403862b0046)) (q (w 0xacc39486210202 0xdc43dc83290076 0xa6a004c00906ce 0x116c01285d700ee) (w 0xf1419d84590822 0x193c283850b0792 0x1b43ad87b10d72 0x46c333857d0bde))) (q (q (w 0x95c00585590ca2 0x742011c4dd09f2 0x11400b40398012 0x8e01186d6802f) (w 0x32408c852b0085 0x18a4106852501e6 0x5c06386070046 0xe74016843d0436)) (q (w 0x17fc308813f051e 0x18cc27c8039008a 0x2400d80110c56 0x65c1eb826a802f) (w 0x162c31c84ef012e 0x25406782dd0d8e 0x2431980170036 0xe607980ba8047)))) (q (q (q (w 0x188407485590cc6 0x184414681830046 0x188201dc0110c56 0x1564331828d0072) (w 0x18ac01d862905c6 0x6201cc6110022 0x674124865f0146 0x79c0a584590332)) (q (w 0xc440a08025082e 0x18e420581b509a6 0xe404a823f0976 0x163428786590056) (w 0x15842af81950cce 0x110c0c182e30ab2 0xa3401d862904ae 0x127c008862b0c22))) (q (q (w 0x2431980170036 0xc04740198016 0x164c38f81e70e26 0x158c356866d002a) (w 0x17142df846908f2 0x13740b884d30206 0x18a40a1819704ae 0xebc011824d0d02)) (q (w 0xf6420584370172 0x18e411f86330622 0x2c008862b09f2 0x64228859f0976) (w 0xe004801b002e 0x1f4c0f981790109 0x16cc2f4825f03ce 0x3ac0ef80a50ab2))))) (q (q (q (q (w 0x2c18883d90816 0x195200ac43704aa 0xc0c182846900e6 0x62c2c48037001a) (w 0x7340e3801f02e2 0x5f400a81970342 0x1884140809d041e 0x13e418883d90006)) (q (w 0x10dc20584bb0c72 0x64228823f0b3e 0x4431586330016 0xe00b80090036) (w 0x183a004c0830135 0x8f40684011887e 0x5e0c780a8802b 0xb2a00cc20b02ed))) (q (q (w 0xd1c196401b89be 0x181a00fc3b1079e 0x5ec01e402382ae 0x13740fd4025843e) (w 0x11bc027402b84ae 0x1fc3bd4039886a 0x17a418186670bae 0x11bc32784dd028e)) (q (w 0xee188840b086a 0x37406b80350db5 0xc31f403d8196 0x76024801c8087) (w 0xb62022c65d0c0d 0x44a023c03500f6 0x11ac20a404980f6 0xad4045404d881a)))) (q (q (q (w 0xc31b404f84aa 0x181c32e810480a3 0x186044820680a7 0x201c31f817303e1) (w 0xba405c80030212 0x34c019801c80cb 0x1ac0b88301001a 0x1b94209814d0062)) (q (w 0x1374356866d0c52 0x128c3b985cd097e 0x18fc21f820906be 0x86408a401d8006) (w 0x12940bc83210762 0x104c0f384e70fa6 0x19b42d185cb0dca 0x16fc2e186670d5a))) (q (q (w 0x16f420f835b06c2 0x18e40c983110816 0xf5c00e830b060e 0x10fc27684ef090e) (w 0xacc00586c50c66 0x2f430884f70412 0x17fc17480030c7e 0x774314403180ca)) (q (w 0xd7c108879b09ba 0x71400c819280d3 0x4cc2bf4019839e 0x1cc31484ff09ba) (w 0xcc01a800d0d9e 0x4342fa40198032 0x18fc27d8607029a 0x6427640338502)))))) (q (q (q (q (q (w 0xc31f84fb00d6 0x195a00cc6210502 0x4cc2b184ff00ea 0x193c088857f0bea) (w 0xcc00c862909ba 0x5c40c481790432 0x95414080370baa 0xc403285ff0c42)) (q (w 0x2f4308820909f6 0x6617480030c7e 0xc143ba81790075 0x18a40a384dd04ae) (w 0x6440181810352 0x17fc05e861100d2 0xc6c174800b00ca 0xc31f835f09f6))) (q (q (w 0xa0411986208033 0x5c40c68037001a 0x18fc27b81c50386 0x13a018c25b0006) (w 0x1ca431486210502 0xc31f84f70d9e 0xb6413a80308067 0x56c01a817f00f6)) (q (w 0x13ac09d81290066 0x82405e861109da 0x17fc174801904c6 0x66001863f00ca) (w 0x86432f80a30d39 0x5e419083b10caa 0x104c27387d3094a 0x168c2e587e303ce)))) (q (q (q (w 0x170c33386ad0cda 0x107c1ad83610b7e 0x102c31c83110b7a 0xc1c215819301c6) (w 0x2f427b8611003a 0x18fc03285ff0412 0x121c174800b0006 0x1b1430840198032)) (q (w 0x6431980bd003b 0xc31f80650bfe 0x74319401985d2 0x18fc00c843f0882) (w 0x6603285ff0006 0x8c421f85b50b99 0x18ca00ec4f708e2 0x17fc183801d0d8a))) (q (q (w 0x2f430881090326 0xc31f82e9030e 0x1e0c000401d8032 0x18fc17485ff100e) (w 0x20401e40018006 0x69427b80390ffa 0xc6c000826309ae 0x15240908621030e)) (q (w 0x18fc00e873f0b76 0x1842000c0190006 0xc31f80bd015a 0x6000863305d2) (w 0x1ecc0588013007d 0x3bc25484890072 0x173c0f0800109f6 0x16ec2db85530bde))))) (q (q (q (q (w 0xba411481870e7e 0x7421a801908e2 0x1952000c0030c7e 0x18aa009c08d010e) (w 0x16c00740018002 0x661488060801f 0x42a00ec28503fd 0x95c176403184ae)) (q (w 0xde04886068067 0x181a01cc2ab0c0d 0x54c303403b82a2 0xfe07f8606807b) (w 0x181a027c0930c0d 0x3d411d405b828a 0x19617284ee80c3 0x984136826f09ad))) (q (q (w 0x1ae1eb84ee80d3 0x4b2036c39b0e39 0x58a039c3cb06be 0x1b443e440758306) (w 0xb4c27740778306 0x158c2db874280f7 0x90203ec5f50bde 0x84c27682fd0356)) (q (w 0x20e0af878a80ff 0x16c01e82510401 0x9cc03d408584a6 0x1ae166806a8117) (w 0x942031c1ab00c5 0xb3427782fb04ee 0xbe416b8250811f 0x114048c03b05fe)))) (q (q (q (w 0x21602280848127 0x8c166803905f1 0xa9c01f8124812b 0x6b40378067034a) (w 0xbe413c820300ae 0x1d1c16986b500aa 0xfe13184d70076 0x76c0b08063011d)) (q (w 0x4ec0d180e280ab 0x15e0018307034a 0x18fa031c26d00f5 0x192008c0510022) (w 0x24c000405184ee 0x18ca047c5ff00cb 0x9c430840938736 0x184204dc2e70ace))) (q (q (w 0xbec10886330daa 0x27631c809b0566 0xbec1288277056d 0x1d404d83c30566) (w 0x184431c82430882 0x11413386f3013a 0x26e23780010046 0x184413081d900e9)) (q (w 0xa740a4409d8022 0x11bc04d826d013a 0xc31f80010046 0x214310408f811e) (w 0x122042c001011e 0xbe417f869f00ce 0x126000826300ae 0xc8c18e8769003d))))))) (q (q (q (q (q (q (w 0x1c340ca858d0cb2 0x1dc2ac85610abe 0xa0c0e58075043e 0x184402186330c72) (w 0x2c00885ff00ae 0x7e23d800304aa 0x16ec2b1878d0c21 0x8ac20581d5082a)) (q (w 0x17fc23d8003030e 0x18ca00fc085003e 0x143c31f8611088a 0x19e0c386870abe) (w 0x8140d980af01cd 0x87c010818f025e 0x1844021816f0882 0x19642cd80670636))) (q (q (w 0x11ec343855f0a1e 0xc12a8085030e 0x188200fc01f050a 0xc00085ff007e) (w 0x5a00fc01f010a 0xb431486330062 0x10c10f870d012a 0x7c04280010522)) (q (w 0x29403c401f8c22 0xc14124863900e2 0x18a431980570026 0x17fc11584c5078e) (w 0x11940ba835100aa 0x1f8c230873100ee 0x954000844108de 0x15642af86590306)))) (q (q (q (w 0xc31f82830f1a 0x2dc013870c8027 0x16140cd82c10a36 0xd4402a83c70c52) (w 0x11bc3f1873108ca 0x19640c1800b0882 0x1e342ac86630abe 0x4009863f0506)) (q (w 0x942009c6110006 0x18840ae874700a2 0x2412440278bfe 0x5c3198093005a) (w 0x18841e380630c72 0x1aa4398846502ea 0x60c220846f0876 0x14bc32c863f0522))) (q (q (w 0x994004c5610abe 0x60c01382910112 0x400986110006 0x1bc17e4013803e) (w 0xf0c16682a700fe 0x10cc024811f00c2 0x57413183070456 0x4141816f0bfe)) (q (w 0x184412a826708f6 0x1341e38040802f 0x8401286a9023e 0x61c02182f10882) (w 0x143c2a886590c22 0x5c142801d0abe 0x6b40fa80a6802f 0x13b413d808b00c2))))) (q (q (q (q (w 0xc1c16982f904f2 0xc2ff862102ba 0x7c00980170002 0xc00480188043) (w 0x400b80210c22 0x6a004c013003e 0xa434e813506f2 0x954173806d057e)) (q (w 0x17c00586630582 0x4f417380890736 0x1bd2009c6630142 0x5e15982cd0fd2) (w 0x37c07b83c300a5 0x19cc14c84e50102 0x137432585710cda 0x17fc13180468033))) (q (q (w 0x9b434f815f0037 0x2640ae85fe803f 0x7e0008277003e 0x7c16981bb0131) (w 0x7e000800904ee 0x642b386f50c41 0xacc021846f0b3a 0xb34314869f02be)) (q (w 0x7c13680198c72 0x8600f87ed0002 0x1bf2012c26d0c71 0x188400b81870ba6) (w 0x8400f8025002f 0x8600f87ed0002 0x18e431080130c65 0x157c1e6852f0cb2)))) (q (q (q (w 0xc641d985590ac2 0x4e23782eb0ce6 0x18a400a81fd0e7d 0x64c20580890026) (w 0x8c14f84d70866 0xba402180ad0132 0x24000827704da 0x7c3f68021003e)) (q (w 0x4c0dd87468027 0x2400082770d62 0x57c034801a8027 0x18e200dc69f002b) (w 0x20c0348045002e 0x6200bc01b0d3e 0x5c030801b00d2 0x5e166869f0106))) (q (q (w 0x1a7c00b87ed0029 0x4009807b09de 0x47436c40098012 0x58427782f905ee) (w 0x193a009c2cd0072 0x17bc00986290272 0x10c238873f0b6e 0x16dc2f780b0802b)) (q (w 0x2400a80430e7e 0x4c31440158002 0xbfc01e869e802f 0x13c025401985ee) (w 0x1ac401a824b000e 0x40a782d70d3e 0x13c01b800c800f 0x2640e0812701aa)))))) (q (q (q (q (q (w 0x69c00382fd09de 0x64c01d816b0b3e 0x1fb2003c001002a 0x4e401580cd0302) (w 0x4c31480070bfe 0x5400080090086 0x12003c611030e 0xd7c3b84005881e)) (q (w 0x18cc09c80b1087e 0x11c42f08169090e 0x10c0c986c509ae 0x18a2006c0150012) (w 0x64409b80fd00d6 0x1f642ff81390796 0x64c26b8471072a 0x4004800d0086))) (q (q (w 0x18440038187002a 0x1be41af8632800f 0x11c410f813909ba 0x4c00886290086) (w 0x400480030456 0x3600381b9002a 0xa0c24386b50bf5 0x137401984670522)) (q (w 0x11c410f84410272 0x24003800d0086 0x3600080170002 0x44319813900e5) (w 0x54004822b0086 0x2c2001c0030372 0x1104238818700fa 0x4414885fe8023)))) (q (q (q (w 0x1c00680030086 0x1e03280038012 0x24400c823d0bf1 0x360018001008a) (w 0x8b2008c1310c51 0x1a7c14c805901c2 0xfda009c2e90566 0x4c17e84f10256)) (q (w 0x1e6c0fc84a3090e 0x1b14319843f06be 0x166c2f4811b09ea 0x1fec2f985af0be2) (w 0x8f400483cb08de 0x4e26e80010006 0x119420a808d0009 0x644043846f0322))) (q (q (w 0x95c009400588de 0x184400180010022 0x3600685ff0086 0xd7c3b981f90009) (w 0x8ac09886290c66 0x16dc21d8415097e 0x139c08385ef0b9a 0x10c220846f09ea)) (q (w 0x400480070796 0x342ff81830006 0xb5c1288018800b 0x94417b4007808a) (w 0x11400382f900b6 0xa8a003c0030002 0x18a4166800d83b6 0x7b430f40118632))))) (q (q (q (w 0x7ac30840138172 0x1741164015886a 0x5e205835d03ee 0x25c1fd800f0189) (w 0x75c26b827b072a 0xba427e8517002e 0x199c01784f5026e 0x166c2fa85130bd2)) (q (w 0xf2c23787fb0be2 0x3940c48179002a 0x2c38f82f306c6 0x4dc29d80fb01f2) (w 0x1fec2fa85630112 0x18a2005c3cb08de 0x4c169800b001a 0x7407c80df0022))) (q (w 0x1fec2fa85630a76 0xf2c021846f005e 0x10a005c089026e 0x1c005829101b2) (w 0x1400180010012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h26 h30 h42 h50 h63 h89 h92 h105 h113 h123 h124 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123) u125 125)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u62 := (R (R (R Z4138 u42 42) u106 106) u126 126)
  have u127 := (R (R (R Z4139 u42 42) u63 63) u106 106)
  have good : Claims4 f s2185368 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1163 71),(R Z2482 u128 128),Z3953⟩,⟨Z440,(R u26 Z1395 26),Z2795,Z440⟩,⟨Z699,Z1712,Z3321,Z699⟩,⟨(R u26 Z878 26),Z2193,Z3618,(R u26 Z878 26)⟩⟩,⟨⟨Z155,Z1196,Z2616,(R (R Z4041 u42 42) u106 106)⟩,⟨Z503,(R (R Z1495 u89 89) u125 125),Z2874,Z503⟩,⟨(R u71 Z745 71),Z1829,Z3388,(R u71 Z745 71)⟩,⟨Z932,(R u124 Z2255 124),Z3721,Z932⟩⟩,⟨⟨(R Z270 u5 5),Z1221,(R u50 Z2660 50),Z4142⟩,⟨Z559,Z1565,(R u57 Z2924 57),Z559⟩,⟨Z778,(R u101 Z1901 101),Z3508,Z778⟩,⟨Z1002,(R (R Z2325 u105 105) u125 125),Z3789,Z1002⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R Z2748 u113 113) u125 125),(R u7 Z340 7)⟩,⟨Z602,(R u127 Z1595 127),(R u62 (R (R Z3180 u30 30) u58 58) 62),Z602⟩,⟨(R u1 Z814 1),Z2030,Z3569,(R u1 Z814 1)⟩,⟨(R Z1102 u30 30),(R u127 Z2411 127),Z3854,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1171 71),(R Z2487 u128 128),Z3980⟩,⟨(R u26 Z452 26),Z1400,Z2807,(R u26 Z452 26)⟩,⟨Z703,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3327,Z703⟩,⟨(R u50 (R u26 Z884 26) 50),Z2203,Z3653,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨Z159,Z1201,Z2627,(R (R Z4056 u42 42) u106 106)⟩,⟨Z525,Z1528,Z2885,Z525⟩,⟨(R u71 Z751 71),Z1849,Z3432,(R u71 Z751 71)⟩,⟨Z948,Z2267,Z3752,Z948⟩⟩,⟨⟨Z290,Z1225,Z2679,Z290⟩,⟨Z570,Z1581,(R u57 Z2928 57),Z570⟩,⟨Z790,(R u37 Z1908 37),Z3515,Z790⟩,⟨Z1019,(R u62 Z2343 62),Z3824,Z1019⟩⟩,⟨⟨(R u71 Z367 71),Z1358,(R u62 (R u50 Z2758 50) 62),(R u71 Z367 71)⟩,⟨Z628,Z1606,(R u127 Z3257 127),Z628⟩,⟨(R u1 Z830 1),Z2051,Z3577,(R u1 Z830 1)⟩,⟨Z1109,(R u127 Z2424 127),Z3873,Z1109⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R u57 Z2499 57),(R (R Z3990 u42 42) u106 106)⟩,⟨Z467,(R u26 Z1408 26),Z2833,Z467⟩,⟨(R u7 Z713 7),Z1773,Z3337,(R u7 Z713 7)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z2220 u105 105) u123 123),Z3663,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨Z179,Z1209,(R (R Z2644 u113 113) u123 123),Z4075⟩,⟨Z538,(R (R Z1551 u90 90) u126 126),(R Z2907 u128 128),Z538⟩,⟨Z764,Z1866,Z3439,Z764⟩,⟨(R Z964 u67 67),(R u37 Z2278 37),Z3763,(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z320 71),Z1229,(R u124 Z2691 124),(R u71 Z320 71)⟩,⟨Z579,Z1585,(R u57 Z3015 57),Z579⟩,⟨Z796,(R u37 Z1913 37),Z3531,Z796⟩,⟨(R Z1046 u5 5),Z2359,Z3829,(R Z1046 u5 5)⟩⟩,⟨⟨Z386,Z1364,(R u50 Z2766 50),Z386⟩,⟨Z637,(R Z1628 u30 30),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z637⟩,⟨Z864,Z2056,Z3591,Z864⟩,⟨Z1127,Z2438,Z3877,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1191,(R (R u50 Z2566 50) u58 58),(R (R Z4008 u42 42) u106 106)⟩,⟨Z496,(R Z1470 u30 30),(R u127 Z2843 127),Z496⟩,⟨(R u71 Z736 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3382,(R u71 Z736 71)⟩,⟨Z921,Z2230,Z3691,Z921⟩⟩,⟨⟨Z186,Z1215,(R u50 Z2651 50),(R (R Z4132 u42 42) u106 106)⟩,⟨Z546,Z1556,(R u57 Z2919 57),Z546⟩,⟨Z772,(R u37 Z1885 37),Z3456,Z772⟩,⟨Z970,(R u37 Z2291 37),Z3780,Z970⟩⟩,⟨⟨Z334,(R u57 (R u26 Z1244 26) 57),(R u37 Z2703 37),Z334⟩,⟨(R Z596 u92 92),Z1590,(R u62 (R u57 Z3110 57) 62),(R Z596 u92 92)⟩,⟨Z801,Z1957,Z3563,Z801⟩,⟨Z1058,Z2383,Z3835,Z1058⟩⟩,⟨⟨Z410,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u62 (R u50 Z2770 50) 62),Z410⟩,⟨(R Z675 u30 30),(R (R Z1655 u92 92) u128 128),(R u62 Z3280 62),(R Z675 u30 30)⟩,⟨(R u50 (R u26 Z873 26) 50),(R u57 Z2080 57),Z3614,(R u50 (R u26 Z873 26) 50)⟩,⟨(R u7 Z1139 7),Z2460,Z3940,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1165 71),(R Z2484 u128 128),Z3956⟩,⟨Z441,(R u26 Z1396 26),(R (R Z2800 u114 114) u126 126),Z441⟩,⟨Z700,(R u50 Z1724 50),Z3322,Z700⟩,⟨(R u50 (R u26 Z879 26) 50),Z2194,Z3619,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨Z156,Z1197,Z2618,Z4042⟩,⟨Z506,(R (R Z1496 u89 89) u125 125),Z2880,Z506⟩,⟨(R u71 Z746 71),Z1833,Z3390,(R u71 Z746 71)⟩,⟨(R Z940 u3 3),(R u124 Z2257 124),Z3722,(R Z940 u3 3)⟩⟩,⟨⟨Z285,Z1222,(R u50 Z2663 50),Z4143⟩,⟨Z567,(R Z1577 u63 63),(R u57 Z2925 57),Z567⟩,⟨Z780,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3509,Z780⟩,⟨Z1003,Z2329,Z3791,Z1003⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R u26 Z1313 26) u30 30) u58 58),Z2753,(R u71 Z363 71)⟩,⟨Z605,(R u127 Z1597 127),(R u62 (R (R Z3181 u30 30) u58 58) 62),Z605⟩,⟨(R u1 Z817 1),Z2031,Z3570,(R u1 Z817 1)⟩,⟨Z1103,(R u127 Z2414 127),Z3861,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1172 71),(R u57 (R u50 Z2490 50) 57),Z3982⟩,⟨(R u26 Z454 26),Z1402,Z2813,(R u26 Z454 26)⟩,⟨Z704,(R (R (R Z1762 u97 97) u106 106) u114 114),Z3328,Z704⟩,⟨Z891,Z2205,Z3654,Z891⟩⟩,⟨⟨Z160,Z1202,Z2630,(R (R Z4070 u42 42) u106 106)⟩,⟨Z529,Z1529,Z2888,Z529⟩,⟨Z758,Z1850,Z3433,Z758⟩,⟨Z950,(R u124 Z2268 124),Z3756,Z950⟩⟩,⟨⟨Z293,Z1226,(R u124 Z2681 124),Z293⟩,⟨Z571,Z1582,(R (R u57 Z2929 57) u58 58),Z571⟩,⟨Z791,(R u37 Z1909 37),Z3519,Z791⟩,⟨(R Z1020 u92 92),(R u62 Z2345 62),Z3826,(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 Z368 71),Z1359,(R u50 Z2760 50),(R u71 Z368 71)⟩,⟨Z629,Z1614,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z629⟩,⟨(R u65 Z840 65),Z2053,Z3578,(R u65 Z840 65)⟩,⟨Z1120,(R u127 Z2427 127),Z3874,Z1120⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1184,(R (R u50 Z2562 50) u58 58),Z3991⟩,⟨Z477,Z1411,(R u127 Z2834 127),Z477⟩,⟨(R u7 Z719 7),Z1799,Z3339,(R u7 Z719 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z2222 u105 105) u123 123),Z3665,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z181,Z1210,Z2647,(R (R Z4105 u42 42) u106 106)⟩,⟨(R Z540 u67 67),Z1553,(R Z2909 u128 128),(R Z540 u67 67)⟩,⟨Z768,Z1867,Z3443,Z768⟩,⟨(R Z966 u67 67),(R u37 Z2281 37),Z3775,(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z321 71),Z1231,Z2692,(R u71 Z321 71)⟩,⟨Z581,(R u127 Z1586 127),(R (R Z3024 u60 60) u63 63),Z581⟩,⟨Z798,(R u101 Z1934 101),Z3534,Z798⟩,⟨(R Z1049 u5 5),Z2370,Z3830,(R Z1049 u5 5)⟩⟩,⟨⟨Z387,Z1365,(R u62 Z2767 62),Z387⟩,⟨(R Z647 u69 69),(R Z1629 u30 30),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z647 u69 69)⟩,⟨(R u26 Z866 26),Z2057,Z3593,(R u26 Z866 26)⟩,⟨Z1128,Z2447,Z3878,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1193,(R (R u50 Z2567 50) u58 58),Z4034⟩,⟨Z497,(R Z1472 u30 30),(R u127 Z2850 127),Z497⟩,⟨(R u71 Z739 71),Z1818,Z3384,(R u71 Z739 71)⟩,⟨Z922,Z2232,Z3701,Z922⟩⟩,⟨⟨(R Z191 u67 67),Z1217,Z2654,(R (R Z4133 u42 42) u106 106)⟩,⟨Z547,Z1558,(R u57 Z2920 57),Z547⟩,⟨Z774,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3458,Z774⟩,⟨Z992,(R u37 Z2294 37),Z3783,Z992⟩⟩,⟨⟨(R u7 Z335 7),(R u57 (R u26 Z1245 26) 57),(R u37 Z2710 37),(R u7 Z335 7)⟩,⟨(R Z597 u92 92),Z1591,(R u62 (R u57 Z3111 57) 62),(R Z597 u92 92)⟩,⟨Z802,Z2023,Z3564,Z802⟩,⟨(R Z1072 u69 69),Z2389,Z3837,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u62 (R u50 Z2771 50) 62),(R u65 Z415 65)⟩,⟨(R Z678 u30 30),(R Z1656 u128 128),Z3284,(R Z678 u30 30)⟩,⟨(R u26 Z875 26),(R (R Z2086 u33 33) u42 42),Z3615,(R u26 Z875 26)⟩,⟨(R u7 Z1141 7),Z2461,Z3943,(R u7 Z1141 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1167 71),(R Z2485 u128 128),Z3960⟩,⟨(R u26 Z443 26),(R u26 Z1397 26),(R (R Z2804 u114 114) u126 126),(R u26 Z443 26)⟩,⟨Z701,(R u50 Z1728 50),Z3324,Z701⟩,⟨(R u26 Z881 26),Z2195,Z3620,(R u26 Z881 26)⟩⟩,⟨⟨Z157,Z1199,Z2619,Z4045⟩,⟨Z509,(R (R Z1498 u89 89) u125 125),Z2881,Z509⟩,⟨(R u71 Z748 71),Z1839,Z3401,(R u71 Z748 71)⟩,⟨Z945,(R u124 Z2259 124),Z3724,Z945⟩⟩,⟨⟨Z287,Z1223,Z2666,Z4149⟩,⟨Z568,(R Z1579 u63 63),(R u57 Z2926 57),Z568⟩,⟨Z787,(R u37 Z1906 37),Z3510,Z787⟩,⟨(R Z1017 u92 92),(R u62 Z2332 62),Z3792,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R u26 Z1314 26) u30 30) u58 58),(R u50 Z2754 50),(R u71 Z365 71)⟩,⟨Z609,(R u127 Z1598 127),(R u62 (R (R Z3183 u30 30) u58 58) 62),Z609⟩,⟨(R u1 Z821 1),(R Z2033 u39 39),Z3572,(R u1 Z821 1)⟩,⟨Z1104,(R u127 Z2418 127),Z3866,Z1104⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1174 71),(R u57 (R u50 Z2493 50) 57),Z3984⟩,⟨(R u26 Z457 26),(R u26 Z1405 26),(R (R Z2830 u39 39) u63 63),(R u26 Z457 26)⟩,⟨Z705,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3333,Z705⟩,⟨Z902,(R (R Z2217 u105 105) u123 123),Z3658,Z902⟩⟩,⟨⟨Z161,Z1203,(R (R Z2641 u113 113) u123 123),Z4072⟩,⟨Z531,Z1534,Z2892,Z531⟩,⟨Z759,Z1853,Z3434,Z759⟩,⟨Z952,(R u124 Z2269 124),Z3759,Z952⟩⟩,⟨⟨(R u7 Z304 7),Z1227,(R u124 Z2682 124),(R u7 Z304 7)⟩,⟨Z572,(R u127 Z1583 127),(R u57 Z3013 57),Z572⟩,⟨Z794,(R u37 Z1910 37),Z3521,Z794⟩,⟨(R Z1021 u92 92),(R u62 Z2349 62),Z3827,(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z369 71),Z1360,(R u62 Z2762 62),(R u71 Z369 71)⟩,⟨Z631,Z1616,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z631⟩,⟨(R u65 Z849 65),Z2054,Z3579,(R u65 Z849 65)⟩,⟨Z1123,(R Z2430 u103 103),Z3875,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1187,(R (R u50 Z2563 50) u58 58),Z3994⟩,⟨(R (R Z491 u90 90) u106 106),Z1447,(R u127 Z2837 127),(R (R Z491 u90 90) u106 106)⟩,⟨(R u7 Z722 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3351,(R u7 Z722 7)⟩,⟨(R (R Z916 u90 90) u114 114),Z2223,Z3666,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z184,Z1212,(R u50 Z2648 50),Z4109⟩,⟨(R Z541 u67 67),Z1554,(R Z2910 u128 128),(R Z541 u67 67)⟩,⟨Z770,Z1869,Z3445,Z770⟩,⟨(R Z968 u67 67),(R u37 Z2285 37),Z3776,(R Z968 u67 67)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 (R u26 Z1239 26) 57),(R u124 Z2693 124),(R u71 Z330 71)⟩,⟨(R Z593 u92 92),(R u127 Z1588 127),(R u124 (R u122 Z3092 122) 124),(R Z593 u92 92)⟩,⟨Z799,(R u101 Z1937 101),Z3545,Z799⟩,⟨Z1051,(R (R Z2380 u106 106) u126 126),Z3832,Z1051⟩⟩,⟨⟨(R u1 Z392 1),Z1384,(R u62 Z2768 62),(R u1 Z392 1)⟩,⟨Z652,(R Z1632 u30 30),(R u62 Z3278 62),Z652⟩,⟨(R u50 Z868 50),(R Z2059 u103 103),Z3610,(R u50 Z868 50)⟩,⟨(R u7 Z1132 7),Z2458,Z3879,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨Z87,Z1194,Z2594,Z4035⟩,⟨Z499,Z1487,(R Z2855 u103 103),Z499⟩,⟨(R u71 Z740 71),Z1822,Z3385,(R u71 Z740 71)⟩,⟨Z924,Z2241,Z3716,Z924⟩⟩,⟨⟨Z267,Z1219,Z2657,(R (R Z4135 u42 42) u106 106)⟩,⟨Z550,Z1559,(R u57 Z2922 57),Z550⟩,⟨Z775,(R u101 Z1891 101),Z3469,Z775⟩,⟨Z994,(R u101 Z2304 101),Z3784,Z994⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1248 57),(R u101 Z2729 101),(R u7 Z337 7)⟩,⟨(R Z598 u92 92),(R u127 Z1592 127),(R u62 (R u57 Z3112 57) 62),(R Z598 u92 92)⟩,⟨Z803,Z2025,Z3566,Z803⟩,⟨Z1076,Z2395,Z3840,Z1076⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u62 Z2773 62),(R u65 Z424 65)⟩,⟨Z682,(R (R Z1657 u92 92) u128 128),Z3317,Z682⟩,⟨Z876,Z2170,Z3616,Z876⟩,⟨(R u7 Z1146 7),Z2466,Z3945,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1169 71),(R Z2486 u128 128),(R (R Z3971 u42 42) u106 106)⟩,⟨(R u26 Z446 26),Z1399,Z2806,(R u26 Z446 26)⟩,⟨Z702,(R (R Z1734 u33 33) u42 42),Z3325,Z702⟩,⟨(R u50 (R u26 Z882 26) 50),Z2201,Z3635,(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨Z158,Z1200,Z2626,Z4046⟩,⟨Z522,(R (R Z1499 u89 89) u125 125),Z2882,Z522⟩,⟨(R u71 Z749 71),Z1842,Z3415,(R u71 Z749 71)⟩,⟨Z947,(R u124 Z2266 124),Z3746,Z947⟩⟩,⟨⟨Z288,Z1224,(R u124 Z2678 124),Z4158⟩,⟨Z569,Z1580,(R u57 Z2927 57),Z569⟩,⟨Z788,(R u37 Z1907 37),Z3512,Z788⟩,⟨(R Z1018 u92 92),(R u62 Z2339 62),Z3823,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z366 71),Z1341,(R u62 Z2755 62),(R u71 Z366 71)⟩,⟨(R Z621 u5 5),Z1600,(R u62 (R (R Z3184 u30 30) u58 58) 62),(R Z621 u5 5)⟩,⟨(R u1 Z823 1),Z2049,Z3574,(R u1 Z823 1)⟩,⟨Z1107,(R u127 Z2420 127),Z3868,Z1107⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1175 71),(R u57 (R u50 Z2497 50) 57),Z3987⟩,⟨(R Z462 u42 42),(R u26 Z1406 26),(R (R Z2832 u39 39) u63 63),(R Z462 u42 42)⟩,⟨(R u7 Z707 7),Z1765,Z3335,(R u7 Z707 7)⟩,⟨(R (R Z912 u90 90) u114 114),(R (R Z2219 u105 105) u123 123),Z3661,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨(R Z164 u3 3),Z1205,(R (R Z2642 u113 113) u123 123),Z4074⟩,⟨Z535,Z1540,(R Z2906 u128 128),Z535⟩,⟨Z761,Z1865,Z3437,Z761⟩,⟨Z958,(R Z2271 u106 106),Z3762,Z958⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1228,(R u124 Z2690 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z576,Z1584,(R u57 Z3014 57),Z576⟩,⟨Z795,(R u37 Z1911 37),Z3524,Z795⟩,⟨(R Z1022 u92 92),(R Z2351 u42 42),Z3828,(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z370 71),Z1363,(R u62 (R u50 Z2764 50) 62),(R u71 Z370 71)⟩,⟨Z635,(R Z1627 u30 30),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z635⟩,⟨(R (R Z859 u89 89) u113 113),Z2055,Z3589,(R (R Z859 u89 89) u113 113)⟩,⟨Z1126,Z2435,Z3876,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1189,(R (R u50 Z2565 50) u58 58),Z3995⟩,⟨Z493,(R Z1469 u30 30),(R u127 Z2841 127),Z493⟩,⟨(R u7 Z725 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3372,(R u7 Z725 7)⟩,⟨Z917,Z2228,Z3670,Z917⟩⟩,⟨⟨Z185,Z1213,(R u50 Z2650 50),Z4110⟩,⟨(R Z545 u67 67),Z1555,(R Z2911 u128 128),(R Z545 u67 67)⟩,⟨Z771,Z1870,Z3446,Z771⟩,⟨(R Z969 u67 67),(R u37 Z2290 37),Z3778,(R Z969 u67 67)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 (R u26 Z1242 26) 57),(R Z2696 u114 114),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z595 u92 92),(R u127 Z1589 127),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R Z595 u92 92)⟩,⟨Z800,(R u101 Z1939 101),Z3546,Z800⟩,⟨Z1054,Z2382,Z3833,Z1054⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z1388 u89 89) u92 92),Z2769,(R u1 Z405 1)⟩,⟨Z659,(R (R Z1654 u92 92) u128 128),(R u62 Z3279 62),Z659⟩,⟨(R u26 Z869 26),(R u57 Z2076 57),Z3613,(R u26 Z869 26)⟩,⟨(R u7 Z1135 7),Z2459,Z3881,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨Z141,Z1195,Z2615,Z4038⟩,⟨Z500,(R Z1494 u89 89),Z2859,Z500⟩,⟨(R u71 Z742 71),Z1825,Z3386,(R u71 Z742 71)⟩,⟨Z926,Z2254,Z3718,Z926⟩⟩,⟨⟨(R Z269 u5 5),Z1220,(R u50 Z2659 50),(R (R Z4136 u42 42) u106 106)⟩,⟨Z557,Z1564,(R u57 Z2923 57),Z557⟩,⟨Z777,(R u101 Z1892 101),Z3505,Z777⟩,⟨Z996,(R u101 Z2317 101),Z3786,Z996⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R u26 Z1310 26) u30 30) u58 58),(R u101 Z2742 101),(R u7 Z339 7)⟩,⟨Z599,(R u127 Z1594 127),(R u57 Z3123 57),Z599⟩,⟨Z804,Z2028,Z3568,Z804⟩,⟨(R Z1098 u30 30),(R (R Z2408 u39 39) u63 63),Z3853,(R Z1098 u30 30)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z1393 u89 89) u123 123),Z2783,(R (R Z436 u89 89) u105 105)⟩,⟨Z697,(R (R Z1658 u92 92) u128 128),Z3319,Z697⟩,⟨(R u50 Z877 50),Z2191,Z3617,(R u50 Z877 50)⟩,⟨(R u7 Z1148 7),Z2468,(R (R Z3951 u42 42) u106 106),(R u7 Z1148 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
