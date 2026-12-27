import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (lf 29140078370853) (lf 125907571875973) (lf 1908841)) (node (node (lf 918828891648401540) (lf 425991) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609451) (lf 15906611405) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 139649252048936) (lf 47830433718291) (lf 47830433718291)) (lf 3557187619) (lf 1777753) (lf 69826438225983)) (node (node (lf 121506572230805) (lf 15033983072) (lf 121506572230805) (lf 121506572230805)) (lf 8389091381) (lf 69825498701915) (lf 3375401))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (lf 1026913085091496068) (lf 7896134315035445444742) (lf 132506789388489)) (node (node (lf 3288604689) (lf 15301927012) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907620) (lf 12396576851988690042896) (lf 1007735)) (node (node (lf 118208171532435) (lf 13422362676) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579116744491030) (lf 123709622509721) (lf 1843393)) (node (node (lf 10805829787) (lf 139651399532616) (lf 10805829787) (lf 10805829787)) (lf 69823216705567) (lf 12986944727638820388896) (lf 3424565))) (node (node (node (lf 1122439) (lf 3309933) (lf 1122439) (lf 1122439)) (lf 127005338427555) (lf 128106595131529) (lf 15906726059)) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 14295916691) (lf 1728691)) (node (node (lf 101715094462613) (lf 117659958689846) (lf 101715094462613) (lf 101715094462613)) (lf 855785096552431766) (lf 14832853203) (lf 3178761)) (node (node (lf 53328528744465) (lf 125358687682646) (lf 53328528744465) (lf 53328528744465)) (lf 9371810785588483047582) (lf 59930162520101) (lf 3506497))) (node (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (lf 10920940888539839889416) (lf 1925315) (lf 132507057823917)) (node (node (lf 46732801155093) (lf 126454307012636) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 990910679573217428) (lf 8523833403)) (node (node (lf 10404224882845128286226) (lf 109964048269376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 138001528610987) (lf 105181121517887267174711324) (lf 3408153)) (node (node (lf 8265006124671624773776) (lf 16913399932) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1630403) (lf 1062975421309026468) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 125908377182341) (lf 57731139051561)) (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 663631) (lf 9372026984762366017742)) (node (node (lf 47832446984211) (lf 116559775957036) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 53332287348809) (lf 14093884496544365527102)) (node (node (lf 990879889489084564) (lf 1966275) (lf 990879889489084564) (lf 990879889489084564)) (lf 8389140533) (lf 123710025162911) (lf 3506473))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 44535120453701) (lf 128108474212521)) (node (node (lf 10805715085) (lf 16912449543) (lf 10805715085) (lf 10805715085)) (lf 1433647) (lf 123709085524113) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 14362001460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437512784544503480342) (lf 15101272277) (lf 3195139)) (node (node (lf 10671579287) (lf 1966287) (lf 10671579287) (lf 10671579287)) (lf 106115691405495) (lf 1859683) (lf 3359031))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 9224444023324234498218)) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (lf 8781505959783715651750) (lf 8043744303020015894674) (lf 8523800631)) (node (node (lf 119307817394327) (lf 138550679928886) (lf 119307817394327) (lf 119307817394327)) (lf 12953526455) (lf 16846151899) (lf 3211535)) (node (node (lf 88521357631641) (lf 139652339056726) (lf 88521357631641) (lf 88521357631641)) (lf 4362477601) (lf 59930162274341) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 3473789) (lf 110511187435657) (lf 110511187435657)) (lf 128104447402149) (lf 5436448837) (lf 139104127590573)) (node (node (lf 83418980840616371454885892) (lf 94569274638376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607917) (lf 1761367) (lf 17114816699)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 855786745484361882) (lf 139103053766813) (lf 3522841)) (node (lf 6644097059) (lf 46734412161093) (lf 108203214782563847118798918) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 8412670170696942895236) (lf 128108608659657)) (node (node (lf 1433735) (lf 13422362631) (lf 1433735) (lf 1433735)) (lf 95119232770189) (lf 1712335) (lf 16175194349)) (node (node (lf 84023517546408279781031942) (lf 16107536428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388643) (lf 53332287332377) (lf 2089213)) (node (node (lf 1302559) (lf 17047249022) (lf 1302559) (lf 1302559)) (lf 8389042221) (lf 1843297) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 99135164195684672269221896) (lf 8855486620552901755048)) (node (node (lf 11879587985) (lf 85772107743256) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 8855446076609906966672) (lf 811059)) (node (node (lf 18143619768341) (lf 1966132) (lf 18143619768341) (lf 18143619768341)) (lf 101717107859607) (lf 15101272265) (lf 3293443)) (node (node (lf 14966579351) (lf 117661971955796) (lf 14966579351) (lf 14966579351)) (lf 106115691372719) (lf 6913024035) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3359091) (lf 40133852274697) (lf 40133852274697)) (lf 22542605918217) (lf 745549) (lf 68726792429613)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 12544200349672429731908) (lf 1908953)) (node (node (lf 119307817394313) (lf 117660227125306) (lf 119307817394313) (lf 119307817394313)) (lf 106115288604825) (lf 53332555817045) (lf 3326223)) (node (node (lf 88521223381137) (lf 138553498501216) (lf 88521223381137) (lf 88521223381137)) (lf 12953575601) (lf 13134568224772871192612) (lf 3293511))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104447385737) (lf 7315497029) (lf 9298240007368016167084)) (node (node (lf 86321931657349) (lf 105564391079976) (lf 86321931657349) (lf 86321931657349)) (lf 132503030800529) (lf 103367511405016791359471638) (lf 2072701)) (node (node (lf 981886983952621714) (lf 16107700288) (lf 981886983952621714) (lf 981886983952621714)) (lf 1126002723126591642) (lf 139103053717709) (lf 3359011)) (node (lf 11476983971) (lf 55531042021381) (lf 128108608413863) (lf 3342673)))) (node (node (node (node (lf 873787397950718084) (lf 3473761) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 98530627489893313900199942) (lf 15638257865)) (node (node (lf 1187857) (lf 14228185172) (lf 1187857) (lf 1187857)) (lf 130304007577765) (lf 1712209) (lf 16175145169)) (node (node (lf 100615985504407) (lf 12482723892) (lf 100615985504407) (lf 100615985504407)) (lf 3557187621) (lf 119311441764553) (lf 2072801)) (node (node (lf 2080595991) (lf 123158724870216) (lf 2080595991) (lf 2080595991)) (lf 69823350956087) (lf 53332555735073) (lf 3326257))) (node (node (node (lf 73735) (lf 3211625) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 119310502125765) (lf 109412288176133265261609002)) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 5704933395) (lf 2056403)) (node (node (lf 10330573015638421454856) (lf 12214362166) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 7010591510958326464662) (lf 8265118743802991411352) (lf 3482023)) (node (node (lf 53328528793625) (lf 16107864148) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866551) (lf 15772475619) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786647049) (lf 1679555) (lf 130307900350637)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783085) (lf 119311307530437) (lf 2056315)) (node (node (lf 7969822190145161576596) (lf 138550948364346) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 864792845495894168) (lf 53332555767837) (lf 3227927)) (node (node (lf 123705863938193) (lf 139653278580836) (lf 123705863938193) (lf 123705863938193)) (lf 565315) (lf 130307766132901) (lf 3424585))) (node (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (lf 8560118005452542083208) (lf 15906513101) (lf 1957999)) (node (node (lf 954846693886673028) (lf 123156577386536) (lf 954846693886673028) (lf 954846693886673028)) (lf 8855301943827497287824) (lf 999917878962176150) (lf 2089087)) (node (node (lf 6241361941) (lf 14227767363) (lf 6241361941) (lf 6241361941)) (lf 4362559517) (lf 9298167940976811344076) (lf 3162407)) (node (lf 24741763391523) (lf 125907840344261) (lf 1071984270166999206) (lf 3473749))))) (node (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (lf 55528357437477) (lf 125908377247941) (lf 57731273498697)) (node (node (lf 253969) (lf 1105972) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 14832738445) (lf 13503516619794991923246)) (node (node (lf 30238650343447) (lf 11543150636) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 53332287348821) (lf 14093884496544902529118)) (node (node (lf 121506572181645) (lf 15302418532) (lf 121506572181645) (lf 121506572181645)) (lf 8389091357) (lf 69825498701911) (lf 3408169))) (node (node (node (lf 78582687194285503361908741) (lf 3391845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026915284114751620) (lf 8486430125394151096454) (lf 132506789388457)) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (lf 1062946280693907596) (lf 123709085556937) (lf 974947)) (node (node (lf 118209782145171) (lf 647220) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578662) (lf 14564384969) (lf 1144052859925168320)) (node (node (lf 10805829783) (lf 14362001487) (lf 10805829783) (lf 10805829783)) (lf 69823216672815) (lf 15101321425) (lf 3473717))) (node (node (node (lf 1237127) (lf 3162479) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 8560262142083443769540) (lf 16040943843)) (node (node (lf 12013707411) (lf 92369446043676) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 14698602707) (lf 137454121795762)) (node (node (lf 119307280507029) (lf 123157516910646) (lf 119307280507029) (lf 119307280507029)) (lf 855784546461073558) (lf 16846135515) (lf 3211529)) (node (node (lf 53330676293657) (lf 126458199326806) (lf 53330676293657) (lf 53330676293657)) (lf 1581121) (lf 55531981545509) (lf 3522881))) (node (node (node (lf 110511187370117) (lf 3391869) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331929608) (lf 1925339) (lf 139104396091565)) (node (node (lf 46732801187861) (lf 16107405340) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 972894631594852500) (lf 16980599019)) (node (node (lf 10404369013426366930962) (lf 12885549120) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 138001528610971) (lf 123709890977949) (lf 3424537)) (node (node (lf 8265006124671624741008) (lf 17047617662) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1728707) (lf 1062977070777794724) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 8412670172896167502018) (lf 1621353597059760200)) (node (node (lf 1302673) (lf 12885426183) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 647239) (lf 9372026984762365821102)) (node (node (lf 47832447049751) (lf 117659287601196) (lf 47832447049751) (lf 47832447049751)) (lf 3959840803) (lf 53332287348761) (lf 14093884494345342271550)) (node (node (lf 990879889489084556) (lf 16912449603) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362444829) (lf 9371954918371161129118) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 40136939708425) (lf 16175145161)) (node (node (lf 10805715081) (lf 16912539772) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 132505178546321) (lf 1007699)) (node (node (lf 7896026202252887867526) (lf 15033172020) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107957927) (lf 14564368585) (lf 3227907)) (node (node (lf 12819095707) (lf 16912449615) (lf 12819095707) (lf 12819095707)) (lf 106115691405487) (lf 6913040483) (lf 3408183))) (node (node (node (lf 22541666164741) (lf 3309935) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 1744981) (lf 7986798679)) (node (node (lf 119307280507017) (lf 139650191573046) (lf 119307280507017) (lf 119307280507017)) (lf 101717107875993) (lf 14967070875) (lf 3244303)) (node (node (lf 106113677910173) (lf 125359358771296) (lf 106113677910173) (lf 106113677910173)) (lf 1441187619047604256) (lf 13134568226422340206660) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 3506557) (lf 110512261177481) (lf 110512261177481)) (lf 101716705222823) (lf 6241787981) (lf 130307497500845)) (node (node (lf 86321931657363) (lf 11274715176) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833297) (lf 47834326425623) (lf 16846250171)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (lf 1126004372998078634) (lf 139103322218709) (lf 3195163)) (node (lf 87650737709102135901454371) (lf 55531042054213) (lf 108203214782563847118798886) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (lf 125905424130211) (lf 8412670172895966150788) (lf 128108608659625)) (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 130303739125925) (lf 1695943) (lf 16175194289)) (node (node (lf 87421443301523) (lf 138550008840236) (lf 87421443301523) (lf 87421443301523)) (lf 12282388627) (lf 48933972287513) (lf 2089201)) (node (node (lf 2214846487) (lf 13422420040) (lf 2214846487) (lf 2214846487)) (lf 8389042205) (lf 53332690051153) (lf 3211569))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 99135754527523827993837576) (lf 1925227)) (node (node (lf 14027071633) (lf 92369177608216) (lf 14027071633) (lf 14027071633)) (lf 4228243495) (lf 1728595) (lf 679987)) (node (node (lf 13745439023113) (lf 16912449588) (lf 13745439023113) (lf 13745439023113)) (lf 105015642841255) (lf 123709622395033) (lf 3326211)) (node (node (lf 14966841503) (lf 123159530176596) (lf 14966841503) (lf 14966841503)) (lf 106115691372703) (lf 15504023779) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 40134926016521) (lf 40134926016521)) (lf 57727112241189) (lf 876621) (lf 13429720636300764741676)) (node (node (lf 29138736029715) (lf 109961632350236) (lf 29138736029715) (lf 29138736029715)) (lf 11215841098488869093392) (lf 12544200349672429731860) (lf 1908921)) (node (node (lf 119309428072601) (lf 123157785346106) (lf 119309428072601) (lf 119309428072601)) (lf 12953526441) (lf 68725987057755) (lf 3227925)) (node (node (lf 106113677893785) (lf 126459138850916) (lf 106113677893785) (lf 106113677893785)) (lf 12953575585) (lf 13134568226422339960868) (lf 3342663))) (node (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6789194545579406164104) (lf 7315496973) (lf 8855504637150434525356)) (node (node (lf 117108525703317) (lf 109962437656616) (lf 117108525703317) (lf 117108525703317)) (lf 7084346957107568115856) (lf 103367511432038939215052822) (lf 8389501021)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 9224227823600260169882) (lf 121510330736797) (lf 3391779)) (node (lf 15235113123) (lf 97926090784102505085681668) (lf 131407143526599) (lf 3375445)))) (node (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 98531217785703672605851654) (lf 15638257833)) (node (node (lf 2214731785) (lf 14362001415) (lf 2214731785) (lf 2214731785)) (lf 130304007577741) (lf 53331750395977) (lf 16175145137)) (node (node (lf 118208171548823) (lf 12885426228) (lf 118208171548823) (lf 118208171548823)) (lf 3557072917) (lf 14564384981) (lf 2072769)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (lf 69823350956079) (lf 12986944728738600517712) (lf 3277107))) (node (node (node (lf 188423) (lf 3228009) (lf 188423) (lf 188423)) (lf 100617059377319) (lf 128107132035271) (lf 16040960235)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 6107619411) (lf 2056371)) (node (node (lf 10330573015638421438472) (lf 13087719478) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 855785096552530086) (lf 1794139) (lf 3514795)) (node (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866543) (lf 15504007331) (lf 3375425))) (node (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (lf 57727649128457) (lf 1794253) (lf 139104127639725)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849709) (lf 121510330785989) (lf 8523849851)) (node (node (lf 7969822186296669536392) (lf 139650460008506) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228341787) (lf 68725987057741) (lf 3277079)) (node (node (lf 123708011454621) (lf 16108011622) (lf 123708011454621) (lf 123708011454621)) (lf 581699) (lf 1062977070778040516) (lf 3457353))) (node (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123400) (lf 14832738501) (lf 69826438324327)) (node (node (lf 954848892909928580) (lf 126455112319016) (lf 954848892909928580) (lf 954848892909928580)) (lf 1466419) (lf 972895731106496662) (lf 69827243663455)) (node (node (lf 88521223397525) (lf 14228676692) (lf 88521223397525) (lf 88521223397525)) (lf 8389140539) (lf 9298167940976811278492) (lf 3211559)) (node (lf 29139809902627) (lf 112713432342661) (lf 1044962122311188646) (lf 3490133))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902597) (lf 117111747289221) (lf 57731273498665)) (node (node (lf 385041) (lf 12214255623) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 15906480269) (lf 132507192090855)) (node (node (lf 47830836387863) (lf 102266124582956) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 48934106603593) (lf 14093884496544902529086)) (node (node (lf 720662262378037388) (lf 15436636262) (lf 720662262378037388) (lf 720662262378037388)) (lf 4362510381) (lf 69825498701855) (lf 3424553))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 8486466157489704943750) (lf 15638241481)) (node (node (lf 5436219409) (lf 1966087) (lf 5436219409) (lf 5436219409)) (lf 1062944631225090188) (lf 132505178579145) (lf 974931)) (node (node (lf 118209782210711) (lf 1695796) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503578646) (lf 119311441666201) (lf 3162371)) (node (node (lf 12819112095) (lf 15033172047) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 15101206689) (lf 3506485))) (node (node (node (lf 1368199) (lf 3211631) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 7969930299079227113608) (lf 16846282987)) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 14430134419) (lf 8523800679)) (node (node (lf 88520954929289) (lf 126456051843126) (lf 88520954929289) (lf 88520954929289)) (lf 106115288719529) (lf 14832853147) (lf 3326217)) (node (node (lf 53330676293649) (lf 16107880534) (lf 53330676293649) (lf 53330676293649)) (lf 4362592305) (lf 59930430971973) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (lf 10920940892388331913224) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 46732801122309) (lf 138548935098396) (lf 46732801122309) (lf 46732801122309)) (lf 132503030833321) (lf 990909030104334484) (lf 16980598971)) (node (node (lf 87421711769747) (lf 13893107776) (lf 87421711769747) (lf 87421711769747)) (lf 102816351084699) (lf 139103053766869) (lf 3473689)) (node (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 1892455) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (lf 55528894275589) (lf 7822338331541218279556) (lf 132506789404901)) (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (lf 97318390292645) (lf 778319) (lf 9372026984762097385646)) (node (node (lf 84022336846697872777953286) (lf 125355869110316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 92484965266054652776169490) (lf 48934106505241) (lf 17114718399)) (node (node (lf 990878240020267148) (lf 16913031292) (lf 990878240020267148) (lf 990878240020267148)) (lf 8389140525) (lf 9371954918370892693662) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 44535120437257) (lf 16175145129)) (node (node (lf 11879456905) (lf 17046683655) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 8855446076609906966728) (lf 1007667)) (node (node (lf 7896026205551422750854) (lf 15301640244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091751) (lf 119311307448473) (lf 3252619)) (node (node (lf 14966579355) (lf 16913129596) (lf 14966579355) (lf 14966579355)) (lf 106115691405471) (lf 7181475939) (lf 3424567))) (node (node (node (lf 40133852209157) (lf 3342703) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 647245) (lf 68726792478821)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (lf 35737416622121) (lf 46734814781461) (lf 7986798647)) (node (node (lf 88520954912905) (lf 105565599039546) (lf 88520954912905) (lf 88520954912905)) (lf 12416639145) (lf 9224371956933029675162) (lf 3260687)) (node (node (lf 123705863954589) (lf 126458870415456) (lf 123705863954589) (lf 123705863954589)) (lf 106115691389089) (lf 13134568226422340206628) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (lf 101716168335497) (lf 7315529805) (lf 139104127393965)) (node (node (lf 117108257235091) (lf 100066832859176) (lf 117108257235091) (lf 117108257235091)) (lf 106114751733905) (lf 103367511432038939215151174) (lf 16846119099)) (node (node (lf 120409073868947) (lf 125357211287616) (lf 120409073868947) (lf 120409073868947)) (lf 1126004372998078618) (lf 123709890928797) (lf 3359007)) (node (lf 11208532131) (lf 55530236715013) (lf 108203214755541699262988326) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (lf 125905692565667) (lf 1630279) (lf 16175145191)) (node (node (lf 1695903) (lf 1695879) (lf 1695903) (lf 1695903)) (lf 130303739125901) (lf 1827023) (lf 16175177961)) (node (node (lf 100615582834835) (lf 139649520484396) (lf 100615582834835) (lf 100615582834835)) (lf 12550824099) (lf 53332287234073) (lf 2089153)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 53332690051105) (lf 3244337))) (node (node (node (lf 13221798021) (lf 3506535) (lf 13221798021) (lf 13221798021)) (lf 96218610196643) (lf 99135754527527676485877768) (lf 7449976939)) (node (node (lf 14027202705) (lf 10200973336) (lf 14027202705) (lf 14027202705)) (lf 7449468967) (lf 5839167571) (lf 13651140118577370775602)) (node (node (lf 10330573015638421454868) (lf 17046683700) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 100617327796375) (lf 15101272217) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 125358553464916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309487) (lf 15772459235) (lf 3211583))) (node (node (node (lf 40134926082057) (lf 3473779) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663433) (lf 876635) (lf 132507057873125)) (node (node (lf 46730922074131) (lf 10469629980) (lf 46730922074131) (lf 46730922074131)) (lf 11215908654132681342992) (lf 12544182333624451366932) (lf 1777849)) (node (node (lf 6789122479188201341064) (lf 125356808634426) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526425) (lf 53332555767885) (lf 3277077)) (node (node (lf 123705863938201) (lf 16107995236) (lf 123705863938201) (lf 123705863938201)) (lf 12953526433) (lf 128108474425541) (lf 3375433))) (node (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560118009301034123428) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 117108257235077) (lf 116559507521576) (lf 117108257235077) (lf 117108257235077)) (lf 8855234388183685070992) (lf 119311441649815) (lf 1711436586065690716)) (node (node (lf 2214830107) (lf 139650862661696) (lf 2214830107) (lf 2214830107)) (lf 4362559541) (lf 139103053717661) (lf 3522851)) (node (lf 8338730055520019054755) (lf 97926681079912863791333380) (lf 131407143297191) (lf 3391829)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 98531217821735768159698950) (lf 128108608430249)) (node (node (lf 3288473609) (lf 14362402902) (lf 3288473609) (lf 3288473609)) (lf 130303739076749) (lf 53331750395921) (lf 16174948529)) (node (node (lf 118209782161559) (lf 548916) (lf 118209782161559) (lf 118209782161559)) (lf 1387137825643986964) (lf 119311441764505) (lf 1974497)) (node (node (lf 6375596055) (lf 16107765832) (lf 6375596055) (lf 6375596055)) (lf 69823350956063) (lf 12986944728738600517664) (lf 3375413))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 119310502125705) (lf 15906726115)) (node (node (lf 3422740499) (lf 16107372568) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 14430150867) (lf 1859795)) (node (node (lf 88520954929301) (lf 109963377180726) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552530070) (lf 104576584825608357357961242) (lf 3522821)) (node (node (lf 53328528777241) (lf 139652204838996) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866527) (lf 15772442787) (lf 3408193))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (lf 10920688686960707141640) (lf 1925325) (lf 139104396091621)) (node (node (lf 29138736029701) (lf 123155772080156) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 117112149942421) (lf 8523833451)) (node (node (lf 7969822190145161576584) (lf 12885450816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911276715) (lf 68725987057693) (lf 3326231)) (node (node (lf 106113677861009) (lf 138553901154406) (lf 106113677861009) (lf 106113677861009)) (lf 680003) (lf 1062977070778040484) (lf 3490121))) (node (node (node (lf 95118293049477) (lf 10469212167) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 15906480325) (lf 61030076833839)) (node (node (lf 1237015) (lf 16107503656) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 999917878962077846) (lf 69827243663423)) (node (node (lf 88521223397517) (lf 14362001475) (lf 88521223397517) (lf 88521223397517)) (lf 3959857197) (lf 1826911) (lf 3227943)) (node (lf 55528088969251) (lf 125908377215173) (lf 1071984270166769830) (lf 3539285))))) (node (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 125907840311429) (lf 57731273269289)) (node (node (lf 385055) (lf 12214919222) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 8707854109071898083468) (lf 140203773485287)) (node (node (lf 47832447000599) (lf 105564659515436) (lf 47832447000599) (lf 47832447000599)) (lf 3691405347) (lf 48934106603545) (lf 14093884496544902398014)) (node (node (lf 8117288054694580748428) (lf 1966147) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362510365) (lf 123710025195735) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 1646665) (lf 15638241449)) (node (node (lf 9731940489) (lf 1966215) (lf 9731940489) (lf 9731940489)) (lf 1062946280693858444) (lf 132505178579089) (lf 974899)) (node (node (lf 6715326495144419672198) (lf 14227767348) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512780695877238806) (lf 14564384921) (lf 3187075)) (node (node (lf 14966595743) (lf 1966159) (lf 14966595743) (lf 14966595743)) (lf 96111964126363120197550110) (lf 8302034753247350751392) (lf 3522869))) (node (node (node (lf 1630343) (lf 3244399) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 8560262138234951729288) (lf 16040943787)) (node (node (lf 10403111059) (lf 10469408796) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 14698569875) (lf 8523800663)) (node (node (lf 101715631349911) (lf 16107618358) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719513) (lf 14967070931) (lf 3162383)) (node (node (lf 87045020344130017658339344) (lf 138552827412566) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362592289) (lf 59930430971941) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (lf 92919941079177) (lf 1679437) (lf 139104127590605)) (node (node (lf 83417800140907063963435012) (lf 139648446742556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766673) (lf 990910679573102740) (lf 17114816747)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 138001260044443) (lf 121510733455517) (lf 3490073)) (node (lf 2617548835) (lf 1613893) (lf 61029808365639) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 15638257893)) (node (node (lf 1302663) (lf 1597575) (lf 1302663) (lf 1302663)) (lf 97318390292621) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 84023517438318590189256710) (lf 126455380754476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550856883) (lf 53332287332425) (lf 17114587327)) (node (node (lf 990879889489035404) (lf 17046683715) (lf 990879889489035404) (lf 990879889489035404)) (lf 8389140509) (lf 9371950412022486253726) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 99135754527527676485877828) (lf 15638012073)) (node (node (lf 14026940553) (lf 17046757502) (lf 14026940553) (lf 14026940553)) (lf 7449485359) (lf 8265082710607389065360) (lf 811091)) (node (node (lf 1253401) (lf 15435874356) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 14564368537) (lf 3260675)) (node (node (lf 12819095703) (lf 17047347326) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 6778806307) (lf 3473719))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 630851) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605737) (lf 48933972254741) (lf 7986667575)) (node (node (lf 101715094446217) (lf 13087752250) (lf 101715094446217) (lf 101715094446217)) (lf 12416639129) (lf 1810525) (lf 3293455)) (node (node (lf 106113677910169) (lf 16107962464) (lf 106113677910169) (lf 106113677910169)) (lf 12953575609) (lf 13134550210374361710628) (lf 3227975))) (node (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447402121) (lf 6241755205) (lf 9298240007368016167116)) (node (node (lf 117108525670547) (lf 102265856147496) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 103367511432038939215151126) (lf 9372081034554964132026)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 1126004372998013082) (lf 123709890863261) (lf 3178785)) (node (lf 15235063971) (lf 55531042086981) (lf 108203214782563847118569510) (lf 3260753)))) (node (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (lf 95119098552453) (lf 56630687899719) (lf 132506789404873)) (node (node (lf 927837191354318982) (lf 14227767303) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390243469) (lf 1958095) (lf 16175177937)) (node (node (lf 118207768879251) (lf 12214255668) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 123709622509781) (lf 2072817)) (node (node (lf 6375612447) (lf 117661166649416) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 53332689952801) (lf 3309873))) (node (node (node (lf 7231862348606289805445) (lf 3539303) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707747) (lf 99135754527527676485861384) (lf 7449960491)) (node (node (lf 7674638256168252833928) (lf 100065759117336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 6107603027) (lf 2056419)) (node (node (lf 10330573011789929414664) (lf 105565330604086) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105015642742935) (lf 14564270233) (lf 3449251)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 15369789603) (lf 3277119))) (node (node (node (lf 79791760533807327459983364) (lf 3506547) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 57727649128487) (lf 12175328519692063703106) (lf 132507057873069)) (node (node (lf 46732801122323) (lf 13892812828) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 12544200349672429617172) (lf 15571026104)) (node (node (lf 7969714099905612644488) (lf 16107651130) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416524441) (lf 68725987057749) (lf 3211543)) (node (node (lf 106113677893777) (lf 138553766936676) (lf 106113677893777) (lf 106113677893777)) (lf 869299194036617376) (lf 130307766132933) (lf 3408201))) (node (node (node (lf 86321394720901) (lf 3473791) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 14832771277) (lf 9298240007367613317292)) (node (node (lf 117108525670533) (lf 117659019165736) (lf 117108525670533) (lf 117108525670533)) (lf 8855301943827497320592) (lf 999917878962176198) (lf 139105000063196)) (node (node (lf 2214830101) (lf 13423370312) (lf 2214830101) (lf 2214830101)) (lf 4362559533) (lf 139103053652125) (lf 3178789)) (node (lf 1351717) (lf 117111747322053) (lf 1071984270166999238) (lf 3424597)))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (lf 774711505958748292) (lf 127008023060679) (lf 16175145189)) (node (node (lf 5435957257) (lf 15033491552) (lf 5435957257) (lf 5435957257)) (lf 792728653582860428) (lf 53331750363153) (lf 8892402629997261095088)) (node (node (lf 100615985488019) (lf 1597492) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 15101272279) (lf 1974465)) (node (node (lf 86441664369572614550798358) (lf 138551887888456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705591) (lf 12986944728738332016672) (lf 3391797))) (node (node (node (lf 581639) (lf 3195245) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 119310502109321) (lf 16846266603)) (node (node (lf 10134659219) (lf 138548666662936) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 14698586323) (lf 1859763)) (node (node (lf 84122774184073) (lf 116560447045686) (lf 84122774184073) (lf 84122774184073)) (lf 828762948696850582) (lf 14967087323) (lf 3547567)) (node (node (lf 53330676293661) (lf 123159664394326) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588751483038) (lf 1876069) (lf 3440961))) (node (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (lf 10920940892388331929636) (lf 1794243) (lf 132507057823949)) (node (node (lf 46730922074117) (lf 125354795368476) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849705) (lf 990910679573217476) (lf 8523833435)) (node (node (lf 7969822190145161560200) (lf 13087801408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911211163) (lf 68725718556749) (lf 3375385)) (node (node (lf 123705863905425) (lf 139653412798566) (lf 123705863905425) (lf 123705863905425)) (lf 1614019) (lf 1044961022799544484) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 10470088732) (lf 112711552966797) (lf 112711552966797)) (lf 32438613270563) (lf 13758931085) (lf 69826438324271)) (node (node (lf 30238247673875) (lf 138549740404776) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 999917328870719638) (lf 69826975096895)) (node (node (lf 121506840682651) (lf 14362894422) (lf 121506840682651) (lf 121506840682651)) (lf 3959857181) (lf 53332690034775) (lf 3309863)) (node (lf 55528894275619) (lf 117111478853765) (lf 1071983720075411622) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192c37a4b778cf217f25bac2fd1589150e2a1854506d9281e2558a0696e701ec0c2441387be104a089c0eb022605623c3cac10f0e0c72266c6af099a173a5b8c11709f12dbe25a84d296db125c24985fc94fb0cf419d811914f92dae20a8b5a96d32cec0674b6784760cea5b2c6790e0915062a0853f09ed2d8e23d847708852d8607e834096bf03c40af4b5d87660ec404b4b5b87ce110a5acc045008e17f2527c2ed149d2d5e08e815c96ab12d42784ab988c615e2310c6210bb501960328ab896a703f427c4b5181fa15f427c4b4f8b6616d43474b4d84220a1414f4b4b850a07d25a4c06b04f52d1e19b827a8aff12ec2bf84ec968b219c37a4b438db61c1a5a0c07b03a2063a392c85d0e4a00123e5c8590f952cfe15583228feb21941f387f509a12cf63ff87d49007167439bc73710052cee0c481850a82120c2bc4a57868a295a59cc4fb09fa130c2c54b3793921b3c4a54b358a3613e2599c62d0dad2cc61c489748fcf1f9c22b4b2f8dae2cb6315872294231444070855714212cae33085e2942304ec3cfca110f3d2ca612e822506852bee2d5860515822bec2e64b278c961bda592c2fd064d2c8e2ba84e09643127c21a4a53867e0cf41618a52963f13e421e84fe95771bac55d4b1d902e168258dc5370c5e01b42234b198aae134a58bc6ab09a52c5608180ff0e592c4e1038b1185fa0c7257cc3eb15f11e7e3cf87f514a30c7435984d28f0f29443c34b0f846e28ca586c1070d9e0c92585c6270bbd21a620b85ec904f0b9c16c80968ed31bd443488268ec7216c3b1473f8e7e1da2584c62d13c51d263a48088960f01fc15247398e721e1a582c66d15ad2c0e11e833a8f0b216c3c247678c1a177239dc2250ece098c39d878893eb09941e589f50f092c06091833e8fc71f8c22b4aff8f0e213c3b24afd94221fd257dc8230f052be62d585ca95ef047427d4af58b2a04d2579c0e115e314440e1813495ab031c56a4aef8a4e1b5a576c0e30ab22b9a575c5cf0d5e1352573c50f15cd2ba61f58a4695cf0fac26b4ae5823a0cf2571c71713c52b86289805502752b7e1a5833c95bb184c2ee4adb81c213520a2c14504e52b6611b833a95af01fc1534ad5835205c2569c81d0ecd2b4620085de959f27d43b14acd850e0a92565cab3043609e42ee85df08fa00ac2064ac9823a0cfa563c5b3083e18442fd4aa58c322a92562c6cd045e0c8a561c03b007a0c9a560c605045e097a55fc36b06d21bb40d4816e957b08bc30382608fff21c43ff4abb861e0ea41b647b78e9a21243db4ab9843609e255bc0b1012d2ad62d983fd0c22177a559c21b0812177a558c6850b7217da2c3c587098613da557c119012d2ab632286c295570b7c04b47df81ea138a393c7270fbe115a554c85f0e512a9e212861d08410b0631d868b058e0b041b54aa5883e29a435e85fa9547027404d83ca954306b42a5858a8e1712d427747098e161a843844a9f8d4e1ab438342bb858a0aec13d47f790b61fda2d2c1a30b492a761de80971537059c1db836c877b0a0c1de4a9987fa176a4a7c169129d2a5e3f08456877b0ed41b543bb87760ef404b4a958d7213e2549c28506e12a462ba84bd09c12a3e37286e913c92a3618783b70679296e1d58a5a9517160c3834a89834229ce1b68371034a29ca543c2d7012d0ce611d83b506712a1629680f302ad2a0e35e84e0920b0e141ba8904950309ec0f6827c94ff0ea419e4a7d8476025a53dca0f09a929e61c488be94ef0e141c4891294eb0b9410c827c94e70afc04b4a71842609e2537c5b30bb529b6325869e94d70b9413e4a69883e13ea2d2c5a503c1299e29586d690d3213c4344a6587fa177a11ac21105ae08d413b4a63846e0c4419f4a618c5e1b5a52fc01914bb0f7c1f0844693e70c744f985ce94b70eb404b4a59904e213c3fc4a5784760ec41a04a558572294e0d2809694a31ce43d14a4f85ba025a411c8651045293625f84e094971124223847508251cde39b8816949314dc1aa86d6948f12d426a4a418a6e2902522c41f08911dae42f876a9487290c17082e512e1290e48382ef1221290631286d6947f27ac3de478d90be1e324bdc97b0031253e26080ce904b216c4124889929e222400c4a3d90de204a51dc9f70f0128e609a87a98f5221c43af4a378112115c3a4885f0fc128d6231857a94670cec19f81af025128c635e84d90bbd28be2b684e09037207440d4a2d8a5e1b5a431c86310ca2052515c4bd09f520c642d88309453102427247b38e7e1eca513c559037e1672437c87110dd289637286c2944706a406381269443160c2ce4a1f90ea1eb642d87ac943b13bc50dc8751433216c4014a17897e1b0a3d3c73f0f4d285625e84f694271e7c508c8650ec1283e3fd87a490a3214435a4741811201643a3885d0e81283603d82a68ea31f4c39ac0890e6a1d42505c07b012d28262ae859c940f01ec05b4a0583e2092a501c61f140319842ee49ff8f42219a3fdc73b0ff527f6432886293f7131c36149f9904220b6438882c93ef21c43d449f590b61efa396c00501121ca442f87488e570014396872a93e71e8c4f8c84f104d1f0e39f87c293df21943fa49ed800a115c39588590fc51e8639b87a093d721943cf41d986be0a8a0e6c1d9039a025a230c461003127a611785eb0d620c8a4f3c3fd09bd) (q (ReplayFast.packedGroup 6 0x2b6a5f5c22501fa0d0a5d3c965174d2dfe0068b7e97d300ec01c813697b32f6427d4b61872a08945b04be7882a19e42fb4be58b0a04425f1c39b073a1cc25f0c5ab0c0a1732393c4a10e4e1fa25efc6e1072e2a2a5d4c9251751080e10185cc97bb02fc0944bdb8ffe1d7a5ecc12517af125427b4bd5858609225e9c6e115152f462d9860f0bb92f3e35b86b90bf60cc427d4bcd8bee17ec162868a97970f9c2e74bc981ae03944f64bc78e062f1650d84ec97870fac2e74bc18aa215543f34bbf893e126c5d84a8b8d8e2a2a5dec5231777186436b4bb98e621f3c20d4af5820e12d4288879d0f4a1ffc56987fb15e92ede1178bb58b5617b257ac85515ea134a575c60907d62baa5d9c6190bf12ec62c08585146d2ebe02781c102752eb638b89ce975712e42694ba9802e0054006883a974f005c00a800d10792e7620f861917392e9650f870497471c5c45e4ba18e2e255a5cfc71712612e762fb86bd09ed2e6e4378704972b107c2224b7f802e00544084b1584562c525a7caa712e61c7c4f04b15844e2a22566c7b10fb613c2565c05512412a9e38d8a9d8e2e25c23a8c48b0ea2107254bc64b0b99281630785b31323177c2ee847d08190bd604582f4931b1b2419149898352031c096498580f60a7a4c1c6b909c11a1e34385b90c9126061878211046e0cfc19d8119076a025c03382e304e525fe1d4834707ae209c08c8aa692f70b841a883d692ef0a145c7801692bf0c5c5bf801492770c5c2a1857302d20054375836c895312a405b491f8dda1532468c5b50d85228e18b831508bd228618083030e55227644c8b85054611fc2724899890211f4272489582ce0edc1b44893861e0ee4447c6e906d5221e16c82e710ff296c04b816706d121c618a837090cb1ae4271485f8d82139242ec2fd0649216e17e832282db05b422f477787be1392107c7250e561ddc3f1864f041d2166151829f0cae198400b800d0441215e4b28287001a25941428287002a20f204ac08f012921563678acc8033229c00c4849913e2122421c8ab108520fe443883e907b223441e483b910620ea429c89912f520ce44e8832903b228c40e481190fe2042406c8a11019202e457880a8f73224c3dc449389262812232c89508c90f8602383e0909f0b1c54e458b808a162a212c4930849108624984208847124c211441d8916107220dc48b083510662458418883b0f6c20e441b87b6106a20cc3db083111964478464802f005c232400d801a119200ac01508c900664c480189093260400c4843931a006241fc93b003120f64af80189077247c00c483392fe006240ec985003120464688018901b260c00c480b932200623dcc9770031117e22f801887c30f8400c43e387c6006222cc45900310f7e1ef801887cb0f9400c47338f721cca3ccc7b90f311d763dc875c8e8b1ee43a244579022115a044c8110111001640880048fa320443e8472f90921cba3f7c8490fdd201e42c883a8efb21643be475990b21d623a9c8590ea51f3e42c87ce8fcb217c54b472990be1ca23eec85f107d1f2642f87c88e7b217439e47c590ba210a3bcc85d0ef107ae3e281ea80471f14011478b8f8a1e2a3ecc85b0fb11db6432876c8e9f21943a7474790ca1d1a3edc81d100d1e6e40e87dc8eeb213c4194773909e1f6a31cc8710c7114f6438853c8e9721c43a5419f90e2067a35ac8550d691dc642b86b48edb214c35a4639907a18e229ec80b0a791d3e406853c88af1f9422b430d8f360c320f5c77503d51d2e3b881ea8e8f1dcc0f5419f8eda067a044c74f01111cf63a380888e631d2c04440238e7a008a002c73100091cbe39780048e671ccc0024a9d8e1a18ec348868a885314242144a7d869629f2544c03b162929760068aca8fc30c3c54e4497891e1f82160c4970581025604a8a8894972974525474180721d02566c50717292a9e187833c822707240894aa58a462a9253ac65b159928161f08aa6877b0c3c1de4339861e0ce22d2c0b30b49188e3118a74846700f4119410d80760432118c03d0461128624484a087eb0f641fa4683891e1a0a1f9c3d907e5016601c805880af00e402b441d807e107220dc03f0835106601f8418822300ec088410f8076043a257c497169d10361ef840c80e70104039406f808201ba038c04100e1124624884ae8963124425844ad892212b2094c043025104b6021812c824f010c093458b857a2812124c0450491091e0228246849701141254495892a162a264c3e30991102e1ef840a881f0f7c207441187be1042344c4970d111a2e24b868a8d1b125c346458f892a163a2c6c4950b1910961f0842488430f84210468f892e1a3a211c3e1084504ae021812a80eb010403a4aa1892a2a82511c04314452e662d585ea972f107c2fb4b95896a041c2774aa98eb60dbe1b7808894ab001455487568e9b1d341d347298e520012058c0b114a92e4e171809690a321c442842db85d60b6c04b4b91850a0daa5c7c6eb06d5281e0348a06971b0f9c26847e188ae1a0c3f0885f10892e2e27c86bd0bf12e261af829e970f049419e4b858902120c1514b83823a13f25c0c30f16ff1bac143836a96fb081c4ea4b7b87ce2caa3b7c4cd09a110a62cd842909d9071e04481c70e8e21743b747b7883e13f23a6c7b701110dbe424874c86d30dbc35d836896f3) (ReplayFast.packedGroup 6 0x33842fd86b70d7e16ec19f833b181e06bc163805d012d10f621e842091af235c5bf4835882e1b1c2848583106a1aa43578bc6956f068455b4c2780aa145409d454d89661aac613854c9a771b943768c289a730afc16181f49a3b34741934d37962e1bd269ac2070606034c18e4c3f8b5a30fa16ec35105da0b745ae809702320d02699c11d0a3a28aa1f9c4710e4a1f1c1f94d3182be068c0ad4d2f8b9e173423883f29a5b081c2e94d2983ae34a2695c2e515ad34a60e58096810306240c284830101349e04f809b0b3d310662084ec9a4b146c36b4d23859609ea690c4bd0a36138268fc67b146d1cb611582270e59347612881369a3706c409349ff8dea27fc5894d1993ee20b419385ed01fa105427d4c758d9a041c28684171a3213c435986af064e31d42f64d198d9a202440287b30eea0c9c35885ec9a2f1f0c4044d158386344e28885570b39344663787489a1f070c54581390e7e21ea686c707147a1672685c4bd0a36320c5158ccd03621384684c53f092927b632681fd13d9341e06a80df0e5134166378326994f186420f8ac70b66329c5e84d0381e6139a680c6270dad33fe30d86d699fb074c67dc0f302b133e64f784d099ef0e540db83d699eb183c36b4cd999b2166a679c7750ff133c635486f499df0fac5f64ced81a2057a675c4d918e21b0a674c39b073a28da673c62f14cd2cf659e843299cb12d40708b1899c71afc19d4a09837a2822670c61b0bf9315e38682c7077d10de62b84369947328c40a4cdf8a462982086c0bb021910a640d842909a11c3e08e8af709fa1b04387833c90c71bd4431859a97432e844ab4cd98e6e13b25d0cba112b21c7c66c4cdd8c2a1b5a66dc62b0dad3366632894c99af015417e86cd045e2af464e820503f62a2266acb43143613ca669c3e70b95334618882430685333e64684f28ccf1034333847b0dee1adc2ee4a3994722172666c4fb09ee06c4665c0bf024d2d964378b6499571ec43d687db10ea32aa664c4fd09f62ce436081b3170d331e19d833f072a03f450e8708998b1094291842299872f44652cca50bb532ee3348cba998313d42fd4cb78dba32da65fc4b509d932f641687d4997708645e84cb9897a137a65bc6df146d32d62dc86c2996703d4271802b02b532c61ff87de995f041c2858b0d0d6613ba656c6af0ba117a641685e897c3081c5f04cab89de1aac5454bc98aa215545e44ca98bf6329e0f68246994b00d42064c9f8c0616ac64f4ca393de134a650c1c30795327e400880510461dcc3ba85cf086609442f648358bd220d441887db10ea13b43558c629523146c5484c9d864e1ea409b4c9b8ab2326625a84d309da325e4f78800992b1f6c3d24bed81c22fb2649c4bd0d8531b620b8c6c99231adc2ed4c8f88f6178a646c7db106920663b988189917085410e8460991316cc2fd4c878d821382632c37b18c932160ae815b03a203ea61ccc391299320e28d8a14894b12942434a5987d618245738a590ba52aae15e8aaa9903083418e4a7b803a007c53d4c7f98fa210c5c8c315172131f618b816906d931ee5868c5d10a92aae0f8828885e30bc45554c7985fa0e641924a7f861e29fa5f6c20717da1ac43578a7b94f60c7263bc4190f9e1f8a5f6c20717d931d63ba87ae98e700cc2074aaf868e2d7419d833d048a2aba638c31106260f7a080c10502021cb2637c30706121ca2636c6cd0c0e31b435886af158a31742764c6d8d9a08bc2f68837106a1ecc3ed8ac50d6613b2635c3fd0bbe1af42714c698a22200c42a4c678ec6205a632c3891231318e36385830e052f9e36387ff10de13b45f387028407194410142478bf617dc162824698c32bf409b4c5f87d618242e586af09a131763ed87b098b712d428385570dea2184433886b0ffe1fdc40d84d30262038449a4c59824613145344a478a0e291a627c5110aae313c37a4c578ee61fe262ac50716dd04c62ab84b50d8e160c58c84ef02621672629c39f060a2f4c50f8b0c98a3144458c4c4f90ce1fdc26b4c4d85ce2832625c193033a1672624c2b5055e097a623c2af092d31162d685ca988726744e28ac713b5310635785ec987f1f8c2d7872a987b21f44678a368c2f185c61dc5bb048617e261cc37b0702246a16ac0890f2e0b52420c65308ae210261bc67f0e0930d64528987146d30ce1eb8b87104d1226244848d0b35307e2d78c1e986316cc30885dc97d32fa46048a36962b0c8c58a832497d72fac09c4c2f8b6e0f92616c07d006d30ae13281e704c52fae5f58262985326b400b800d002a210a613c57d0e0d3096331866d184726a400b800d002a006260ac66318292436488865d121930861d283a30e91307e0fe85cc983b15442ce4c1b807600e409c4c198942168260bc46b08d2135a60ac66913a9304e3f685cd0f960fd2608c4a11036167a607c3e307ca1b0a606c489091a167a605c47109ad11be269846f09a930261ee83d909a9301e33486f6980b160c088453d896e15442c0853c980712d425c8a550221300639e87490f8e1ca425c84d309aa11bc1fa4197832a065c3834bff891e12343814bfd8a622eea5fdc39507ad2fe600580f897ef189429186d68efb1df41194bf5896e1544269462187f218825f9c3f90c22176a5f8c09301160be25f7c71713712fb62e7882b10521e9c3fd831d0d66))) (q (ReplayFast.packedGroup 6 0x1bb44518a9289a703842694bab81aa2eaa447c3af111d37261d583689b8f0afc14f4dc580fa0a9a6e1c707056e1c0a6e0c1c1009e04e26dfc6bf0c9134de4f789fd1a6d36f64f78a5090e31bac4384dbb8dda36e60b5836c971f19045c74b7183ae01dc0c749e7898a2dc21b9c52b13cd07ce18784bd1456320c5ec804315421bb450b853f06e607cc61e4db780f60a8a6dacd651a7e0e244934db38aba06fc2c185091a1936c66bf833b03ea0afc1df4daf8c56299a6d6c20503f61caa6d5c65f0caa30a26d2c347067920de63a89c6906316ac364822f0c0a17b441b88310f6621d46cbca9f15892d2e18a85bb04222d2a6bbc4e11aee35d23d4c1390f520ca26c0c4bd142a33340d88d750012049a415c7b3105531e63648c789a8b199432b8c289a7b05ac0c64c77850e195c3428648923f05ac48f4c038d7a176a1edc3db18ed0f761ee8c02930300444c04c098c3634f233bc7e9094119c6338845d0ced30066048c00998f1b1c66341318a0604c2278c6cb09e11536352854c977f12345df46678d8e3602208c66708211cb601e872c995f1b3c65749e98d9a27a2080c03b020129ee0728a7a976312345d84c77891a31da61ec6bd1b2d06a61a281a8980700ec6014c35934e30d252ec8d5187926061a5898092ef0c544bb4a539ae6294a032c06514b934f61a68d3c978f184c5e34b0f80222c3a695c6651a5533962888ce495f3180c57c4c39869a33fa064c34d01911d9e2d98766984b319461c453d8dbe14f25f9c5b317e5188632f86208ea300fc3a840958116025260acd5f1a89243632d8c248dcf305448646878dce1a1a323c0450c8d34ee3758d3a998b011c6624493808e124a212c0470849108e023842299e7063c0c4807d02d2202a4d7c9af001a3692254c07b095107c60f8824895ff04e457f825c931f16ac25a84170a0a0fac2f68cf309a913c62828417096a16ac30183eb0b9e208441487ff0f361fec278843309aa03f402480d102b5240641085ce915b02ac03943f3850e0dc20f2c90113b207dc456898f126a088417e81e5064e1eac4f58823162634d42e785cd01ba0fca6d4c3fd09c51696036815f089216940ad4c75845e31d26d3c08b00ce04b40ae4c758c0e31d26d2c9af002e00544054da380f2002401a8029051a0a4c1b680b7090e05fc0b745478366151c24a4c7b8b0631ea5fec23d19110bb61768bfc9b430ea4187833a98ef160c2c08c7680cb18a40324c898c263222675cc71142d28ce6b98a32998716cc2fb8bcd08ba18ec66144218b6614e421085f7179a191431d85db081233aa6cfc047084136761f3864b189d366e5ae8b87012d088e111807104f13666187823b076a0cea6cbc4df09c200cc05f83e49b2b087441d4437886e13426c9c0c706793646176805d04f9363e6418bd91b1b116c29f8c739a4231cc26f4bb58c062ed2587c013161d362e262812309fd362630185ab178534f669e86d69b0f127c0e285a0895f12bc2ed4d85893e167a6c1c169031921a630185ab10d136062c18a8b0d5613b26bfc33f035e0cea6bec6db0e0535ee3ed88289af3010c02283409aef15cc2b3800c9aeb138c270847b081d35ce0218045067d323636586a90d5617b464684f09ae309d4014827a961f0c445874d6385c601745bfc21704f92b661888ad895770f9c144c9ef15b5031e0638b7e83530c3c1d4833d067608ec11b8d6305c20bb404b887f03522aec1444d6f8d8a0e6c34087049adb11e42584ca3837e15646514d6b975a27426b4c9e10e22278a6b3c47d082535965f789ba9ac734a41eb4d619a9225d438989709abf1c7439089709abb276c6adc71f12dd35664b48d578e3e27126aac3d7059234a26a9c83d0e3e00626a8c8130ffe1c2a6a7c6c918421d246a6c5850e0d328e651859c9a972a041254d498e2a1c7c4f14d4592d61c7c4e74d3f92ce33be38f89b898af1b5c298872297fb01ac13e4b938386309a5bfc1a902512db6079852d09cd013606e804d02752d661888243067d2ab6039815c91630564013815c8c8f17c4211443d86220f8217bc5130c1233ba15dc00900260882111c275015a09e2064c23d0c361b5c28086470192088c556833b06821afc188830f008617ec1f08ba1082a108421e853719ce2ff413c827b057604a410b869301160bdc38d871516b2236c45888dd11b2231c47388e50d8e160c070855719312d661bf8930955b186c36b8223047a0b1c2f985fb008e108421e853704f209ec519869318ad17ce11e861b0be634fc5bf869304f5088e11e861b19c217e45ac84210d7e14dc51940c98c8e186c36b823d16da0024007801306260cfc19d81af019233842fc843d0b6609e413d822305722e4a064c23d01921c7c38b8d451559351e1c3892a9a8b350448d8d43871e24ca6a0c393070e25ca556c8c70e1b23341c488e481930c4c19d82c70e1a0cfc0648d3f155a1a2a323c23d0c8e2c061898b008c8f186c36b8d3d047a191c13c827b05761a4c11e8d3f0bf613d419f834118af0c4418783d107c2315c10b808b05ed34fe35f85b906761c343454d3d847a186c67085f909ea1afc19f4bc78b66086c10983e10bf5191e30d86d7047a2db40208b7f09ea0cfc1a086bf062217e41f0884f0e1a0b1c014805d004a09d45ae86930d160bdc32382a496ff010411e861b16da) (q (ReplayFast.packedGroup 6 0x26e449888fd0dee1c442bb83c10826005c32486c30d1a13242d3877d109f22f417b899c8efb148c5ca45a7869e2b222c7cac114762dd226ecdeb1a89136e008800b15260a1414e8dff13ae2754372823489531df45f1410d94aa0432222c389126d0a76008800b152601fc14e8976847308e45a543bb85b623f21d7c011169a0b8c543426b91fa2df449841e5862a0a14038852b1bce1ae41b886bd06d613740f6829d002238140d58a0b05460ebc0f2817f02f6139c1f3823504d6002c5498dff1bc6192c0fb83951bde0f4c1dd83b911fa37dc6ee43bb80e2004418a8def050a14ac6f386b906d608d435e829d04d613740f68e0506e206ac50582a3075e07941dd83d302fe05ec27383e700162a4c6ff8de30c9607dc1ca872303aa357c51988fd1baa37721ddc3d307761c8c0ea81cd076a0d621ddc3bb077207441ac43af8c32213c2fc41e5850a0c54038852b1bce1ae41b582351bde0ebc038852b0022002c54983151bde38146f386b9050a0dac11a837103560a746ff86bd04d6137450582a3088a12a42c784db1bc6192c1ca84270996376c1d48a5b00d2079226dc56d0b4d12a6057889c888b01c42958de7062a0a1435c836b053a136c0088e0506e206ac50582a30c9613740f686bd04d6002c5498dff046a37bc2228479002e18ec69c84470bfe180444e84a913020e5421384cb13122a141d781e591fa079470489e083cb252c4ec89c91182277c367822f0b56041c0f24e09938a273c36d8a8b10f621cc3d3882313fa1bd42a7818f01a238244988be113a938264e9892f1626251244ec89d1ad9381e1c488fe9a7310ec2fc8424941714ac05882b9012e02b405a84db088b112c222861908491376038852b1bce1af418a82850d720dac14e826b06e206ac7028011053e34e40fa80b1110e025c05680b51416299c30c8425088a136e26e84db031d282e1968989150a0d62135c285062a339c1088b4d04d607d2038c0710a52282c35c82351bde22726ffc2151bd20a9244ecdd91abd01c67028def062a0a14008800b152601c4079852f14161af435c836b06e20a740d58235113a055c151829f1bd207b46ff83af875e376a701ce03071224b448b88eb15f624ba701c8ff1292275c57d89dc9bff14bc1e686310dae0d54391498191260ea43914157835602c415c8097015a055c0af832f1311227614e828500222d344c082e307762c1a11ac315050a0dac1b881ab053a00440058a9305b608d447c4071850a00440058a9300e225dc1b4807f02ce227416d8b4d11f122766f7807117220a141b486b91bce00440058a9312ee059c6ed8827113a05ec36a83d69bfb278c70089e080e301c4008829d016237fc0d582db050a221c6f78dfd11261c8a700c6db151537f60088071053a02c46ff81ab05b60ae404b82e3050a221c16583951c0a37bc6fe80d11c02380c6fc4e0192d638044b44e05897a146c6f34e03895a1efc3b188fd117a2e4c4ce4e01917a24c44a38971020e142c0e186cf147112b625683ca9bff0a14008800b1526062c4388573002d37a632c8de89bfb0a14008807101620a746f7818503562c1c16d86f913c224c46fdc3891ac137e64e88df592560e244b545d985fa2c32256c1c314f222d2038c29d1bde0c54142801100162a4c038823500ea0a8c14f88f90bb207b40f78631095a005c2b98df508f2023405b8d291bb537de498838912e137d652d83bb079a0d8c0c581a503c50f3636182c1079933566cf85fe895b1bac31d86c3079b17fc25e8d9e853b0a14008800b15260c5403f807b002e296c1dd85bd10e21bac0d587e1078234e4163829d0c9108d6142801100162a4c18a8211169a261403f80170b7a21c469c84ac80e30a14008800b15260f341088b4d130a01fc0388017046a21c4256c1ab012d0f366f782850022002c54983cd112622541d483b5012e01ec47c8722879b002c03a8def050a00445498cd506b20f3452d807b054623e425680b69bdf00440058a930dca15d437b8deb8cda196c00b4a33850a0c540088013112a28cc1da81ed130a025a66acd251b3e002c03a8285002233546f58723077626140f681ef0bf637bc4758df391fe37c61c488f09bdf27844e289db133a251c63a88b91bdb0e2445a4deb87a6296c03d80b7054612b623c84ac99ab0a14008800b15261c7c38988f900fe005c2de88710dd6195c0d58649058e0f0247cc2a30cca2162459c8f911e623dc47f88ed11f622cc2c18417020e33526f4c66b002d379e008800b15260c545058dd3002e16f437586c29bcb0e244b64b0785722c1a6f1c8fd13aa378630289da9bbb24cc4eb894913ba174c415c2fd10562b12583c8870781060626f818109c5282e142801100162a4c18a8ddd160e08542db8d391bc2100c00b865910e20a940d58a0a9bc316dc10a84df0bc215cc32c8016960f3774142801100162a4c6ba8b0709be15cc0c08ddf90e2005a583c285062a0044005840f08fa11ec23f8b07054607bc058818b06c61b0a6eec2850022002c5498b9112ee0da4372857300fe059c26f847d05460b6c4138ddb92e237666ea89e09baf2754304899c9bab0e244984dd387ee15cc26f43ff87fe03dc2714dd1843e00a42254dcf8a4e14dc6cf4b2180a62c826e6c39f1319372e00380110f712ae622e8ab8946b117451a4a9382d6) (ReplayFast.packedGroup 6 0x16145d8873100061a863ac811083d7167c38484a10d061f143f441998d8e1b1435186a701a203840698a150a9e235c31989790d421674409881f10de1cfc3848c1b03321a0c12a8847108a1cac3c681ea8d4316042c28bb114ba22a42ba889683331b1435286a1183604e45d8859d102620544378709188e1a0c3a7884503321dac0b0497992fa233c4bc8a911315235e46b8a33937623942b985671851235e6b285718aea15942b888d6942b28546b287171a42271250ac9c71a4226ea4ffc6e50dce1bda227c6a30d4e113c229872903d70a040f549ad8d4634ba4d4c73f0f860cfc19d80fd072a04e41e580491a452636187833e92ef16ec35e841f0a3229a450a8bd9008614fc61e496587d62b6a492c62d13b5225630d83571459224e2c18caa911f0d3436b487f83a625ea438c5271a01213e20b84ec905701f40c641798a9e2c9a0bbc17902ee16723c3c34703a60f5a3bec5830e151da61f584b50b06105c64f84ec8dd303f4279468d838a1cd2344c29106e11a1e11782388b1f085c6e24305860a373226ec583151633dc2ce44db9a2e13b221dc76110462be21ddc5570ed22be21d7c2fd07322632164c9a90e2e0b22190c34d04e90b264d689a90e3e25941c48924858334945338d9e83eb35fc6cc809683df18645cb4141829e07bc0a081f50cca24c214ec19b0269053e0088285053a05041608895029e0b1e16d86650545053e14282c11126050422e82f90d1237dc1d4814e8583050422e81e50022002c5498285053a37fc18a80130582221c4478b4d05460a7c5c2864b0cca11e40fb8689029e0e5452d81d7016e063c06880f900d2251c47e8de313aa24c4589879d0f4627dc4f88b750ba626dc1f5899a829f0a1414e8011110e0a7c0f68141054611e45c281e50016004c6aa82c910fe34a405b818f029e03e2160c14100220a1414e82c106420b1c05883bb04220ebc152816714650eee17c82c111e20ca61c488ea858f0a145a682c686430b040a08011050a0a741b48167075e0eec163c2a30cca23f2160c2f9050a004416382c106d2059c16d8df6858f050417c8285053a0a8c3328df6858309340a0801100162a4c142829d1bfe0b2c16082a50c9619944ea89db128e09ac57d42c1802202c416583950282119c17c81e500162a4c142829d1bfe07dc16382350db21ba41b1818b030a153c2b780d11bea0b0448d896d12de24dc17e8786858309343788e03071224bc48b8927125a24d432686c50b5618141178ac10f021e0c416886f13de17b43838ae707b5076e63a899c828300440058a93050a0a746ff801712ee16f443886eb072a059c0ed82a5054619240fb82cb05b60ae416081410d1a224c163c9db128e27542c789308283076c142801100162a4c00b887102ce050426d42c1850a00440058a93002e21c40b3829d03b60a8c16d83af11f9076e160801100162a4c00b86570c960a74142887102ce0ebc4bb83951bfe27544b888fd110e076c1d4829f1bc6276c4a381f70b5624c441585cc858300440058a93002e195c6ea82f88533274c103892e84730ca4353832083df0be41c481ee83eb0a7414282a503da13720f7c1ef03b625c20f7c239053a0a14008800b152608d447c86eb002e199415281ed03dd05061428141062a16ec12181f5053213720a0c2c1050a0a74008800b15260c54121823911f207946ff81db05f205042d389b9047224c447e884f1bc90b06008800b15260a142dd824304720a7447c82a3112a224c17c86f1058d05060a082c1062a0a142dd889503ca0a74008800b1526004c26486c308760ed41b18097031a074407c443b8486004c668833b028e04a2160c2850022002c5498b8502fe377a0a0c01100162a4c142829d047223e449882390022002c5498285053a37fc1518141170a005c31d83150b76090c47c81e505f2076c6f889d50d0e26e20a0c01100162a4c14283150b76090c11c829d11f20a8c44a889303ca004c0c5818f01f205041da8363012e0b0461d85ff069e0cfc08e813f1b3e10ec05b4141848633440a0833a83b71c84008800b15260a144438239053a23e418a888f05f2076c36d89e283b7076c00881e50016004c142829d110e2a4c17c86f10efa063c07c897f01a208e447c8dff0546192c4a389d5137224c447e89cf0aae27fa3becb850af1076e008800b15260a144438239053a23e46ff81e50546359c3258315111e0be40ed81d31a52075c6b6806f07562e4436c877c941703842ab85110dea21b443387a70fee29423bec9d5137224c447e89cf117a316c17b89c50efa2672163ca3b002618642fc85fb0c76107c34582c718ae33441a781288d271b1c4944687987617fc30c8d9f133a169c17b88bc89bb0a1414e82a30022221c0f78df705f1136e142829d054600440058a93002e25dc3438b0683df07bc30a86930bf10be614e82850022002c54982f909ba136c15282a303ee07b40f782110596221c16d823502ce225436c86e5151e0da44a4893311fe25cc1ca80b114161b240c289dd01a2185458985f916ca1e7217cc01100162a4c17c8deb13c128ee1a48da0946712040c542f985f22782505c3990b1d260626a8a0f162522765a8870685f30a1414e82a30022221c1528211062a1b941b582b905f202d40568371035607bc0f681e500162a4c6ff801309b6)))) (q (q (ReplayFast.packedGroup 6 0x35cc1228d29186517ce0b186c70de2195438b89c5169e11ac2d1c23d069a2c04604861b061e36642f985a2844716cc5e380650445195600183d38e2e23f20b1c6c902c60f4c4a48561871211162b0893687a71b240b1832b8e2e251a12cc0af016a09ea0f9c4451291058e00186c502c623ec492888e82c7000c61c88fd0e2e1c7c6f9400384b2058c00186c506560f4c6ae86c90ac21b1c6ac86f90e420d2469281f308430e045d043d38d8e1b2436286f912de24dc4b4896d12e2146c10386150e3a34941e989610c121084612864387260e4446689070ace15cc5d3851f8b721bac63b44218a3612f435186a71a42137c06883e713e50f4e4bb841f08410cc630c8a668657000c5a741f38a3628ec1d485f103e50bce1ea83d3067909660b180030d8e1b24362825912de24dc4b485b30c1e146c6928421083e000c362825912de058c36389690c1e349425e85b30d9224dc28f82f30d860c44189832b1aa617e420486910bb50bce12c800302c61b1c4b4851b0a3e1b144b786c9126e16cc3078d2508421c745a78717097a093437c86bb066213e45508549072612544668093011606cc0d3834319a217d4321845d0caa12445e885db0d3e00d41798297107a03bc0c246438a361bbc5d3857304ad0cc65a7860f1a4a16cc09183310bf21a445e885db006a20f410a85d18722241a28fc259000625c2210ca2b066217ea12cc16309961b1c36486c50df204bc28f85d10e420d2438f8421138612f428d8d2517ee108c5158c8317b2010c2a4853f0726096426f88e101ee175467544218b66183c67a8d250582299c21080450bf5174636485608a3f147c1a4871b1291147e28f860f1a4a1c6c4e3451f8e3627721fdc4c3123d058e00186c502c625bc4b380e112e21a94353871712e60fec4b68c1518a21ff41c887a7120e0c7433081f717a10fee07086a50d4e081c18e87a50e3a1fec628896a82c7000c3628d5d0d921b1c38d824d0d4a1a9c2b083490e3e27844e289b901c2058c67a89d504d60bdc18e899d0f4a0fec3fd8c51139d058e36389c513c20d2428f8523139e26742ab838100aa058c5d080fd14fd168e660833e8b13283c18e45618e3e251a14cc9d505322672001c3890005128e38e89b887f7186428f86d70a3e31641fd86190ac10fee164851f083e161c30c85fd154a17ec32180430b760f9400683fb0946110a2b0c2c9083e2f3c62c804504860cac1228331181e1edc2c485a3012e017c224446b86ea2e8222ac7191759000e00184538e32114638e89e0889f2b1c19887b6883b1c5c30c899c85330bdc4dc4003800635aa0b1c6a501c2144c63084d28007000c28883891aca0e2400185110a2a14042c886c70d921b1437c8299070e0dcc0b184bd138e15d446d437388c61594519416382c610742ba89c713ba0dcc4cf441d82c6238446d88d306e7107c5ec42998d8a1b242c880030a0214541c4812f06e6137c2708299006624f44cd899f06ea2e8418786e50d8616cc207847d0ded0dce3638389097a113a14cc6c70d8a1be41b984df09c20f9c068837517420a6420e844f938e113638b89c4883b29a420f8bbd1a160cbc0f942998d461a9c14c89dd13a60c743d189f10b9e1c5c6f042579a4203bc07b883f07c207ca069c6e7122619844f04003800607dc103820101a6095a12cc9c31a4226da12bc6c506ea2e841c489ff13ba244c4f089d70cc21d9a06cc9ff13ba244c4f089d70c2a2caa069c00303861a942a7838701b2038426987fd0fee1f0c39f88170276167412c80d281b30e2400182010d8a0dd412b8ba080071b1c362800301a2038406c837517420e241c28a1504af235c12b81eb8dd6277448989e10b7231da0cfc71711c5058e4a4893f0aea2322069c6ff0795000e0e180d300061a9c18e87a50f422b4c40d87bf18362e4c5d78c0d07960e6c1ce86ff0e7a066433b859e81a71a9c02580dd0276284c18e400385a20b3416781c30d8e1b140018389070e0dd41e28ba102c615f4069849b08da11a40f580d101c2067c50a41eb8d8e1b1435286a30d4e0c743d287a30ff627c423785d103d6067e0cf82579aca1c5c2ba88e283d727fc0cfc9c713ba26ec4cf841f1905034e0e182cf059a0b440018389070e0dd41e281630b0a2e8422686c70d921b1435286a701a60c743d287a315a61fec40d89f118362e4c09a813b08de168439880fd04b6153c3e58759135a285408889ff03d602e44ee89bb1292239412180f71085034e22686c70d92034407080d3142a153c2d0881f0e7e306c39880890e921d643c78111089e095409c416388a6114422686c70d8a1a9c0cc8813103e205440b886f0f4e1cfc41187d90e120c7460d868301c2034c4238845109a1f2c3e7876b0f1a1cd420e8163089e067c112825504ae03f40f5849b086907ae36386c5135a07ac38b8c4313a907ae4e389dd154a267a0ccc59d08d6167a001c2d1059a0b3c0e186c70d921b1435286a30d4e0e241c38375078a2e840cc831d0f3a1e943d1886f15a61fec40d89f118362e4c09a813b181a03f412d800308aa07ac56d84d30a9e15842be85850e621f2c1fa85cd0c961f144e389dd133e148c3db47c58dca1bda2b0c6a30b3e1c242508635182507ae0f585851896167c2b084a10fde203a0f5cc0d06de1cf440787e90ac23062001cc0d03d6) (q (ReplayFast.packedGroup 6 0x11ac1c28389069e0c3c6b9852f1b8a0d3c1878cb51ae614bc48981411b362cec421807d031e06140b3816b0af211dc1b1805b016e0b6c4f0436382ce0c3c6b987e1012e0d8c122833a996b052465a4dc58dc632ae38b89108dc71b9418781410fc21b8c0758caa8dc701ec0e881410dca2d040c285690aee05a42648c0f0dc600326cdc0eb01e2210a6c0c0eb01e220ca6bfc0eb01e2214a59dc30f022a05a40678d39167535de25a8ca29ae312fc48f4d6d82d206126b5c30f022a253a6b3c18f006e15dc2054d55848a0ed41a14d3982a632d60e888968fb30c4c26281230fb2033a653c5670ae62ea258ec6a507ce00ac26884490fee126458e46e38dc632d2423c5bb194d17c609185f11601069e42384fd035a069c0c2469380061a4c49a4d2f82d2033a5aec11d0a3a34cc65983e080cb1afc11e806516b9328e0718ca29a5319b41534b8d8a9e2e3232ac4650ca9348e1a5823d06811f7e20487de9a371d4421a4d17847a0b72681c23d05ba09ea67bc47b0af1336e2048cd1843a1782309c1dd039e025a179c9e50d922522034cda505e623a4034815c804b279436289dc8007009400187150c261c6c38f8cd11a9222f44f086c9128e336c2104ceb82be138c0158d7499b7047453f4cd1878635243638d58999b279436389c68c270d541a48612985b045c0ad4a1581e230b2438c35710e1009650a8c610049285601283891429332638989e0998315d46814a0785d607445034cab81e2303a653c2430bf529c611b8a709913086c03b80368e1f149c1a7870e83c302340f04c7791a2100a630c6f91ac1315e62b85030a1e265a62bc9b10a122652621c0f100b6057a59bc069166d30f60348096966f07440af4025804a2cda61dc6a507d6143c2684b37966e2f0a619c6c50d9225125e1c9750d9224da59bcb371786306638b86ee9787278c59bc6c9166e1c5c1c4894883df329c2d9869103dd2cde3648946916f2cdc36486c71281184e46086c9116d0196309806496ef0184458815b016200c41394a79823a25f444788bb8c3618bc21141d58d460752353c225082a2dda0eac609178500960128d5f004a1a9c53c81d511752bbe08e8c3b1a49075629a86ef0f961bfc2e883890d8e07540a089c7023a056445880eb108522ee00188ba94f30094001834f11771c7445e46a78e3200922f8c5f112f900960018c19004a1c8c35388bb150a149c08e897d19b6108a353c0250e46306430a80030dde1b1c2d38aef0d4d169e53c88b8804b1c5c01289db0d8a278a1bfcc3d1389009638b8c191866310c4e28527023a1b5c4be80470be2169c1a0898d0d8210f45d0837f09f203c41ba837d036605640ad8907077e02c401480251b8d310e38b8c3d8d8e278a61dc4bd1a6632cc2f8843d0b4d30ce38b800311792a1654286c50d8e270a45dc8c10d8a22ea60cc003069e22e41c488cb974622fa164c4bd059117fe2018a6e892717fc24985f886ff0dfc1c383751195304e0078007103925464e3838112a12f1e0078007002222ac1c4883c972b259c5bec389137522261ba888883530d140d480451b412d9635f823d0bf635c421e4b5d847a10f46444571899615c45194b4d8476025a5a5c189031a068c05481e2967312f428c8dd2887b0c4c21e45178a2e100c65c4b31802e087a593c4a10b35100e204840308ca005400b83de8e4315cc3904b0781fa04e257dc0f709c92b1e021804709f52ade4cf8aaf93ae0bdc4dd4a938e263752492c61b12492a460cd8138950b2a144ef4a8f844a0e541a04a858d962722001c0031bf6000c54287131ad12a1e19e80c706d92a160018a7d93ca1c5c6b44a738a26259252ec54f09cd296e36589c494ab12f46c084fa94a733346904a4f9a3613da50ac7130e222782500c2190b662802164c5750dee058c26f866d081d07d616481f482830b240a0414f8592053a163c2c9058d284e1648d76941f0b2452749ff859237a247cc2c911f1055e164815693e70b245834235859208d2038c2c900e10be616482f883cb0b240f249ad85922ada16ec2c905b906a616481a892ff0b246cd497d859233224bcc2c91a5125de1648aae85e30b24178495f859230ca006c2c900190056164801492770b2449d48fb8592257a413c2c9104d221e164888690b30b2442c40178592005a477c2c912fd23a61648b5c81630b2405848d7859229f216dc2c905b5225e1648a52908f0b2459c4845859229ca3f0c2c90fc120fe1648a5a812f0b2404b41cd85920732407c9dd071225ba203c66b080d1fbe48a839113c91f6655084f88f9f01fc14f8b850062063a2e8ca770ba225ca3e5cba1184a0dd44b9478f8cd61c32390c0f7080a139a386c21d080f101c2f146ff9a821c32377cb3113c91aee1648543002a00342328c0e86ff23341bf8ba08cab0b245c0895f001a303a2b0c3e709cd088e309822282c7137c01984e080071b24001856102c625222b0c6c9000615820b1c0030d920caa001c0030d8a058c47d834d0d7619544ee46bb85921b141c48393070225bc4708ba1061e35cc0d446558d8a058c2f9c71713b5058e32a823d0be6058c35d85a317420dd4373c381169d1aee36389c7071225a41c08a3b17411a9e6ac86778712271a32ac2c90be6000c36388f711fe0e241c98381072223c446188ef11d20d241878a3b0752) (ReplayFast.packedGroup 6 0x9ec13e877510a6089410d8869136905262c1814b0292046408a804301fa14dc1a585010e16200440287ff143227bc3ba881310ea2f7c5d0830f1b32025c6bb8ad90676089470b89d3191212d44348e19171a00624e9c58313a532264ce8717133d2e364ea807719122e340c74e1985e209f438b88430436275a70bc6010c4e18b44ea85ab0bda105c4ce4d778232010c1a5850101fa160c3858a1910ea2f7c5d08d99012e052c19b86d104f60bc41718d399262326e1c2891084f3052c08c81150086149c1a58b4d17aa2b644198d39066a09e410b8c9a9a730d2c46b8d631937242c4e2838d0e2e271a5eac043066e09ec17889c4969b18b44e240a98a5e14dc293803906960d8c2808a630152246c4b7896912c225c44b38583082e18b46f88a1910ea0ae446681c900c220f4189833d072a2d0c5a742b981c6326a0e4c34b02aa35bc69c81c905722d32054c52f0a4e00e41a583630a0202a4189833d072a35dc70b892f136e270c5ea88e09c2f35dc70ac52f0a6e149c2808e139c222d064948921124e231c2c18b409c23379437f4d7786960c4c19e833f0476003c6b78097076e2e846f4833986ea2e7a054c0390696298c29785270a020ce440880610151231649789b7138635dc4704811907620cc4298d77102102a619c80a9118a2e820f0c1a503c20efa462c37906ea231a054c0390696055419c8a63061e35cc19e8897016202a44624bd58b062f52462c8c510760e1c40848c58a5e14dc462803704fa189c205847b08fa0a9c3e28a76918b085c4624e098e2e37944984dd3925222261c388da867300e41a58a6306720d2c4448905000e018470482d7042e08ec1394339869635bc18783391ba60edc6b980969c1f0bc413e4a8f81e22a3a6f7cd6f1bdd1abe43786ae951f03ac424466790de1ffc5a1899f0cce271a357c7ff105a13b435586af0e0e2a3c2f64e0980c203c46b781551bdf072404b4dd3861e2b7a333c4170ccd1dde1f187769adf019c0e88154998f07dc13c4c9f90e616ac3b64b4d9af22d341a042b9861e0ccc1df82b904f532363828d6f0cf62ec237dc6a90df617aa5eac559037e34343558ca29683105c0df8559100637c201cc3630a0204bc01c891b12c6222c4ba896b12de149c29b852f12d225844b38583096a25c420b84ed0ffe286440988750e2e2d3c36d85571a82383201cc0391677374c495403986c6140401c8935125e149c29b852f125224844938583096a105c49884ed0ffe286440988750e2e24cc4e9c5571c1123661f58c9e80730d8c01c88d90ddd264e33082db054d243e187898d17aa0cf246cc8d90a5e2e5246ccaeb0a6e203c3e588d90712267a46cc5270cee181c41a848f0a02105c6f88801069e0c3c6b984cb07121bfc53b898b115227840a78cc70b5e366c69d89d71676116430f878e80732b8c1e980391bc9224629788d8899314bc4d8403f861e0dac19d82bd03e100e61b1850106ea0e145d08527132614dc48784c9007600fc01c803d113637bc44888091432181c3c58875191a098c1e28a8a932714bc5f7490f86ea2e841c283630a4e13247078537089a123c4c9860710691326265830f0dca2a6c280890f13860d3c29b814f077a160c25a8d731336092404b833f01fa04540a1870b181e2d04400854f0ad215dc4f784c9001a134436183eb0b6a274a707c3630a4e0dd45d083851c1e1c5c4c34e0f8dca0d3c2268cab198f12d42c1830f1ae614040a783bd0fc2092404c833b067e331c1ca80fd02861a043858b4110021ffc50c854f13de204c43a859b0b3a13445458469037632da706cdc30b3a166c0cb8e0b8146071a704cb43078e1672703c577135d381601d803f09e5380e1da8341057a0daa61ec3cb0332167c16887268083010461e4b73801e05a45b98096918b2314481838b118d37fe1a1836b057a09226fdc7050e121b6c6fac583138d2dbe2ac80e316dd124e2c1823d15161c0c1ca867906761afc24947d18fa21dfa6f9c59d033215443f2405780ae09726f8c583197d2ee62458bb89bdf00ec01f8b5511352f263988be3059a0f2a2d7c3eb104627bc10385ae94ef29dc499838d12052bae70388ea920b241448c837712052226444883a8b5f173c3b78aeb0b5a16bc5e4476f87d6208c4f7876f15cd37ae0dd859c9bd331943e589329adb0edc372809700b6029c6b68c0e9bc726ec6d9c6db1b652f4e2c18bd314361c2a484c58317be21e43ed870b13760e3448443638a02149c1a7852f06c6378c495891b126a24a449388c70b0606fc2ac859d10261ffc437870b17be03f448c830f067a0e547008dc49bc70d8c6f189710e2e1bfa6f1cde3070e239a6f1cde31bcf0e1c46e4de3871214042978de31bcb1c5c6f04de3938e26ec6bb88e49bc30e1c47148c5870e0e1446248c391ee23d44618d778b0635da6efc3d311fd0d8e1b18ddd926a2b8c377436386c6376e495896b1ba72eb46e6c38913a1371e04c80969aa30e2449543638a5e14dc1a7850106c6246c4948921124e160c6e2855718ca10a41878e01072a0f1c19e859d01fa35426e2cb9f12650d8e2978dcf0a6e0d3c280836312d2259c4b08583096a2a744b985570f960c3c4b88615085238046be83950cf20cf42fb80fd0b661c2c4b6880107d633e2214c4b510e621e44f787db0851330e3078cc286c7))) (q (q (ReplayFast.packedGroup 6 0x223c3168018829303ac6c088c5103902a601c804701220d2c0478d01015205245168ce701e618b4698815f13aa1c8c0e88337012e12cc6cc89c51742142437082ff17be327c4cd41498696298462b40a98072011c1a58091011e02a451680f306ee18b4698815f01fa1c8c0e88337012e12cc6cc89c51742160c50e8bde815300e4023834b14c200e4023834b011e02442eb811901fa02a434a809703a2057c07886470292207411b827b13b505261a588c5046e052413d8c9a8d2b08ec6cc8ba1072e09ec11fc9c50b062f7c5e98879136e1f6c11f427b8c5a09ea11fc70b047d191e08c834b1b022b645a68bd48baf0d2c054842502b6298c0788d81103a0f7c58d88c4877f0d2c08e889f097a298c0768b5c86ef03cc1a5815b02b235bc03088970d8231c427140918696227c075809084f70bc413d433781e62c8a11fc4f3082e265211ac0b3112d02461a5811d113e25f453180f107c1023e0218045011e02446bc898d077d02a608a80eb02b5011e0238df9008e2eb202dc503144d011e01c8047123608fc05487230ba2016c3e5414f8ffe1ba4357405b9236223437f834f1b5e28b430f80f31ad60de41a787e1046a074402d815e8153011c11f891b11e20d3c01c8967015233d44b6814f177625820a7c20712e6155c36d888d1116258c1a7812f0c12143c3b78c250dfe17446a0881510e60c3c0a08e0d0afa160c4b4811d06c613e407880eb07c502a6023823f12e6259c2ab86db1236222c4b1834f007204bc05489690b06140c61286ff0ba235040a7890f01fa1c2c3ff8a19102621d4706423f954e011e1a78039008e28b411f87230c3e36bc34d86990d2a0ddc499838d12060e3c4638de9110603cc6b5807106f220ec3f0805b00fa0cda1bbcde906ee1bfa1e6c8690a12105c66743798d721bac509405b861e1f8402d8c0e86ef03cc6b5834f061e35cc53b838900e2210c390807d1a760a9c3f08029066f074405b423f8e2e24c42358047007208fc38b8de1069e0c3c6b986e5145a186467a871701e615d46608a9b09c22a0c3e28849097e11f41e6840f066e2e3c006423f8e2e24c4235834f047e1c5c6f0830f1ae61b940798a9b166e00fc1da8096847f1c5c378834f145a18c42df823f17420ddc1bc80d311c60afe07982be847f1b941c388e30aea33042eb86f6808f00e41a7823f008e17c666e8722847f011c5758039069e1b5c0238b2d047d09e61c489d6847f00e402380a90e46315c30f823f125e249c49689210ed224a211fc61f069e2e5433b880f0712275c4cf820709e102a61a786d713962cb4211404780720d3c11f86d70e2e011c547871712620d3c36b86190e2e1bc405488891aca07862c18c5704f102a61a7830f1ae61c5c3718c9a808f18641a78039023a17c44e588af008e191c4588341131a07840d280f1077e056c01480a8847f08fc38b8a8f12a624c438b86f11ba6359428189b492a71c5c498834f0e2e254c07880eb070a26cc4884953869e1c5c4a98d38847f0d3c38b823f151f2e84538c3751261272e1a7897d823a25f24d9c30f0dca05046b98c0e92a70c3c372814115360ef46b9803f012e07446b6815e915f04744be8b5907c1151e2a3836c913f04744be836302b6227c211423f861e04744be8d73121e263419e84230026002c11f83b7012e0104642489f80c610f2424c30f02b6056470180ab012d0d8e08e815b02b202ac44b42bf8aea260c37b41c9814a167a0b2c5811839050e360843d15ed02a605882bf076a241403e829e80730d8c01c80a913be149c4e48935069625d41c388e702ca050c07880eb14c6202a0b2c5371342105c29789bd069614040b280fd02962d54400880510461dd458481c913b216ac30183eb10d2173c1128cc68393046408a88af069629c4405821b04fa0bc44f141658696298c29b89a1082e14bc4de88af0a0235bc0e4804900c2202c189833f044a08ec133826f012e059406786bd1322276430183eb10d232f421941c9961207220a4c21104e60b5c1718096815300e41a580a906c627344b5884914c624ac0a48a8f1bcd0526054803906c627344b588490292379a424c527137e14dc4cc84170a5e26cc44f834b0a0203f408a811902962d5440287750d6a212417889ce90932a0413d827d1092089410d88691395052629780a91366149c4df84b50a6e266444f8363139a00e41a58d6f171a00241898cb5067e0cf40aa8225047609bc1338097076e05944a980cf0dc20bfc35e8991139616ac0a48868971b00e41a58a630152212403081c90d6b18b44e741498eea1ad2054c52f0a6e149c01c834b06c61404054814314c6052448d896f12d225844b38583118a105c15c88cc829314bc2938501029224bc4db89c3096a160c65188e101e203ac40e41498a5e14dc29385010292384c462c58301a235fc07880eb0f72105c00c8c990e2e155c6cd41498a4e24a46c08e10815314bc29b852700720d2c1b18501015203f402181150232052c0a4896f12d225844b889670b06105c31682f10e162a0413d827d100a20f4112821b0eea2ed44b641498a5e149c1b185010292385446249d38c5a26e44dac58304f312d465188e282930d8c0a4892f0be6203a0a4c0a90296046408a804301fa14bc29b80390696140413c85830292265420b89b909e618b417888051502) (ReplayFast.packedGroup 6 0x59c006865b050e16e4151864913e619e41b58709143e16522d2c399084e269c6eb8987114a27541f585af0f7a1eac3eb881510e62dd463c885b0e0e1c2411586dd0dbe16942cb4869870a32aa424c8491221214e38b8c9b1093050400c88338dca301c2b4857700fa087453a800c902300e4408482b94ea00d4369844a90230cac3cbc1f3122d1da61178b988eab312c34a4699814a1a36044879705a509be1cc86050b562b144f48681158209bc1688d108bdb16ac302822f09d22b14343830901fa043c27e8757082a31bc2f689f904dd191e5258035088d09be104826e8b2b0bec3608b530649164e2ca859307960b4412a8d1a8bd70bf41cc8c7901fa042c0ac83bb036e0b441e545a58aaa125a267c60516ea16ac3d589eb10462c4c26785ce8a8f0e64117860516ea16ac3d587af0f6227dc3d689ef10461dd440d87bb10ea2f842e785ed0bd6016c31a83ef07b513b63db8a6905732a843608546837f03c4415404780c6011a0ddc09f0b41038e075864680b71c1c38486ab0dba1b7c3408c3d0376169201ec52f09da00f44b58d4711b900f62768501007200f446685270a6e373c4b48583123625844b388f1126e2dbc07182b90ffa105c3d3896f1626002c4b6403d89da140401e8527118623aa01ec4ed0a0200e42938537007a1d440df839900b506fe1c7894880b71a6402d89b11bc6265202dc1bf0ab20e3c4c589c7133e160c25a805b18da3434409881f102a1b7436f886f0f8627bc38483cb0d1a13423a8c5011192224447288db11a60e641bb403d807a1abe1c38b9e8d3306fc49c893f128224f42ac8583096a16746868813103e205436e86df0ffe21bc3e189ef1be21c241e584d1082e1a361f48c46807b373c29b85270a02232444888db11a60e642c18c6d11c2002c01e41e183761a3201ec8d311be0e6446d858318da238446788d510fa231c0f08615039100ee01d803d047113b629784ec881f00bc20744ed89da376a33bcd5113a113b629b85270a0200e427688f111da23d41cc88f311ee0ddc6ef44ed9b9e14dc29381730a0200e4097867712c62574445893712ce25a44b084b50b061a644b986db0aae0ddc2148e0d09da20544b789ef001613441f5896c8d3300e454e86779b9e14dc29385010d5e1a6433b82790d6b2e544934279873209e44908377126509e62c1839905fa0e24374898b1356267c26a89dd001609e40e4861513c1002e307800a8cef19dc49446998d5e373c29b852717de1bc42268dc50a021a64371850107320bf43748717134e261c35a46e98076224c56146b58732160c2808c6d0e2e276c4ea86d103911a6634c86b50dc71c5c4ce46b58732160c63685f28d5f0cac34dc9490712245a34cc71719851a562ce8e0b0b351a260a0888d0c8e20f410e807d054a0a9c0c7818d050626b2323c317022e07c22ccc433085e09542cc83ca8b2f361c6258751086610bc12a849b079632dc2cb87068bdf1b7424b45d7862e07c21e0c1a50781039e1f589ef0ede2b9c26881fd041212e4397875501cd16960e28735196e2f042cd846909a113b61d183a50b0608bc20b86071be220143ff87730eea204c59085ef038e308433d8df289ab105c5ba8c5d1be10dde2c18557085238020e4c6090b5e1eac439885b06ee1c22005c5b3048e17ec00581ed1409028605081c8877f05a406781850d721a221ddc323064a042439643778cf208942fe42df80fa359a137c3f10b9d08fe03e818f030a00dc2a28cf684171ae406741f593ee21bc6cb41f1898a34ba0a4cd75006a138a086c28303e1024627889d8807300e46ee40478802087450a4039808e0d2c01c831f1a0230e4048896f12ba222c48d896d03ea259c0a4804900da108c4b089cb021a25a20fac34b033b28b4316897082930d2c5308c3903ea25a44b3834b1a0225b44b7897112c213c40fb820b027e241a086c4170c0604bc25a850507d613c421981ff041a1f543eb87ff13de2d5427684d5033a02ec08640918072011c61c809106961ad436b413f8c5a29aa048c04700720244497823f124e04fc030806700da108c49089cb0a1e05245a0423f869628b43168930827f0244023834b011e00e40fa8a61124e24a4281834b1a0224b4497892112622d04278862d0bae07dc08c8e0e8123011c1a5808f007234041bb806100ce01b40488a2d0c5a09bc138823f022a046409f80971aea366435e86c11b620f8a11fca63067e0c4c00c40918072011c1bb806d0846272c033806101220d2c0478c57077603f408a8119012e0b7c11f43bb80da315c030834b14c62044189833f04de1b5a1bbc091008e0d2c01c8377077628b467383bf0c5a1694284899c8b4b0d2c5a68a2c87770d2c68081f5084a0eec62b43778122011c1a58377145a18b46f040f581da03d400c43bb8c5e2c6c2d2803314950dde023834b007202440fa8b33047f1b5c4e989c483eb0d2c53c40a991761b5a048c04700720244054806100ce01b40fa8c57029107d6036806700c20d2c0478d01145a03cc1bb8d7504de09c408a86bd0d820f8c0fa8db0829300e402380910696023c0a480fd022a046404b8d9917420e5c11f82df9b322e841cb86e10476340438b862d05be0c841dd8bd31212084442943bb938627044d889971066271c10883bb0ca2242a0a4c34b14c605240ac88970626)) (q (ReplayFast.packedGroup 6 0x259c084803d0072246c4b985570db623c449b888b12ba258c09782fd02f215f42c089e700ae18540d5896d040e07244f5882313fa2c4c37a80d701ca193c61f876d0966133427b8609083e25820e4c7ab10e6217442d870501fa089433c8b8a835718544b986db126e0e4c466855703de258428781ab0f5627f437a85d10f96192c0a08bd1043a20f20d5c5b310ba216c07e822509f217e425986790d221c1453787f510e5015e2be897307262334446896f0ba625b42e887cb0282015c41e41798726155c4458963168621ec43c87b3103621745ba885b01fa25bc112822b154a2584287875482df18645d985fb0cf210545e28708821f224c42e41098de22d3c01dc03b15d60f4c01dc03b0d5e039e1c38d42808f06ac0b7403b8076231c1c4819f11c900ee0bc86b502f2204401d8583021224a40848931007a04240238933007215f44f381c9025e220448e8883125e29dc496861501ce090449040e78aae1b6c1cc850f01ce1eac40a8d87021e1bd443387f7104a317a087c5830b0a1604246864d0c9e2ec43f3822b0eba0c8c11c8309021d072630f8883125e29dc3308767039229ba023c5850afa0e6409789330db6155c440891d04f2109c023892d0c0a17b43d587af13fa1dd437a8bb70c9a193c1ed404786f62e844f38a770282011c41d4279923a22042f2857d07322484211850f09fa13dc07e84b30d0e1eac3d887ad13de206c43a84d11b0e0fa464641098b060e244e383850712244c45588a9131615f401e803913ce278408489dd0c2a089c4eb8279133e090620f8a070f6e13dc08d86bd012e091c12085fa84f3160c2c2848d0732143c1f58609083a1ef43d587d7102a21cc63c885b0456164a113c5bf0b66034c2ee85db0393087410a83de821315f44f38399070a244c2f285d313ae11ac45581411086015e03e821d008e264c211811b09f900ee0bc8811073200f401c8057007604244998557168621cc43c89ef0fb6206c49789311252185428184b504f2042e2cd84d11be212645b54109873217940fa84250fe6204c49989311252155c28184b504f2166c268862b09322d6a01dc81102f2015c1cc803d025e042408589330db6155c5a1887b10e61ecc4fe838d00761bd41bd864b1742038c48e892f126224b44818615028220ec03e80e71242107c031864708921a7415340e78a1e1824073410b873224cc39186db0aae2d0c43989fd071a1bd449789031bd2192c0a080e31b2a1d9a084c399045e04240858ba101c624cc4968b43071a20c443d8903082a1ecc0a08687107603f4078807d034d042e3708305143e1c1a084c3990bca24cc5a1837b071a21ec5d087b301c61a1c48180fd028220ec078807d008e108c0d34057873200e409783850712262c45489ab122627841ba8ba10392271c28184b5099e27740f5848b0c2a275c1038279084e136c08487af0f6227dc3d687390fb6206c3dd88751be21c1c384841508361b7436f86790fa630f42fe8745038a0f24112805682130bf41cc8c7910b6042408582270775136e07283f113010eee1dd872905a207143e683cb0836136a13cc5031b3e09e2245c1410cc2122c2d9804717e6210c69d8c290a8f0c5c4fd44cf8a060e646368b7503ea1eb43dd87f3102621d402d41c987120e641c28913135622a44c58375174205046cd89e1007a13a4071884300fa16bc4eb84cf13ba18540e4899f028f107c03181a70c8e08fc0a385f08393133c1cc850f07d618240e4841d082a1ef43d587d7102a21cc63c885b045616642cb44cf840e0e645ba8605099e1eac20e85468b5f278448986610b5e08743b389dc8b5f187c2df85e516ea1eb443a8b430e0e22ac48980d30dc22e840718141108601f410e80470bba264c21186bd023613ea20ec50f0b5d05e60bc8bee837f17ac27b4179973e06fc408846b0b0600f401c844d0dca0e641c2857d01c613542768179084e174c2f98717083a107c48884f7028217ae35e82468ba7081c17e822f16ea18142d587ab0f5e27ac411877516261bec266876c82f31b8c103850f07d618242f587ab10461dbc0bc85d28bd718241f5850f073217ac2c18585091a00ec63c885b04561c5c4c385af0f7a1f5c40a88730b27164c2cb45eb85fa15f42f2822f16ea108c3d587af09ee1dd425986050b561bec3b644ed8e2e275226ac717109106fe0df833986722e820dfc811037e2e7a245cd9f001506fe01e803909da20ac0df8503089906fe17e839910d2050438b86e909160f04135898713aa271400c801b01e2135421381bf0a8e204c4ed89f70ffe21bc20e885b1be21a9c38444d5938a27544c3839909160bf43748d9f1bae267426a89db0b5e07243de87ab0da617aa1e0c6e501d60c5c0b48c7d06e20a1c14183c1030a062403f85690029122e245848f134637c450d87088dd31ba444d48538ad21692415c7170dca21a40a08c07106615dc2b480190b4b0c5c0b483f3002913b61cc83850dca038c42985a50a1e32ac0a08717133a09ac00c89d5099e13b22d2c0e310a613a4372839910d2050438b85a5133a09ac00c8987114a269c4ea854709db001c07884ed13b506fe372882b0a9e1bdc0df866d0cb621f60b5800c9057018c03e80f10b3a166c0db8499031e057c2bb856910560032276cbbd09da051c03e86e5031e06142bb85691542) (ReplayFast.packedGroup 6 0x25c20582d708fa2b5a0a9c0390f2d054641287f7195a1342073c0e70a6e149c28087510d360e640a8838912520ddc49041518732149c2808357138e24cc1ba810f0ba22e8407e82f91b3635bc0a98151027e27820a8cd9b02a20184421831702d22da20a9c2f91156085c421831702d20efc06786b9108900f601e8bee816b25a466f8960808712c404680b51a96096201eca9d00760d5c01c803d0a02140c2878cff00860e1c029c92919be2482021c50f0a060d5c02188d319be236a021c7170a1e010c280835718ae1094029404386ae1c5c66f899c807b1abc0d3803b0072054c38b89310e2e010c0ab803d08d5055e4da88da807b00ec1ab871719fe10940d38039007a014e036862f1636112423a8157096100f61c283571a021c5c1cc86f100a61eac4f7844d021e32ac07e82f907820ae401e405386ae34046cf83990de231e41d780fd044a113465582f90782014c01ec7b91b9600f2029c3570e2e014c3f982b9857203440788ae910190ae60ad81f580c20062029c5830ffe21bc6f88709082e19e46708c13007a2072021c46b00761c5c01c88e30e2e326c1ab86d7117607d408d804300a61bc417c803d07c6117c5eb403d842e00f20fac6e509f60ae427e4153973e11ac0fa8385033e0e6408780fd0a6e1bc465582f907821c5c15f815300310afe3138669043220cc20885e282a703c40a941f58a4e11320f2c1e7046107160438585038907862c28dea83930f2c2d082af0d3107160d58bc10f3207841e580a105a502960e283cb014a1682072c0e51901054e10b806100fa00dc00382df02a637bc20582d7160906ae247848d0e11055e0e88b3701d6369a029c357098a045c36b88bb09f500f61ab8d0100c203c403e8d3102be056c01b81d1025a025c66f82d71a52102a01dc03b1bf22eb401dc03d007606ac0e4897300a6246c192815709c225c432187ca82af00e449b891b12e61b6c25e89690b06055c16a81e482af12f44b9888d10c20e4448386ff02ae1f2a029c1ab00a6246a038c87910ee1f6c3ba824080a706ac4788039126e25bc11781c912e600ec01e82fd05f6014c4b482bf072a0e7c4a6832509c60f9c0fa896d0fbe25b427084e307fa174437f8071127620f2029c2fb007224dc4b7832509c60c141f3896d040e18142d585cf1042209443380530dfd0c9607986fe860b348427183fd0846320c27d81b11a110bee4b98039126e25bc25e8969057e0b561cf894d072a25cc44685d103de0e4c46642bf9c02287c5ba41f5840e18142d585cf104227dc41681f5064e13ac5db42418a12181c20b8c4083eb18142d5882d10a21bf43b441e58d7a27dc437885b0e12089433c81f4839306ac54e41bf93ee21bc44e885c80a712f44b986db00a60e7c4a684bd12e603cc27084e30a9e15cc2b385d10dea215c0df864b0481014e17e8052837f038c0f2883c835706fc0d58aea837f06ac0df81c9126609e61c788c6839300f40d581bf007200ec48b8399039224cc1c68c650db624a44818e0110e627f40f2888301e6055c27084e30a9e15cc2b38ca70dea1bac143864b0b4a0f7c120c07d006a0a920abc1e501e61b0435c84bf098207bc1f1872100fa0034143837102ae076414f864b006a297437a41c9807200f401d81ab037e245c49980f31a42159c2b98ba90a9e0e3448186db01e612f42718ac70732319407181e50dd60a1c1ef807d006a0a94325863d0dea1b0c43082fb00a506fe0d586ff035600e40e481be83df079436086b9097e13041f1836b0e420a1c00641bf837e00ec0d5803d007207bc0f941f5976633520f7c3890f9629dc0f2838501e605cc26588ab138e160c0f784e109c615cc2b38a331a7616941ef83ff133e142463681ea83df22ac0f280f30d821ae425f84c107c61c8403e800d050e0dac1b8815710b227820dfc1ab007206fc0e4c39903e506fe01d80f31a42159c2b9803d035600e40f98a770f9603cc25e84e307ce2b1c07181e507be1f7c1ff807d001a00d41bc8287054a0a7c32586570c7a2fc46eb86c3092a16543d58823071234b44eb41ab973e00ec01e803908d606ac6f2404786d6011c1b841ab8e2e326c0a3ccc10dca15d437b847d066e12fc0a3865b08c9069e01c832a82f311f43394147866e0afc0f283c1097e0f8c336865b0019042e4fb81f516a21a1a084c5bb01af0c5451240578d06125c426849d0e69014e4fb886f064a2d445a1403b8076246c01d897112ce04244b985570db600e449b805707460e944458963025e0bf41c9805312d2160c28184b50d2a204c3ff886f10a237c46be85a90bce25bc30a8be680a700ec01c893712ce04244b986db0726233402b839f129a23c42ab85d102820a2c4b883a3074a0e54445895d12c600f409780e3107a006c078807d02f225b4103810b12de18540a389610a1e18241f5841d034e1e0c3eb857d00a606fc20a842f16422efc396864d01ae2962029c25f04c2014c16a414780fa03c40a341a78a1e107440a869482170bf4117860502161eac4178327176e03f420a81a6821718142d5820705fa27ac411810b0ed905e60718141107a03c430f8661043a1c3434485dd15721adc35f86ba8217133458940578076259c01e810912e6155c4b8805712d2160c28184b51c020ddc439887912c227bc3ed881b0c56042a02bc03b12e2))))) (q (q (q (ReplayFast.packedGroup 6 0x22a44c581c30d5a228400d804b18fe04ec69d875f08ce21bc6468a9e81670e2445489ab0e62070c1ba8ba113c2262c28880e1076e0ed404b80b313ba07ac30a829313ae2abc4cf8bb909560afc18e879d0f4a1ffc5698df10276271c024852314890afe07086b31142012c1f8813b15fa2b6a149c9e10c2a0ed41db809700f60c3c33082270b6629bc0ec82a306c21b0c26380c5185211ec0c640b3871222a44d5873106ea2e844c5851101c2179405989d70c0a2fb41f783f1196e228418e879d10de323438340b380f614441c480e10c3e19840ec82a3050e1a3c34f84ab0166267c0c58b930a9e1e7a12dc0370b4d078e07081c30a2228e408182fd03c5020e37880831ac90956083810e8107020c5d642118ffa1e9c58841d18c5e223a0cfcaf1003e04ea041c08307320e541ba8ba1070e0e140cf81c5865632ac072c6e5057e05041878b8106da05ac32a4083870e067c1c282d503860dd45d0851101c221a438b8987134e0c8427681c510f621cc43c87c30f4e1cfc3d9881b07962bc409d8aa30106251c17e832301ca2c42041c823064213b438b8987114a0c7c04181f7064a09aa041c82313de144407082b9063a153c35880830f8a096c54b41c58386144407081c503a21ef43b0825483a3071404281c306ea2e841c28869064213b438b89a7130e229428880e113de208c17d8bf503ee0c64135820703fe08341928947147203fc39587330e521dec0e487bb04220cda0e4c08503861444551813b0ebe1d8c1088817178202920e2c1c310d21c5c4d388a5070a144407083770f7a1eac3b083cb15e204ec0e2894705fa040c19182ab03a107160e1851101c21d8409d804915e203f43de83cb059620541ba8ba10dca0c842768717134e229418781c503ee09ac1038325069a20a4047833d04fa1fec3f0862f04b22614506899d0a9e0d7c486854d14e5071618f81c30a222054070876102762bc43de83cb06ea2e8419084ed0e2e269c4c388a5038a0a4c3fe87a7063a1ab41818a9f0e0a161407381c88527070c1ba8ba10dca1c5c47e830f063e1444070876102762bc440a87bd064213b44d38987114a0964041854f063a1f143d1890d13e205ac192829306e107160e183cb059a096c01c854f0aaa1f1432581c50f4627c42e686a90b5a2ec438341c581c20c7469a81c486ef070c1ba8ba1070a21a419084ed0e2e269c4c388a50a2203844f7882305f62fd40fb831904d607fc1068325128e28e407f8a890e561ccc10583378fc62f041f784d6864b1b9419084ed0e2e0d3404787e100f60b8c15382f90c9624342f9856902d62be40c5899d015618bc13e43218dca0afc26a8853180d0bee4f582b9063a153c3568a9f0f8a2a2c2be890d07f6271217cc61b047a0c8216fcaf102a604ea16bc5b50bb90b5601b8ba2857f15dc33686f6857327ac6de42598386134c0f086ab03390956551813a84231b744fb886f06461c1433d823084171b741cc867f0e0a21ec3e187b3167e0f2a0f1c3990f3a1e943d089f715a61efc191813b07960aac55181d184aa1a320e2ca9f0b0a039a0d3c1c30f421efc1e587a510361e7443785510aaa144438387090dba0abc0e28be8833b072438241538106007a072c0e503ce0aac5444147812a078a073c0e315161c1408882af1551038e2aa86dd196e2f04157875d180a1c2200fc6b306020c0c56d801f0e521c943ab87c707ea10b4215859f1be22f92041c6b306020c0c4b28adb07e21ca43a1875700b2020c6028d26816b1f241fa40398a2203840e181e10b3a2f242c1875900721ff45d58a5102221e945698af280731e9c39f8d3502222bca01bc037126a00dc01c86ee807718942f185dd080230ba01ccae3006f00dc495803712d637345d68037806e00e401d8357033900e601b803b00720d5c391862d145902a605a8d2480732e7c01b80390e2e14bc1c3838506ea24445d0814711c5010e036862f163611241fb8042807b02a425e8cdf190628ac68081b1092a116c2b28c72806f00dc493803712ce00f45be40b58c5a1c8a01bc037123600dc01d835701c6140c28780b481c700ec01e8037007224dc0a982fd12e6155c36d8357025e038c6a08b2f12d212d42c1888b12c625846cf842918c6383433c80e681c700f46a08037119a00ec01e89730ba2069c07183811299038e07181411079069e1ab8061042e04fc4b8415782a2219a0a9c2fd12e6155c36d888b12c604bc28085270a6e373c4b489610b0612d41bb84291afa370c6a083a50cf21a54073c8130ffe21446f885a90bce25bc30d85f6806f00ec01e803901ce00dc281850f02a600ec1ab805282a7143c281803b07120e1c1ab88e5138e267c03687230ba204fc10b82111b3630b44214037807a00dc499838f007600f401b89330aae1b6c01c80e702a60e641ab81571252160c25a83771c02343443981b713de248458c806d19d9055e01b803b007a231c53b893318ca0d5c07181411076018410b813f126100de1c38389007a00e401d80e702a60e641ab88e5006e0dd44e38ba1021e03f453b88ab05f2366c0ad815900c237bc4218283062e05a41058370806f00f447288ab007200ec0738357006e01b4317872314ee04fc10b82111b3630b452f403786ae34044728a770f9622ac07182f91b36210c030807d042e08fc698803703a2) (q (ReplayFast.packedGroup 6 0x3844b5851112e6155c15c8873102a1e0c3b086db1416192c37f87cb0ba205041c0888b12ba258c5d7802301c6034c4b682f70c9a193c06c82ad0566370c12e825f0b02012c2e287e309ae22842c440d98e6a2ec43f88b2681a725c445c80e10a220ae443987830c3e036406940e38b0a065468940d9872a093444682a907460ab415982b71b8624dc12e8c630afa0c3c02a896912c22fdc291844f04920d0c091803b043a354a069c8b901c2144415c8761175e09343c1888b12ba258c3a6831f16220d643d28af50ff625a426b8bf707ce25845378cd712dd008e07085110aae0ae43b08baf10e61b6c5058391111625744b187050e0e2a2c33c86350afa16042c2896900460bdc32789611762148c3408b9d12dd008e31a80e105721e0c420847108e6135c3fe87a7063a0c04181802311421ca43988839055e312434082b50c16015412e40238096008a059c51109ae168409d809f182e10b425080590e8a1fc2041caa70003020c0008b94814302fc07c40959a4e04e2000c08300023732043c61f0cc2177401cc6b7003f1f841758a0c8003020c12d837517420e244f08bc7070a1bfc2e8801f072a0e641e28949061e2e040008aeb0c5a0b941a682271b32358c19d8c7f047a34ec3478665094e1a7a000c39506ea2e841c4839912922e0418789e1000207dc10389d701a6187c2ee86b718fe0db4203887c80030e241cc894906ea2e844f0851101c2000404c8baf009e1f843b087650d6e34ec4f589ef05721ce4332807f063a153c13286b30c022b6c1f385db094a2ada000c389073225241cd839d072a070c1ba8ba1028226ac454898b0a2203845f18759100e00e418e8a3f000100e64f088a91316038435982bf1142275c069801b0096187c63f813b0d6e1d8455d85da80031cd4126830f03860dd428880e1063a1e743d287a30ffe2b4c3fd881b0e722bcc5c9813b01fa012c1a1822504be00043028039177215545e08df1196e16b4149811080030c3c07e8343044a21bc3a4878d1802182c00085b10bca04443a58dff0b060a0431b86d90e05007e04186ff04b6070c1ba8ba10ba205041c2838913c226ac454898b178e14440708037003e2bac31682e5010e07dc18c8d2b012a07cc51c810301fe02cc25680a10d1a0aa410582af0556216c3d587b10f5a27bc569881b10ea04ec12c8705009200742a78bc10d5609dc3998adb049607fc1f385e501b10286070851103860e244f0862d05ca07dc0598a3901fa31ec4e380ff135622a44c58aa302761d7c3b189f7102e0c8c050822503ce15f413b80e3041a1ca4399877b0391038e4f089d701a62cac2ee802b081a1af458f40b38f761efc4fb8763064604ec112804904ed025637f85d11a5634ec17280e1061e0d3411382f9153604fc03d8a0d101e012403589930c9604ec4cf843b13ad021e1c489e10c5a070c1ba8ba1028226ac454898b0a2203840f18949069a089c6b18099108602e404a80870f761ef43df87c10ffe27ac4f782b90ec6206c18e855505bd021e0438389131622a44d581e30a22038425682af01660c743ce87a510de2b4c3fd881b0e0a2bcc07182588167070c28880e10d5a1acc382887b10e621e439f89ef0fb6206c579813b08de054a04ac389131622a44d581e30a2203840598585012a12b41698795033e0c743d28ad30ff6206c0d381e0833f14443598a9f033e228443983f10511078e07081e31621089e0a0834d0fc2366469d80971a562a3410b811f108502ce1c489ab11520384398873d0eb21e4416984ad0f7a1efc04a89eb0ec6160c588831d15e60c0c088401f870a0e244f089ab1152262c0e1851101c202cc00f8087059a12b43dd87bd0f7e27dc43789ef0ec62bcc5c9813b133e012c315822703ee0c640fd8207162a0f744eb8b7b15b5089e4f78bf513d60ae418e85550d5a2284382805b8cfe1f8a00fc0e10a2202cc0e1837517420e244f0801f0322161416d81031292016c0fb820713ae034c30f8a0d0bba1adc3f0405b81c2025402d4103820628e204ac7bb0f7a21bc4f58a9f0639016e1c489ab1152262c0e1851101c202542df819f063a1e743d2886f15a61fec40d87070e122e4c02d419f8386144407086ad153e343443d887310f2155439f89ef0fb6206c0cf4095871226ac454898b0386144407089d7155e025418e879d0f4a21bc3fd881b0e0e1c2402dcbf500b606642f740958a221ab415f8a9f1a1a1fb443c85551821007e070851101660dd45d08141071227844d588a913161cc400f81f7040e36b44eb80d30172187c59585dd108600cc015802f0d6e1afc11f80951325007e070851101660e244d5898b0386007c17e8b110f3a1e944fb8ad3162a039e025813a81670b445d78acf0959007e1c489ab1152262c0e1851101c21cc405987bb0f7a1efc3e087ff13d627bc15c876310360c742aa8af302760afc00f40b3871222a44d587350e6225244c581c30a22038425682cb0166089c4eb82bf063a1e743d2886f15a6206c57980390aaa2f040738cb70b5a0a4e25c8850844f0dd45d0838913c203842df861f0cc20a4c4ee82270b6629bc63e86d91a76188423a899f0d3e2e4c33c8b9b0ebd0a4e1c488a913561cc43ac898b038614440708293063a1e743d2886f15a61fec40d8af3172604ec02d804b0b06300400081108527) (ReplayFast.packedGroup 6 0x1d6c112836f009e0972069c1c30a22220c578813901a201543ec89211076087401d40b98732245c1cd839d1266070c2888d150afa160c494809f833a248c48e8881110624cc53b838f118e05040b0883b05b601f404f892d009602643f080970dda0a0c47c409f843a264a011c9330db600dc45a85110aae070c686858312520e3c4638de9071a240c2c285811246247444088830e46008c126862d05ca020c48b80850daa148c029809d1026207c40a886f0f8627f438284ad0dea19e4157864b0c6a1a3434f80990922119c24b88410c061dba04ec9330db622d42888557038634342c2838d124622042d08d870932060c25681510d1a21ec43982a905561ecc4f789fd06461bd4359864b09a21a7c1f383eb095e24b2042c90305ca09340a089330db622d40e18d0d0b0624a42c2857d1246220444180851026207c40a89f710de1f0c39f89fd0b2a1c1425686f5055e192c346809d027604e406880fd03e2163c41d408585ca093436d8d0d0b0a15f42d08499030612b405281510d1a21ec43982ab0f6627f411c86f501fa192c27c84c50b1e0f8a041c62d049a1b6c0e18d0d0b0a0d346cc80831026207c43787c30e0a12b4157868d0132025c0928a8c8107366418782e5049a1b6c0e185a10932060c0a8887b10e626a44fe823d0dea192c34f868f0dd60a1c6db87e0804724cc36d88b51bd214442ab81c31a1a16142c08923123a22044758023063e0d640418813103e20544fb886f0f8627bc4fe8705095a1bd416882cd0c6a038c51b80df1815020e49986db116a14442ab81c31a1a16142c0838d1246247444085a1013e1eec3de87bf13ee20b4437882313fa1e1438286f50c6a11b422b8841109609bc6238683010a034c041409f916a14440e189330aae168424c86db1a1a160c494838d12061614491891d110212b405282cb059a1d24025892d0c3e2fdc330869f124219e4382887b0e7e1ecc5c980df0171008e47589330db622d42888557038634342c1892906f616141c78923123a220448b819f0046207c40a87c30e7e27bc2568bab05a20b345e481530eb224b40888bf7159604e2011c8eb122e067c49986db116a14442ab81c31a1a160c49485850b0215f41c68923123a22042d081570f761ef43df886f13de27f43b187850e0a2eac37a863508da210404f8085189218240114157916a14440e189330aae168424c88eb071a240c1c788c70282248c48e8881095a02940ab82cb059a20ec0258b010246362c0ce892d121e1b4433085f50d3d067e49986db116a14442ab81c31a1a160c494838d12060e3c463814106f616142be8923123a220444186d50da6058416d819d107601f40cf881f102a1f0c4fe84ad0dea0b44166864b02a60a9c10e892c833f24cc36d88b50a22155c0e18d0d0b0a16840ab849903050676262812309f1060e36d87bb0f7a21bc4fe87050dea19e45364161861e2a6c0928a9482af22d4499838d1206070c2ab838f118e01f42888923123a220425680a505960b34025892d0cc20874153409f8a22155c0b285a10096193c326809f0fc61a8409c41538aae1b6c28887490ed6012c409881513de27f45d586f502c2193c326853d146d012e39a87f10aae1b6c0b285a1009628dc250864d07d6055c37a404b8c9e012c5a2415183c20672081cb5517b604da071c1ab162a02e43568d4e810714442d081650f761ef43df886f13de1d8c2888c1b035604ec26b8c1707b2020a069c22b04ba04cc11c40b998de2c52041c42d0045012e234846d02a1008e25087eb0fd21f9439e86dd186d007e5cf8001806e000445c896312ba222c4b5888d12ce038404189730dfe17443e58391004607dc18c801f072a25c4025896d040e07fc10688f1148634ac05c864b05420a9c42b807d0dda05ac451836c8173155c36d8511189e1bd469b85c307de21844338761102a21443fb80b301c612dc25c81c10e521ccc3a487e7056e0ac431c404b8282187c33085dd0d6e1afc2da836d18fa05ac41e870d174d007e28889730aae0c640fb86ff0f9617440a0839101c2222c4ae896312e2007c4788a431a56012c4b681ff041a034c325864d05420a9c42b807d0a7620f405c820e81a7155c36d8511111625744b18c5b189e1bd469b89690b860fbc1f5886110ce1d8440a887312c221443fb80b30e0a1c1c29184b3096e12e40e081b90afa13dc3998729083e1f9c3a4867d12dd012e695862d028222343308b2b0bba0a841538a0d01a61af435f828310ae01f404b81af03660d7c48f83df0306033a00fc1f70f96174437f888d040e25b430f86610ece2cac2ee896f07ce1adc26b801f0fe607cc4fb8b74804700dc4b588b90a2225cc2ab86ff0f9617440a0839107021b6c070888d111625744b18a0b0572192c3d5881510e6008c4788971148618b4025839501c6034c4b6864d0c9e048408182a907460adc49b8c63061e0d344b4833d170e048c04b8d631079048607085110aae0ae440a81c103762842081ca370e9a08445fa40d38c5a08642ee8d2b0d6e1afc2da8db9174d012e316864b0db6222c4ae87050e0e2a2c33c86350afa25a434f84990b420704025896d0c9e2ec434082b512de216c6048936809718b40a0888d0432177469582a1054e283435e86bf0b6a2e9c141807d012e247c22f8121030607c2011c0371172))) (q (ReplayFast.packedGroup 6 0x211c12cc03507bd092e1cd84a8847f137c2ea86c28423096411f82110496000c37c83c308a600da12dc71d1ba9096611f82110712092e1e186f90496043401b424b8df21b143648693125e067448b4211847e092c10842578006094e00284a2849f00145f7424b8006001437c83c3094600da108c211124d090629385350d2600da11fcded119508ce0118573044f159c0414211800a1b2436286f9116a24c448b8693125e0d3c2938cdc841f003400b8c0e8247048c2eb420b88b6082a0cfc503033d06761a7819c81b3122406c41bf800606fa106cc331165082e0458da283ff182420e41fd8a36095a0f9c50b1a1d015e247805683e314242144069868e01a20f1c6cb048107861a28d0283931b1c6d941bb9af2257a038c6cb00e100f628d803c83731b2c1e641af800e2dda0d5c14119e5069e0018a38833f1b1c6f8419d8a4e2bba025c6cb0095013e365804e83070c3c54d41618a5a32c20abc6e506d9054e3068a0082a3000c42d413f89960dca09dc6631a8904ce32e8daa824b11fc207411f878637a2088c55f0c9e1bd2086c71d1261039e1cc891681c714c40e840db8a0a2ba2002c0050e320014069c71d1bb102f6187833b007e0da4375810d155502960a0818f031201f40b4883a813b1bb463e40859a7636e461440838b4a1bac00a4063872a0f1c19d873b027101760318b5e80a7019c0af404f896a1414427404b8c06263a01cc2bd157d001637c84cb07860004002892a804705a45a58d83019e01fc35c84c70b49001637c83c3099600040028dc4803f206c60640058df20f0c26580010aae00dc45a8511000a00e4632838f118e0e34378801f11d60d3448b86d50e461b4c042401f8de20f0c37c80370996000445a8039000a29dc632838f118e248c48e88831102007c0fb824d12620d6418f8023010e24b2011c5570db6070c2888d0d0b0a160c10481fd00461ccc397872b0fe21d6c08880a5009e01545e487bd0f8227f440d86f50b42193c25040058df20f0c26580010732245c01c8037116a1bc400f81f7069a23ac53b838f118e00144968399122e0e5c48c8883010e24c2002c399072e14440e18923123a22042ab86db0df208240fe80230e5e0c340028c5b096a160c2e0859d10361dc2002c1fd04121b6c011872b17c61cbc3ad839d07321444002881f02221cfc6e040238a22155c06a84b91756008c3f987f7017a219c42885c10de9001668a87010aae14440e185a102ca07f4104839907360e741e286db0e661cbc002872b0fa61d6c3bf8be3022237046c3849d01c61d7c20c8c3f0466094c2f440398df20f0c2658001009623ac2ab86db006e22d40e18511007234342c189290de229dc632838f118e0e3449188831102007c0fb805319be24c431682e5010609d406d8917044a24b404e83eb102620544fb89ef06461acc268404b8df20f0c26580010aae1b6c01b88b50386144401c8d0d0b0624a42c286f1003e24c406989170172155c1e186f9006e132c00088b50a22070c48e888100ba168449886db1a1a16043788a77071e231c491801f03ee248402a8d870936012c25682cb059a093c3d480db125a08240fe8a8881b7198430f85e315ae0a9c017840c81a71b6c632830f063e09343788a77071e231c0a085111246247444188810aae07dc37c83c30172248402a8087125a08240fe83eb014a03f41ee890f151a13446aa82db0fee025c4338b79141902960fe82090a22070c2ab813900461d8c06a87bf102e1cac0528bc880731be41e184cb00020e5c48c8399122e0c3c1ca801f006e22d406988eb067a03f437881f7007224b401180db1baa231c53b830f170234ac6dd8ba88073220c37886f907861c8c53b838f0cc2280c01c88c681a70e5c48c8399122e0c3c1ca833d01fa0cec112839d0736248c48e88810db61bc40fb8a77078a038c069892c81c714442ab81fd0046341c3a48dc1009e1d843b289fd0e721bd42e38262804714442ab802281a709341cc8917072e24641ca80d3140624c2069c6b70b6600fa011caf10ec227bc69b85c909ad007e37c83c30996000400f80228173148c597409f94362a7a02ec1c30a22204c40f89f710de1f0c39f8ca100b60172025c5110f761efc025876300b5017616882cd01c5016e06f80e6809721bc4fb8b1501c61ab418483070e0a1cac02d402380460e5c5d08399122e0c3c1cd839d072a24cc01b88b503861444491891d1102220c391809f069a18b419e8d9915b203f4025881f0e7e2bc409c80db009229dc09f8623042e24b441d8153023e371a025c1c30a22248c48e8881110634542c18929170e048c17880971076026402e804b04fa086c496409f872e2e841cc8917061e0e6c1ce839503861444491891d110224cc47580b9067a03f404f8813103e1ffc39f8dc115e204e406d805502a624844968bf70efa24a204fc39717420e6448b830f072a0cec112833d01fa24cc68a8583125215f44758399122e0e5c5d0839b073a070c28883c5013e148c490805515fd02e6475839717420e6448b830f07360e741ca89330aae1b6c28886d50172204c40f88150ffe1cfc3c589ef13fa2eac37a8a77071e0f1432580d31252160c25a8c5509de04cc07e8b2881a72e844638141122e0c3c0e185111246247444084e9024a370406981531259049607e81110686) (q (ReplayFast.packedGroup 6 0x1c8c348868514de100c3768a1680430e2401040e782ca03a44cc40218df22a1436d892b038603a400f80e71252160c545891d124224bc43d887900aa105c30380710e7e1e6c0f98433164208b41148c2700420402074c1650a16265a073c39b073a24ac0e186f9150a007c494858304962474490892f00aa0112011c25b0156016c1088c650712146c6cf802301d2140409780e703720832074c60f0b6617dc65482470bba177c518831501d106e601180e70a361b6c09181b903d7160c545887b10f21ecc3ed8caf122d06e628d8928824726644df894318ea2732074c63b0d8602ee3768402808b160c20b860705520a4c41a849b093e347a011c389061e146c6cf85010db604bc37c83c30246183c2d988470bee17ec33c804501760e3c49581c3118e248434988eb125237ec2c1887b1a1a1cfc53b854f12622e4c33080d10046097205dc30f0a36140426586db037224ac0e188c71102248c49088eb125201542c18c6310f621e439f881b172604e42cf80d1017603f424f8be30ea603a400d894f107506e649589290db6160c6318a3d1411048e28d8279125624844758929125e070c02a860704c629da086c4bd0b0e234428b40ab8df20f0c05280ab017b000c00040ab814a016c10880ab124e319400286c9122e00143628627025e223c29c85a3125d02ae052805b0422319449380050d92245c00286c70d8a1a94498838f0c3e24ac2ab8511038624bc494892115d629dc46385b30cc205045018a6f043a0f9c41d84d102461ff4068873f15c1029612b810c810b031c05e4063924e1a4c002405b8422016c052826100c623fc042811f133e274428a89d7025e02ac4a48399070e033c4e3851b097a094c21185e50277239445584cb07860e142e881eb028228cc11040cf80060952055c99f13a204bc37c83c3061e0d340548d99138e2c3c2c1813b13c218b445583b7012e0c3c2e886ff05c6358c42184c101de05a45b980cf01562d1a09dcb03067a0cec4ee80fd044a06e2042c26108a1018e0528261133e084402d812f0df20f0c126805508a227440e18375070e2e84031808512920d642f8842313ba094c41b408591ca275c4cf8609040e09344558085072a0edc1da89f5012e0b2c167891313c2050403d82650442130425f8843027603dc0ec818c84cb132c09f8a33050e23e2110c27709c102161e188e51156132c2e88b81028207bc51982771425018e4e885150006146c4e3806312920e6412a406393a2146c4e389e100aa275c103838711ca070c304824d1156132c37c8063070a244c13181eb146627d416580850d7212fc26c87e1027630a403d84a7090d02160a0830f1156088404283b7076a163404b891f02762832042cdbb010a04ec56b42638282160c28a84170daa0a22031c30f00aa275c28a86090daa018a130c3890149007e36d8bff134a21e40e1801e8497306c5ed8e048443088401a8afa839b13840b180ef00310296499892d00b6084409786f907860dec1c78ba1039a092c28d84bd158e23ac53b88c702820294054834d04a6108c391851f194e284c1378cb884970e3c37c892112521a4c4758a77118e143412589170732041c052892b0b06380410bc893143632ba052c141110614a42b68281098207bc41d80f7042e01f4052818d01622e22125c9291242143447586f90d260e3436d830f069a043449581c3049624bc11e861b092626a443d424b9252160c37c86931242248c48e8881082e180c154814f106a1eec409867b0d02167c0cc87e5093e1e4c67482d3079507361bd8ba1071e016c108812f0df20f0c12681cd0496146c25e8253158e108c1ac8a77118e17c40a0828084971b6c4908929122e0154132810d125507361bd8ba1071e016c37c83c3039a146c25e8ac714ee231c0a0828103aa108c2f881fd076e0cbc27c82099b1a12520fec51b028212f45638281063e07f45c08ca6839b0dec5d0830f04220e3c36d805b1b3e24a436381cd1256070c2c1850b110224744918921118e0154155892f0c1224c430a8ab1194e0824130824b1c0234340f9887b10e6156c3798553020a1f0c4118c1f07960b341688101146e0fb4622424b80aa070c18f8395078a2fac61582630ec6092c40b8d8484c3185436d87810f1221bc5698c63172619e406885f70daa2a0a104c50b0b06070c363830f0db6018c7008d0d03e621ec43986f301fa1f0c3c58823131a0f2c60f8225059a0b4413082090201018e1ca83c5067a03f403142ab80aa142c2c181c30d8e1b6c3028417106a19ec34082930936127c1548ce9146e04140f942a98afe154c40142938b3e206421a42898bca1b1c0a7890f0ebe2c1a0e6c38f0a52220c53b88c7028215b414086b909820f8c1de80f7039a0292140c56d145e09de26f826f82c603bc1ef425f86b217c2129c51b14a9075628d84bd1b1d059628a850d137d035613082290201016e37c83c300b6000c129800080b70844086805b124e24b449989211256001428983eb0aae070c49886a50d8a1b24268862d125e245c63287fd047a0d3418789a880b70434108825f0d461a944938881123a248c4968933124223ac49580550a260fac3048557038630ec21b87fd0ff21fdc24d873f13e2205c5c9805b03aa172c0b280d513d909961cc810703e5097e002892684bb16cc30687670bb6) (ReplayFast.packedGroup 6 0x4fc04140458df2007c00280010a4600940e88211025e034c68584bd158e24cc1c788c7071a2ce41ff890318ca0504110822707c100961e18025010e1c640424025814a00041e1805f00a20212011c1070a16008a000c0250e2e00041cc8045042224c44e2850b019d000601280010655011622a8024807b15d401e40258002084406986770d361be445b8399004a271c49981070a16043a012c3891252142c02240238b06008a000c01f000a0d3467380e30001001600f8005004a1c5c295893114e20e145d08911070e238c2ba8141039a1f1425f890c809b14ac312804c804b009400283c3010e0212012c719000b007c108812f0df20f0c0128523015222ac4998003000a26ec25e80ab01720d643e583870ba21bfc031814107fe0cbc04f884281571144054c01f004a148c108812f0df20f0c12d805f097a02e41ac838918ca0e3c53b88c702820ffc0fe883b065e027e07785d680bf007c2918211078602140028dd500061b14364862b110624ac49789170386155c2888c65071e29dc20f8c59118e050441d8b1d088e017c3f08bcf0dad016e30285ab02162402012c01f042204bc37c83c30d26034c000852b00b622ac4e889c71266142c2c1837517420e1c2e886ff004a17942f8835900c604ec1ca832d0d7a12cc0b740258786016c49985d101a6084400f800106ea2e8437f8141070e22ac2958425004a018c1db83b5012e278403d84ab05d618ac13284490886088401584c11085018e0a08b8103de15c4110405b87861be4108812f003e034c000805b0a561a4c36d838918ca2bac1c78a771252220c495892d118e142c2c181c3028201145978063072a0edc1da832d1c02343404b88730a9e1bcc41182210d7a12cc0b78425125e18142d58931095618ac669844280c705044418b8103de329c110405b8a5618941fe804d084a0b0455a8a6f06b21c8c34886610d2e185c6e8404d87fa111c22180af00de00a40138c6a807b050411040258df222dc4e888ff138e27744a4850b045e0e6408388930471000637c83c30d26000437c80628047224c586809f195d007e00f8211025e1be40268023004a12f438c803d069a342c21188bb00b616cc65d8ab3120a042406a405b803e008c012851b0e2e016c547408f8c820dc2026c04d004a007c108812f0df20f0c0118719011e02a419c408f8a360d6405540238046007a043c08f0009013600f871711fa007c38b804c810b249c0018084809b0844012801f151e013428d805a809b0a644984025804a007c108804d0671021637c8001124d013638b804d0e32039c37286f9138a24c44e780cf1bca0e144a385750306244437b858d1ae22432012c01f042204bc37c8395072e0e645d08085004a189c04380230e3212f40548d0b084616cc0848ab301ab289418b83e0810f0cac0978086804b084400f83971742021409786f907860094011851b01520d6438c80ab99ea108c68540a9897a146c372830f144a16cc21181010ad60432047c003173d0096108801f072e00945d040878dca0d341878a86810b0094011851b0e2e016e70484bd158e1b942ba82c904421bdc65c80d70b7a05e2011c6f907862e7c0018022804b0e641ca812f0df21a4c0028025173e07146f24025870a0e2c48b8927118e0394012404d8df21a4c1274025861e1b942ba81570dee0dac0638b8f15560d0a011c7190001008618780850679007e108805b003e0084026811f025e1be41e18023004a0bcc002808713750096313888f0b460092011c99f13a214544e3802312920e640678932804722ac1e189e11266174401186fe809b007c010805b042223fc026811f025e1be41e1808f05e600144dd851b0245023e37c83c3061e009430785b300a226ec25e86c30e461bac37681330bfd014600280031265009637c8025000a26ec28d8100809b084400f802100b6047c37c8ccd000a26ec4e889c71b3e267c02a8515038601344ee860f0b6617ec112805112920e6408387a880a30f0c074404d938e160c37c8ccd133e015428a81c31152262c4d584170c0e31d4149883513c2252424c849b093e19e433d86810c3e0c3c49980510cce1d7c3c08b930272013418d80d480a3070c1ca8ce90a7615fc09988090d3e1cfc3c582cb17d50086228801f80b60844055825b0042319409786f90786007c02880879a16108c391815314ed014600f80e71aa20e24022c6f9116e1b6c48b89290732041c2c182171515007e31386f907860d34447872301520b042808bfd1aa2007c1c486f907860d340478929124207244638a7700470864043401f83861be4542801f061e0e541ce839b067a03f41c486f9150a1b6c4948881123a24844978583082e0aa427988090ffe286439f881310ea04e40cc8c6300a2347a010c25b0156016c108802318ca04bc37c83c300420114091cd0b04be108a022c0210df20f0c6cf80450c1e16cc2fb8ca90e461a445e840458712039c0978045041a048c36d81eb1251011607386f9116e007c1cc839d073623b449e8939110a25044a1894500aa070c02240218df20f0c1878021097a040430785b30d861c8c37586ed080629bc27185df0cbe19840188b30820312f4563830f08460c145158c8317b202fc29f86ed1972058c36185b707bd008637c83c31b3e03a4010832881d30c3c30785b30bee)))) (q (q (ReplayFast.packedGroup 6 0x102423e866e827704ec4714007800e060a0bdc00702f5058e003816282a7001c0a94147800e051a069c00701a5042600381088217001c0854101800e040212cc00704b100ee003803a84f7001c13d42cf800e1dda124c00704910b36003861283c3001c0f042c7800e0b1a165c007141d0b2600382dc857f001c4bf42bd800e25e215bc00718e10ac60038c8a8443001c11042af800e303a0b6c00702d90ab600388a28557001c41342a9800e0f7a14ec00707c90a66003845e8527001c52f4289800e1182140c00707c509e6003888684ef001c22c426f800e23ba135c00711d102c600380b084cb001c46b4263800e20fa04bc007012d098644c8c230cde150c514425f9132308a105c1a703d2177a0ecc00708ee120403e816702fe209c3e782a703b20a0c1b383650416025a0cbc585032e167212ec52b09c508d638f86d10469096e52784fa827f2af415c87828113022409f40218bca008212bcb03027d095667f813e84a72ff409f425185f204fa127cca9027d092e661813e8017002c09f42499a2e04fa032c065027d091e5b2813e848b179454242439a4604fa0f0c1e1027d06760ce813e8447088c09f40c9819204fa11ec5e5198908e65cb813e846b2f3409f423394de04fa118ccf5027d08b65f3813e844f091c09f422192ee04fa10bcbf3027d0846618813e841f2f4409f420d848a04fa0fec243027d07ce20f813e83df08f409f41eb8bca18c20f4c60f027d079630e813e83b7186409f41d18c2204fa0e6c5e50b1507262f28248838b17ec09f41c38bee04fa0dcc5b9027d069e2d9813e8333179421241958bca108a04ac41b0fa208c2008c1c10129003e0e085a0800f06540088007001e354a0cac011000e003c000880b0e26229a0c6c8bd11fa27140ed8946830701b408e816514ae184a0bdc6bf114600cc668417987520c3c1b5416f8b061ffc43784ef1c0203f41ca8da482cb14945ab416382f6040209fc9db027e356a0abc3a90f0d054e4bc8101050605f4151413f800204fa014c029016d051e080818a827f1c4c4ef41378a12127c2cd41178ae60fdc5b640898b662b72038c10701c20bf400187f30ffa27dc3ff87a70e7e17641938b55063a04dc09a805f0566347400e809b0e82022420b877f01bd01a610d8d908087131408b84fa807f010c38f803e80b722c4556403f86aa26e4038833100e21c544f1852f114e0d541e189db007e12f45fb8b4f02c201a44a389d5097a23f4498826b00b60e4c1f388e301e6138a034c11d028601a201fc3c3007e03cc099c8e3126203a61c98b4e807f24c44e2871513c623f4038812b0b06276c362852f06aa0f0c0998b75128e299c5a786010c4a2d0c4ea826b10e6208c07483e710ca0e044ab83a9007d04ce4e2812b0e2a278c1e187ad10ea38045a7412b87863052038c71b13c214bc1aa807119ea04cc25e813f025504ce4f083c3182a267438a89e30a5e0d546ac837f0b06380428488790fb604cc07e84ef096604ec471813f81e6074c675413b823e2782038c3c3182a357c4ce871513c614bc47e835513b61b1409d8d590b063804284841700e221e4112822f0fb6251c0868a3b01fa255c67e838311c504ee2978d25097a18c418280f3025504e61c988e280870d541e18cef0a5e1c5444a8d5d0e3e2d3c6af8c15008635644388d25097a337c45d8a2b09ee046c1044043878614bc1aa8d610d8a22542748e01084a21e43ed8043133a142420b81390219010e44a852f03a2010a09cc0fd026733f4095c8e3023f0e4c498410f817e04aa074c5cf0b56276a073c465002e003400a83df07c6137a06fc25103c902f638c8711017a25d201bc9711abe35843898037021d02ae060836c806f246c08f8d5f12e21c4c01b87170f961bfc0a080ab01d220f403e80a901be003420285730cca121c42f84e5031e129c35c814681bf30546b08d5f12e21c4c01b88b9023e037c49b8bc30e2e1f2c37f8141015620f409989610a3e195c4b784230246342c07388f08267223429583ff097a07bc4b483950045037e08f8d5f12e2358406f8b4e82470a2c521858e81bf1c4c01b8717184a0c3c48d80bd0dfe03a40a080ab107a01f405480df080a15cc39086651a42063c0c686d5090e031c11a40df911a2e9c42b86eb0cae0a8c17587e0808b155c36486db0b0612d4011810718d221541d283a30382202440087490f6627bc62880df0089047e4b887170ba2246a087c0bd123502ee37580ba821b160c279410b907e2e3a084c287110e0a8a080c97905063722074c141015603dc41e40e798ea25a2072c0c101860092071c51b1971036e3758046806f00dc001891a815703bc05540d787720ea44f2800112e503561e381c681a7077c3098036819f065454840b989b2300a057c66b184502ae18b82328153159c69e40a58cb20b5a04fc5671845023e08381a6810b023c000808514f9023e38880851991021e2328015041d02160008a93071224d2031c7131261017e0ca829c80a3036c64b804e808b341c637876d0d4607a4193403d8dd6023a012c6eb07e5007e65285dc800b142c5104001803e00042918025000a1c5c25e8ac712620dd41c28ba11bc200f44884005803e001400080250a4612f456381d1042204bc37c83c301a6342c0228389070e239459c83ff0f9629dc0a0822107c2) (q (ReplayFast.packedGroup 6 0x4e44ec415383b20da4148815283b305ac0ec89ae82a7066c0a983d70606061415d803108f6104c18289ae83b305040b481d910150aee0a081850062202c1a986d318fa324415d43058dda05ec6dc43038ae6159c4d7409d82822b5c15382a100fa0a1c405809d135d0c06288855701c2282c3568589162d0bee0018b24857f15a4703416584d62d9c15f40d382ca0474069889685f30d5c6808d4904810bd6131836a85e7116c231866e85e30d0418881c8824f022c09342eb8a96097a0eac001006d01160ea804480e3075403842e583aa1c9a171c1d50e99071e0ea81c685bf075439642dd83aa308216dc1d5146d0b5e0ea87e4843f075454441ed83da0722004c0090026087a16ac25303de2c046cf40bd8e3602f2049c09305e90b4e25e8c7283a307440d38a988327076c0c942358e2a08d20ffc1d503fd008e3678022828b0d440a242d18d96213a086c6c70219014e1a88052800f0d1c00342b18ace35c2069c08d01a50a7e2c88722853b16442bd427f8b2215e2136c5910a7109862c884b084bf164424a41df8b22163208fc1df023d096e2b1811e84ab148408f424b8a66047a114c56f023d082629a811e83f3120464741dd83e60712044c21901110756072871f134d0396042803680bf017c6a640a581ca0ac405241c184f20a7a0cdc28d04f1064e0f982270026096a0c1c24b1b9e08c20a2c2cd0476051452b418183920cea029c1dd00a505e60ed86d682db11ec23b844a829f16dc14e4139834e1b0a09bc27905560a3c0b38146824f046402d400b8462373c005411f96763052085c06702b9036e36082cd03ba0ec413240d584c60db2066c22504da2fec19140a98232025a027c09f009e02a437c80c1810a3582054c09f1a4a22ec28d8d0113c607540008d5e813f0d4c0428970809f146c25e8d25009e340445d8a551906046c04f89e30002357c104409f92621be46b083891ad1004626580110a5e22f41a980fd009e2714083894714fe255c01cc3c30dce24c2008c9b906a603f4027825514b627141e186d719ce18044ce8b4f1ac2305420b85090b06047c4718011013e053c01c404f8a36349445d8a2a807322f408389468023204c4ce84171ac230542c184e90d8a2d3c008884f009e043425989b901fa00e204fc52f19f900e60b9809f11fa0b4448889310702023c4ab802f0246015c00c80ef1a5d00460b988130fe6267420b84e91ac230542c186c5169e1b6c4b88a1910ea1c1c3818039072a19ec04f88fd06a60b444888a4310fe24c426e88bd19ca26e42c186db143221d46e188130faa153c2a9855b002230d445e8d27093e14bc07985610861004636d8583143221d438387ff1026202439f89a7130e154c2ad87e5186a1ed40088381126100461d38107002100e61ca83a50742251c4ab8349035200e204fc09f11c6271430388350cf61a041268509082e160c36d897114b6269c45289870152154c2ad87e5018204344028a190ee621d459087071a9e30d41ca894707420d244ab8039807204bc01040c1930e269c3f289b90a1203042cf849f186a04140cd813a818303f44d388a5036e064c3a481c1117a0d542978cfa8153271430388350cf61a0428484170b06296c2cd859d026e126c054810d0afe064c61a40a9938a14242c1859b093604dc2ce8607106a19ec3408a5b134e22944008a1910ea1c1c0cb80d5186a31d425d874f06b61d3204fc9c50c0e20d433d86810a12105c2c186db14b6269c4528987096a067c2ab81f11932336440087ff11b21c1c24f849b13fa204c37a859d032e03543a48c750fba341c3a68653061607e413f82290b621d1a03bc57d0b06320c4e24039869229fc51d83a9061e22f408a807703a600e41664077917a0f0c5a7893104de01da047c381011e255a023cb4f16323052017cc6112ae02a4017403d80260a140a08046805f25c401789e1126200f400c808f87260e444718141122100f602b8931007a004c260809f13c2132c0608395075204ec4a3808f184619d43768371052a03342b38138819b051c09c408f8982120423e889901c6137c06880ef138a140429488e3011e06f44e740c189820db43768c23113203bc09c40a98e3625c204fc01902da030412f403d8e36015c01e863f0c7a027c06686c2813f190431f805708c624c44f08019008e050403bc3911221015e18a8317003100be4b8809f00ee118c31f8179005e0dc41b486c1075a0e544a38009099625c409d812f024e30544f186c90b2212540118b35138900be4b8809f00ee2a9c4f0893100ae102401a802f0ce20a7c13c813880af192c31f8179128e2784498818313c61b6c31980090152036c2a7856d139e1bd4430886b0ffe21bc40d810b0d8206044f186c913c21b6c2808197114a261c28d852b0a5e27144ce88bd020e37f42c1810d18c60e8c277859b082e12ec02b410b93c218f431f8b8f072a380464989c481b7217c5b8810a8153118c06d86c110be138c2948a3480ef027c4b8871b00ee24c405489e1030703dc09c40a986d2060c05486c110be22642a28c2281530dac35c826080ef24c413182d311c603dc03b8b710152120461142d38726278209dc03f1179027e4b8871b0c8225c409d82d30902027a169c0f70c82060c4f08b7110be098c6dd8c23090a063c15e828312220b461c889308307) (ReplayFast.packedGroup 6 0x98c1d683ab128e01ec5b982fd01a203ac06288bd0a2202c44e280690dea192c04e8c4d054627540fb836102220ae43d58873013101a617e83d7072a000c430886d13ee06fc3d386d1063a07dc066401b810a25c449880e10006027c126812b0a222d3c2ab8d490036048c430886d10ce21ac4fb87ff0e7e1fdc40d813109a6135c4e286b307ce337c4ce83eb13aa189c10d85df00d21afc0b2894701660e440db8a430199048e36d86f50722192c0918066826f24c41c380e8817b021426580bc82130a0c03340758de201d4377408f811e0062057c0650bc2336c10a81370211019632c80ae80a30144032415d8cc2019a0a6c4b50006053438540838282020c0eb82bd0202058c141816902fa070412c885f09ca1ae417a415b896a041c58685071599054e10a8066829b33e44004017802e003400a83e08207041c07085070205052e3668d18819b033413a41478432019a0a2c71f1179050e13b829904fd01960328256827b0b540f78222827318ec0e1412d8aae1bd208fc6c9074a0b7416f8d048233016c0ef825f08b614fc169405b8116073c0d8805a808f0464023891a82331c7c49841158d821ae426184c506d62e4415782870f1e0032082c41705a213cc25d810505b5042e5a780011ad21c4c53e40fb82b222b40ad402d805a03e207ac4c1097a04b2073c1ad05d5036e2db83150d85026636d809918f9034e0d1809680a307bc0f28050816314440388ce4815308bc17d409183d208ca033c067122101b625a85030b0608b2020c11d0a3a34cc25e8195196613e421e8ae51592034c16181b30081019e389871f122a0004483406387020f5c1d48ba080a30d141d9826b05962d22025c1b90c91011e031804a8063011c293834b008e0474531803100a22bdc021828080a3011c1a5806d159207bc53081948063011c1a5806d00ce0d8c0a68051016200c413e809111762e0a048c05100ce011c0d2809101522bdc261870f04bd02a6028806701620d2c023806d06c6053401888bb04f901b60288047023a0d2c19981af0285019e0288047023a0d2c0ae88b100da019c0a18ac9047607bc073809681230144023811d069609540488143159208ec0f780db112e025c05480e7836606545c140db80ce047c0ae4091808e0954028811d069622c40d7811f0666225a028c0470696149c66f811d06962b9412186c1032a2bda025c0011269011e02387131389011e00389690002272201fc06116fd001e003803f0e3e2672003c04702720d2c03680070c5e339c52085370332191a01fc34b007e047452b8145059a03d201fc04b022a011c38f803f0436084c00c403f809600fc38f81390e2a0914297850101fa011c0fb805113aa26e420b8b551af63622028c03f009604641658209008e07dc09c84c913820fac2d586031252173c41487fb15da236c0ab871b12a100fe0258119084e011c0fb81390696014401f80db059a04f411d8d0104f605244e289d509e226e2028c04704e2223a01fc12b0e3e011c1a5815f006203440258119059604540fb81391a021c540858269147600fc079871b00a2272404889bc80a301442c189c4807f0d2c02380310096045407d84cb0e36039c56c8395007d039e144829904ee0a74073410b86962a04516810b01f501460a389c500a226e2025c34b14ae0b340a2815d0a020514297804b04110516023834b04ce019c13583408097295c166834b02aa1c7c02380310e2a0d2c531810b028a089402589b8828b0cfc18980fa809703441a58a63027205144e4804b05f227620a2c139008e00c408588e30ab2091406889c5082e160c64c410b81d6006207ac52702b902a6036824b02b9011e1e18d6102560f0c5a781390296054c11b823b01520514166810b1aae1b2c06883c30e3e03d469f8503096a011c0b787f282170d2c08e810b02c902a6166834b00a602a40ac415386960b24139806704d60514132414b8696052c13583d100ce05820a5c34b02a604640a582cb02c31b4413e415395be05161a5815302c209cc13e8145066a1b440ae403380660ada0b0c2ef12620bbc18783c312ae0df452141538e3e0c4c18881f4827309241288249069604e40338271048e08820a3c92d13ae0e044aa4139924a078209bc4c10501042607a84e280af1b040b080568147028c0e3859c8187155c3f988131632028c2ce8177038d001639b80048157030c05540a38146167206ec06d0a5a057a051c0a30b3502661ca826316861c1419180990c6a0ad45d840d5868a07bc6d040758de20e041c987ef12b601d447340b7840a0374588409d85c2189c1a98219054209d40e6820e810705fc0804075828201d422e84630106202c03e81090cae278a03ac075026e02740b180b7135e1bb40b5814700f601f415680d4816f050403f818b02d2059c40580310f9e009c153828308f202dc04b409d80ea06ac08081a1057a05f40b58283135e0b1c4f1407580ea12044d782bf013a19844f140cd819a09f204ec71f05e501d603a8c4d04c6027417489e280eb07640808303137a153c0a081f70336054c1ca8263075a0ea403d894b054606141ae836101a200c449a880b01d6031405f88c116221e743d289f70ff617644e48139135e08a423b825f016e2c7c4d0807515ce08644ec41398a9e096c29f84f909fe148c11e89a115ce))) (q (q (ReplayFast.packedGroup 6 0x4360b38176820b05f40bb410382d205da07ec6f904bd03ee37c868a81eb381408240778ab601da079c523032503b6367815a81cf000c0814031806204f2038c50700e1036e0f4816e815f054c0574005800a0632069c6ed0a8d012e375804a80a30d14028403d862a00f2032c15d00c900ae38a802a806300c412984e91b3d03360a38b0a818705644ea40a982b22292053c159130d012e03f804a814736ec0bb408d831e05da03bc47108d2218a03ac607133901ce2b3817680cf26ec47f89c7117e2524070820110aa3254588406386760cf410680d280bb056445e404982b2251a021c4bd0a3236a2015c07502b20004015804312e2011c38d89e100c60e44000815912e203a40bb81d306aa012404b80d107ae0eac3738ba080930564000897101d21c6c4f08c150aae1b6c00188a5130e04dc097819100ba140429b8527133a27140ff8583102a21cc024405d82b200044b880e902ee1c6c4f08c150aae074c1aa811300ce03f408d89c50b06140c0a6808f07d601744ce4067800205644b881d306aa22c4047406380ea00040ac8971008e03a40bb81d306aa018c0bd8075008e018c045808d000205644b880e902ee1c6c4f081d306aa0e540398c4302b2019a039c07500023054015804302b225c4023871b114a261c09b85370a4e26744e281ff10e637f2033c08f02c203ac0988ba080c7056400089710e36015e1c889e08093370c0514043808609041aa82090a4e14dc280802b099601d40008159025e011c34988a5133a27544e280e90306105c2c1819f0ffe286440988750e36278436d85571b86065c051404380ae010c1aa815914822752021c0750002305403a8001006e0d5401581590996010c0c189d48087065403a802b0092018c021835502b21b6c0008137000a27540b9804701fa046c08e80e9128e05dc05487ab13fa04b4325808f0722006c03e80d10071018e362855702b21b6c2658001025e315c4ce8137114a271430384b50b06105c41a8cbf03e21a043ff8813032e030a02dc15913c1015e0ea8074805700ac024c07500022d3a015c159005614bc4dc402b80ea00ac020c001182900ae03a80011a7e1bc40ac829f025e010409d8395009200ac0b08ba08057056402383910342015c01580e7072600940bb81171b76308a024c3950b7e1bc40ac829f03420d5403a81190092251c1cf8ba10057011c0ac835507220e4c0bb81d300560ac42b983d7184601fc066404982b204dc2df8dd7133a1bc414f81a100e60d5403a8a2d03d606740238d9f138a01dc024881502f20e4c1c081771742074c06240498a1216740db812700c60e4406840418de2056414f81a1009212f41aa8159025e01d409d89d504622fdc3ef86c5008206544a38c8300860e7c02d80191742097c37680da80931bc40ac829f034201cc1aa8075034604dc4c388a513aa08c4024817701da10241fe899d0a12105c033810d01fa029c07d40ed846205640768a41133903b60ac88a5130e04dc2c1850900ce0b4425987df09c6029e076808f008d019e30388350cf61a0420b85090d8e160c36d8801100a1ffc50c8773102621d4590859d0b36065c24d82db097605d43a7404986aa08c40ac80f303a633f40af80fd009200ac2b98567184616d402380a70722019a053c13707ce0ff44ce86070a12105c59e810c805703cc01584e680e7153c0cd802b0aba05da015c35501e6074c67e815f09c229340158a2d088201cc04580ad014e03d40c3815715a9068e0008d5883430564002419b8a9e157427380f302ed06060ac813682ff04046c9417b80220f5a0bcc9fd1046080c3288cf082ef0564471417389f613f4261805b04bd05be0d38231046a04e4107416586aa14dc0bc416387860bf42224075821601d402341618702011a0acc15900021c7c01b4159808e1c4c38f8c188283004c1898180826f001447e41118c4a2b42057c1110bb9019e057806680cb01940334115822a019a049c28b012502960528066807b00f4033400985160022044c08900cd04ce0bd8066804b0094033413196e6019a091c78f00cd04464ff8066820306ec03340dd91f6019a068c2ab00cd033613c806681932e1403340c584de019a059cb8100cd01ee03d806680f301e403340b1852a019a04fc29b00cd027614b806681330a340334083851e019a040c2d900cd01fe143806680fb01f40334069850a019a030c2e100cd014e1528066809f0a8c033404580fe019a01fc66b00cd00e6153806680370874033401185ce019a002c011000a37da008c00512e200046b440058786001401f8132800b00144984007938a01144a34005826e238c00283c300d22d3c00d808e800b0f0c04f8cef009e271401c8ba1000a251c4988b4f1a9204ac003802307260e5447183910786019c521808307ad001e49883c3007e03a4471400580722e8467781a911c6001c45e804f138a027c673899d0a1a00441e181730192105c5a78d490256157408681bd0009013e04f8cdf009d00fe1e18b4f1262018403488bd07022e841c8809f0786019c521814110fe006413180f1007e1b440294061917a001c0e9809f19de04ec079852f01ba0e54029815902be013c4bd898900c20202034c3c3169e0e441e18a4300ce1c544f18b4f0db604ac2ab8003013e261c4528381174205a408083d700c6) (ReplayFast.packedGroup 6 0x6e06083490dae03a41d480a30166005c11a401581820212005c0e500160054095400b818200bc074816506aa1b5c0058dcf046a036c22e810900be103200ac0e51a9202dc00e80a900ba016c072804701c21b6c1c08ba1002a006c05d8d9d018500560608015011e00fc02282770122013c081847b025900760238159005e009400e8035072237d4033401d8152109c072835300fe051406080e506a61b5c280824d008e000c07480e1072222a44a489c701aa31ec03c807115ea007452383a30aaa0c740f3809501bd02a60ac802f1371021605d80db08721b5a012c0e5008e03040ac80e900a6018c00a8ba1004a00d402e83810109009606080e906a6033403081070dae10fc13e4015818203a400a8317062a0aa41f080b0802b03a4054802501a60052054c0c101d202a437586ed015e005c15480b1819a089a054c0b1055d018e02c801b00c50036041800c81470c3c1d480a2811f00bc074808e8023004413180e6811f041404740498dda044c06480490261029e075827e80a700fc05c404b8096014a01ac03501d2076c05a403581d2076c0f9824f018900be072871b01ca00bc060815901d20d2416086d71a92036c0e1823501f6118c31d8109014e00d415b80a8805f00bc05bc05b01130e4402340859292314c4e3402f8112016c042804702b20e0401740898182011c07480f1018602240488105049e09646cf8115192602dc0884115862e04465d0838100b5042e089812c81f703a40e281c3041a191407d4001829e0002084c1390001008e0888000803b008c00e40df8046037a066c0cd0001036e06d80008087010c000401b80360002083c14700010226044800080cb019400040af815e0002082c15300010246048800081e7045400040f183a20002052c0a5000103ae0fc80008017002c00040e9834e000206bc1330001031610880008187083c00040c183d2000205dc20b000102e610b8000816f02ec00040a998ee0002053c0b90001007e00f8000809b01340004097847e000201dc03b0001023e4c880008107048c000407f97ee0002031c5df0001017e10d800080b31004000403f807e0002029c5e3000101462da800080970fe4000404187fa000201ec629000100de31280008063000402883450061008e2df80018182075438d804700020e4c02d400181820754053871b0002016a00cc34901ae0c3c0204001804600dc0c08001008e0e045d083c300be0934097814b007a0ea4187804f069204040104001800236d4011804707022e841e18019007b0564017401982960ea4059804f02b228ec01e81fd003101061eb811b00c5008e0c0805b00be012c02383c3088a02a41c08ba102b2014c0a580c3040e00dc1c083c302b200bc027822f05fa1814097803d0046271428d813d0275008e0a5807f0dd60104060802301060e5433c8dbf06d5012e023803700be052c1e18159088a02a41c08ba1005e013c025805381ee03bc047404b809600f2027c11d02360344131809702120414027403d82b2052c01e80590285012e0ac824d025e052c0dc807f009619e404189c50a3612f407984e30292014a041c04101821b6c061850b0046041c631887b0f4e1cfc3d980b71a6a370408f403d82960554093808d0a56040c03e8125059e00f4272405f800236d2024c07b04c500de015805c8003042c06080010082052c06186db0aae06040ac8037008e000c10380830702144407082f702420c045d082b9014e02a40ad864d0f562054439805f1b86160c2c089c505ae0b942d081b7015a01241a4830f07520402056c2dd04560542041c04701820004074805d0182132c000803702320d540a5804702b2010437883811742020c0628263015a03c4075808e82b7010406086db0186193c1f78c4e81cf039c0684157821a04b2020c041018100f635c84bf0079014e092805282ab260c058808d09ce049c03e8103055100ce6438033197104de2a080d9826e13da02fc5110aae1b6c09082b90ec22054439805f01b102d611c80b503ba0b1407d414b808e0e44085401981ee03bc00c4105820a0da20a1c073184504f629585ab097a052c12e8821179500e608e803880af056402b401380262fe209ac04502590326098836d090601f4156827e815b01ec0148131015a057c0aa8527131100a603d808d0262044c081827f019200a409a408382320f5c068810d06d201a40418131025a03c40758142826b01a40a140ed80c20d141eb40e7821a055a05ac63d0c7608e2058c3150279026e089815b025a098c058836880f303840388c5480b3045c022808c8073046c04b402980f2120423b80290071007608382fb0f622b4c3d589ef13d60bf44cf89d7193a2c4409a81f7003a026c532805913761d0c25a8adb08de02d206fc0e1096a041c0768b5501ce202453d87a70f660fd458883270f8e0acc3bc80de81ab0bfc17e895901aa25220adc07b0259055e096808306d104e60f481390121053620b850d086501ae223844300d6098209ec069007a044c1b8413b832a295209bc4fb036203f2088c01b022100960818024826306140bb412d831605da093c18902ed04760e5817680f701ec0bb407d80fa05da078c0f102ed03de07b81768237075c0bb411983a605da075c0eb02ed03be0778176808b01140bb41178ae605da089c16b02ed)) (q (ReplayFast.packedGroup 5 0x1c0018349061e0ea40518065009e040400540038012011c05e805b0db606040ac8001133a01540708987114a000c4a38163045e04fc64e820503f603fc394821f05ba1a045d280ac800f2ebc6338006800b1c6c002400b80120ea40104005801200040ca80050692002c02381590786060445e899d138a01d400484170b0614540c0805502b2261c452831f0006016c41a86db0d0219ec006875f0faa2c840a6807701ea286443a8a8b019e0e04171400d8012105c2c187ff105a21bc0f184f316c22a2a005cc83097a146c69280d9026e15240198096800b00240ac8001032a001425e851b026e294a003c49f001d000638d805b008e0e4c01b8a490256352402d808900b6011c000811b001a001c1a4801b04d600240108420800f002c003800d87aa01fa000c009001600dc0c0824d00020d2403f800d075209ac1d883b300f600440098bdd03920cfc35f831300c603e2008c009026202342a280c702e2032c05381ed067d0036004834900fe0f5c0408141001a0044098801301f207246718022802300241eb808102fe031c178400d813a027c01d40018016000400383cf00fd0006023818107022e8412680250012002c01b8015033200440008b6304fe150c35f80630559000600580370002029400b800d01f203740818134802f006437680aa800300a4093808d0206044c03e8001015e01bc1494015801600dc0798027002a007400b84f90a7e09fc07e816d0106022c0374017806e056400f401586d201a4079801509f2005c27d40279446043408980fd09f1005e01380a5005a005c07e804502ad00b604d854b0a92035c1b64027824e0234081807d07c100960058523000d00460688011021a00741b4810f013206d429f80a6800f05646da805d114a261c003401f817e332c07c808b00b2009c0418261089500760988049008a09fa00ac12d024e01f4050400b806e0564020852b0016013400a806a8017002402080370332038c021811700e603dc077800b015e0f8200dc03d00c2041c1a2827505da08ec135803901d90066089810b005a049a00ac107007a00fc025400b8d6e1afc02880868013039438d800900b60e4c02340098016030401780e901ca0d2436b8009002a373c0e1823508ba18ec00f4015808e015c00480e50016011c02d80c1025600bc1a486d704da108406083490dae03a41d480b314fe13d411a400981ca002c0188349008e059403f8015003600241c8801906fa2e8200cc00b00620d240ac8a7f0032024c094401b81ca002c1a4801503ee01fc0b280c10256352402380e900a602a400d8ba105fe0e0437088bf138e0384036879d0639) (ReplayFast.packedGroup 1 0xe51a9200ac0958005008e056400081a11b6a060445e899d0a22038405e805b07260e041c885571742))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h56 h58 h64 h90 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,Z875,Z1754,Z2647⟩,⟨⟨(R Z296 u69 69),(R Z3903 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1047 u5 5),(R u101 Z1939 101),Z2824⟩,⟨⟨Z497,Z3998,Z497,Z497⟩,(R u57 Z1244 57),Z2223,Z3231⟩,⟨⟨Z685,Z4090,Z685,Z685⟩,(R u30 Z1507 30),Z2385,Z3508⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z914 u90 90),Z1813,Z2685⟩,⟨⟨(R u7 Z342 7),Z3928,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1124 u94 94),(R Z2034 u56 56),(R u57 Z2919 57)⟩,⟨⟨Z532,(R Z4022 u90 90),Z532,Z532⟩,(R Z1362 u28 28),Z2256,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u71 Z733 71),Z4113,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1569,(R Z2461 u64 64),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3816,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z956,Z1860,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z418 65),Z3959,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1171 71),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨Z575,Z4042,Z575,Z575⟩,(R Z1392 u123 123),(R u101 Z2307 101),Z3351⟩,⟨⟨Z776,Z4141,Z776,Z776⟩,Z1604,Z2548,Z3618⟩⟩,⟨⟨⟨Z181,Z3873,Z181,Z181⟩,(R Z994 u28 28),(R u101 Z1899 101),Z2792⟩,⟨⟨Z456,Z3975,Z456,Z456⟩,Z1219,(R Z2166 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R Z620 u5 5),Z4067,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1488,Z2354,Z3433⟩,⟨⟨Z808,(R Z4163 u56 56),Z808,Z808⟩,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,Z1758,Z2663⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3908,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),Z2853⟩,⟨⟨Z509,Z4008,Z509,Z509⟩,(R u57 Z1251 57),Z2228,(R Z3235 u64 64)⟩,⟨⟨(R Z701 u94 94),(R Z4096 u56 56),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1513 30),Z2415,Z3514⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,Z1819,Z2689⟩,⟨⟨(R u71 Z362 71),Z3935,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1129,Z2055,(R u57 Z2923 57)⟩,⟨⟨Z541,(R Z4026 u90 90),Z541,Z541⟩,(R Z1366 u28 28),(R u124 Z2261 124),Z3319⟩,⟨⟨(R u71 Z742 71),(R Z4125 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1580,Z2488,Z3572⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,Z966,Z1869,Z2748⟩,⟨⟨(R u65 Z428 65),Z3963,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1177,Z2112,(R u57 Z3012 57)⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,(R u124 Z1427 124),(R u101 Z2316 101),Z3384⟩,⟨⟨Z785,Z4146,Z785,Z785⟩,(R u30 Z1620 30),Z2560,Z3633⟩⟩,⟨⟨⟨Z185,Z3877,Z185,Z185⟩,Z1000,(R u37 Z1906 37),Z2797⟩,⟨⟨Z465,Z3980,Z465,Z465⟩,Z1223,Z2170,(R u121 Z3144 121)⟩,⟨⟨Z631,Z4071,Z631,Z631⟩,(R Z1494 u94 94),Z2365,Z3439⟩,⟨(R u1 Z827 1),Z1723,Z2615,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,Z1762,Z2676⟩,⟨⟨(R u71 Z328 71),Z3915,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1108,(R u101 (R u71 Z1988 71) 101),(R u128 Z2887 128)⟩,⟨⟨Z519,(R Z4013 u56 56),Z519,Z519⟩,(R u121 Z1276 121),Z2236,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z705,Z4102,Z705,Z705⟩,(R u30 Z1518 30),Z2435,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,Z940,Z1840,Z2696⟩,⟨⟨(R u71 Z368 71),Z3939,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),Z2061,(R u57 Z2927 57)⟩,⟨⟨Z547,(R (R Z4030 u56 56) u90 90),Z547,Z547⟩,Z1375,(R u124 Z2266 124),Z3325⟩,⟨⟨(R u71 Z749 71),Z4132,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1584,(R u57 Z2503 57),Z3578⟩⟩,⟨⟨⟨Z159,Z3833,Z159,Z159⟩,Z973,(R u37 Z1875 37),Z2771⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,Z1199,(R Z2138 u58 58),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z590,Z4057,Z590,Z590⟩,Z1437,Z2330,Z3390⟩,⟨⟨Z795,Z4151,Z795,Z795⟩,(R u128 Z1641 128),(R Z2566 u58 58),Z3649⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,Z1012,(R u37 Z1911 37),Z2801⟩,⟨⟨Z477,Z3984,Z477,Z477⟩,Z1227,Z2194,Z3158⟩,⟨⟨(R Z651 u69 69),(R Z4075 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1498 u94 94),Z2372,Z3477⟩,⟨(R u65 Z849 65),Z1732,Z2630,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3761,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,Z1787,(R u124 Z2681 124)⟩,⟨⟨Z334,Z3922,Z334,Z334⟩,Z1115,Z2011,(R u128 Z2902 128)⟩,⟨⟨Z525,(R Z4018 u90 90),Z525,Z525⟩,(R u30 Z1293 30),Z2251,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u7 Z716 7),Z4107,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1560,Z2450,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3794,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,Z1846,Z2722⟩,⟨⟨Z387,Z3945,Z387,Z387⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨(R Z571 u28 28),Z4036,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1388,Z2271,Z3335⟩,⟨⟨Z765,(R Z4136 u56 56),Z765,Z765⟩,Z1592,(R u121 Z2525 121),Z3613⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,Z982,(R u101 Z1890 101),Z2786⟩,⟨⟨Z452,Z3971,Z452,Z452⟩,Z1210,Z2145,Z3105⟩,⟨⟨Z595,Z4063,Z595,Z595⟩,(R Z1441 u90 90),Z2342,Z3425⟩,⟨⟨Z799,Z4157,Z799,Z799⟩,(R u37 (R u1 Z1666 1) 37),Z2580,Z3654⟩⟩,⟨⟨⟨Z285,Z3885,Z285,Z285⟩,Z1020,(R u101 Z1934 101),Z2806⟩,⟨⟨(R Z490 u90 90),Z3992,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1233,(R Z2219 u123 123),Z3211⟩,⟨⟨(R u30 Z671 30),Z4085,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1503 30),Z2376,Z3498⟩,⟨Z865,Z1750,(R Z2642 u123 123),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,Z877,Z1755,Z2650⟩,⟨⟨(R u7 Z304 7),(R Z3904 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R u101 Z1940 101),(R Z2829 u56 56)⟩,⟨⟨Z499,(R Z3999 u90 90),Z499,Z499⟩,(R u57 Z1245 57),Z2224,(R Z3232 u64 64)⟩,⟨⟨Z696,Z4092,Z696,Z696⟩,(R u30 Z1510 30),Z2388,Z3509⟩⟩,⟨⟨⟨Z61,Z3776,Z61,Z61⟩,(R Z915 u90 90),Z1814,Z2686⟩,⟨⟨(R u7 Z343 7),Z3930,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1126 u94 94),Z2048,(R u57 Z2920 57)⟩,⟨⟨Z535,(R Z4023 u90 90),Z535,Z535⟩,(R Z1363 u28 28),(R u124 Z2257 124),(R u128 Z3314 128)⟩,⟨⟨(R u71 Z736 71),Z4116,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1571,(R u128 Z2469 128),Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,Z1865,(R u101 Z2738 101)⟩,⟨⟨(R u65 Z421 65),Z3960,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1172 71),(R u121 Z2102 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z576,Z4043,Z576,Z576⟩,(R Z1393 u123 123),(R u101 Z2310 101),Z3352⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,Z1606,Z2551,Z3619⟩⟩,⟨⟨⟨Z182,Z3874,Z182,Z182⟩,(R Z995 u28 28),(R u101 Z1901 101),Z2794⟩,⟨⟨Z459,(R Z3976 u56 56),Z459,Z459⟩,Z1220,(R Z2167 u122 122),(R u121 Z3136 121)⟩,⟨⟨(R Z624 u5 5),Z4068,(R Z624 u5 5),(R Z624 u5 5)⟩,Z1489,Z2359,Z3434⟩,⟨⟨Z809,(R Z4164 u56 56),Z809,Z809⟩,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,Z1759,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u71 Z320 71),Z3909,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u37 (R u7 Z1971 7) 37),Z2856⟩,⟨⟨Z512,Z4009,Z512,Z512⟩,(R u57 Z1253 57),Z2230,(R Z3236 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4099,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1514 30),Z2432,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,Z1822,(R u124 Z2690 124)⟩,⟨⟨(R u71 Z365 71),Z3936,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),Z2056,(R u57 Z2924 57)⟩,⟨⟨Z543,(R Z4027 u90 90),Z543,Z543⟩,Z1369,(R u124 Z2263 124),Z3321⟩,⟨⟨(R u71 Z745 71),Z4128,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1581,(R u57 Z2490 57),Z3574⟩⟩,⟨⟨⟨Z155,Z3824,Z155,Z155⟩,Z969,Z1870,Z2753⟩,⟨⟨(R u65 Z430 65),Z3964,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1182,Z2117,(R u57 Z3013 57)⟩,⟨⟨Z581,Z4049,Z581,Z581⟩,Z1428,(R u101 Z2317 101),Z3385⟩,⟨⟨Z787,Z4147,Z787,Z787⟩,(R (R Z1631 u28 28) u64 64),(R Z2562 u58 58),Z3635⟩⟩,⟨⟨⟨Z186,Z3878,Z186,Z186⟩,Z1001,(R u37 Z1907 37),Z2798⟩,⟨⟨Z467,(R Z3981 u90 90),Z467,Z467⟩,Z1224,Z2185,(R u121 Z3149 121)⟩,⟨⟨Z635,Z4072,Z635,Z635⟩,(R Z1495 u94 94),Z2367,Z3443⟩,⟨Z833,Z1726,Z2616,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,Z1763,Z2677⟩,⟨⟨(R u71 Z330 71),Z3916,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1109,(R u101 (R u71 Z1997 71) 101),(R u128 Z2894 128)⟩,⟨⟨Z520,Z4015,Z520,Z520⟩,(R u121 Z1277 121),Z2238,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u7 Z710 7),Z4103,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1519 30),Z2437,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,Z943,Z1842,Z2700⟩,⟨⟨(R u71 Z369 71),Z3940,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1146 7),Z2064,(R u57 Z2928 57)⟩,⟨⟨Z548,(R Z4032 u90 90),Z548,Z548⟩,Z1378,Z2267,Z3327⟩,⟨⟨(R u71 Z751 71),Z4133,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1585,(R u121 Z2516 121),Z3579⟩⟩,⟨⟨⟨Z160,Z3835,Z160,Z160⟩,Z974,(R u37 Z1876 37),(R Z2776 u56 56)⟩,⟨⟨Z443,Z3968,Z443,Z443⟩,(R Z1205 u56 56),(R Z2140 u58 58),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z591,Z4058,Z591,Z591⟩,(R u124 Z1438 124),Z2332,Z3415⟩,⟨⟨Z796,Z4153,Z796,Z796⟩,(R u128 Z1642 128),(R Z2567 u58 58),Z3651⟩⟩,⟨⟨⟨Z190,Z3882,Z190,Z190⟩,Z1017,(R u37 Z1915 37),Z2802⟩,⟨⟨Z479,Z3987,Z479,Z479⟩,Z1229,Z2195,(R u30 Z3178 30)⟩,⟨⟨Z652,Z4077,Z652,Z652⟩,Z1499,Z2373,Z3479⟩,⟨(R u65 Z856 65),Z1734,Z2632,Z3707⟩⟩⟩,⟨⟨⟨⟨Z35,Z3762,Z35,Z35⟩,Z906,Z1788,(R u124 Z2682 124)⟩,⟨⟨(R u7 Z339 7),Z3923,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1118,Z2022,(R u128 Z2903 128)⟩,⟨⟨Z526,(R Z4019 u90 90),Z526,Z526⟩,(R u30 Z1305 30),(R u124 Z2252 124),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u7 Z722 7),Z4109,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1562,(R Z2456 u64 64),Z3559⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z948,Z1850,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z389 1),Z3955,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨⟨(R Z572 u28 28),Z4037,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1389 u123 123),Z2276,Z3337⟩,⟨⟨Z768,Z4138,Z768,Z768⟩,Z1594,(R u121 Z2529 121),Z3614⟩⟩,⟨⟨⟨Z178,Z3861,Z178,Z178⟩,Z989,(R u101 Z1891 101),Z2788⟩,⟨⟨Z453,Z3972,Z453,Z453⟩,Z1212,Z2148,(R u57 Z3106 57)⟩,⟨⟨Z596,Z4064,Z596,Z596⟩,(R u30 Z1450 30),Z2343,Z3427⟩,⟨⟨Z800,(R Z4158 u56 56),Z800,Z800⟩,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3656⟩⟩,⟨⟨⟨Z287,Z3886,Z287,Z287⟩,Z1021,(R u101 Z1936 101),Z2817⟩,⟨⟨(R Z491 u90 90),Z3994,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1235,(R Z2220 u123 123),Z3225⟩,⟨⟨Z679,Z4086,Z679,Z679⟩,(R u30 Z1504 30),Z2379,Z3500⟩,⟨Z866,Z1751,(R Z2644 u123 123),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z878,Z1756,Z2651⟩,⟨⟨(R u7 Z305 7),Z3905,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1054,(R u101 Z1941 101),Z2833⟩,⟨⟨Z500,Z4001,Z500,Z500⟩,(R u57 Z1248 57),Z2225,(R Z3233 u64 64)⟩,⟨⟨(R Z699 u94 94),Z4094,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1511 30),Z2392,Z3510⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,Z917,Z1817,(R u124 Z2687 124)⟩,⟨⟨(R u7 Z344 7),(R Z3931 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1127 u94 94),Z2049,(R u57 Z2921 57)⟩,⟨⟨Z538,(R Z4024 u90 90),Z538,Z538⟩,(R Z1364 u28 28),Z2258,Z3317⟩,⟨⟨(R u71 Z739 71),Z4118,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1572,(R u128 Z2481 128),Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,Z1866,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z422 65),Z3961,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1174 71),(R u121 Z2106 121),(R u57 Z3010 57)⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,Z1425,(R u101 Z2311 101),Z3359⟩,⟨⟨Z778,(R Z4143 u56 56),Z778,Z778⟩,(R u30 Z1608 30),Z2553,Z3620⟩⟩,⟨⟨⟨Z183,Z3875,Z183,Z183⟩,(R Z996 u28 28),(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨Z460,Z3978,Z460,Z460⟩,Z1221,(R Z2168 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z626,Z4069,Z626,Z626⟩,Z1490,Z2361,Z3436⟩,⟨⟨Z811,Z4167,Z811,Z811⟩,(R u101 (R u65 Z1704 65) 101),Z2594,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,Z884,Z1760,Z2674⟩,⟨⟨(R u71 Z321 71),Z3910,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1103,(R u37 (R u7 Z1973 7) 37),Z2857⟩,⟨⟨Z514,Z4011,Z514,Z514⟩,Z1256,Z2232,(R u128 Z3246 128)⟩,⟨⟨(R Z703 u94 94),Z4100,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1515 30),Z2433,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,Z1831,(R u124 Z2691 124)⟩,⟨⟨(R u71 Z366 71),Z3937,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),Z2058,(R u57 Z2925 57)⟩,⟨⟨Z545,(R Z4028 u90 90),Z545,Z545⟩,Z1372,Z2264,Z3322⟩,⟨⟨(R u71 Z746 71),Z4129,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1582,(R u57 Z2493 57),Z3575⟩⟩,⟨⟨⟨Z156,Z3825,Z156,Z156⟩,Z970,(R u37 Z1873 37),Z2758⟩,⟨⟨(R u65 Z431 65),Z3965,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1187,Z2126,(R u57 Z3014 57)⟩,⟨⟨Z583,Z4050,Z583,Z583⟩,(R u124 Z1429 124),Z2325,Z3386⟩,⟨⟨Z788,Z4148,Z788,Z788⟩,Z1638,(R Z2563 u58 58),Z3644⟩⟩,⟨⟨⟨Z187,Z3879,Z187,Z187⟩,Z1004,(R u37 Z1908 37),Z2799⟩,⟨⟨Z470,Z3982,Z470,Z470⟩,Z1225,Z2191,(R u121 Z3150 121)⟩,⟨⟨Z644,Z4073,Z644,Z644⟩,(R Z1496 u94 94),Z2368,Z3460⟩,⟨(R u65 Z840 65),Z1728,Z2618,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,Z897,Z1765,(R u124 Z2678 124)⟩,⟨⟨(R u71 Z331 71),Z3920,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1112,(R u101 (R u71 Z1999 71) 101),(R u128 Z2896 128)⟩,⟨⟨Z522,Z4016,Z522,Z522⟩,(R u121 Z1279 121),Z2241,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u7 Z713 7),Z4105,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,Z2439,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3791,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,Z1843,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),(R Z3942 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1148 7),(R u57 Z2067 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z569 u28 28),(R Z4033 u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1381,(R u124 Z2268 124),Z3328⟩,⟨⟨Z754,Z4134,Z754,Z754⟩,Z1590,(R u121 Z2519 121),Z3608⟩⟩,⟨⟨⟨Z161,Z3839,Z161,Z161⟩,Z976,(R u37 Z1885 37),Z2780⟩,⟨⟨Z444,Z3969,Z444,Z444⟩,(R Z1206 u56 56),(R Z2141 u58 58),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z593,Z4059,Z593,Z593⟩,(R u124 Z1439 124),Z2340,Z3417⟩,⟨⟨Z797,(R Z4154 u56 56),Z797,Z797⟩,(R u128 Z1651 128),Z2570,Z3652⟩⟩,⟨⟨⟨Z191,Z3883,Z191,Z191⟩,Z1018,(R u101 Z1932 101),Z2803⟩,⟨⟨Z481,Z3990,Z481,Z481⟩,Z1231,Z2205,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u30 Z655 30),Z4078,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u30 Z1501 30),Z2374,Z3486⟩,⟨Z859,Z1735,Z2639,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,Z1791,Z2683⟩,⟨⟨(R u7 Z340 7),Z3924,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1121,Z2026,(R u128 Z2905 128)⟩,⟨⟨Z529,(R Z4020 u90 90),Z529,Z529⟩,(R (R Z1312 u28 28) u58 58),Z2253,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u7 Z723 7),(R Z4110 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1563,(R Z2458 u64 64),Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,Z1853,(R u101 Z2732 101)⟩,⟨⟨(R u1 Z401 1),(R Z3956 u56 56),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1167 71),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨Z573,Z4038,Z573,Z573⟩,(R Z1390 u123 123),Z2299,Z3338⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,Z1595,(R u121 Z2532 121),Z3615⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,(R Z991 u28 28),(R u101 Z1892 101),Z2790⟩,⟨⟨Z454,Z3973,Z454,Z454⟩,Z1213,Z2152,(R u57 Z3116 57)⟩,⟨⟨Z597,Z4065,Z597,Z597⟩,Z1484,Z2345,Z3430⟩,⟨⟨Z801,Z4160,Z801,Z801⟩,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3658⟩⟩,⟨⟨⟨Z290,Z3897,Z290,Z290⟩,Z1022,(R u101 Z1937 101),Z2819⟩,⟨⟨Z493,(R Z3995 u56 56),Z493,Z493⟩,(R u57 Z1239 57),(R Z2221 u123 123),Z3226⟩,⟨⟨Z680,Z4087,Z680,Z680⟩,(R u30 Z1505 30),Z2382,Z3501⟩,⟨Z868,Z1752,(R Z2645 u123 123),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,Z879,Z1757,Z2657⟩,⟨⟨(R u7 Z314 7),Z3906,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,Z1957,Z2843⟩,⟨⟨Z503,Z4002,Z503,Z503⟩,(R u57 Z1250 57),Z2227,(R Z3234 u64 64)⟩,⟨⟨Z700,(R Z4095 u56 56),Z700,Z700⟩,(R u30 Z1512 30),Z2409,Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,Z1818,(R u124 Z2688 124)⟩,⟨⟨(R u71 Z361 71),(R Z3932 u56 56),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1128 u94 94),Z2053,(R u57 Z2922 57)⟩,⟨⟨Z540,(R Z4025 u90 90),Z540,Z540⟩,(R Z1365 u28 28),(R u124 Z2259 124),Z3318⟩,⟨⟨(R u71 Z740 71),(R Z4124 u56 56),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1574,Z2483,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,Z1868,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z424 65),(R Z3962 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1175 71),(R u121 Z2109 121),(R u57 Z3011 57)⟩,⟨⟨Z578,(R Z4046 u56 56),Z578,Z578⟩,Z1426,(R u101 Z2313 101),Z3382⟩,⟨⟨Z779,Z4145,Z779,Z779⟩,(R u30 Z1609 30),Z2554,Z3632⟩⟩,⟨⟨⟨Z184,Z3876,Z184,Z184⟩,Z999,Z1905,Z2796⟩,⟨⟨Z461,Z3979,Z461,Z461⟩,Z1222,(R Z2169 u122 122),(R u121 Z3142 121)⟩,⟨⟨Z628,Z4070,Z628,Z628⟩,Z1493,Z2362,Z3437⟩,⟨(R u1 Z814 1),Z1712,Z2606,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,Z887,Z1761,(R u124 Z2675 124)⟩,⟨⟨(R u71 Z327 71),Z3914,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1105,(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨Z515,Z4012,Z515,Z515⟩,(R u121 Z1274 121),Z2234,(R u128 Z3247 128)⟩,⟨⟨(R Z704 u94 94),Z4101,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1516 30),Z2434,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,Z1839,(R u124 Z2693 124)⟩,⟨⟨(R u71 Z367 71),Z3938,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1139 7),Z2059,(R u57 Z2926 57)⟩,⟨⟨Z546,(R Z4029 u90 90),Z546,Z546⟩,Z1373,(R u124 Z2265 124),Z3323⟩,⟨⟨(R u71 Z748 71),Z4131,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1583,(R u57 Z2497 57),Z3577⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,Z971,(R u37 Z1874 37),Z2770⟩,⟨⟨Z436,Z3966,Z436,Z436⟩,Z1193,Z2132,(R u57 Z3015 57)⟩,⟨⟨Z586,Z4052,Z586,Z586⟩,(R u124 Z1430 124),Z2329,Z3388⟩,⟨⟨Z790,(R Z4149 u56 56),Z790,Z790⟩,(R u128 Z1639 128),(R Z2565 u58 58),Z3645⟩⟩,⟨⟨⟨Z188,Z3880,Z188,Z188⟩,Z1006,(R u37 Z1910 37),Z2800⟩,⟨⟨Z473,Z3983,Z473,Z473⟩,Z1226,Z2193,Z3155⟩,⟨⟨(R Z647 u69 69),Z4074,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1497 u94 94),Z2370,Z3469⟩,⟨(R u65 Z847 65),Z1729,Z2619,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,Z902,Z1773,Z2679⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3921,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1114,(R u101 (R u71 Z2000 71) 101),(R u128 Z2899 128)⟩,⟨⟨Z523,(R Z4017 u90 90),Z523,Z523⟩,(R u121 Z1280 121),Z2250,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u7 Z714 7),Z4106,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1557,Z2444,Z3550⟩⟩,⟨⟨⟨Z87,Z3792,Z87,Z87⟩,Z945,Z1844,(R u37 Z2716 37)⟩,⟨⟨Z386,Z3943,Z386,Z386⟩,(R u7 Z1149 7),(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨(R Z570 u28 28),Z4035,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1384,(R u124 Z2269 124),Z3333⟩,⟨⟨Z758,Z4135,Z758,Z758⟩,Z1591,(R u121 Z2523 121),Z3610⟩⟩,⟨⟨⟨Z163,Z3840,Z163,Z163⟩,Z977,(R u37 (R Z1888 u5 5) 37),Z2783⟩,⟨⟨Z450,Z3970,Z450,Z450⟩,Z1209,(R Z2143 u58 58),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z594,(R Z4061 u56 56),Z594,Z594⟩,(R u124 Z1440 124),Z2341,Z3424⟩,⟨⟨Z798,Z4156,Z798,Z798⟩,(R Z1653 u94 94),Z2579,Z3653⟩⟩,⟨⟨⟨Z284,Z3884,Z284,Z284⟩,Z1019,(R u101 Z1933 101),Z2805⟩,⟨⟨Z484,Z3991,Z484,Z484⟩,Z1232,(R Z2217 u123 123),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u30 Z664 30),Z4080,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1502 30),Z2375,Z3488⟩,⟨Z864,Z1749,(R Z2641 u123 123),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z911 u90 90),Z1799,(R u124 Z2684 124)⟩,⟨⟨(R u7 Z341 7),Z3926,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1123 u94 94),Z2029,Z2908⟩,⟨⟨Z531,(R Z4021 u90 90),Z531,Z531⟩,Z1341,(R u124 Z2255 124),(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z728,Z4112,Z728,Z728⟩,Z1566,(R Z2460 u64 64),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3811,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,Z1859,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z415 65),Z3958,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1169 71),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z574,Z4041,Z574,Z574⟩,(R Z1391 u123 123),(R u101 Z2304 101),Z3339⟩,⟨⟨Z774,Z4140,Z774,Z774⟩,Z1603,Z2541,Z3616⟩⟩,⟨⟨⟨Z180,Z3868,Z180,Z180⟩,(R Z992 u28 28),(R u101 Z1898 101),Z2791⟩,⟨⟨Z455,Z3974,Z455,Z455⟩,Z1215,(R Z2164 u122 122),(R u57 Z3117 57)⟩,⟨⟨Z598,Z4066,Z598,Z598⟩,Z1487,Z2346,Z3432⟩,⟨⟨Z802,Z4161,Z802,Z802⟩,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3661⟩⟩,⟨⟨⟨Z293,Z3898,Z293,Z293⟩,Z1028,(R u101 Z1938 101),Z2821⟩,⟨⟨Z496,Z3997,Z496,Z496⟩,(R u57 Z1242 57),(R Z2222 u123 123),Z3230⟩,⟨⟨Z682,Z4088,Z682,Z682⟩,(R u30 Z1506 30),Z2383,Z3505⟩,⟨Z873,Z1753,(R Z2646 u123 123),Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
