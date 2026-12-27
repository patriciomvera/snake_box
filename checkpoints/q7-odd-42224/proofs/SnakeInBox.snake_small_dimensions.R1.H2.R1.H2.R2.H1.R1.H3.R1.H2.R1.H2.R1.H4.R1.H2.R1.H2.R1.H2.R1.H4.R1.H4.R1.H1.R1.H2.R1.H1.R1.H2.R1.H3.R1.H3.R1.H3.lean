import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1984585 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 97318390276241) (lf 7181492323) (lf 3359063)) (node (lf 237593) (lf 69823216672799) (lf 68726792429613) (lf 1376296)) (node (lf 14966579355) (lf 6241755205) (lf 17114833147) (lf 14966579355)) (node (lf 57727112241189) (lf 6376104027) (lf 3473689) (lf 57727112241189))) (node (node (lf 22541666164741) (lf 499749) (lf 130307497681093) (lf 3375461)) (node (lf 10256777031044749778962) (lf 55531042021381) (lf 140203773485287) (lf 1884262)) (node (lf 11208532131) (lf 6510223437) (lf 16980484317) (lf 11208532131)) (node (lf 102815948431523) (lf 53332555767837) (lf 3326251) (lf 102815948431523))) (node (node (lf 95117487743109) (lf 1499305) (lf 7047274597) (lf 3408241)) (node (lf 87971199107208) (lf 56630687899719) (lf 974947) (lf 87971199107208)) (node (lf 2751766533) (lf 14698569875) (lf 1148555359906676926) (lf 2751766533)) (node (lf 6936768500368374268044) (lf 139103053717661) (lf 3473719) (lf 6936768500368374268044))) (node (node (lf 5436219409) (lf 4094124077) (lf 16846266603) (lf 3416479)) (node (lf 990895282651873420) (lf 99135754527527676485877768) (lf 137454121795762) (lf 990895282651873420)) (node (lf 56627600613411) (lf 103367511432038939215151174) (lf 3547567) (lf 56627600613411)) (node (lf 16040468655) (lf 1144037465621479582) (lf 3408201) (lf 16040468655)))) (node (node (node (lf 10872832132) (lf 483379) (lf 15772459235) (lf 3490135)) (node (lf 237573) (lf 105015911309471) (lf 139104127590605) (lf 126455112319016)) (node (lf 53328528777241) (lf 14027432133) (lf 17114816747) (lf 53328528777241)) (node (lf 10920940888539839889416) (lf 14832853203) (lf 3359011) (lf 10920940888539839889416))) (node (node (lf 40134926082057) (lf 65425170161703) (lf 1062975421309026468) (lf 3506533)) (node (lf 118209782145171) (lf 112713432342661) (lf 131407344877742) (lf 138553498501216)) (node (lf 11476983971) (lf 6510223377) (lf 69827243663455) (lf 11476983971)) (node (lf 129205167022243) (lf 68725718556701) (lf 3178801) (lf 129205167022243))) (node (node (lf 918828891648401540) (lf 1531963) (lf 7047274537) (lf 3506545)) (node (lf 102814874558611) (lf 127008023060679) (lf 1007699) (lf 102814874558611)) (node (lf 6778363941) (lf 5973385285) (lf 17047716064) (lf 6778363941)) (node (lf 8707709976289488437388) (lf 1826911) (lf 3244351) (lf 8707709976289488437388))) (node (node (lf 11879587985) (lf 8389107757) (lf 15772442795) (lf 3539325)) (node (lf 6375612447) (lf 936859236700815496) (lf 7986798679) (lf 6375612447)) (node (lf 56628540137507) (lf 122060220809414) (lf 3293453) (lf 56628540137507)) (node (lf 12819226791) (lf 12986944728738600517664) (lf 3539273) (lf 12819226791)))) (node (node (node (lf 303109) (lf 3691405331) (lf 15772442787) (lf 3375457)) (node (lf 1237015) (lf 1144019320927797406) (lf 1135037413930401964) (lf 1490998)) (node (lf 88521357631641) (lf 15906480325) (lf 16846119099) (lf 88521357631641)) (node (lf 11879653543) (lf 9224371956933029675162) (lf 3375401) (lf 11879653543))) (node (node (lf 110511187370117) (lf 11437512780695877238806) (lf 108203214782563847118798886) (lf 3424615)) (node (lf 963870386419851410) (lf 125908377247941) (lf 7449747505) (lf 139654889193596)) (node (lf 1351717) (lf 6107603027) (lf 14093884496544902529118) (lf 1351717)) (node (lf 90673421238059478307651620) (lf 139103053766869) (lf 3391797) (lf 90673421238059478307651620))) (node (node (lf 1433759) (lf 138001528610971) (lf 57731139051561) (lf 3424627)) (node (lf 981871590655615122) (lf 1646665) (lf 679987) (lf 981871590655615122)) (node (lf 125905692565667) (lf 120960574963908) (lf 3252619) (lf 125905692565667)) (node (lf 7449485359) (lf 53332690001951) (lf 3547567) (lf 7449485359))) (node (node (lf 1204243) (lf 139100906021021) (lf 8389501035) (lf 3441023)) (node (lf 6375596055) (lf 181426532859980) (lf 8523849851) (lf 6375596055)) (node (lf 96218610196643) (lf 53332287348821) (lf 3260687) (lf 96218610196643)) (node (lf 1450033) (lf 15101321437) (lf 3342667) (lf 1450033)))) (node (node (node (lf 13221601413) (lf 12550824099) (lf 13134568226422340206628) (lf 3490145)) (node (lf 47830836387863) (lf 55531042054213) (lf 8523735143) (lf 1736788)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 1711436586065559612) (lf 123705863938193)) (node (lf 10994736874783114616866) (lf 68725718605909) (lf 3522857) (lf 10994736874783114616866))) (node (node (lf 756688309946753156) (lf 12819292311) (lf 130857387704486) (lf 3359083)) (node (lf 10330573015638421454856) (lf 954875284611965060) (lf 1657385143260282928) (lf 10330573015638421454856)) (node (lf 6778298403) (lf 14698586323) (lf 14093884494345342271550) (lf 6778298403)) (node (lf 130303739125925) (lf 123709890928797) (lf 3522869) (lf 130303739125925))) (node (node (lf 3288473609) (lf 9224227824150619963546) (lf 7181459499) (lf 3187075)) (node (lf 121508719730843) (lf 99135754527527676485877828) (lf 2056371) (lf 121508719730843)) (node (lf 125905692565637) (lf 14765695172) (lf 3350935) (lf 125905692565637)) (node (lf 7449468967) (lf 123710025195735) (lf 3227975) (lf 7449468967))) (node (node (lf 945853788618670227) (lf 34638576148511) (lf 7315693613) (lf 92369177608216)) (node (lf 12819112095) (lf 15705260236) (lf 8523833451) (lf 12819112095)) (node (lf 1035923583082487970) (lf 48934106505241) (lf 3211543) (lf 1035923583082487970)) (node (lf 3288702993) (lf 1859683) (lf 3391829) (lf 3288702993))))) (node (node (node (node (lf 1204357) (lf 97318457376912) (lf 6913024035) (lf 3408215)) (node (lf 5704491033) (lf 11732412989545260630046) (lf 139104127639781) (lf 117659019165736)) (node (lf 14966579351) (lf 7315628109) (lf 16980599019) (lf 14966579351)) (node (lf 57727649128487) (lf 6241869907) (lf 3244315) (lf 57727649128487))) (node (node (lf 40134925950981) (lf 169328817618980) (lf 129757741859012) (lf 3391845)) (node (lf 87421443301523) (lf 11953868503918762827780) (lf 131407411994799) (lf 2064508)) (node (lf 11476967587) (lf 6510223433) (lf 16980353213) (lf 11476967587)) (node (lf 129204227498147) (lf 68725987057741) (lf 3440941) (lf 129204227498147))) (node (node (lf 95118293082253) (lf 1499289) (lf 57731273498697) (lf 3441009)) (node (lf 1269787) (lf 179226167279687) (lf 974931) (lf 1269787)) (node (lf 6778331173) (lf 981902380739747986) (lf 2089213) (lf 6778331173)) (node (lf 8707655931444491223180) (lf 139103053652125) (lf 3506487) (lf 8707655931444491223180))) (node (node (lf 10805715085) (lf 4094124061) (lf 15906726059) (lf 3441021)) (node (lf 990895282853224588) (lf 99135754527527676485861384) (lf 8523800679) (lf 990895282853224588)) (node (lf 30239724216359) (lf 103367511432038939215151126) (lf 3383707) (lf 30239724216359)) (node (lf 11745452199) (lf 1144036915530088606) (lf 3424585) (lf 11745452199)))) (node (node (node (lf 1089541) (lf 417827) (lf 15369789603) (lf 3539287)) (node (lf 696349) (lf 140200551866551) (lf 139104127590573) (lf 138549740404776)) (node (lf 53328528777233) (lf 14832771277) (lf 17114816731) (lf 53328528777233)) (node (lf 10920940892388331929608) (lf 16846135515) (lf 3391779) (lf 10920940892388331929608))) (node (node (lf 9740061028098951421956) (lf 11437260579116744491030) (lf 129757741613220) (lf 3539301)) (node (lf 118209782210711) (lf 125908377215173) (lf 139654017663150) (lf 126459138850916)) (node (lf 12013854883) (lf 123159329734800) (lf 69827243663423) (lf 12013854883)) (node (lf 1417261) (lf 68725718491165) (lf 3211569) (lf 1417261))) (node (node (lf 148437157003280) (lf 94905178124558541550665770) (lf 57731273269289) (lf 3539313)) (node (lf 120407060603027) (lf 14362935495) (lf 1007667) (lf 120407060603027)) (node (lf 6778298373) (lf 6241820741) (lf 3162371) (lf 6778298373)) (node (lf 1433647) (lf 53332690034775) (lf 3277119) (lf 1433647))) (node (node (lf 14027071633) (lf 8389107741) (lf 9224444023324234498218) (lf 3359103)) (node (lf 2080595991) (lf 110514207752328) (lf 7986798647) (lf 2080595991)) (node (lf 56628540203047) (lf 122060220809366) (lf 3162383) (lf 56628540203047)) (node (lf 16040452263) (lf 12986944728738600452128) (lf 3195211) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 12550856883) (lf 1053968771944571042) (lf 3408225)) (node (lf 30238247673875) (lf 1613893) (lf 1957999) (lf 138550679928886)) (node (lf 123705863954589) (lf 13758931085) (lf 2072701) (lf 123705863954589)) (node (lf 11342749833) (lf 1810525) (lf 3408169) (lf 11342749833))) (node (node (lf 110512261111941) (lf 11437512784544503480342) (lf 108203214755541699262988326) (lf 3457383)) (node (lf 1253401) (lf 117111747289221) (lf 7315529777) (lf 1253401)) (node (lf 2751766563) (lf 5704933395) (lf 14093884496544902529086) (lf 2751766563)) (node (lf 90673421238059478307602444) (lf 121510733455517) (lf 3424565) (lf 90673421238059478307602444))) (node (node (lf 11678236816) (lf 7010609527555859234970) (lf 7047028777) (lf 3473779)) (node (lf 1286173) (lf 44535120453701) (lf 13651140118577370775602) (lf 1286173)) (node (lf 95119098552453) (lf 14765695186) (lf 3260675) (lf 95119098552453)) (node (lf 4228243499) (lf 69825498701855) (lf 3178821) (lf 4228243499))) (node (node (lf 188435) (lf 139100905906333) (lf 7315742765) (lf 3473791)) (node (lf 6375858207) (lf 1794253) (lf 8389615723) (lf 6375858207)) (node (lf 127004935774371) (lf 48934106603593) (lf 3293455) (lf 127004935774371)) (node (lf 3288719405) (lf 15101305041) (lf 3457357) (lf 3288719405)))) (node (node (node (lf 13221798021) (lf 12550824083) (lf 13134550210374361710628) (lf 3514795)) (node (lf 47832447000599) (lf 46734143692805) (lf 7449927727) (lf 1753174)) (node (lf 1335331) (lf 1712209) (lf 14020088513050138345532) (lf 1335331)) (node (lf 10994736881380318609451) (lf 68725718605853) (lf 3195179) (lf 10994736881380318609451))) (node (node (lf 900803498022609028) (lf 12282290327) (lf 127008761233574) (lf 3285391)) (node (lf 10805780631) (lf 1026932878649892996) (lf 1657385142991847472) (lf 10805780631)) (node (lf 3020234789) (lf 14295916691) (lf 17114718431) (lf 3020234789)) (node (lf 130303739125901) (lf 123709890863261) (lf 3359031) (lf 130303739125901))) (node (node (lf 5435957257) (lf 9224218816401005428890) (lf 109412288176133265261609002) (lf 3219847)) (node (lf 846764701413228684) (lf 99135164195684672269221896) (lf 1859795) (lf 846764701413228684)) (node (lf 774711505958748292) (lf 1761367) (lf 3449251) (lf 774711505958748292)) (node (lf 7449600047) (lf 140202833862871) (lf 3293511) (lf 7449600047))) (node (node (lf 204819) (lf 69823216705591) (lf 8389501005) (lf 1245208)) (node (lf 14966595743) (lf 1679437) (lf 8523833435) (lf 14966595743)) (node (lf 1035927981531652258) (lf 53332287332425) (lf 3227927) (lf 1035927981531652258)) (node (lf 3288670225) (lf 6913040483) (lf 3424597) (lf 3288670225))))) (node (node (node (node (lf 1335429) (lf 1466419) (lf 13060772241828668530722) (lf 3424599)) (node (lf 204805) (lf 11732696719070832476190) (lf 130307900350637) (lf 123156577386536)) (node (lf 1318945) (lf 6241755149) (lf 16980599003) (lf 1318945)) (node (lf 26940786647049) (lf 104576584825608357357961242) (lf 3522847) (lf 26940786647049))) (node (node (lf 40133852274697) (lf 1499191) (lf 129757741858980) (lf 3424613)) (node (lf 118207768879251) (lf 117111747322053) (lf 140203773452463) (lf 2080894)) (node (lf 12013838499) (lf 53331750363153) (lf 1139548160517701820) (lf 12013838499)) (node (lf 129205167038635) (lf 68725987057693) (lf 3457325) (lf 129205167038635))) (node (node (lf 95118293049477) (lf 1384601) (lf 57731273498665) (lf 3457393)) (node (lf 10404368998033204142098) (lf 179227241021511) (lf 974899) (lf 10404368998033204142098)) (node (lf 55528088969221) (lf 1744981) (lf 2089185) (lf 55528088969221)) (node (lf 8707709976289488486540) (lf 9298167940976811344076) (lf 3522871) (lf 8707709976289488486540))) (node (node (lf 11879456905) (lf 8389107771) (lf 16846282987) (lf 3473789)) (node (lf 1302559) (lf 110514274869385) (lf 8523800663) (lf 1302559)) (node (lf 56628003282983) (lf 103367511405016791359471638) (lf 3178761) (lf 56628003282983)) (node (lf 12819226795) (lf 1843297) (lf 3457353) (lf 12819226795)))) (node (node (node (lf 73733) (lf 417811) (lf 15772475619) (lf 3490139)) (node (lf 696325) (lf 140200551866543) (lf 130307497500845) (lf 139649252048936)) (node (lf 53328528744465) (lf 15906513101) (lf 17114816699) (lf 53328528744465)) (node (lf 10920940892388331913224) (lf 14967070875) (lf 3211559) (lf 10920940892388331913224))) (node (node (lf 9740205143287027277828) (lf 11437512784544503578662) (lf 1892455) (lf 3359079)) (node (lf 819742003801809042) (lf 117111478853765) (lf 139654017630382) (lf 138553766936676)) (node (lf 15235113123) (lf 1728595) (lf 69827243532351) (lf 15235113123)) (node (lf 33538393350187) (lf 123709890978005) (lf 3309873) (lf 33538393350187))) (node (node (lf 1302673) (lf 94905178124558541550665754) (lf 7047258185) (lf 3359091)) (node (lf 120409073885339) (lf 15436677319) (lf 811091) (lf 120409073885339)) (node (lf 95119098552483) (lf 12544200349672429731908) (lf 3195139) (lf 95119098552483)) (node (lf 3288719399) (lf 69825498701915) (lf 3326271) (lf 3288719399))) (node (node (lf 14027202705) (lf 103916399599773) (lf 1941613) (lf 3383707)) (node (lf 6375596059) (lf 114362699792520) (lf 7986667575) (lf 6375596059)) (node (lf 10847144907794660253730) (lf 118211594469526) (lf 3211535) (lf 10847144907794660253730)) (node (lf 16040583343) (lf 12986944728738332016672) (lf 3244363) (lf 16040583343)))) (node (node (node (lf 13221568645) (lf 12282388643) (lf 1876069) (lf 3440993)) (node (lf 47830433718291) (lf 46734412161093) (lf 7449960551) (lf 1523770)) (node (lf 88521223381137) (lf 15906611405) (lf 1711436586065690716) (lf 88521223381137)) (node (lf 792726454291169416) (lf 53332555817045) (lf 3424553) (lf 792726454291169416))) (node (node (lf 110511187435657) (lf 12282388631) (lf 108203214782563847118569510) (lf 3506535)) (node (lf 18143619768329) (lf 125907840311429) (lf 1657385143260479568) (lf 18143619768329)) (node (lf 55528088969251) (lf 6107619411) (lf 14093884496544902398014) (lf 55528088969251)) (node (lf 97318390292645) (lf 139103053766813) (lf 3473717) (lf 97318390292645))) (node (node (lf 3288473613) (lf 9224227824150620029098) (lf 1925227) (lf 3252619)) (node (lf 121506840682651) (lf 40136939708425) (lf 2056419) (lf 121506840682651)) (node (lf 125905692598437) (lf 14295908548) (lf 3293443) (lf 125905692598437)) (node (lf 7449468971) (lf 69825364451415) (lf 3227973) (lf 7449468971))) (node (node (lf 10403111059) (lf 1564735) (lf 68726792478821) (lf 3506559)) (node (lf 86441664369572614550798358) (lf 1925325) (lf 8389615707) (lf 86441664369572614550798358)) (node (lf 127005875298467) (lf 53332287348809) (lf 3326223) (lf 127005875298467)) (node (lf 3288719401) (lf 15101206689) (lf 3490125) (lf 3288719401)))) (node (node (node (lf 882795696314450053) (lf 837769598262853778) (lf 13134568224772871192612) (lf 3539297)) (node (lf 47832446984211) (lf 55530236715013) (lf 8523735087) (lf 1835104)) (node (lf 2617548835) (lf 53331750395977) (lf 1711436585126035516) (lf 2617548835)) (node (lf 10994736881380318601250) (lf 53332555767885) (lf 3244331) (lf 10994736881380318601250))) (node (node (lf 900812294115631236) (lf 855784546461073558) (lf 130857387475110) (lf 3342703)) (node (lf 10268893321) (lf 1026937276964839556) (lf 1657384043480219696) (lf 10268893321)) (node (lf 24741763391493) (lf 14698602707) (lf 17114718399) (lf 24741763391493)) (node (lf 130304007577765) (lf 139103053717709) (lf 3408183) (lf 130304007577765))) (node (node (lf 3288604689) (lf 9224227823600260169882) (lf 16040960235) (lf 3375485)) (node (lf 990895282853224602) (lf 99135754491495030974873608) (lf 1859763) (lf 990895282853224602)) (node (lf 1368103) (lf 47834326425623) (lf 3482023) (lf 1368103)) (node (lf 11879702695) (lf 140202699612375) (lf 3342663) (lf 11879702695))) (node (node (lf 237587) (lf 69823216705583) (lf 8389500973) (lf 1277980)) (node (lf 10671579287) (lf 5436448837) (lf 8523833403) (lf 10671579287)) (node (lf 1384489) (lf 53332287234073) (lf 3277079) (lf 1384489)) (node (lf 11215841098488869093392) (lf 7181475939) (lf 3473749) (lf 11215841098488869093392))))) (node (node (node (node (lf 1335443) (lf 450611) (lf 15504023779) (lf 3473751)) (node (lf 696345) (lf 105015911309487) (lf 139104127639725) (lf 125355600674856)) (node (lf 53328528793625) (lf 100344827939109294114897932) (lf 16980598971) (lf 53328528793625)) (node (lf 10920940892388331929636) (lf 14967087323) (lf 3178785) (lf 10920940892388331929636))) (node (node (lf 40134926016521) (lf 34638307581975) (lf 125909249589412) (lf 3457381)) (node (lf 118209782161559) (lf 125907840344261) (lf 139654017663206) (lf 125357748158536)) (node (lf 15235063971) (lf 5436416017) (lf 2089087) (lf 15235063971)) (node (lf 129205167055019) (lf 68725718556749) (lf 3522861) (lf 129205167055019))) (node (node (lf 112711552966797) (lf 12215189656) (lf 7047274569) (lf 3482023)) (node (lf 102815008792731) (lf 179227241136199) (lf 1007715) (lf 102815008792731)) (node (lf 3020201989) (lf 5704933445) (lf 2072801) (lf 3020201989)) (node (lf 8707709974640019669132) (lf 9298167940976811278492) (lf 3359035) (lf 8707709974640019669132))) (node (node (lf 14026940553) (lf 4094009373) (lf 16040943787) (lf 3506557)) (node (lf 2214846487) (lf 114362699792580) (lf 8523800631) (lf 2214846487)) (node (lf 56628540153895) (lf 103367511432038939215052822) (lf 3227913) (lf 56628540153895)) (node (lf 16040452267) (lf 12986944728738600517712) (lf 3490121) (lf 16040452267)))) (node (node (node (lf 106501) (lf 3959873587) (lf 15504007331) (lf 3318163)) (node (lf 10182981046451145162756) (lf 140200551866527) (lf 139104127393965) (lf 1409068)) (node (lf 10625473221738958618640) (lf 14832738501) (lf 16846250171) (lf 10625473221738958618640)) (node (lf 11342766245) (lf 14698569883) (lf 3309863) (lf 11342766245))) (node (node (lf 92918464454789) (lf 11437512784544503578646) (lf 108203214782563847118798918) (lf 3408231)) (node (lf 963857191877664914) (lf 125907571875973) (lf 7449976881) (lf 138553901154406)) (node (lf 8338730055520019054755) (lf 5839167571) (lf 69826438225983) (lf 8338730055520019054755)) (node (lf 26941055082509) (lf 123709890977949) (lf 3375413) (lf 26941055082509))) (node (node (lf 1433745) (lf 94905178115550791936065562) (lf 7047258153) (lf 3391859)) (node (lf 102815008776339) (lf 15436792007) (lf 811059) (lf 102815008776339)) (node (lf 125905424130211) (lf 121510330785989) (lf 3227907) (lf 125905424130211)) (node (lf 4228259887) (lf 69825498701911) (lf 3350935) (lf 4228259887))) (node (node (lf 7674638256168252833928) (lf 139100906021037) (lf 7315742821) (lf 3408255)) (node (lf 4228112407) (lf 114362699776136) (lf 2056315) (lf 4228112407)) (node (lf 10847144912193109418018) (lf 122060220711062) (lf 3244303) (lf 10847144912193109418018)) (node (lf 8781505959783715651750) (lf 12986944727638820388896) (lf 3293515) (lf 8781505959783715651750)))) (node (node (node (lf 11074117765) (lf 12282388627) (lf 13134568226422340206660) (lf 3473761)) (node (lf 30238650343447) (lf 55530505183301) (lf 8523735147) (lf 1638472)) (node (lf 123705863938201) (lf 14832738445) (lf 1711436586065690684) (lf 123705863938201)) (node (lf 10994520702001000833058) (lf 68725987057755) (lf 3457321) (lf 10994520702001000833058))) (node (node (lf 110512261177481) (lf 12819292327) (lf 130857387704518) (lf 3539303)) (node (lf 2214797321) (lf 125908377182341) (lf 1657385143260479536) (lf 2214797321)) (node (lf 3020202019) (lf 14430150867) (lf 14093884496544365527102) (lf 3020202019)) (node (lf 103915460059301) (lf 123709890928845) (lf 3506485) (lf 103915460059301))) (node (node (lf 2214731785) (lf 9224227824150620029082) (lf 7449960491) (lf 3449251)) (node (lf 121506572230797) (lf 48933703852101) (lf 2056403) (lf 121506572230797)) (node (lf 125905424130181) (lf 120960574963908) (lf 3326211) (lf 125905424130181)) (node (lf 4228243495) (lf 69825364418591) (lf 3211591) (lf 4228243495))) (node (node (lf 12013723795) (lf 34638576148527) (lf 8389501029) (lf 3539327)) (node (lf 10805829783) (lf 1925339) (lf 8389615675) (lf 10805829783)) (node (lf 819750800968704162) (lf 53332287348761) (lf 3178773) (lf 819750800968704162)) (node (lf 3288703017) (lf 1013431976714698912) (lf 3375445) (lf 3288703017)))) (node (node (node (lf 1122313) (lf 499763) (lf 13134568226422339960868) (lf 3309923)) (node (lf 47832447049751) (lf 55531042086981) (lf 13503584176538450182190) (lf 1867876)) (node (lf 87650737709102135901454371) (lf 5436448841) (lf 16980599005) (lf 87650737709102135901454371)) (node (lf 102816082665643) (lf 68725987057749) (lf 3309867) (lf 102816082665643))) (node (node (lf 9887652997286160605188) (lf 12282306713) (lf 1071983720075411622) (lf 3375473)) (node (lf 10805780617) (lf 1630279) (lf 1007735) (lf 10805780617)) (node (lf 55528357437477) (lf 14430134419) (lf 17114587327) (lf 55528357437477)) (node (lf 130303739076749) (lf 121510330736797) (lf 3424567) (lf 130303739076749))) (node (node (lf 5436088337) (lf 1548349) (lf 15906726115) (lf 3391869)) (node (lf 8117414157133615939724) (lf 99135754527523827993837576) (lf 1728691) (lf 8117414157133615939724)) (node (lf 30239321546787) (lf 52232641372183) (lf 3514795) (lf 30239321546787)) (node (lf 12819243183) (lf 1008928926708973726) (lf 3375433) (lf 12819243183))) (node (node (lf 696339) (lf 69823216672815) (lf 7315497005) (lf 100066832859176)) (node (lf 12819095707) (lf 6241787981) (lf 8255266875) (lf 12819095707)) (node (lf 26940786663461) (lf 1794139) (lf 3375385) (lf 26940786663461)) (node (lf 97318524526761) (lf 6778806307) (lf 3490133) (lf 97318524526761))))))
set_option maxRecDepth 524288 in
private def p1984585 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x952051c21b0676028c06780788c1f086412d460d89ae0d52304c207045d17d6103822c8bd7069417c45cf8e3a1c52143c26d050d14f60f6853c8aaf173c2ab45cd8b9e17322d0c5cf0b410bc630782f08097183c02540018c1e00022b4c60f0ad1176e30785da8aa718ec2a9457b8caa15ea2ecc6550bb1174632d85ea8a9b196c2a6456b8cb215aa07ac5d101e916662e885988b4f17442d345898cae16222f1c6570bc5161633085848adf19842b743858c360e122b9c61b0ae517ce30d86088bcf186c2f343078c8e0c1a2f7c6470c89179632386328b17191c2f2445b8cda116a08fc66d023d134e32984d28b13194426945858c9e134a22dc63908b5101630f8404870b18341c243078be60c1a2b9c5f5060d0bc62f782f0823f162408f456f8b16047a07ac58501e9012e2b9804a8ad715ac02545558ade012a000c5550001154e2a980008aaf155c000453d8a7a1174255428784260a1a35ac4eb0d691d7e243875e8e6b083c39a417b83c605ea3e5c4990f930fec21847c7859210da141c3210969096629984b703ea14c425b80f303f60964141454d8a9a00023e2c4b5097a125c0fd86fe8e271b0c20f45c78cda171a034c0690e251f0e26784188dbf19b436f47c1834209523dfc50f04a9160e0d1812e8a9f0234062c0c50002153c2c14317862a0c5c0e247bd8426143c0d2825487af019400e43d587ae0f5437f47bb8f5e0d323dcc027021f012c087856b0cb2161a3dbc167093210d23dac4f10a311ece164836e8ae307d40fd84d9850a09662b8804a84a7096426c82528f63081c3ab46f38cda1bca2cbc597030d1ebe266834708351eb6052836a8f4f0afc3d345b389e216ca3d5c4930a651ea6187830b05cd1bbe24986ee8f4f0a4c17347a5840e1b623d1c4c108311e8628c84c906991e7e19783648f3b0c8c25e474381220daa2d9c5b30e8614623cdc09107920daa3ccc14d034207023cbc1a1025d1e5619a83cb06c11e4e33185148f23010c3c7c11501c5152e32c854b0001175632a85d48f1b021c045810e8acf19542b34709881e1382302c7090c0917c62f882f08f170cdc1aa476b87f611143a9876b08311e2623685248f0f081c118478587820d4a3c1c3b906b11e0619282e08eff099438b477d832a10623bdc40108061b023b4c2070aed024e04b80930d911c4614c87688b2f1c442cb47798df612f23bbc09b09da08ba2d4c1fd0b52012a3b7c1090edd1dd60ca84168c4f14540cac1950c4d1dbe1be876e8ee711dc28b456d8ada012a3b8c5b10bc11aee1fd842e8ac7158c276809b0d7515762ae85968b2b195c2ca476f86460fba3b6c2bf086d17b62f682f08ed7188c2c9476987f6105a3b3c299089a107a3b2c2a7084504f609e818c8ec7058c13b822c8ec30abc213455b8b6616d42ad855d0cc6189c28d84c708311d76130875c8ebf09bc0d281c68ebb082436c474d880e1d323adc45306460b823acc407059210ea3abc4eb02ce08b23aac419098e145a3a9c44502ce061a300c167089606222e5c66d0c0115de13482228ae315c431d85ca811f0004047854b0cb215da3a8c4070556109a0abc157056e109a1ecc3d9067a0da23a7c33906a11d360a784248e9712641e785368e930fec20c474789e2145a3a2c5ff0a2d1d0e32b86628e83117425581ed03ce09521c6c2c90e36136c21d410182020e341f0473f865e0d8a29cc2df00b60b6229bc539097e14da39ec4fd04951cee26284cb0a691ce63628222822f045c34e47378cc617ee32b85fa8e6b139c13d822e8e67132c28c4287850e014c063828904ad0a1e0cf82868e630aac211472f893212d22f5c5eb05e10a1e14382548e5b0a3414780528e57068412d472987821c9e19b83528e430f3c29a40f984ae096c07c87208e4b07fc029472389b60d4a380c39f07dd18b6380862c8e430794029471f880e108a38ec2eb05da0a9c195471b85920db238cc12904b91c5e27b85188e2b1c5418445a58366169428b41958c8e19920b8c14d03fe05c40ca471585da0bac152832a8e27077c07c80528e2315742da45a58cca191c2d2470f897a107c386c6410c471984311470b86720d4a184c2ed05d60c2415e47098ab61852383c4db06a9166e32d859a8e0b136c1a846258cae1892381c5310cd61842380c66d0c7d1bfe02582f10ada196c2f546198c36186232fc65f0cc2184a37ec33706d91bee36886408c6319ac31f45c58cae18c22b0c5610b891be6310866b8cda19aa37bc6310cae19c237ac50709c11bce31684308de30f3c1f446ef879214c2376c40708711bae1e085248dd319c42dfc6570b7d1b9e33886570c091b9619c84e08dc7059c21845b98ac216e2370c33706d1193627b84d30a321934336865c8dbf193426946dd89d610c426782308393010c0e445758bba156602585590ae91b6e02180528db304ec11146d784d21b560a4822282f704a40bd46d38286088a2ffc6bf0cc5157e2af85fe8da3198432f46cf86821382366c6210d9719b431645bb8cda16ea364c0010096153432d856c8aa300042a7c5510a9d1b1e20c86c58b6a1b0e32386268bf319842fc46c180020bc42a786550bd91afe2ad85b28d7b13dc28b46bb8b7608ba2d8c6610b6116a62b586590b511ae608c811300a51ade276809b06ee0d9235ac16b093610c2359c2ab06a1) (q (ReplayFast.packedGroup 6 0x104001801b002606dc0da81b904ae01bc18c80d501a115d624c8441119e234c310862506521b2c32186bb10e615d21e6c3cf079a2142439c47903e612da24bc44d06460df427884770a2a220433186650cce0f4c2f185ef0c3212d41f78497093a043443946f38de6184246ac8cd0d41234e23c88cf0e1a1cba468c4df06d1233e0a484791175233622384990c69232e20781730871232613680c901c118163028366874b0df419183a48c5b18b425a47a18bf21b443d0482b877e0ecc17c47c786aa0d4c1498393082e065428e465f86aa0d4c18782ba874b04241d283ef0cbe14720aac1550d1d02be415836480eb01d405746ef85921f1c3778368918f0c3419548a389e211dc45148c584f61fda15ec3110579230e249843c91831f4c35148bf85920baa45ec47711770fec22084188963138c3e5445b87f6110421840fd8f9a12c422d40af81fa02ba45cc26b0d4522de2d886d10446132c28d48b5899214c231ac2c109ca0dd41e78635098e13343f548a18a220be20f4c1e503d204ba09ec50b0279205e19183e68ba70ff440b40a7814e1bf21cdc39b1141152e2a585d3054522ce09c814b00fa1532458c223099e106a457c1390aa122b60a1841e9157101c3ac81eb0f8d016e02c805b097922a602d805707d9229e3ab8167099e10c2451c44111451b260b1815f0d91226e08180ac909f226c28c46078b761b2c118843301220afc1b644d189d6026c1bc82c10c0e0d9426884cd0462213c219460789d6182c30385610bca08c42678432914b0cdc37086fd02060d4c1c383e08c6318c429948a38fc61264318476b82861daa3ffc4170ffe0b62450c4f50a310b5627581670c020b5421946fb8a2a1bec397487f90fe0f9a44fc3d107961bfa44ec1f70ef1226e1c98352913315b403d854c8e9311dc0a187488ef31de428e4897882e131c28a4895889e050c0c34197832e116a449c449093612ea448c47109e6145a447c4f1093214c2446c49d092e1bfa445c3231113111c397488784be21023efc027064e220c3ef84ba910b1bdc21a485f888e0b0424d885e9107111c16082e09103145432f83e690ff18141b046bb8882138c24c86ba8f9711043e5487d8526105a43ac32307d9219e2e185bf0be619c4433486190c2108a27cc4f910e921ee197836090f30cdc1a8487789321f8c29b84f90fb121d627d86fe90e70f3c3ec82c7052e0b62438c40d09c121be1d8835290db13ec298486b855a0d523e6c3290f9921a604d83770eee13441b1480182862002433c36309921c82432c2bf06cd218e1ca839d0fd9218600d82b890bf18b425d48438646114c25d46d3840e1b4a316c62d085d18d621786350b8a17cc33883610992210a42ec44902ce1264118884f0861216e19b84e090b31ba43f1485782a205640044855880e10ea2c4c4df06a515f62c486628aa708c4116855301de15f405045d784ca1a52199c4c3065e0ccc219854d0bae0b0a3e0c2190f81214e10d80c904ad214616185d90bd915d62ba82c2909f17942e0484d8c1a0c3c3274217835204ba10ac215042e0022425c2ab10931c1c21348478e8e211637d84b6906f20dc24086c30cca145a421c4e5079e14c2420c5170df612d241fc4770286145c41ec5ff044520ee27285cb0cd60d844018530907317fc3bf483789021ff241ac43b086e07ae0f58176906717cc2e14657880e10ec21b84a502ee001409087f50cae109a381c70307cd20c613d820f0fee1ba43bb47f3841e09ec3ab86e90fe520be13c82770aa920b607380f107d11d8e10787629033083c04b88189057133421948178bda0ffc2a848118ba2205c40886fe905301140714827881e05d421c482584f614ca411c3a7104311ec28a413587fe04d209ec33d09c10086010813c903f102c004481d881610a240dc0450039206613c822e902f0a0413f856c826b04d420c410b82160fba3f3c4bd0fce0ca42b6481586420e741f34813891614923f3c4bd096e0c843f34811893a14ca407c4930871203633985e5085d202e24c84e30a6120261f684b10a6d11be23783fd083105be0ec816e80a3014402682028c6318c425b48078a06120c292480582761f5a055c0ab06d9200e15f8493086d20061fd844508311ffe31185e08ffb04fc20c47fb8e1a12da055c0ab07c20da23fcc1f70d1d1fde27e87208feb101c21247f389fa1f8a3f8c437087607ac25547ef8592101c3ac843703d612ac0bb845d024210923f6c07f011a1b023f5c5310fd31b9c1b0470f83ee11e4191870e8fcf125c2e847e5880e162c2f784bd097611b42498423086e0a4c15f82d88e43139439047e389c6126429947e18aaa176416247df8bc6190a3eec16707f610ca3edc15d0311005e00b80e28fb30f341e986fe8faf00a4229818c8fab021c34c47d38a861a923e8c5990bd11f3e2738163093a08b437485328b03162c2c047cd86421bfa22bc4570b3f00042cf819885d30b24174471d80521d6a38ac5470d3919b604d869a8cc312f432dc5950c850b1e2ba82c68cb3101c21384250caf0c4415c465589ce08b2329c4a1086d02c607e80750161194613680430381193e26b8352839309b40e446478942103423546458122030231dc1a10f7e0be231cc40909c118ce10d82190011187e105820d0aa1186e063828904a5033e109828b0a1a) (ReplayFast.packedGroup 6 0xba608d821904da068401d823f026200143958043038a0bec2b1844f08ee0534003825500d2077c101869900ca01b431388eb0ece0a4c34b82e906861c22313c4770c4a198c36d456389ea13cc3f686988a7b0e4c31343f783c210e211fc0050e5608fc47986a287c7113c41e880081bf0c5406f423f847e1a8a128c79b0a6907860f084aa847f0684021826d038a00ec10c850704aa096c0ef80ff0d32150c1488239848608de043867a840301fc2a64043800a1cac1368047008618ea0dfc1730f2d05c63cc80d584021c92058c6a509e21f8c3378623117a1a7a01dc26d0432068401d88e909ae096c26d82550162048402188f901fe08fc0e28237037e03541ac829302e20014395860108da04c413a88f504721cb414581150d56094446c8692847300ec10c88f5034209b447484d704aa136c02181710162048412d80ff047e071411b80050e56180413a8238846f14f421c41bf846e068410c826d007623a426b8255008623e4058813109b605c4002872b0c0209d447a81bf0e5a0a2c01a88f704a31a0c343868b0d1219fc33c88bd040e158c31041bf800a1cac10c88f511f223a426b81a104da095412d80ff0086180426d8171016204c411b825104ea0f8c1fb81bf0d0a1a0c343868b0d1a1a2439086f9117906fe01d80050e56086447a88f911d2135c0d0826d04aa096c07f80430c02136c0b8823f038a08dc12883e307ee11b40df869a87ef0ee41fb425180ce1ae20dfc275037e1aa435886ad0d5e1d2c37c8800837f1a74352869f0d4206fc390423784da00ec47482190342135c12a8043046e23e412d80ff047e0714058812109b6001439582ef061a0be422e825105d523de35188d98d42228e34f869111b21d2236dc5150726038a35cc2750e5a08e2353c6870d1a228c344425188720b3a11fc06903be014c032806d046e0bba058c26d11d2136c10c81a109ae0954021817104b603fc47c81c103d204bc034805300ca02c211bc34f01c502c611b80b10182091a0b8c1a1043205343cc8191025d00ee0d0826d04321b6c26d84d704aa096c02180ff007605343cc820103d2014a01dc26d000a1cac0d0821900761b6c26b82550086180426d83b911f223d41288171047d18060a888f1038d09461dc828d0d72038a0b8c2190342095412d80ff07c605c403481df07ee01b40294171834208640e281c1024205c211fc2750a8a08e635186a50d3e1a0435084f10fc606fe37c8748807723e447a821903420014395826d00761b6c26d84d704aa096c02180ff047e08e40e281c10262048412180b10a921cb43c88115077e030417c801f037e1a7434d86970d221a04350837506460b04300423981fe01a40ef805300ca030411c80b0847f010c1368799047e080439688ec807709b401d87c109ae23a201dc8f5034209b4021803b03e201a40ef88fb01fe014c1008251038e04c40a8869d0cf61a5c351869f0d0211dc22687d706461982128c03b008601a447d8251034223e413686a7019e23dc10c840f02ea05c2390c4f10e411a9e002872b11e211b401d804300d223ec07f81df00a608040f8827511f21a74353869a91f30cdc47446a78d2e23e4353844d0d0d23ee0d080050e5609b406f860f077e0be2478c48511e123e634b8323097a18fc2dd867b0d221946103877682e313843a08170837f143c22e84e102e310fc19b82ca80870684002872b04da0864023804305f21cb4208860f0a1e03fc143829103d207b40df846a80770684002872b04da23e40a687990ca2011c01d82f902e2183c07f805291f323d40d0826d048e033c2a448f78d36235634e869711aa1a9247ac0050e5609b428383c10a4a23ce247848705f123c624682f891d3001439582190db623a417c841111df143c27048ed83be0a42355c8ed089e112435548ed8d0e110434446938d5a1a4c357841f11b3081c46c87568db70684002872b04da086447688ef02a2102c0f488f105620be4242860f038e03fc36d48f1881605441a88429077e121417c48ef800a197a476c0050e5609b43e0884d0c751a9e22784530d4d23ae23b841e91d30a941df835091cf12fc28b48e58d4a1e062a2869c8cab009c3c0404981ba03840318048811309ec32a404d8112187a01ec3e1009a03ec01e80c08e5709b406685110c661caa471c1fb03ea1f6241ec4990ff51efe41e87468c1f143c307419f833e0702231c4630f7d1eb619f87ac91c30e8c28e48df828204cc2a848dd8e761d5a3cbc219081e05343cb482b90560d4a46dc3370dc2040c32f800301590b560a183fb040e13ac0b382310b7a1704311855d0bca0b5420d47d1909a1f4246cc5610c55235e0ae880e914f136c21148a18e62204615587068fbf139c408470f83f61f7a192c13f0e1d00960128324842f104410b4333899a0cca300c44b0c010b5622582d48fbf114c3ef470f88a61c3a192c37d064921a62768868912713ac453485f89d2217a42ec4e710b91fae27287ea8e9311243a4463b843218ea388c1f51125110e2218710842f086410b487d880e1d92323c5090c8d194e20686528fa3143c45046018c021f4417045818b32061a192c325021a0b842c080b890e7069412d485185560d52268c323088e0b6218cc87d06a106de0b381b6837317fc28e41b7889613420dac44709a103f625980fc80df))) (q (q (ReplayFast.packedGroup 6 0x198c28b851908da0e4c07b869700520df4191845305c608ec1498704852313141118131097e213c28b84db08da109207bc2ab114e1aca056c6c7044500ce1eb806f0066150c0e4406f8a021434067403387ae150c067806f04821a4427586a107ae151403782410a861804021841904be02b417a80470d461a74148800902a600cc07b86970d3e0df41c88699077e1c9a1c8c4c3097e0e7c0e24291898612fc10d8853067e138429f8369080e0b2434f85cf119103de246860e806700cc15488be815b1804021841904be02cc351869d07220024022815305220be41ee80cd067a0dac05680f701b50e4626184bf0436214c064833f0a7e096c2708369034a17ac20382c907221a7c2e7c82b0d2e0e4c34c837d03890a46250840d034a0a4421c45938d2213ac35044198d2213b434d43d7846a1a92037c0b300de091a185c1f5058d0a1e0a18477083101be2e780cf00de072635182690d1d033e2eb86a280df173c30082350d4a097c109850d0516033c021825710a60a1c06680c7001201042c98631061e0c54185806f07ae0722318c25f0b9e1804021823504261a94145850d04ae03342c988530012189c3ea461b891a186a313c2b306b1186e0ac860f856a10aa300c8b90cf9173e11a87d28b6719f413186948b271ef417c441d883a15d614983588acf1b0c20b423589ce1a4411a82410d01158e2d9822289a3099441f423589ca1f5411a84d10a7b130425f869b0d3e050c2278477083214f439344d189ca1f5434d86a3095b1c9c232c3c1010219f211dc4c508461094149813105c61dc411142358faa139427384e30d421a4434d8407095a0b2427186a10faa139434d8337080e139c34884d10ac60dac11d8235087213842328727076e0eb417c456387e21c9a268c6970faa138c35084e70d22139434d8407095a0afc19b85270d3a1524191837d0e3a178c30a84d106d60f241f3855787261c9a268c23509c2147c32744ad8dfa08ec21d44a7889e1062055c0ab070e0d4a251c5070a49110e155835885ff0fa417f83ec87ef0f3c43343e388861c3425a43c584de14921a1c2c109a1042e194810a862f155c2ee42e980f602142ab42bd8646111c1cf84f10df50a460c881c0847f0b041b0423388f61472115c04501c1080e23d83ab0a3907be0b387ca83db099c36c41e990b21ec20eec4c91015072e19d8008838b0a6423b834d0e6e14520d4c3ff023d064e0948176805b00b42b38554825f059c0974089841e02220a6c1430311037e03982308093037c35187d304821a8424c850704e2151c34e80430d1e1a440c9835b029a012417d83c30a4a122434f8441119e05c4469862103f207cc191866b0aea05d61408876829b1a8424c852704e2141c10c84110352183c12a80c704ea05d4148846b039607a4236848302621a7c45d844102e2188446981f90cd605320c9c5270a0e09c42a38219000a0b3c34d88d5038a012420881a90c1e09540638291009e07a40c985ce838b0f0c2928311061a0b9a0bac1ed095901260218271000a0be406683b5009105c623c88cf08821fea0a6c32110ed037e207817308720904351806d881e086428384e10a8609c428382190e82103c10c84d70a4a0e241e182f90352183c23584a304aa031c148404380a208fc13681a101be033c021861b00da07c4002872b0c0205c41158680816320f445d406d84da0684021817501be186c036827505ea033c253803b03820c5c09081ef00a61e440f0406d84da010c0d080df0c3605c4067823f000a1cac30080b104da04c40e0806d040502c605886a081bf05d413681a1008607140ee823300d20af40a68171038e031c06f42bd838a1a02119c7990d0107760e2826d0342010c12980c703b9080e0f886a6838b09b4002872b0342010c300806d04da001439581a10086180411f8203038a11b40be86ab0d3e1a8434888d911760fec0b384eb04ea18843e086cb0a1a10c424c86a4840709b4002872b0342010c300823f03e2080c3e0850d04571a7c35086a508ee0f8a101c27511b107760b8868082eb09b402181a1000a1cac17c860f018e05c4340826d00860684002872b0c0201b40ba41bd889e1a7a0bac26d000a1cac31d8275047e0684021860100a21a8405880cf114504be11984c50455014613680050e560684021860102ea0144036c1430d3d01962da86bf0d86198c3aa405182ea09b4002872b0342010c300869f00ca07c402881c080cb09b4002872b0342010c300869f02ea08fc23b803b0d3206fc207821900a207040e3812f057a05740ee88950406164c032806d0c461d9c177869680a304840284175837e1a02093c40f02ea10ea028c0430076049c0a6826d000a1cac0d0860100a206f417482bd068610e422e82f9062e0c3412382ef017e038a1a1c043007608fc098826d000a1cac0d08051037a11b428982190686143412a872d078a1e3c0f043c5862e15141e2434383c209b434c86a50d2e13c43b386250cc614541c9839f022e038a174c24303c308dc34c405184da010c11f80510342033c0988127038a07c417481e1104d0ba6067844f08ee143c3de846b04ea124c35284b709e2190431886230f4501460a681a1008609b40e2805105d20684021826d038a001439582f90c76191c47642e98342010c13681c5024e0bd4174850d07ed) (ReplayFast.packedGroup 6 0x1fa429b422b848601b417f806b0d2e1a643408691093a1a843f782c9071a1a7c0ae8143089e17d434485bd0b82170c2df86950aba1864338814d112a1a1c00f87f904560c22035c69906f60b443408691093a0c8c350806b0d3e101c31382bf03c6170433980e78bea235c29b406b8646114c1bd83fd053216f42f086130cde0b8c3048817102a14dc01380e700d501b6340869107920f3c34d87ad047a01b4350848f0d2d01b634c837b05a20f3c34d83c90d021a4411e83230d420b1c34f8627057e078c2e0867300d9078e229858b0bde0b6414884c080db101c34885f500da057434a81e308710b1e191845306f60f3c1e983fd05320b1c2f082d903f60c2a17fc2430d321a0434886a70d361a341b886a9013e127435083e90c220fb417f832909f619dc33a85610be617d425581630fc11aa61fb860887d30dc42dd85cb0cd60fa2353c2430d221a0434c868d0d2e127435087ef071a1a7c0ae8143089e17d42de85c10b8616fc2ae86190ce2061c34388088d1b0dec24e845310ea1a8430886130b7619ac1fe85f50a6e1a7c0ae84930dd9123e3f782c9091e1eca29ac32f102a0f9c18d84fb0cde19d42fc85f3069a1e9c25544fb8a6e14d427d888c8d1703fc068423d847a1a2c26587568d17126422487e3047a1bdc449468989fa022437485348c63086c36743fd86f60ff211ec5bf0ce217042f28167089208f43f1448f86d202f426d8309000a20d2163c37b058d121e021868d001101b6203850704e217d4344815d087201b43a080090846006c3fa406b872a223200bc407055e00c438f82ef084e1484463806b002d0bb61658626809f0c2417682eb000a0aa4027817687d317d425586310a6d0ed610d80c910e60be2115c50704e20ed41c985250456123c24380cd05f10ed6018804504e20fa41f381050636038c1e183b50d160be2349c6230ba5127624e87b08d1b141c1388813076a0f0c02281590ebe0be224ec4990b7e19c429b42c7889e0ff414c83230bc2190417184bb05b2009c24e8499058d1a1e3118535098e1a1a345c75f00360bba307c1670f91174e0a1807f011a0d2c2e9841a828b05143074689840a137c3a1822e8d0f0d2420d45578062155a342c08b0d31196619187c48caf006415d405f87d2017c1f34653857e195408746478db21a3a18bc317058907ae21d8437024207aa2b3c5fd098e159a313c407106a10ec00281210cb1183e150841a8bb716ec33588dc8b27195444f4557855e056440d453d8d9619ac21884c7101507760ee83628a7710041ea40ad8996131c05644b38d461a3c0e4883681ef11b425980f709450e461c8835307af0ec41eb44c381de0d8a03ec07d098514a61e082730253193c2924111842604a2037c11100dd08f626385290861017e02f810e82f30f441b34129825205e20f1c4fd0f5504a611e812904a905e611e825503c605e2262c4070d3d130e46f804c897f176c2c744ab879e21ea026c04d04450ff614c86230286106c25583fd07fe218a255c2990c4617e43dd448d8cee19bc2dc86231161122e30883e68723140c438429188da122c3fc84bc850f0adc1aa413d8efa145a08ac2b70197056421440518bc20b62019c0510066091433d406f822a014a028c60f0b2604f4255860f00a21a0434885430d461a5c229806f0d3e0a1c36286d280df1a0434b84530832150c3518527097e1314472832300de195c34c82bf073e0dec28c84c30fca19a42c585b90eb60614111406f8646101c22984bf098a0cdc14885e10c82155c28c86690b72088c0988355084a0a4c23684bd096a0614249876d05b9014609e86970956183c03786270832149c2a188e50d461a04229835b0646014434f853d07221a62028c0cf0c02072402886a3080e20d415f853b0d320e7c1bd84c30b160b64149842708460564246848500120be4052833f0436032a261c4c3097e19942fe86470a2914ee19b84e106aa086c15b8008827b183c2c984ab0c1e10641ad8527097e150c29d813d0d021a7c35188e5089e14f423b82870d3218941cf87928a770b2421d843d09b614ec1b4413d8592194c20388ab0256048409e8427054e0be2341c3c106b119fe31c82b087230dec1c84679806a014a323c34d08da130231dc8450a2d12ae30786a509ce1a421c6c2c9071a10f421d80a5017a1034207800905da0bac25582a9009f013c195463182ba0afc4614627806619ea307c033048619ea2ebc33710a1173e138825689830a4c38f42b185620be2143c4c1050d15161df862680cb01941114501855a0d621ebc3bd05f10b6e1c983588197032c03c4291897e1b444274235866e236c1b640f787260faa05bc4db069e10a2019c7d501ee09041eb85430066130434886a309d613b4350869b066e02dc34f847701021c9c3e3867d07660efc22682f90d2e0b2432940b787ae03dc120869109da1a6c19b84eb0d42150c351823511ca00cc262829111ce19a433186670b72178c30c8223010204c439383550cfa212c1c983b3077e0a4c34b82f906fa0c8c32983ef057e02dc16d429188da11f40aa87f48477226c1b440f78faa0f5c2a18033046a12fc262868111ca1a8c41f869f01ee088c14881310cc6212c2f1869700520df4191845305c60a4c42440f787ae150c3518033097e131411a883f0d3e23942db86bf0bce)) (q (ReplayFast.packedGroup 6 0x1b6019806c81631114058430b84fe1f3a17fc4e305fd03ee13480fa8613110446942d5888a183a163c44b05a908f6274823c847f09b411f42b9806617d2148c3130cad0a1e478842484a3117c209423f876a143c17c423d865e0dcc11f41ff873214620f7c47d0932211a058c13f08f202c20f1c5bb0cd6022446b853283c3006415c41a78dce1cea0cfc33f01520daa0cac3c3091214920c9c20704821a420bdc01503c102e645480b882e7102421241718c3e088a00ac0150d49048e2158425055e207a07dc6d7090206e2027c40f009d039e19c886e809b15b42aa88b300990056122801481471024241842480d712640b8404f82e610ea01ec1ff033d005600a869c802f11dc2278515032a22b200ac549007a005434082430d22005c051827b0d2a039c283806b01f61a7c1a9835507220ec41de804f05f103ee14384070012086c27040e78d02090c34886a102ce005c00a803d0146081c34d83550526039c34f8143088a0fec20d86210b761b2c091823106ba1f72073c35505562352051c6910d02028c3c2869b06a60d541c881ef07620ef4149869f05f2050c227804f0d2a16cc24687f6809f013c10d80fb0011028e34d81e30d4100f600b8015048600f4348827b0d2a09d4103833909ae137c34080e70d3e050c05186a1089e064c1ac8293034e09bc0bd868f0b6a11e438941a78a4a0c4423182f883270ce426b84df09b60ef417c852304aa119c0d38193087108ae1e78375102d028e13d8695040e135c19681230b5e18840bd80a30f122002091c44507f61b2c36f852b0c1d039e34d80e70596040446a40e789b60aac0918730807b090c00a869b079e1a04348801703de1a7c0a1803d0d2a1fdc33b866f0b72188c369875d0b661a3c3418529089e039a0f7c6810d2208f43508101059607b615588a1024714841ac403d840e050c11e86a1089e00f42d7862102f6028c1ac84a301cf0a4c236841e814705ec19d833909ae137c1e083bd0cfa07b434785eb025d00f626d85bb0cd6039a00ac01704861a4400a827b0d2a0cdc340872706aa0ec41de82f9009e00f434f80fb0012028c1f087ac81f70a4c435801b00321a5c3af83250d1d00f619b8287055600f400440158d02090c00b8729066e1a44393835507620ef417c8503002a1a542d984fd00da16bc369869f050e0aac31c8483007a087409287f5047a1a8201ec0a5007a1eb2036c5bb0cd6094430440158e4e0ec41de82f904861ca433e83370d2200542d7806c818318e410d800880db013c10381ed00da1a3a027c411009d01b61aa823d0d420e4410d806d0011005619b835504861a442dd81230c121a84048839100d60dac10d83e1001203ec00a80c082f7097c1378646807700ec13684df09ae0ce419d800904aa15142f5412f84aa1a2c12d41238b76176c3cd812e80db006400d875e80d7103c027c2190de9005e2a48699009e1a6c1e7806b04ea090c348827b0d2a1a0413f8281016601b435080170d3e048c168808b089e050c140827f04f61a5403683710a0e19f4138817b07260e741ca852508da1a4c301864109561f9c0fd87e082f70dc41e7827f05020c2c02f85cb0c3a1cfc2558599044e1f840fd818682471a0422786990d360dc434b832305320ff434285e10c260b8c3dc8874802f1a6434d832f06e2090c28380b3080e0bb408082bf01160d8433e85cb04e2214c18580170726002440385250432122427085cf071e0be2080c40703d603de3f884830fe901b61b883cf0a0e059c22482ff0c22188431f830b011620541c983950cfa174c138869f0a4a204c23687f90fcd013e34c806b04ea090c348827b0d2a081c340828100da0f24297852d0f5a03dc34b804f0d421124080869f028607bc1fd862f0bca134c31187ae82030f2434a8101011619f2080c6910d42059c3d6850704e204041b7836911a202f419e825505d605ec15382af00120be409182168203112415f8487086a1a3c3fc83090c6d03de1e486990d2a1a0434882d106f6114c07b86a1058e1a7c31382bf011619f4243868f0ff204ec421864b0c86023403f85990bc6061c32a86c881ef114c16882070d2a10b40b382cd06de024416a82310d3e17042f7884301161fe4243867c80db0d6c34c806b04ea090c348827b0d2a1a0413f8281016603dc350804f0d2e0dec229806d07260e841ce83950cfa09c4251846d0cb21904321864907fa178c30c869f10ea194c313404f8a0e1fbc1c682c9009e02f401887b30e36040426f833f0e320022036c6990d020b441bd8453064608ac309861707fa01b434f40f782ce1264224829105fe184431f834b0e5e12ec3fc81fb04de15ac2c3878d01ed0d2e24c83290642155427c85d910160b0c442430b8c22022c02f42ff893214f2148c4490932141c19182ff07260e8433e8271094611b414883e30d3d0a4640982910d1e1fe432583098276160217fc32306f61264381822b098e1bca035c06b0a9108f611e849c84570dec40b41e389321d2c22486770ce615842f2889280d71a64045806a80db189c15f81e280d719f4121806d05fe08ac34d86910d320dc4354809f0d021274350806b0d2e0fa4308862106120fe4203869f0286113c20d834b07ce0ca429a4309865e0dc4184815d0bea170c2df85f30ce212ac4018536861310e421d8493057e) (ReplayFast.packedGroup 6 0x2aa125c4fd0495134627b84d080cf13b403340eb89ce03aa05ac4490169009e229802686cf13941b3447589ce11d21f2c3e50a910f1e1f283c686570f9419543e187ca0f821efc3e507bd044e089869c875f0ebc34e43ad875a1a721f9c3f30d390fd61fa869c87b70f6c34e43f187e21a721dbc3b70d390eee1dd869c87730ee434e411982321a72274c2c90819134e03b867e898b09a43a244c1840a082427085110d2912fe19b8077087e197a01dc03b06a512ce07381dc8957020433d41e384f6078a254c477089e050c056417186f2220a07cc8df011a05c2031c06301f203721fec20f07f912963c582ce88bf1d1c472440f84ca1af2131c40f0dca001a116c2c9045908c61048263044504be0fb845e815f172c36580ae805b059c103803304621ec40778753029a073c02c802c800f001c0d08043025d10b6362841e87db0ed4213423b84760db20e2c39f089a0a6423b81c5099213341f640ed885a03b20f3c42d03cd078e0f186a08947232c3504251885a0942027c04f0d410446216811083d707ac35042ed85da1a82093c1270d4106fe0df86a089431bbc350449d8e3e1a8224bc83b0d41123e41a86a0891b21f435044898fea1a82243c7ef0d41120e3a686a088c71d4435044578eb21a8221fc71b0d410b2616486a0887b1294350443b89421a82207c40f0d4110e621f86a0886f10f4350441388721a82206c43b0d41101e21b86a087b310b420943c5881a1a821dac4070d410b3e21682ce859b10b416641c585320dec1cf81c50ace0d321d2c6d50d8a233a162c2c5097e05b205cc10d01710a9627e82a4873b1b540a484790f850e5e333862907390e0e1cf8716870309a4192c47d113908361048265044505be104824e812b13d41cb851480cb23c440e40158d4611f435284f104d2145c33485990b7204ec0fb85a5035615dc3b4820b041a005400786910a9a1a7c2c6854900ca1a5c229863b08c612640b74065848619ec04380810d320f1433e401588f2113c01984cf0ffa189433180650a4e02541f28015004102560d583a480cb239410386910486008623c844f03ee19ec01981ab012a1ff4310862b0c4a19ac2dc85990c8601ec3ae838300420194265820b040e15342c683250fa612ca192c479089e02c40b7825880cb11e422780950ffa18ac2cc838302ba04ec33d81f70c4a190c0d58065076a021c2a186990d4a02c425b8723101e1a8204ac3e508f2113c33d813b0356133c03280950c420f6420f8381076a15d2032c6a30392019204ac5cb07f60ffc266867b006602141da80870a861a6435287270d360d641bb83cf05260c9404a43d98b5e1b5c18bc5430d4502561b18361012a0c5a1e2c2ab0f050d2e06781c904da010c07180dd008a0324004433180660cf41b483d907ba0052116c33f014a0db2050c231045a03bc05042a58496004413d873501121cf42998073023a115a0f6c2a505f10776479868e82cb13942e5866b03b904f612f822304120406040869501ef09c433e40ad80ca02b4267813c816b126c0b28434804f009c0fd818a815712dc25e849906462392051c54303da028c3408547020202ac203834b016a0b2c09880f6814707b42a180a30a8e0cc2051c543048a101c33d80a3078a1484398410186621a04080834b0595028e05184ad0595028e20388550fe2063c05143318d2e1a9434e86a1059a2334452869a816b1a5c198867b00521a7422986a50156101c1a5869b059602d421d85990fb502ae34e86a50d2e1a8416688cd01561a6a23ac4fd10490d2e198834b08d308940be824686970cdc34884690d3e101c1a5854909c208541a982b70a42108a234c3310d2e1a7419b86a5085a19ec1a98393092e0ed435144638d1e1fe422fc13b030d0d2e2a4851f069510ae2a3854307010ff627b86de87ef090c348438d8a1e0e321f6c7750a2901463d0805087d307ec0fa86fe87c713cc23a8514878b101c3a886b302ae053c0e54367879e0d9a1e1c13b040e059c2cb8576870b12541c24261841205241308222877b1a3c3fc8804876b021c040869904fb0f0433e424b84fa092c0ea8532874b1c5447286a303920e421cac5430a8e00521c1c1f707290c0e36585bb093211240b386dc82f714c429b81cf09f102d61bb83cf07ca13941ad861d0c1617a42938697059608ac19188cd10ea0e4c3508107021a0c0c1b1809b016a1a44120868108a60b8c2ba817a860719dc31584c9099a0e0c2988493111a0c0418183b5082e0e921dac44d074b131421b4173890a05ca1d0c4770749052e0a588ae80c7038403180dc873b145426384a6805f00bc0a9801c83cf119c0f384a8872b113c09f8186862313d41cc83108353066c0d44233874e08ca0ffc4f503fd0c4e2878872808f2324023823e83c30c4c0f0422f90c21092049c22d045e05ac0b48092834f0ddc378406781360ddc1e781a680730aac17582e700ce00e4009884a872313c43b941a787ee1ddc0d388688697135c2818505069506662ce8198871f1444270438d8a220ac21c2c401085d078e27381e2870300cc0bd40ab866e02ac370433587020cd41b0435d8a0e0f121a8c01b00110d2e1588350866300cc00a412d88fa1472076c469025a104a075c66b0b7603b4075873b045d0c4619883848403023410040b183ee02c216ac4eb05a9)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6019839480d709ec27e866b00da01aa04bc0f304b100ee067803b0c0100ae191837505821ffc149829d05b614743bc865d0cc619942e585e30c4a17bc01588ba80c7072c1a9404388f6238201dc3b9008606f401d8353039601141728359012e006c03140df8cba19a42dd85b901bd012613380490cf908c61dc867c831705740c541ff8da203e20e9c375068501f613585b100f9073e34a81430461043e08784b7039a073c15c415f823a1b0208fc337087d03e603f81ff0466224407c85ec81d7050c10385bb07fe057c15c811f03a603aa184c3370f161b8437e823b06a60e341c384d285e3227c43d8363105a1f8211fc1fb113d01960a88064801b111400641e582ce07ba0b7c2090066171c36f845902dd068e20881a308d5077e23b889680c707940ef805c808f0e4c1d4867d00c6011a0d5c23f0d1d02de05b868e809306ac0244115822a1a3a023c0470d1d098e131868e800f001c34740d581aa1a3a0dfc1bf0d1d0b96414868e85c306ac1de418b83161a3a017c02f0d1d00f601e868e82e705cc34742a786261a3a143c2870d1d09ce1ae868e839306ac0e4404380861a3a138c61b0d1d09be478868e84db1f04347425d90ae1a3a113c1ab0ff108962f5868e83b71ef4347404180821a3a0ddc1bb0d1d06960d2868e8347068c34741d9890a1a3a022c0450d1d06860d0868e83a309cc347415b8356056a0e3c1c70d1d070e0e1868e838309bc347415382a61a3a0acc1590d1d06f6136868e831710442c1418180fe153a087c1d903b60ae202ec1c10d1d00ee01d868e80af043c02b805d0315037e10380df0266088a01dc3b90075037e10382230282037a006c16705aa050c31b85610b320034016406580ca1a3a03ec6d100f9037e06f855281eb0a4c29b406f897a074425a4015802a02cc234401582ce01bc00a8181089e114c34f86a50e2a1a8c34b852b0c02081c07a4181837a005403780a307c90056229844f044e139c0b3806f0302057c112817d0cf61a7c34c8697090e10ac103869b002a1a8c1f2832f0d1e13c4045867d0aae08fc11185630b5e1afc1d383990dbe198c44882f1080908fe08b80cf0696010c1d783bb047e0022113c06f0d49060e23e84c50aed05460a8868e82c721442218339062a0be2037c1bd062e059c0ae83b5082610f421d8493081a060c0c08163044a05f4229869708ae106434d806f05f20a9c246846d11e20c343478513044a07243b485b50d7e17bc33182ef0f02091c33c84b9012a224407287cc80df0bcc2858513076a08943c0824700de0fb424e846d092205440ac8009068213843198695041a17fc207406f857e0a4c15582e50d320dc4197808b073e19f41a6806f0bee172c322879e837311f413481b90ed107de41c820c83e70b2421f8481081907be27586068353196c421413f827e11440fb83230351078e0fb81ee816f0ce447880b6835b0f44261417b87462082065c0cb0d1d05d622e840682970e7c28a41358c0a21d208cc4770f39044e0f3825c820b145427a813481fb0dc41a6409782260462035c7f70d35018626b85030a0a07b41ab40498d32041434786970a3e1a7c024825f04e21a541048261074a16bc33587d30a861c54030844f0d020904348814b118a1a6a030c51f0d3e09842da86c308f2052420f82930d0501261e085430d4a147c34f86970066144c1ca87150cf6008434082410d2201840a5869b1062019c34a82750092089c280800880c3081c019849900d6233c1fd830908820e940fc81f3035a1884315862506421b2c33580970c861aec0bd84f901fa0f2c24c82c30bba17640f1872f096e018419081750ab1078e239847f079a21b42f64105820a1a620cac44d08f20652082c68f020a09c434a868301460a4c34f844d029211e42168260835311e433087d6820b1c541e08683020a0d4a0cac149083d041614983c105a2144c34784d7066e0ce437581950d3611b434f829106ea11340a4841f01c618a4082861910ea0f3c4604195832a201c17c417989fa078a075c5bb112a037c00681fb01d5025e0838281012d052e073839a81eb0ed42318731026211b43df406d866e01b2075c5bb040e14bc15c80ef0ada15542cd854d029606a204bc09701d60f4c07a405b88160864270402b864612d40e882e100b6061401585650ad6027c0bc442188da1084294c52909690a96152820c889703bc2b8421189e613d42f6400d801a00440c440df8422037a12cc4b704b212d21cdc3370895096603085a88407103c12c407d840609ac1cd807d112217b2225c2c9087e112c370453d878a23ba276c4490f6d12c60b387490d9a12c2225c10307c10c760b3852e815f13b42e586cb015e1e54219809d0ef5008e22582c102ce13b4197834d0bee17f42e586cb015e162c3ca8433013a0b6416f840308020c7401186c08a6f0ec43a7424d899e131c126453588ee1472240c15d012214ba21bc8df0aa9089e3e88852828b05741138865086d02b624080ac826b0f8c09a8515098e105c0a2829f0d8114ce2ad86d2815b0524056452f80661e1a08cc11900a514b61da81e280c7144406680628a570aac1dc835889cb0cdc27242a3854617542f645298926101a290c3450855147e051842a89f70ed439844e585920da2152c4e70549024e2758092872f11dc1cb40ab888e) (ReplayFast.packedGroup 6 0x9e4070800900e201640a0813311be031406d40e18b761ec413c80330ec61b2c2e3816709ee082408d8125084a11b428b86690b72083403f81410302237c06dc333049e05bc0cc40bb879a1a0411c869100b60dfc02386950d4613dc067801f0d3e037400a80330fe603cc1c785bb0b8e138447287b1063a0cb419e834100120e7c13c83fd0d36046c0fb8181080202740a0820e80b7011c3518695003e1a7c1e68681002a112413780cb084a01c4098823900b3016434840478116007c34f80dd037a011c0658511019a18cc12d81a10011011e0de801f0d3e086c06482a7062609bc3b282f8802b007c34f83b50a3e005412f81c9019e22e402d80470436086407c405b879a03f400f869f0a3e005445c80cf0392097c1da834505da045c1898511019a0cf402d8009008a021c33d80e101b60e1c05d836a822f0d1400f869f0a3e005445c80cf0392097c1da811681fb007c34f851f002a22e406781c904be0ed41a28213008e03f408bc26f06ae0a1c24e822f03c20d4418780c901c103f610982f30a220334152822f04b60e240dd80e0808f0ed402380cb0a22033412d81a101f3002406ec1590ec1032e137835701960022023c3b50626032413782a70619005600a801f0d3e011c09883cd0d0204ec244826f08da147c35188e50e8e19a42dc8237079a1a04079866b0b8e16ec121869104d6022c34a8117075e06f406680dc802b007c34f851f0d460f3434081890c8203cc2dd804702620fb4149813b091209bc23683b5073e08cc04386630cf617ec121869101d61a6c06f833d002a05fc0f9879d0d2d03ae19780fc808f08dc07586bf0cc616bc00f869f0a3e1a8c1e6868104861a44103814b11ca022c3a387b5030603e42368695093a12240de8151008e0d420a5c0eb0d7e198c2db855f003e1a7c28f86a3076a0e7c11983830a3206e4236869509de132424e8489052605441a8834d04360dc4270833f0d3503ae04382230cf6081c1fb401f868a0f1c00f83cd005b12a4340401f879a1a041a2801f005a1d241e3402d803e021c33d81c505a20f34340844f0059007e0e2814b010e19ec12f8299079a1a040a1834508561a8c0e480cf073e0f6c1cb82290abe007c00b84c9069a0dc434d82c9045a0cc40038008803f0d140e280870cf610ac3518265053207241e6868105260f7400f83f7053e0a840a1839f072e18642f9847705a2113c01980eb068e0d2432e86690cc619942dd85990c4a17bc087814d031a129c237815d03f60fe427482f10d35071614c8345038a0f1a0a5c345078e0b44043867b079a1a04227814b0e9200b6310862b0b761664016414b879a1a040a18299073e0e5c2af80870cf600c4002814b09920f7414982a9069a0dc434d82c904860cc424783c505f10f761e68681028611dc0a584c7094e189432184f309920f6c14c839f072e17cc227803305de0bac18d82bf059212d425e806f0d36127c0fd837106c218f41e8855882970f34340814305320e7c1cb85f308ee113c019814b002e198c3328293053e18942f782ef05d6129c237831b057e0b2426684bd00de1a6c0fd889f06e20d821edc2990a260eca14cc0870cf60f3434083450856239435184f10116045c1ed81ab06960e4c1f9801705260a6434b803105dd0f6e1e68681068a10ac1e9c4a90d4500b61218691011a00b21e6c245046d0f1e21586a2835707240d543c1849a0da216dc37704821a4404d82da877f10ac13e83bb0c9e0ef60ee85248777039c215402b816600aa069c0d3078d034606980d081b7036c33e40e181c219f206ec0dd0cf907460e8867c875f0ebc33e4045808a19f21dcc3bf0cf90336066867c81b3036433e40d781ae19f2063c0c70cf90326064867c8767149c1f243a98a4e0f821d3c5410d490e6e21d86a4851b0a34352428f851e1a921ccc3dd0d490e5629f86a485170a2c352438f8a161a921c6c5090d4908a628686a480470dd4011402d828600b207cc4fd01f1011e10d8046828b08a40a241ab835618020c0c08b030105be27f816e8077072401d41e38892078a131c21904c50d9e00184be86970d2c300435d8412134208cc44d02310d5e0a88286868713ac371431789c613b2056c26901590c4e2888630800f08640034041842614f2017c041005d0456204811483ff16c436882230a3a04c418940df8066037a0c4c5b103fd01660b384f704ca08342d785b50d7e16ec365855d0cc60ae40c3818900b220bc18b84af0a2d0c5e0198431080602342a841bd837a19f2189c46d091109de2be8516849b0f6c352420f841e093412782770b3d038e071867c8113022413285bb01e50c3624682f885cb147c35142db8a5e20cc1b342c7879e0ddc24b41d988a61a5a08ac1d902290a96109838e853b0ecc33e427b84d21e92135c20704ca0a920afc6d1112201ec28c851d0e66131c27a808508f6088c0af843281970abc0654147810208c4393400188fa147433485b900f6198c2f1865d0b760ddc10381b90ca2026c3d280fb026204dc0a3852f0d3e00040eb8409084e212c2c782930d2e0d0c0b64183827613c40c142678d221a7c1638696820b02ac34b40d581aa054c02e40eb80fe0e7c2278477006602541f181050d821884315859901d507160e2869684670e7c28e4117822e19f207cc7f30a5903ce2d7865d01f1)) (q (ReplayFast.packedGroup 6 0xf3c02cc05906c6124c45a405f87261dbc13e40598b9616ec04d83cf00ce0514297405780421a040018699048a119433d404780421a04122867b0a3e1a7c02c85af020200c6010868104821a443e9800300d61a62010c7d30a3e1a7c0018699028601b433d805f0d2a13f40108523027a16bc01884db065a0cdc163869a80431f4c02f869509fa147c34f804700da008433d80030d321a5c227803300c216bc2db85b50cd61864361807900ae0e4c13e83d702120f140d3869b066e128203cc46d03ba03d4456406180061a6428f869f039e09f403080e70779017e28f869f00da00840be824700be09cc1dd81dc80bf084c0e080030d3209f41d883d70082076c153833b05120342023c04700da19ea023c51f0d3e017c0238081077d017e09f871480b7047c272810301ce0ea202cc08100b10146001800d0d0201440248193074901460068681048a19ec1208691008e1f4c0018699001a1a04122867b095a1a6c1bb83cf013620c40b286950c42141c01188bb04fa1e22023c08103a1003602884ab00061a641fd814300a2011c31187d309321c54220841b0526003431a878b0d35014602888010c5616e4001869904fa016402b84b301621f4a02cc1d101ee098434a4057800604a434c405180061a6413e846d08f207440944047808e12643e940478c5e0b543488243095500d635182410d0222e4254403180060d4c34c400d8166003200fc01f0d3e0b44040867b001b09141218681001a1a42011c2450955007e001869901460aac00a801f0e620d641aa8389062a034a00fc00310221a6200ec28b02260e9a00ac0030d320aac00a82e70bae0b3a00ac0030d320aac1f983588007022c1e68681002a011c34b85210d4600d4011801f0d3e239402884f10932102c224801d059e000c00482af02b20114173812306360fcc1fa846d110e038a001c3cd0d02005429086a3006a008c472849907f211240018237048606ac34881890c5e0d0a00ec5210d4600d401188e509e2005424c84db07f20f3434084490066007401882470152067c1b683c9057e20342984031800600d447283cd0a421a8c34080150892090c3d681ab0d220f24079816705fd00761e68681002a011c34b85210d4600d4011801f0d3e2394028840b00120abc0ac8045010e0074018867a80a307240f14035846e014402386970a42007c34f80350d360ecc1e680230d46102c20484dd09b613541fc8681002a11241218691040e059c0f7859101e604bc12f80cf00ae0dac1cc839505f2095c13880c90011015e20580a5017a00241578159008a0072028c0350d360f3401185210d46136c1fc8681002a112445c808301e619ec1218691040e079201ac08b046e00d42fd86150bee1b2c2dd83710a421a8c1cf802307f20f343408015089200cc05982430d22059c18e86b50866027c1af805e806b00541ad82cf065e011c34b85210d460e7c00f869f0046102c26e84db07f200cc045808701d619ec149824305ce0bac3488031006a02f405f820700120cac03c87a901920d2c3268694808f08dc168801f0d3e011c02b82e4808f011c1e68681002a112400f869f06460b94134839f0649011e168802307f200541e686810066148435180870cf6015c1cf837b0646016434d832f05820144023887f04ca17e41e883cb01d601fc0468221043e0a542c2821109e615441f4805b0be1016600a82cd0046136c1fc83cd0d02112412183690d220f24103816703de122a02bc015059a008c26d83f9079a1a041218691040e036c34d83c106da024442e4023803e1a7c28f8022808f0dec30185e1047a074c14a80588047011c34b83cd0d02005422480330d4608e4348820702ce02241cf837b0646015c3d8831d01de028403e869b0582008c02882950536099405785710b2208840c340a186460dec1cf8167057a1264278830b08f611c438187d911c606a4013407d86b608e434883cd0d02005435181670112011c34b837b0646015c18e8091073e0b3403e861307ce0f241b7407d863a1ec40778167040e112401986d1031201fc3bf8087044202842b885790af6061c10085c90b22100c14286cb0d69015e1cf84490b7a17042e1807d0aba17bc30c80870e220f9c38080e900ad022647283cd0d02005402382cd0d4608e434880db0d36037406285b104f61b440b382070d2e112400f869f0066126427881e901120c2c1408823031209d434a825f06861004070809101760db41b786770cea137c26b83c90b32095c01380c306221bfa070c1e904ea0a0424c816700660c7418185bf0b2219c401385310fbe0f241bf836911a209bc26b833f04da0954004822502b20ad421440dd806618dc2e285610ce20c7404880ba81b7031436882070d2e00541e6868100660cbc160837311ca1264278830b0e1e1fac411853b0b09031600a83cd0d020b3434b80330b7a18bc337831d012202ec34d82c1062e239205dc36f0792223c126405b90be16840b0819b0add016616084490c5e0162028c37b05820c8c224839f00a20a54019832f10fe03cc0c486cb00b317841c280b50b25011e1e68681002a112402382270a421a8c1e182390d21011e00f869f0a3e011c34a801f0d3e03741688015079a1a0435180cf00b60dfc05d82150d22059c27b8209089200cc079808b0b76171c36587b10ec6) (ReplayFast.packedGroup 6 0x199433382070b7217bc2bb8037026215cc42583a30d2e2224472403780061a64002869f04821a44103800d0d4611ec2bb8131035e212c0824035806200343518449064900c6002869f063e0c8400a86968057132c18f800d0d4611ec472849910810096224847b07460c843978779096a01bc14581fb09260e9c44c83c9020e0faa00fc47b0086117a000c0050d3e0a4c180800107f2133c263800d0d4611ec001869906b20d5400e81c90a3619a42dc801f0262109a00fc00d0aee1a8a000c0050d3e000433d800d0d460a4c18082450d02112417e80030d320e041ac8355003b0cec018400181020bf41808293001a1a8c23d82fb00061a640158231053a009417c825f01b2147430683550cce137c19683370c32007c34d81bd06ee00041f3869107920f3c00e402b80060d6434c402585fa0c04149800d0d4611ec002869f00061a64118860d06aa137c196833b066e1a6c1bb801f005613c4012851d039200c612e80b6804b09241bb865d0cce16ec30c83e707de0f241e8810d004a1a4404d86510a5e05ac26c402b801a1a8c23d801f05fa0c04019817b110219741e483cf0dbe081c3488025851600c40f38254803f003435180330d2a033c27b820904ed001600686a300061a6422083fb08ee001400f802511ca00ac3318625082e0a4c01a82fb006d00d600686a308ee0fec220802b0cc6189420b88bd02720014001801f048a19ec04282d100f6152a015c025000a007c00188e504821a4400686a3048a19ec168847707f61104019840f012a00ac279804b093600d42dd85cb0d9600fc024843302d20ba42f8403f800600343518005003e091433d82410d2200944728477081e0254015804b09361104056817d07f60bec1d18321008622e40288293082e18a431285730c86021425e8055007e07f42b485ac80a30094002801f00061a6401b88e4806b0034351802b09e6000c34c8005003e11dc01288e5012a1104122867b05a20fec3108035082e0bec1498037894a00da025c4f305a211dc1fd8441009618fc141803480970b4423b83fb088200cc2dd85cb0d961ad421782bf00920bec19084b50c82188c20b8293006f0bac17380370655012627984c9006608442f885d90b9a0b0c1bb8651035a0a12015c02500061a6400686a3000a007c23b88e5012a090434882070882091433d817d05a20fec019817b0a2a0e4c0248495005618fc32086df0c460cb418c4049840e003435184770066000c34c80350dbe0cb41a940358c4202141518416805711dc28b817b012a103c22080ad096a0ca40158621044222f2015c441096e0fec01985bb0d96043c22d81fd02d216ac2cd81970ba10096220800d0d46007c05682410d2205f423b83fb09e2009424c865d0cca1b2c33585ef0d6a202c04b87e2804b003435180030d321d1c1d9803a803f00343518477088200cc34088010c42189433586630c86007c27884b10932080a00fc681001a1a8c23b88010c4a198c20780250d2a110420a80030d32090c01a84a9015a097c00f4025801a1a8c23b88010c4216ec20a869111461dac225831c803f08a4123821305160092002c00d0d4611dc220841500061a6434b80050d02200431286630c86103c34a84a904be00ec45c81c911161e74114801f04260a2c1218025807a076c088825707b2216c03a401f801a1a8c133844b114500161208691040e1a5c00686a308ee0fec220803300061a6400287c7065a0cdc13b869b09e213cc27a82c111ca0c8c1ba802b0c5a1ffc33d849b052e007c04d80250dfd00f60de803c800b012434b8415001a000c34c825f007622e406781c9076608a4002802f007b068400380cd04b500be00186990396197a002c323001a1a8c23b83fb088210540018699000a01140a9803d0096138437283370d360b041ba87ff05260d6401783b900a60be406382a6809703b412881c680930034001869909be012412f803b1172033c0e483b30432086c0048353008a0a741dc822501aa0a3c06382528093137c00686a308ee0fec22080030f8e1a62023c15d0369007e04c801e806308a414583a68043126c2ef85e30d96190c21a81cd0975007e08383d10269003601080030d32028c34f800d0d02090412280310d36007c1668234803f00c434d80210fa6126400f80030d3209f439340318042000c34c80a30fa61c5434f800d0d02090434882450cf601440a48441093220c41e7806706ee026c0408695050209fc0b2827d0c7e09cc236825880431c5428f869f0fa6000c34c80210d020914120867b0d22011c34a883100621a6c2ef861100b61a5c11a844d06460df415f82d90526017c43c4047808e008434082410d22000c34c82450cf61f4c28f869f0a0e01642bf86110c42015c34d809b079e019c1bb808101720a0413f827d009614942c7846d00921f8416d816d07fe047420e40498a0e000c34c804700b215fc010868104821a44122867b00ae1a6c040827d0a4a11b43e9806704fe0a0430883cf06ee026c05c863f0c4216bc28f869f089a0c8c25e85a900920e7202bc0030d32015c393405980421a04120869100061a64122867b0fa616ec03080590d360cdc39381f3078a0f5a02cc66b0b9600cc04d83cf06ee0162030c66b0b96008434082410d22000c34c82450cf61f4c019869706fa015c393869b0136))) (q (q (ReplayFast.packedGroup 6 0x5e00080030d3212241a9872703960b2c241812703d5005600083c505ea0a4c00686a300061a6434f8477002a0e4c00f80170d2e0aec3938291089a006c01084930736119c22e8847072207c433181c30c4a065200bc0150726007c34f8001001a1a8c0018699055a12a43408245048219ec34887270d36026c00b866307220e6c2518062802f081c35f85bf0dae088c1a9852f0262137c0c581ca802b0034351869f08ee0a4c0028001078a000c34c8019003e007434a801709ee138442d851b0cba00541cd8021055a072c1ae84a30d01008600082cb080d007600c801f0d3e0a4c00282f5001a1a8c001869900421a5c22685350cc600943128195034a0072013c28d051605da012c00d0d4611dc3318625115a008e0118680803b06f400e40218032007c00686a30d3e0a4c00280030d320ab42548681048a090433d86910102081c1a980fb09be00f40e5401f8526001417a8001001a000c34c825f1172033c0e48263034a00741568062803b0aec1a982910036137c071805d00d2095200cc69f0526001400083c5001a1a8c0018699069e138400e825f0076033c0e48263043606941a88009055a006434b805d089a07c408c86410c461b440ef401d80061a6400083c5052600141a784e1040a0034351869f08ee005c020821904361a441a88009055a006434b844d003e1a04122801d0cf60ecc0408230803f050c299401d80020e6c1e2800d0d46091433d88e508260e8407d8191034a06f402e4017801a1a8c34f847700020f1434a84f70a36197433485bb0b7200541cd82050d3e000400186990446050c34082450482128c33d8691082608740ae83670cda14ba00ac00d0d4613dc0008014800b00041e2800d0d46000c34c84d709de143c230838d0d2a033c10480050d3e1dcc32e83530726005600b8681048205e43484005801a1a8c00080030d32122409885630726193a000c00d0d4600cc0018699000a1a7c0008015003e115400e84d709de143c327860d071a214434a8393052612643da8697059a082432e8663088e171c33585e30496202c23a83c90d221b8434d82c107aa090c29c83790cf5007e002869f00061a6400f835906aa1c1c19c82f9062a108a00fc001000a1a7c01980030d320a4c15582b10d2e0b34385800f0056111c1c9838706461b8434d82c103a60dd42ef85e300421b2c30a83850216227c1f3401d802a0004002869f001a1a8c0018699004a19ec0188681003e00741558697059a00d434d81b7004e1a4200ec015000a1a7c00686a300061a641ac8355072604b400e402786f20b04014844908aa00cc14982b7042a009c31c85df0bd217840e585cb0d9616e408d815f00f60cd404286c0806b0094002869f00061a6419b836d06aa18e403b82b7006d007e01886810892009433d80050d3e102400686a300061a6433185e3006a212c00f8697059a11b423e80290852045414980270d360cdc1b6863900ee00de10a823a806b19a42cc85b9004a00c433d8681002a001434f80030d3204c411182050c720cec19b825d059e0b8401c8696803f198c2f186690b320094018867b0d021124002869f08120bdc001869910961a5c01482e104de04542148293003e085431c83370d36009e160837905bd007e33285ef0cd216642dc865d0b761a0422480150d22059c0878027003d00c6012867b000a1a7c20482f7002a0034351803300061a641208691040e00c401a865d0cd219942dd85b90bde088c0428131109605cc2128697059a04dc22e84470156043c0fc88990126039440c827505021a541d388e506120f7a01ac0030d32003435180050d3e102401882410d22055c00a851d081e0e4c34a872706a6110c34d81cb0d2e053c0238216806311b423e81550849009612282430d02112400686a30d220094002869f00061a64018817300061a642c48393000a1a7c00686a3026209740fb821b0d2900c608a840902e605440e584e080570eb43854025844e0f0a00ac00d0392033c45c825f000a1a7c0018699001e001c17c82b107720d62000c0050d3e0034001869905f6000412f88b9019e072400782f9000f0454287800703960302007c29d0e15000617d80050d3e000c34c8035000205540b982f90e16008c14e40018d020054018800d0d4611ec01b830508921de428e86630bc607d40fd865d0b7619a42dc801f000219942f7872f0cce1864111820d04161a5400782290486009433d4001889200c400080050d3e000c34c8131030a212c34b82cd03a60b8c34d837d014e19ea00fc6810d22081c0b3852f0572088c0778073086d005634084490062001434f8033002a1a5c015803f0bce007c32e86690b761b2c2dc8599008602cc121869102ce14bc15c80df0446009c077809d0582237c05a85548087001434f80150d2e1a0400186990cf600a40b881470d35007e006801f0d4500fe01b8305001a1a8c23d86670a3900de0188001001a1a8c23d8037060e199428e40378d02112401a8031001a1a8c23d82fb000a1a7c001869907260eac1ac83530c9e1c2c2c482b703960be4137803d03461a5424984f7108100d600686a308f6001434f80030d3200dc34084490276089c01a83c307260c1434884430366090c34b85a30cf61654170403780061a64002869f000200c400686a308f6090400f86910cd2) (ReplayFast.packedGroup 5 0x1a04037810b07ce050c237889e80271a7c007c1750939002e0018699000a0d5419b833906b21c1c00480070d2e0034351823107720c8c17c800f022a002c34f869508ee113427b884109260082005c00f00061a64002835506720d641dc82f909be06f400582a6801f000c34c800506aa0ce41ac83b905f200343518231000e0cdc165869b07261c1c0048697000211f428e86670c3208ac1cd840680170014001869906b2035c063835506720ee417c800d0d46002408a81a501aa00b434f4009800e1a5c0028001001a1a8c001869904be00ec45c80cf039218341ac83550e0e003c13183930772137c19b81cb05f2089412d82550d360b2c08a804501fe1a7c06a868102860e5c30c822b0736002c21c4007800a000400680030d32001c004825f007622e406781c907660ee414e822504520be413183c50736104c1aa800b8452137c0e5825b04aa011407f80d5004d0026003839300061a640008005001a1a8c1aa870706760ce4004869f09f60fb4065846d02c61174098851d08aa104c0fb88b70cd2063c09086410b72169c340815b0db2089c00580130416187c0d882ef0b3a0c6c0ce81d5097100260018699000a0d5419b869b065a001c1c9800105a20034351847709521474340865d0cd2091412085bb0b9616e433d86910ca2081c040809b044608c429781390d6e075c162400780061a641ac800580061a64002800703da1c2c00686a300061a6400382ab0d3e00140f6829d117212a40114007800a0a4c00686a300061a6434b80070d3e11dc226800907260c3c17c829d1172009428e4009800a000c34c800905661c2c17c4009800e0a4c15d8009002a003400186991172033c0e4802f109a00f200ac6970d3e1134000800d0d46004434a80150d0202b40df802e802b00341e9401184121a5c34f844d001a1a8c23b8001006600443408245048219ec34880ad081e197433285bb0bde00bc40c810f0946124c12c401182861ce445640098006162434c4007800a000c34c82b10e1600140018699056200041da833909820adc34b8293001a1a8c1c9838b053a0eb437288b9064618cc0ff86950bc219040fb81310102122433d846d048a1a040ec84210f3a0afc0c282dc800b0a4c000800d00061a6417b83c5000a005415b82ab002e0d3c270800904be033c0e48006801308141c98001001a1a8c0ff8009073611742b181310911002630985bd042a1a441c9869700020f1417b82f5001a1a8c001840708260b2c0ae812b0a5e0024048807104360dac34a83c907e207dc0698323026200441f3817306fa04dc047401780020f140018699002e117420387270595)) (q (ReplayFast.packedGroup 3 0xce41ac87070012003435183b705f2003c254869e8017001c0018699000a0d5419b82cb06721c1c1ac8001001600541db82f90026000c34c800d0d46001c002800b06b20e4c0048697089a14d4012865d0cd219942dd85cb0b7217bc0038697089a0034351847700061a640028355066e1a6c19680090066005c19382d705a60d941b080f109521a041208691021e013200bc0070d2e113400686a308ee000c34c800506aa0cdc1658707000214a200ac0030d3200141aa83370d360ce41ac83930012001c34b8001001a1a8c069832306ea0bec18a849d0d3e11dc22683a10a3a19ec33186650cce091431285ef0c32) (ReplayFast.packedGroup 2 0x240038697000a000400686a300061a64306835906aa0e4c26f833706721a6c165800b0396013c34081d9001e0c8c1ba8015064a0ee4032803d05f21a7c34a845508ee13dc008877911020a5c0fa823e801f001c00080030d3200141aa83370596002c0e5804f0d02)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1984585 : (runProg 6 (evenMask 217) (s1984585,get4 s1984585 0) p1984585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h26 h32 h56 h58 h60 h92 h96 h122 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s1984585 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1220,(R u57 Z2499 57),Z3716⟩,⟨(R u26 (R u10 Z452 10) 26),Z1572,Z2771,(R (R Z3984 u32 32) u96 96)⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),(R u121 Z3132 121),(R u71 Z746 71)⟩,⟨Z974,(R u37 Z2278 37),Z3436,Z974⟩⟩,⟨⟨Z155,(R u26 (R u10 Z1305 10) 26),Z2573,Z3775⟩,⟨(R Z515 u3 3),Z1732,Z2843,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u65 Z840 65),(R u56 Z2025 56),(R u128 Z3198 128),(R u65 Z840 65)⟩,⟨Z1054,Z2342,Z3525,Z1054⟩⟩,⟨⟨Z285,(R u124 (R u92 Z1429 92) 124),(R u56 Z2648 56),Z3827⟩,⟨(R (R Z594 u74 74) u108 108),Z1773,(R u57 Z2920 57),(R (R Z594 u74 74) u108 108)⟩,⟨(R u26 Z878 26),(R u121 Z2109 121),(R Z3263 u123 123),(R u26 Z878 26)⟩,⟨Z1123,Z2374,Z3577,Z1123⟩⟩,⟨⟨(R u7 Z344 7),(R u26 Z1505 26),(R u101 Z2734 101),Z3875⟩,⟨(R Z703 u74 74),Z1843,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z703 u74 74)⟩,⟨Z921,Z2191,Z3339,Z921⟩,⟨(R u71 Z1165 71),(R Z2432 u103 103),Z3653,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 (R u26 Z1242 26) 57),(R u121 Z2519 121),Z3722⟩,⟨(R u26 (R u10 Z457 10) 26),Z1591,Z2796,Z3994⟩,⟨Z771,(R u101 Z1932 101),(R u121 Z3142 121),Z771⟩,⟨(R Z994 u28 28),(R u101 Z2307 101),Z3477,(R Z994 u28 28)⟩⟩,⟨⟨Z161,Z1359,(R Z2592 u122 122),Z3782⟩,⟨Z535,Z1751,(R (R Z2855 u103 103) u120 120),Z4151⟩,⟨(R u65 Z849 65),(R u56 Z2031 56),Z3225,(R u65 Z849 65)⟩,⟨Z1067,Z2348,Z3545,Z1067⟩⟩,⟨⟨(R Z296 u69 69),Z1447,(R u56 Z2654 56),Z3831⟩,⟨Z631,Z1799,(R u57 Z2924 57),Z631⟩,⟨(R u26 Z882 26),(R u10 Z2132 10),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u26 Z882 26)⟩,⟨Z1128,Z2382,Z3609,Z1128⟩⟩,⟨⟨(R u71 Z368 71),(R u26 Z1518 26),(R u101 Z2745 101),Z3879⟩,⟨(R u7 Z714 7),(R Z1866 u108 108),(R u57 Z3013 57),(R u7 Z714 7)⟩,⟨Z932,(R (R Z2217 u108 108) u123 123),Z3378,Z932⟩,⟨(R u71 Z1172 71),(R Z2458 u64 64),Z3660,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u57 Z1251 57),(R u121 Z2532 121),Z3758⟩,⟨Z493,(R Z1604 u96 96),(R Z2803 u120 120),(R (R Z4035 u32 32) u96 96)⟩,⟨Z785,(R u101 Z1937 101),(R u121 Z3150 121),Z785⟩,⟨(R u92 Z1001 92),Z2325,Z3508,(R u92 Z1001 92)⟩⟩,⟨⟨Z182,(R Z1365 u28 28),Z2616,Z3787⟩,⟨(R Z545 u67 67),Z1755,(R u56 Z2869 56),Z4167⟩,⟨Z864,(R u57 Z2070 57),(R Z3232 u64 64),Z864⟩,⟨Z1098,Z2361,Z3564,Z1098⟩⟩,⟨⟨(R u71 Z330 71),Z1489,Z2663,Z3837⟩,⟨(R Z647 u69 69),Z1818,(R u57 Z2928 57),(R Z647 u69 69)⟩,⟨Z897,(R (R Z2164 u108 108) u122 122),Z3322,Z897⟩,⟨(R u7 Z1139 7),Z2389,Z3620,(R u7 Z1139 7)⟩⟩,⟨⟨Z387,Z1536,(R u56 Z2755 56),Z3883⟩,⟨(R u7 Z723 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3106 57),(R u7 Z723 7)⟩,⟨Z944,Z2224,Z3386,Z944⟩,⟨Z1182,(R u128 Z2464 128),Z3670,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1279 121),(R Z2563 u58 58),Z3762⟩,⟨Z500,Z1726,(R u56 Z2811 56),(R (R Z4070 u32 32) u96 96)⟩,⟨Z799,Z1957,(R (R Z3181 u58 58) u64 64),Z799⟩,⟨(R Z1046 u5 5),Z2335,Z3515,(R Z1046 u5 5)⟩⟩,⟨⟨(R Z188 u67 67),(R u92 Z1373 92),(R (R Z2642 u116 116) u123 123),Z3801⟩,⟨(R Z571 u28 28),(R Z1760 u97 97),(R (R u56 Z2883 56) u64 64),(R Z571 u28 28)⟩,⟨(R u26 Z873 26),(R u121 Z2096 121),(R Z3236 u64 64),(R u26 Z873 26)⟩,⟨Z1109,Z2368,Z3570,Z1109⟩⟩,⟨⟨(R u7 Z340 7),Z1497,(R u37 Z2719 37),Z3866⟩,⟨Z688,Z1839,(R u121 Z2941 121),Z688⟩,⟨Z909,(R (R (R Z2169 u74 74) u108 108) u122 122),Z3328,Z909⟩,⟨(R u7 Z1148 7),Z2409,Z3645,(R u7 Z1148 7)⟩⟩,⟨⟨(R Z436 u74 74),Z1565,(R u56 Z2766 56),Z3940⟩,⟨(R u71 Z739 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3116 57),(R u71 Z739 71)⟩,⟨(R Z966 u67 67),Z2232,Z3424,(R Z966 u67 67)⟩,⟨(R u56 Z1198 56),Z2488,Z3708,(R u56 Z1198 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1233 u96 96) u120 120),(R u57 Z2503 57),Z3718⟩,⟨(R u10 Z453 10),(R Z1574 u32 32),Z2784,Z3991⟩,⟨(R u71 Z749 71),(R u37 Z1913 37),(R u121 Z3136 121),(R u71 Z749 71)⟩,⟨Z977,(R u37 Z2281 37),Z3445,Z977⟩⟩,⟨⟨Z157,(R (R (R u26 Z1310 26) u28 28) u58 58),(R (R Z2588 u116 116) u122 122),Z3776⟩,⟨Z520,(R Z1734 u33 33),Z2845,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u65 Z843 65),(R u56 Z2028 56),(R u128 Z3200 128),(R u65 Z843 65)⟩,⟨Z1056,Z2343,Z3530,Z1056⟩⟩,⟨⟨Z287,(R u124 (R u92 Z1430 92) 124),Z2650,Z3828⟩,⟨Z599,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2921 57),Z599⟩,⟨(R u26 Z879 26),(R Z2112 u97 97),(R u128 (R u124 Z3291 124) 128),(R u26 Z879 26)⟩,⟨Z1125,Z2375,Z3578,Z1125⟩⟩,⟨⟨(R u71 Z362 71),(R u26 Z1506 26),(R u101 Z2736 101),Z3876⟩,⟨(R Z704 u74 74),Z1844,(R u57 Z3010 57),(R Z704 u74 74)⟩,⟨Z922,Z2193,Z3341,Z922⟩,⟨(R u71 Z1167 71),(R Z2434 u103 103),Z3654,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u26 Z1244 26) 57),(R u121 Z2523 121),Z3724⟩,⟨(R u26 (R u10 Z459 10) 26),Z1592,Z2797,Z3997⟩,⟨Z773,(R u101 Z1933 101),(R u121 Z3143 121),Z773⟩,⟨(R Z995 u28 28),(R u101 Z2310 101),Z3479,(R Z995 u28 28)⟩⟩,⟨⟨(R Z162 u3 3),(R Z1362 u28 28),(R (R Z2593 u116 116) u122 122),Z3783⟩,⟨Z538,Z1752,(R (R Z2856 u103 103) u120 120),Z4153⟩,⟨(R u65 Z851 65),(R (R Z2061 u103 103) u120 120),Z3226,(R u65 Z851 65)⟩,⟨Z1076,Z2349,Z3546,Z1076⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1469,Z2657,Z3832⟩,⟨Z632,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2925 57),Z632⟩,⟨(R u26 Z884 26),(R u10 Z2135 10),Z3317,(R u26 Z884 26)⟩,⟨Z1129,Z2383,Z3610,Z1129⟩⟩,⟨⟨(R u71 Z369 71),(R u26 Z1519 26),Z2748,Z3880⟩,⟨(R u7 Z716 7),(R (R Z1868 u108 108) u116 116),(R u57 Z3014 57),(R u7 Z716 7)⟩,⟨Z935,(R (R Z2219 u108 108) u123 123),Z3382,Z935⟩,⟨(R u71 Z1174 71),(R Z2459 u64 64),Z3663,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1274 121),(R Z2537 u97 97),Z3759⟩,⟨Z496,Z1712,Z2806,Z4048⟩,⟨Z788,(R u101 Z1938 101),Z3158,Z788⟩,⟨(R u92 Z1010 92),Z2329,Z3509,(R u92 Z1010 92)⟩⟩,⟨⟨Z183,(R Z1366 u28 28),Z2618,Z3789⟩,⟨Z546,Z1756,(R u56 Z2875 56),Z546⟩,⟨(R u26 Z866 26),(R u57 Z2074 57),(R Z3233 u64 64),(R u26 Z866 26)⟩,⟨Z1102,Z2362,Z3566,Z1102⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1494,(R u56 Z2666 56),Z3839⟩,⟨Z652,Z1819,(R (R u57 Z2929 57) u58 58),Z652⟩,⟨Z902,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3323,Z902⟩,⟨(R u7 Z1143 7),Z2392,Z3632,(R u7 Z1143 7)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z1546,(R u56 Z2757 56),Z3884⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),(R u57 Z3110 57),(R u7 Z725 7)⟩,⟨Z947,Z2225,Z3388,Z947⟩,⟨(R u56 Z1186 56),(R u128 Z2475 128),Z3675,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1280 121),(R Z2565 u58 58),Z3763⟩,⟨Z503,Z1727,(R u56 Z2813 56),(R (R Z4071 u32 32) u96 96)⟩,⟨Z811,Z2011,(R Z3183 u58 58),Z811⟩,⟨(R Z1047 u5 5),Z2339,Z3519,(R Z1047 u5 5)⟩⟩,⟨⟨(R Z189 u67 67),(R u92 Z1375 92),(R (R Z2644 u116 116) u123 123),Z3823⟩,⟨(R u92 Z578 92),(R Z1761 u97 97),(R (R u56 Z2884 56) u64 64),(R u92 Z578 92)⟩,⟨(R u26 Z875 26),(R u121 Z2100 121),(R u128 Z3245 128),(R u26 Z875 26)⟩,⟨Z1112,Z2370,Z3572,Z1112⟩⟩,⟨⟨(R u7 Z341 7),Z1498,Z2722,Z3868⟩,⟨(R Z699 u74 74),Z1840,(R u121 Z2942 121),(R Z699 u74 74)⟩,⟨(R Z911 u90 90),Z2170,Z3333,(R Z911 u90 90)⟩,⟨(R u7 Z1149 7),Z2414,Z3649,(R u7 Z1149 7)⟩⟩,⟨⟨(R u26 (R u10 Z443 10) 26),Z1566,(R u56 Z2767 56),(R (R Z3945 u32 32) u96 96)⟩,⟨(R u71 Z740 71),Z1905,(R u57 Z3117 57),(R u71 Z740 71)⟩,⟨(R Z969 u67 67),Z2234,Z3425,(R Z969 u67 67)⟩,⟨(R u56 Z1201 56),(R u57 Z2490 57),Z3710,(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1235,(R Z2511 u33 33),Z3719⟩,⟨(R u26 (R u10 Z454 10) 26),(R Z1577 u32 32),Z2786,Z3992⟩,⟨Z758,(R u37 Z1914 37),(R u121 Z3137 121),Z758⟩,⟨Z982,Z2299,Z3467,Z982⟩⟩,⟨⟨Z159,Z1341,(R (R Z2589 u116 116) u122 122),Z3778⟩,⟨Z523,Z1749,Z2850,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u65 Z845 65),Z2029,(R Z3209 u122 122),(R u65 Z845 65)⟩,⟨Z1058,Z2345,Z3531,Z1058⟩⟩,⟨⟨Z290,(R u124 (R u92 Z1440 92) 124),Z2651,Z3829⟩,⟨(R Z621 u5 5),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2922 57),(R Z621 u5 5)⟩,⟨Z880,Z2117,(R u128 (R u124 Z3296 124) 128),Z880⟩,⟨Z1126,Z2376,Z3579,Z1126⟩⟩,⟨⟨(R u71 Z366 71),(R u26 Z1507 26),(R u101 Z2740 101),Z3877⟩,⟨Z705,Z1848,(R u57 Z3011 57),Z705⟩,⟨Z924,Z2194,Z3351,Z924⟩,⟨(R u71 Z1169 71),Z2435,Z3656,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u57 (R u26 Z1245 26) 57),(R u121 Z2525 121),Z3739⟩,⟨(R u26 (R u10 Z460 10) 26),Z1594,Z2798,Z3998⟩,⟨Z776,(R u101 Z1934 101),(R u121 Z3144 121),Z776⟩,⟨(R Z996 u28 28),(R u101 Z2317 101),Z3500,(R Z996 u28 28)⟩⟩,⟨⟨(R Z163 u3 3),(R Z1363 u28 28),Z2594,Z3784⟩,⟨(R Z540 u67 67),Z1753,(R (R Z2857 u103 103) u120 120),Z4156⟩,⟨(R u65 Z856 65),Z2064,Z3227,(R u65 Z856 65)⟩,⟨Z1078,Z2356,Z3550,Z1078⟩⟩,⟨⟨(R u71 Z320 71),Z1470,(R u56 Z2659 56),Z3833⟩,⟨Z635,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2926 57),Z635⟩,⟨Z891,(R Z2138 u58 58),Z3319,Z891⟩,⟨(R u7 Z1135 7),Z2385,Z3612,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z370 71),Z1534,Z2753,Z3881⟩,⟨(R u7 Z720 7),(R (R Z1869 u108 108) u116 116),(R u57 Z3015 57),(R u7 Z720 7)⟩,⟨(R Z940 u3 3),(R (R Z2220 u108 108) u123 123),Z3384,(R Z940 u3 3)⟩,⟨(R u71 Z1175 71),(R Z2460 u64 64),Z3665,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1276 121),Z2541,Z3760⟩,⟨Z497,Z1723,(R u56 Z2807 56),(R (R Z4050 u32 32) u96 96)⟩,⟨Z795,(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),Z795⟩,⟨(R Z1019 u116 116),Z2330,Z3510,(R Z1019 u116 116)⟩⟩,⟨⟨Z185,(R u92 Z1370 92),Z2619,Z3791⟩,⟨Z551,Z1757,(R (R u56 Z2880 56) u64 64),Z551⟩,⟨Z868,(R u57 Z2076 57),(R Z3234 u64 64),Z868⟩,⟨Z1103,Z2365,Z3568,Z1103⟩⟩,⟨⟨(R u7 Z337 7),Z1495,Z2700,Z3854⟩,⟨Z682,Z1822,(R u121 Z2939 121),Z682⟩,⟨Z903,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3325,Z903⟩,⟨(R u7 Z1145 7),Z2394,Z3635,(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z424 65),Z1553,Z2758,Z3885⟩,⟨Z728,(R u101 Z1892 101),(R u57 Z3111 57),Z728⟩,⟨Z958,Z2228,Z3390,Z958⟩,⟨(R u56 Z1189 56),(R u128 Z2481 128),Z3677,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z1282 u90 90),(R Z2566 u58 58),Z3764⟩,⟨Z509,Z1728,(R u56 Z2815 56),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u1 Z814 1),Z2022,(R (R Z3184 u58 58) u64 64),(R u1 Z814 1)⟩,⟨(R Z1049 u5 5),Z2340,Z3521,(R Z1049 u5 5)⟩⟩,⟨⟨(R Z190 u67 67),(R Z1393 u123 123),(R (R Z2645 u116 116) u123 123),Z3825⟩,⟨(R u92 Z580 92),(R Z1763 u97 97),(R (R u56 Z2885 56) u64 64),(R u92 Z580 92)⟩,⟨Z876,(R u121 Z2102 121),(R u128 Z3246 128),Z876⟩,⟨Z1115,Z2372,Z3574,Z1115⟩⟩,⟨⟨(R u7 Z342 7),Z1499,(R u101 Z2729 101),Z3873⟩,⟨(R Z701 u74 74),Z1841,(R u121 Z2943 121),(R Z701 u74 74)⟩,⟨Z917,Z2185,Z3335,Z917⟩,⟨(R u71 Z1161 71),Z2420,Z3651,(R u71 Z1161 71)⟩⟩,⟨⟨(R u26 (R u10 Z446 10) 26),Z1568,(R u56 Z2768 56),(R (R Z3965 u32 32) u96 96)⟩,⟨(R u71 Z742 71),(R u37 Z1906 37),(R u57 Z3118 57),(R u71 Z742 71)⟩,⟨Z970,Z2241,Z3427,Z970⟩,⟨(R Z1203 u32 32),(R u57 Z2493 57),Z3712,(R Z1203 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 (R u26 Z1239 26) 57),(R u121 Z2516 121),Z3721⟩,⟨(R u26 (R u10 Z456 10) 26),Z1590,Z2788,Z3993⟩,⟨Z765,Z1931,(R u121 Z3138 121),Z765⟩,⟨(R Z992 u28 28),(R u101 Z2304 101),Z3469,(R Z992 u28 28)⟩⟩,⟨⟨Z160,Z1358,(R (R Z2591 u116 116) u122 122),Z3780⟩,⟨Z529,Z1750,(R (R Z2853 u103 103) u120 120),Z4108⟩,⟨(R u65 Z847 65),(R u56 Z2030 56),Z3211,(R u65 Z847 65)⟩,⟨Z1064,Z2346,Z3534,Z1064⟩⟩,⟨⟨Z293,(R (R u92 (R Z1441 u90 90) 92) u96 96),(R u56 Z2653 56),Z3830⟩,⟨Z628,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2923 57),Z628⟩,⟨(R u26 Z881 26),(R u10 Z2126 10),(R u128 (R u124 Z3302 124) 128),(R u26 Z881 26)⟩,⟨Z1127,Z2379,Z3589,Z1127⟩⟩,⟨⟨(R u71 Z367 71),(R u26 Z1517 26),(R u101 Z2742 101),Z3878⟩,⟨(R u7 Z710 7),(R (R Z1865 u108 108) u116 116),(R u57 Z3012 57),(R u7 Z710 7)⟩,⟨Z926,Z2195,Z3353,Z926⟩,⟨(R u71 Z1171 71),(R Z2456 u64 64),Z3658,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R u57 Z1248 57),(R u121 Z2529 121),Z3756⟩,⟨(R u10 Z462 10),Z1595,Z2799,(R (R Z4002 u32 32) u96 96)⟩,⟨(R Z779 u32 32),(R u101 Z1936 101),(R u121 Z3149 121),(R Z779 u32 32)⟩,⟨(R u92 Z998 92),(R u101 Z2320 101),Z3505,(R u92 Z998 92)⟩⟩,⟨⟨Z179,(R Z1364 u28 28),Z2615,Z3786⟩,⟨(R Z541 u67 67),Z1754,(R u56 Z2863 56),Z4160⟩,⟨Z859,(R u57 Z2067 57),Z3231,Z859⟩,⟨Z1088,Z2359,Z3563,Z1088⟩⟩,⟨⟨(R u71 Z321 71),Z1472,(R u56 Z2660 56),Z3835⟩,⟨Z637,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2927 57),Z637⟩,⟨Z894,Z2148,Z3321,Z894⟩,⟨(R u7 Z1137 7),Z2388,Z3613,(R u7 Z1137 7)⟩⟩,⟨⟨Z386,Z1535,(R u56 Z2754 56),Z3882⟩,⟨(R u7 Z722 7),(R (R Z1870 u108 108) u116 116),Z3105,(R u7 Z722 7)⟩,⟨(R Z943 u3 3),(R (R Z2221 u108 108) u123 123),Z3385,(R Z943 u3 3)⟩,⟨Z1177,(R Z2461 u64 64),Z3668,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1277 121),(R Z2562 u58 58),Z3761⟩,⟨Z499,Z1724,(R u56 Z2808 56),(R (R Z4067 u32 32) u96 96)⟩,⟨Z797,(R u101 Z1940 101),(R (R Z3180 u58 58) u64 64),Z797⟩,⟨(R Z1044 u5 5),Z2332,Z3512,(R Z1044 u5 5)⟩⟩,⟨⟨Z186,(R u92 Z1372 92),(R (R Z2641 u116 116) u123 123),Z3792⟩,⟨(R u10 Z557 10),Z1758,(R (R u56 Z2881 56) u64 64),(R u10 Z557 10)⟩,⟨(R u26 Z869 26),(R u121 Z2093 121),(R Z3235 u64 64),(R u26 Z869 26)⟩,⟨Z1107,Z2366,Z3569,Z1107⟩⟩,⟨⟨(R u7 Z339 7),Z1496,(R u37 Z2716 37),Z3861⟩,⟨Z687,Z1829,(R u121 Z2940 121),Z687⟩,⟨Z906,(R (R Z2168 u74 74) u122 122),Z3327,Z906⟩,⟨(R u7 Z1146 7),Z2401,Z3644,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z427 65),Z1564,(R u56 Z2764 56),Z3886⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),(R u57 Z3112 57),(R u71 Z736 71)⟩,⟨(R Z964 u67 67),Z2230,Z3412,(R Z964 u67 67)⟩,⟨(R u56 Z1195 56),(R Z2483 u108 108),Z3707,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨Z141,(R u26 (R u10 Z1294 10) 26),(R Z2567 u58 58),Z3773⟩,⟨Z512,Z1729,(R Z2832 u39 39),(R (R Z4073 u32 32) u96 96)⟩,⟨Z833,(R u56 Z2023 56),(R u128 Z3187 128),Z833⟩,⟨Z1051,Z2341,Z3524,Z1051⟩⟩,⟨⟨(R Z268 u5 5),(R u92 Z1428 92),(R Z2646 u123 123),Z3826⟩,⟨(R u92 Z589 92),Z1765,(R u57 Z2919 57),(R u92 Z589 92)⟩,⟨Z877,(R u121 Z2106 121),(R u128 Z3247 128),Z877⟩,⟨Z1121,Z2373,Z3575,Z1121⟩⟩,⟨⟨(R u7 Z343 7),Z1500,(R u101 Z2732 101),Z3874⟩,⟨Z702,Z1842,(R u121 Z2944 121),Z702⟩,⟨Z919,Z2188,Z3337,Z919⟩,⟨(R u71 Z1163 71),(R Z2430 u103 103),Z3652,(R u71 Z1163 71)⟩⟩,⟨⟨(R u26 (R u10 Z450 10) 26),Z1571,(R u56 Z2769 56),Z3982⟩,⟨(R u71 Z745 71),(R u37 Z1907 37),(R u57 Z3123 57),(R u71 Z745 71)⟩,⟨Z971,Z2276,Z3432,Z971⟩,⟨Z1209,(R u57 Z2497 57),Z3713,Z1209⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1984585 ok1984585)
