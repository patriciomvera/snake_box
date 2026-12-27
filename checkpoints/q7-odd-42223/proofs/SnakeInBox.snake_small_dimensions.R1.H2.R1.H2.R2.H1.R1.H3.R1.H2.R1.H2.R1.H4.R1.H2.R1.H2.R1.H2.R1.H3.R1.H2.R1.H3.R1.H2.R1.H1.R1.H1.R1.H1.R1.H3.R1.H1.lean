import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15033983072) (lf 286739) (lf 286739)) (lf 90673421238059478307651620) (lf 102157552558725185994768402) (lf 115457138711704186634747966)) (node (lf 11879456909) (lf 12550856883) (lf 140202699612375) (lf 3473717)) (node (lf 121506572230797) (lf 35738222026805) (lf 57731139051561) (lf 1278087)) (node (lf 125905424130211) (lf 9371806279240076607646) (lf 130857454665904) (lf 126455112319016))) (node (node (node (lf 9463472261) (lf 15033172047) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 1108007568553853078) (lf 8658083937)) (node (lf 46732801122323) (lf 846777897163456660) (lf 123709957996704) (lf 3547567)) (node (lf 4228112407) (lf 103916399599773) (lf 9224444023324234498218) (lf 1106004)) (node (lf 8412526037914533249156) (lf 1614019) (lf 1859795) (lf 105565196386356))) (node (node (node (lf 1237127) (lf 138553498501216) (lf 1237127) (lf 1237127)) (lf 26941055115281) (lf 14967087323) (lf 3227913)) (node (lf 100615985504407) (lf 106115288719541) (lf 13134568226422340206628) (lf 3457381)) (node (lf 123705863954589) (lf 35738356244535) (lf 15906676909) (lf 13892780056)) (node (lf 26940786663461) (lf 876635) (lf 16577781975) (lf 12214501430))) (node (node (lf 918828891648401540) (lf 12953460905) (lf 139103322218653) (lf 3227943)) (node (lf 720660063086346376) (lf 94905178124558541550665754) (lf 108203214782563847118569510) (lf 3449251)) (node (lf 11208532131) (lf 140200686117051) (lf 17114718439) (lf 14362574934)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 17114816699) (lf 12885491776)))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (lf 6936768500368374268044) (lf 5704933397) (lf 115457101795695841518534718)) (node (lf 11879587985) (lf 12550824083) (lf 9371950412022486253726) (lf 3424567)) (node (lf 6936696433977169445004) (lf 68723570860085) (lf 15638257833) (lf 11543830572)) (node (lf 99517413531813) (lf 11806492703664571285536) (lf 974899) (lf 102266124582956))) (node (node (node (lf 10000375941) (lf 17047347326) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 712729) (lf 8658067521)) (node (lf 86321931657363) (lf 11437512784544503578662) (lf 7181492323) (lf 3244363)) (node (lf 14966595743) (lf 106115557138589) (lf 68726792429645) (lf 15301927012)) (node (lf 100616656707747) (lf 55531042054213) (lf 2023543) (lf 12080283700))) (node (node (node (lf 40134926082057) (lf 139653412798566) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 14967070875) (lf 3293455)) (node (lf 118209782145171) (lf 106115288719513) (lf 1062977070778040516) (lf 3457383)) (node (lf 88521223381137) (lf 69823350956087) (lf 139104127590605) (lf 125354526933016)) (node (lf 10920940892388331929636) (lf 1925325) (lf 2056315) (lf 126456051843126))) (node (node (lf 1433745) (lf 3691421747) (lf 1135030266232520860) (lf 3408169)) (node (lf 828750302635262088) (lf 103916399648923) (lf 9076843046387410583718) (lf 3391869)) (node (lf 11476983971) (lf 140200686117039) (lf 140203773485231) (lf 98967321215016)) (node (lf 102816082665643) (lf 909391) (lf 14020102025499227553852) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 14362001480) (lf 1335443) (lf 1335443)) (lf 8707709974640019669132) (lf 5704818709) (lf 1148555360443678910)) (node (lf 1543675923) (lf 1387137825643986964) (lf 123710025212113) (lf 3391803)) (node (lf 8117414155484147122316) (lf 68723839311917) (lf 7315742819) (lf 12483354682)) (node (lf 125906229469349) (lf 869299194305118368) (lf 13651140118577370775602) (lf 13892943916))) (node (node (node (lf 13221666949) (lf 15435874388) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 696345) (lf 3227907)) (node (lf 99516339658901) (lf 105015642841255) (lf 15369789603) (lf 3178845)) (node (lf 12819095703) (lf 139101174472861) (lf 15906726117) (lf 92369177608216)) (node (lf 127005875314855) (lf 56630687899719) (lf 974903) (lf 126455917625396))) (node (node (lf 92919001325701) (lf 12953460911) (lf 68725987057749) (lf 3227927)) (node (lf 7896026205551422750854) (lf 101716973658265) (lf 1062975421309026468) (lf 3285391)) (node (lf 123705863938193) (lf 69823216705591) (lf 9298226494919463764140) (lf 11544002604)) (node (lf 128104447402149) (lf 1053962173398220994) (lf 8389615675) (lf 13087752250))) (node (node (lf 1433759) (lf 3959873587) (lf 69825498701915) (lf 3440941)) (node (lf 102815008792731) (lf 102816351084699) (lf 7047274597) (lf 3539325)) (node (lf 29140078370853) (lf 140200551866551) (lf 16040960177) (lf 11274838056)) (node (lf 1053937981860438178) (lf 1958095) (lf 139105000063196) (lf 139650862661696)))) (node (node (node (node (lf 1409359877) (lf 16912449608) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 1108007568553951430) (lf 9408965512754617893054)) (node (lf 10403094675) (lf 846777897163571364) (lf 123709958095056) (lf 3375425)) (node (lf 4228128799) (lf 106115557187741) (lf 7449960491) (lf 589831)) (node (lf 125905692565637) (lf 565315) (lf 2023603) (lf 138550008840236))) (node (node (node (lf 188423) (lf 126458199326806) (lf 188423) (lf 188423)) (lf 1450033) (lf 1794139) (lf 3449251)) (node (lf 1237015) (lf 9076653869361651925142) (lf 8634112179769926238370) (lf 3318163)) (node (lf 1318945) (lf 139100905906333) (lf 130307900350637) (lf 102264782405656)) (node (lf 8486285992611741450374) (lf 4899528773) (lf 7986798647) (lf 105565330604086))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 123709890977949) (lf 3178785)) (node (lf 88520954929289) (lf 864792845495894168) (lf 61029808365607) (lf 3359091)) (node (lf 123708011454617) (lf 69823216672799) (lf 13503584176538449985582) (lf 1597596)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 16980599003) (lf 117660227125306))) (node (node (lf 2214731785) (lf 12282405043) (lf 140202833862875) (lf 3309873)) (node (lf 120409073868947) (lf 9224227824150619963546) (lf 7047274537) (lf 3441023)) (node (lf 55528894341157) (lf 140200551833759) (lf 130857723298000) (lf 11274977320)) (node (lf 1417261) (lf 1008921229322190992) (lf 139104060407996) (lf 688195))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390292621) (lf 14698602707) (lf 115457138711704186634616894)) (node (lf 10805715081) (lf 12282388643) (lf 140202699579551) (lf 3522869)) (node (lf 121508719730843) (lf 35738222026797) (lf 7047028777) (lf 11274616839)) (node (lf 99517413499043) (lf 1581121) (lf 129757943038128) (lf 138549740404776))) (node (node (node (lf 10000343173) (lf 15034081376) (lf 10000343173) (lf 10000343173)) (lf 11879702699) (lf 712789) (lf 8658083905)) (node (lf 46732801155093) (lf 1499191) (lf 123709823778976) (lf 3227975)) (node (lf 10805829787) (lf 139100906021037) (lf 1941613) (lf 14362402902)) (node (lf 1368103) (lf 1630403) (lf 1859763) (lf 13087703092))) (node (node (node (lf 1368199) (lf 139653010145376) (lf 1368199) (lf 1368199)) (lf 35737416572945) (lf 14832853203) (lf 3162383)) (node (lf 118208171548823) (lf 101717107974313) (lf 13134550210374361710628) (lf 3539301)) (node (lf 106113677910169) (lf 35738356244527) (lf 16980484301) (lf 10201235480)) (node (lf 57727112241189) (lf 12175328519692063703106) (lf 16577781943) (lf 117659958689846))) (node (node (lf 385055) (lf 11879653521) (lf 139103053652125) (lf 3309863)) (node (lf 828750302635278484) (lf 94905178124558541550600218) (lf 9076870068535266394310) (lf 3187075)) (node (lf 11476967587) (lf 106115691372719) (lf 16040911023) (lf 15033663584)) (node (lf 8560118009301034107016) (lf 14832738445) (lf 16846250171) (lf 13893107776)))) (node (node (node (node (lf 1597573) (lf 647240) (lf 1597573) (lf 1597573)) (lf 8707709976289488486564) (lf 51132995624981) (lf 140204578693311)) (node (lf 14027071633) (lf 1482805) (lf 1843297) (lf 3473719)) (node (lf 8117288054694580748428) (lf 68723570860077) (lf 15638241449) (lf 12080701492)) (node (lf 95119098552453) (lf 106115691421873) (lf 1007715) (lf 105564659515436))) (node (node (node (lf 11074117765) (lf 14362001492) (lf 11074117765) (lf 11074117765)) (lf 11745452199) (lf 6510256201) (lf 70926889394241)) (node (lf 99516071190675) (lf 11437512784544503578646) (lf 6913024035) (lf 3260747)) (node (lf 10671579287) (lf 139101174472885) (lf 68726792429613) (lf 16912539772)) (node (lf 127004935774371) (lf 125907840311429) (lf 1040503) (lf 117659824472116))) (node (node (node (lf 79791760533807327459983364) (lf 139654889193596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702701) (lf 9224371956933029675162) (lf 3326223)) (node (lf 118209782210711) (lf 101717107875993) (lf 1062977070778040484) (lf 3539303)) (node (lf 106113677893785) (lf 69823350956079) (lf 139104127590573) (lf 126454038577176)) (node (lf 10920940888539839889416) (lf 1925327) (lf 8523849851) (lf 138550679928886))) (node (node (lf 1695889) (lf 3959857203) (lf 1135028616763637916) (lf 3457321)) (node (lf 1269787) (lf 105015911276699) (lf 9076870068535266164902) (lf 3416479)) (node (lf 8338730055520019054755) (lf 140200686117023) (lf 140203773452463) (lf 100066832859176)) (node (lf 102815948431523) (lf 1712335) (lf 14020102025499227422780) (lf 125357211287616)))) (node (node (node (node (lf 1597587) (lf 15033172040) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 1761367) (lf 1148555360443547838)) (node (lf 1812127763) (lf 1387141674136010772) (lf 123710025212065) (lf 3440955)) (node (lf 8117414157133615890572) (lf 68723570810925) (lf 7315742763) (lf 12885426183)) (node (lf 125905424130181) (lf 869299194305052832) (lf 2056439) (lf 11543412780))) (node (node (node (lf 13221798021) (lf 16912449620) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 794697) (lf 3252619)) (node (lf 99516071190661) (lf 105015642742935) (lf 15772475619) (lf 3277149)) (node (lf 14966579351) (lf 103915996946589) (lf 16980484331) (lf 94568200896536)) (node (lf 127005875298467) (lf 98530627489893313900199942) (lf 8523800679) (lf 138550545711156))) (node (node (lf 92919001391241) (lf 106114751766697) (lf 68725718556749) (lf 3162395)) (node (lf 1253401) (lf 106115288604825) (lf 1062977070777794724) (lf 3309935)) (node (lf 123708011454621) (lf 69823216705583) (lf 1957999) (lf 12215091254)) (node (lf 97318121824393) (lf 1679437) (lf 8523833403) (lf 12482838586))) (node (node (lf 1695919) (lf 3691405347) (lf 69825498701911) (lf 3178801)) (node (lf 102814874558611) (lf 7010609527555859234970) (lf 57731273498697) (lf 3359103)) (node (lf 55528357437477) (lf 140200551866543) (lf 16040927409) (lf 13087604776)) (node (lf 1053944579064430763) (lf 15101206733) (lf 139105000063164) (lf 589891)))) (node (node (node (node (lf 2483200005) (lf 17046683720) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 999917328870719638) (lf 8658083965)) (node (lf 10403111059) (lf 846777897163571348) (lf 1013431976714698912) (lf 3408193)) (node (lf 6375612447) (lf 103916399665325) (lf 16040960235) (lf 1105992)) (node (lf 125906229436549) (lf 581699) (lf 2056419) (lf 139649520484396))) (node (node (node (lf 319495) (lf 138552827412566) (lf 319495) (lf 319495)) (lf 35737416622125) (lf 6376104027) (lf 3482023)) (node (lf 84023517438318590189256710) (lf 9076626847213796245654) (lf 1876069) (lf 3375461)) (node (lf 10625756950164884619280) (lf 9298023808194401632412) (lf 139104127639725) (lf 105563317338136)) (node (lf 8486322024707362447494) (lf 40136939708425) (lf 17114783975) (lf 13087719478))) (node (node (lf 95118293049477) (lf 12953460909) (lf 139103053766813) (lf 3277089)) (node (lf 101715631349911) (lf 864792845361676440) (lf 108203214782563847118798918) (lf 3391859)) (node (lf 123708011454609) (lf 106115691405495) (lf 16040943847) (lf 1278024)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 16980598971) (lf 123157785346106))) (node (node (lf 3288473609) (lf 12550840499) (lf 140202833862871) (lf 3375413)) (node (lf 981871590655615122) (lf 9224218816401005428890) (lf 57731273269289) (lf 3539327)) (node (lf 88255274378863047984037892) (lf 7084410014100092207262) (lf 130857723297968) (lf 117659019165736)) (node (lf 26941055131685) (lf 1728595) (lf 2089087) (lf 1597524))))) (node (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 103915728511141) (lf 14430134419) (lf 115457138711704186097745982)) (node (lf 11879456905) (lf 12282388627) (lf 8265145767599913156766) (lf 3359031)) (node (lf 121508719730837) (lf 68723839311931) (lf 15638257893) (lf 11275395112)) (node (lf 125905692565667) (lf 11806492703664705601584) (lf 1007735) (lf 139649252048936))) (node (node (node (lf 11074084997) (lf 15302516836) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 794711) (lf 70927023611969)) (node (lf 46732801122309) (lf 34638307680295) (lf 1859683) (lf 3162443)) (node (lf 10805829783) (lf 139100906021021) (lf 68726792478821) (lf 15033171975)) (node (lf 56628540153895) (lf 1728707) (lf 1728691) (lf 12080185396))) (node (node (node (lf 1630343) (lf 138553766936676) (lf 1630343) (lf 1630343)) (lf 11215841098488869093392) (lf 16846135515) (lf 3211535)) (node (lf 118209782161559) (lf 101717107974297) (lf 13134568224772871192612) (lf 3359079)) (node (lf 123705863954585) (lf 35738356244511) (lf 16980484269) (lf 117657945423896)) (node (lf 57727649128487) (lf 1679555) (lf 16577650871) (lf 123157516910646))) (node (node (lf 9961593105864873607174) (lf 12953460881) (lf 1135030266232520908) (lf 3326247)) (node (lf 828746454143238280) (lf 105016045559987) (lf 9076870068535266394278) (lf 3219847)) (node (lf 12013838499) (lf 106115691372703) (lf 17114718383) (lf 16912711804)) (node (lf 1400875) (lf 647239) (lf 16846119099) (lf 12885590080)))) (node (node (node (node (lf 1204359) (lf 1695816) (lf 1204359) (lf 1204359)) (lf 8707655931444491223180) (lf 6241820741) (lf 140203773386943)) (node (lf 14027202705) (lf 1387141674136125476) (lf 6510338141) (lf 3522871)) (node (lf 8117414157133615939732) (lf 35738221977645) (lf 128108541542568) (lf 12214255623)) (node (lf 125905692598437) (lf 7121298999747529801888) (lf 1007667) (lf 11543314476))) (node (node (node (lf 13221601413) (lf 15033172052) (lf 13221601413) (lf 13221601413)) (lf 12819226795) (lf 794709) (lf 8657838145)) (node (lf 99516339626131) (lf 11437512780695877238806) (lf 15504023779) (lf 3342667)) (node (lf 12819095707) (lf 106115557073053) (lf 68726792233005) (lf 17046757502)) (node (lf 100617059377319) (lf 112163408068740) (lf 974951) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 106114751783081) (lf 1810525) (lf 3178773)) (node (lf 6715326495144419672198) (lf 106115288703145) (lf 8707908163813707907236) (lf 3178861)) (node (lf 123705863938201) (lf 69823350956063) (lf 130307497500845) (lf 138548666662936)) (node (lf 97318121824421) (lf 1794243) (lf 8389615723) (lf 139650191573046))) (node (node (lf 1302663) (lf 3557187619) (lf 1135030266232406172) (lf 3522857)) (node (lf 1270064574955216914) (lf 105015911211163) (lf 9076870067985174806694) (lf 3441021)) (node (lf 1351717) (lf 105015911309487) (lf 9372022478413690945710) (lf 102265856147496)) (node (lf 129205167038635) (lf 1695943) (lf 14020088513050138345532) (lf 126456722931776)))) (node (node (node (node (lf 1597603) (lf 15301640264) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 5839151127) (lf 1148555359906676926)) (node (lf 5570224147) (lf 101716973740181) (lf 123710025113761) (lf 3522875)) (node (lf 2214846491) (lf 106115557187765) (lf 7449960547) (lf 12886007872)) (node (lf 99517413499013) (lf 869299194036617376) (lf 2023651) (lf 117659287601196))) (node (node (node (lf 7231862348606289805445) (lf 17046683732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 794649) (lf 3285391)) (node (lf 99516339626117) (lf 7010591510958326464662) (lf 15504007331) (lf 3211615)) (node (lf 14966841503) (lf 139100905971885) (lf 15906726061) (lf 98966247473176)) (node (lf 127005875364007) (lf 963883583311200390) (lf 8523800631) (lf 139650057355316))) (node (node (lf 756683911430455428) (lf 97318390276241) (lf 12839366271999406669900) (lf 3195163)) (node (lf 2214797335) (lf 864792845495992488) (lf 1892455) (lf 3342703)) (node (lf 106113677861009) (lf 69823216705567) (lf 69826438324327) (lf 12483526714)) (node (lf 128105521160359) (lf 7315628109) (lf 17114833147) (lf 13893058618))) (node (node (lf 927837191354318982) (lf 3691405331) (lf 105784551419033653416149022) (lf 3244337)) (node (lf 120407060603027) (lf 9224227824150620029098) (lf 57731273498665) (lf 3383707)) (node (lf 55528894308389) (lf 140200551866527) (lf 16040730801) (lf 11274879016)) (node (lf 1053944578930204834) (lf 14027432081) (lf 139104999932092) (lf 1597512)))) (node (node (node (node (lf 4630683653) (lf 688207) (lf 4630683653) (lf 4630683653)) (lf 7449468971) (lf 1108007568553951382) (lf 70927023841377)) (node (lf 7748434236364146507923) (lf 828761849185206420) (lf 123709958095008) (lf 3440961)) (node (lf 2080595991) (lf 103916399665309) (lf 15906726059) (lf 1695879)) (node (lf 6641602578041397330052) (lf 680003) (lf 2056403) (lf 100067638165556))) (node (node (node (lf 581639) (lf 125359358771296) (lf 581639) (lf 581639)) (lf 35737416622121) (lf 6241869851) (lf 3547567)) (node (lf 100615582834835) (lf 9076653869361651826838) (lf 59930430972003) (lf 3391845)) (node (lf 88521357631641) (lf 9298010295745849426076) (lf 16980484325) (lf 13087473688)) (node (lf 8486322024707295297670) (lf 4899528713) (lf 17114783959) (lf 12214403126))) (node (node (lf 112710479093893) (lf 11879686289) (lf 139103322218701) (lf 3293473)) (node (lf 101715094462601) (lf 1531963) (lf 108203214782563847118798886) (lf 3539315)) (node (lf 2617548835) (lf 106115691405487) (lf 17114718443) (lf 1695900)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 17114816747) (lf 138550948364346))) (node (node (lf 3288604689) (lf 12148170915) (lf 123710025162911) (lf 3391797)) (node (lf 981886983952621714) (lf 9224227823600260169882) (lf 7047258185) (lf 10200743943)) (node (lf 95119098552483) (lf 9371810785588751483038) (lf 1071986469257216176) (lf 123156577386536)) (node (lf 59926672416811) (lf 5839167571) (lf 70927023726655) (lf 14362894422))))) (node (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (lf 130303739076749) (lf 6241820755) (lf 115457138711701987074490430)) (node (lf 14026940553) (lf 12550824099) (lf 9371954918371161129118) (lf 3408183)) (node (lf 121508719730829) (lf 33539064504365) (lf 128108608659625) (lf 11543085063)) (node (lf 125906229436579) (lf 11806492703664705601568) (lf 974947) (lf 98967589650476))) (node (node (node (lf 13221568645) (lf 16913129596) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 712777) (lf 8658067553)) (node (lf 10182981044251920580612) (lf 11437260579116744491030) (lf 6913040483) (lf 3195211)) (node (lf 12819112095) (lf 106115557138605) (lf 68726792478765) (lf 15033491552)) (node (lf 88859811084653856798556166) (lf 1859779) (lf 1126035161941164210) (lf 13893009460))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 97318524526761) (lf 14832853147) (lf 3244303)) (node (lf 100615985488019) (lf 106115288719529) (lf 13134568226422339960868) (lf 3408231)) (node (lf 123708011454623) (lf 69823350956091) (lf 15906480301) (lf 123155503644696)) (node (lf 10920688686960707141640) (lf 1794253) (lf 8590901352) (lf 125356540198966))) (node (node (lf 1302673) (lf 1466419) (lf 1008927827197264028) (lf 3375401)) (node (lf 828750302635278472) (lf 103916399648939) (lf 8781695141208057757862) (lf 3375485)) (node (lf 15235063971) (lf 140200686117047) (lf 140203773485287) (lf 94569274638376)) (node (lf 10994736874783114616866) (lf 778319) (lf 2072701) (lf 117660629778496)))) (node (node (node (node (lf 1335431) (lf 688200) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 6241820693) (lf 1148555360443678942)) (node (lf 7674638256168252833928) (lf 1387141674136125460) (lf 6510321697) (lf 3359035)) (node (lf 8117414157133615939724) (lf 68723839311925) (lf 7449976939) (lf 12214919222)) (node (lf 99517145063557) (lf 869299194305118384) (lf 811059) (lf 11543371820))) (node (node (node (lf 11074183301) (lf 15301640276) (lf 11074183301) (lf 11074183301)) (lf 16040452267) (lf 696393) (lf 3162371)) (node (lf 86321931657349) (lf 11437512784544503480342) (lf 15772459235) (lf 3195219)) (node (lf 14966579355) (lf 139101174472877) (lf 13429720636300764741676) (lf 10470227992)) (node (lf 127005338443943) (lf 1630279) (lf 974935) (lf 125356405981236))) (node (node (lf 92918464454789) (lf 11879702697) (lf 68725718605909) (lf 3162391)) (node (lf 7895918115861830975622) (lf 106115288703129) (lf 1044961022799544484) (lf 3211631)) (node (lf 106113677893777) (lf 34638576148527) (lf 139104127393965) (lf 11275567144)) (node (lf 92919941079177) (lf 1925339) (lf 8389615707) (lf 105565599039546))) (node (node (lf 1433735) (lf 3557187603) (lf 1826911) (lf 3195179)) (node (lf 87421711769747) (lf 138001528610971) (lf 1908841) (lf 3473789)) (node (lf 29140078338083) (lf 105015911309471) (lf 16040960209) (lf 105564391079976)) (node (lf 129205167055019) (lf 1827023) (lf 14020102025498287898684) (lf 138551351017536)))) (node (node (node (node (lf 873787397950718084) (lf 15435874376) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 6376054807) (lf 1148553160883421374)) (node (lf 10134659219) (lf 103915996881045) (lf 123709890896033) (lf 3350935)) (node (lf 2214846487) (lf 106115557187757) (lf 8255299691) (lf 1597575)) (node (lf 125906229502117) (lf 869298094524989600) (lf 2023635) (lf 123156845821996))) (node (node (node (lf 73735) (lf 123159664394326) (lf 73735) (lf 73735)) (lf 8781505959783715651750) (lf 598041) (lf 3350935)) (node (lf 810733704834072708) (lf 9076653869361651925158) (lf 15772442787) (lf 3293535)) (node (lf 8191210140627843104918) (lf 139100905971869) (lf 139104127639781) (lf 100065759117336)) (node (lf 6715398561535624495238) (lf 1035941177349128326) (lf 7986798679) (lf 102266795671606))) (node (node (lf 86321394720901) (lf 11879686313) (lf 139103322218715) (lf 3326235)) (node (lf 88520954929301) (lf 833265998702641304) (lf 61029942616103) (lf 3482023)) (node (lf 123705863905425) (lf 69823216672815) (lf 13503516619794991923246) (lf 12886179904)) (node (lf 97318121808009) (lf 14027432133) (lf 16980599019) (lf 12482936890))) (node (node (lf 1187857) (lf 3959840787) (lf 123710025195735) (lf 3260721)) (node (lf 120409073885339) (lf 9224227824150620029082) (lf 7047274569) (lf 3408255)) (node (lf 29140078338053) (lf 140200551833775) (lf 15638077617) (lf 13892911144)) (node (lf 1053944579064422562) (lf 15101206673) (lf 1139548160517701820) (lf 1695939)))) (node (node (node (node (lf 4630814725) (lf 1695828) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 1108003719927611542) (lf 70927023841345)) (node (lf 1220629) (lf 846776247694688404) (lf 1013431976714698912) (lf 3522881)) (node (lf 6375596059) (lf 139100906021045) (lf 16040943787) (lf 688135)) (node (lf 8412490009117514285188) (lf 811075) (lf 2056371) (lf 102266661453876))) (node (node (node (lf 1122439) (lf 126458870415456) (lf 1122439) (lf 1122439)) (lf 35737416605737) (lf 6376087579) (lf 3383707)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 57731139264549) (lf 3424613)) (node (lf 106113677910173) (lf 1564735) (lf 15906676941) (lf 10201137176)) (node (lf 1384489) (lf 4899512329) (lf 17114783927) (lf 13893025846))) (node (node (lf 112711552966797) (lf 106114751733905) (lf 123709890863261) (lf 3178789)) (node (lf 6789122479188201341064) (lf 94905178124558541550665770) (lf 108203214755541699262988326) (lf 3252619)) (node (lf 2886000675) (lf 106115691405471) (lf 16040943791) (lf 1278036)) (node (lf 8560118005452542083208) (lf 13758931085) (lf 17114816731) (lf 13087801408))) (node (node (lf 10805715085) (lf 12148170899) (lf 140202833862815) (lf 3424565)) (node (lf 121506840682651) (lf 1548349) (lf 7047258153) (lf 10201653272)) (node (lf 99517145063587) (lf 9371810785588483047582) (lf 130857723101360) (lf 125355600674856)) (node (lf 59926403964965) (lf 5704933395) (lf 115457138711704186634747998) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213621284331021 0x213e22d846307a1 0x214628481b103c1 0x13fc40b81b10ee9) (w 0x54c1c9485389e2 0x177c1e84855865a 0x1b8c33948578bba 0x19ce03282450c86)) (q (w 0x204442cc423101d 0x2176375867c90b7 0x1f8442fc6290b8d 0xdac1fb807490c3) (w 0x18a431387e11026 0x171a431c71b101a 0x56c250486589e2 0xfdc131858090cf))) (q (q (w 0x21ae2e885e890d3 0x216a436c6390cfd 0x21c6307886f8b7a 0x7840f181610379) (w 0x21d61e7846a90e7 0xf0c31886df0d51 0x11741e848778006 0x213c3ad487988ae)) (q (w 0x157429e85f1109f 0x20543fa880d10e2 0x21c42b0881709e2 0x21f631e869e90f7) (w 0x126243fc269051d 0x18b4409887907ee 0x220640687f50b8e 0x14f43c681791029)))) (q (q (q (w 0x220403a48838a8a 0x20341b383790fc2 0x21ec2ae85650e36 0x21c42b088170b5a) (w 0x20343fa884e9103 0x221636b86c0909f 0x129c26088878d02 0x220c17f8815051a)) (q (w 0x17c42fa85230a7a 0x22043de8269109e 0x21c42b088170aba 0x18cc318487b90f6) (w 0x21ec3d246318006 0x59c25c46338c26 0x78c043858282cf 0x1a1225cc50b04c6))) (q (q (w 0xaa434c887b8dea 0x1b1637a86c49103 0x157442746bb8d76 0x17d419b875a909f) (w 0x18ce4388633109e 0x18ca427c2cd071d 0x16b42e3463390de 0x1f84444c6291107)) (q (w 0x64425c488b86ce 0x1ba637586e88973 0x84c107816303ed 0x2236135828e82c7) (w 0xa32447c86d0dd9 0x222c309489182ea 0x21c42b088170b7e 0x132a445c6331032))))) (q (q (q (q (w 0x21ca449c541032e 0xdac130807500a6 0x1ef42dc886090e7 0x21ce169887290c3) (w 0x189c43184a11025 0x56c40948638b8e 0x1d42e388630c4e 0x2034309886106d6)) (q (w 0x205c2dc85650e36 0x222c3de88710ac2 0x1d2430c6331032 0x2182431c14702b6) (w 0x5a40de486190de 0x22560bc828c9117 0x5c414648978626 0x226e0aa80749133))) (q (q (w 0x18de03286370c95 0x205244ec0590425 0x50c1ca489f8a16 0x1b642c848a184c2) (w 0x22961b388729147 0x2294450889b0729 0x1dd244dc26105a6 0x1c6c406889b09f2)) (q (w 0x205a44dc4ef102e 0x158443088a189f2 0x10b440748a590e2 0x1d2454c813114f) (w 0x108442d48ab82ae 0x16e434282ab0172 0x17443e948ad867e 0x113403a85eb06ea)))) (q (q (q (w 0x4e4250849d07ee 0x18fc34c86e7070e 0x184c19f88a9115a 0x1c6c40687f5076e) (w 0x1ef41348629102e 0xb443d2830f0596 0x226c3f088a50eea 0x21c42b2856110c2)) (q (w 0x18ce43786331032 0x133c26583dd0759 0x2cc05580170962 0x216a437c71b0fea) (w 0x1441d6489b8832 0x132c1ee857103c6 0x18cc4528775099e 0x13bc40b84f1102a))) (q (q (w 0x21c43fa856110c2 0x16542d0889a8c67 0x20343fa83b70c66 0x18ce43885610e36) (w 0x108244dc4231021 0x5c42d85bd017e 0xedc31981930302 0x1dd438d880d0fea)) (q (w 0x205c2788815114a 0x18ce43088710ac2 0x1a0a42dc5230bd1 0x10a440848618c7a) (w 0x117c22c83d090e3 0x22a60d284dc914b 0x1be4456c6e10d11 0x22c625684e4915f)))))) (q (q (q (q (q (w 0x1392459c63d0df5 0x1be245ac4ad0a0e 0x1bd437948b78dc2 0x18f631e868c9173) (w 0x1a3634f88b30c05 0x1a9a34fc8810709 0x1941e186450dca 0x22ce1a886029103)) (q (w 0x199a45dc12f01f5 0x1b8c32748bd90f6 0xb3c168876e8c9f 0x227e44f8774917f) (w 0x5a460c2610af5 0x1afa461c7d10e22 0x64440a46bf8dc2 0x1fec00b48c58f4a))) (q (q (w 0x231e31685c68ff7 0x17ca464c85d0d35 0x9843c548cb8a96 0x2ac14d48cd84ae) (w 0x1072468c27f119f 0x15142f948d38b7a 0x235e13e829891ab 0x1af246cc17f0531)) (q (w 0x93403a46bd8dd6 0x237631d868091b7 0x237e12681ad03c1 0x1d2470c3630569) (w 0x89e11388e3824e 0xd8c472c5990579 0x1d2470c1ad11c2 0x221c261435f86be)))) (q (q (q (w 0xd9c2df861091cf 0x129c27884c291d3 0x23b6134829091d7 0x23be0d482830575) (w 0x17aa478c6d70ddd 0x14ac2f448f38ba2 0x158430848f58b96 0x23e62ea85f091ef)) (q (w 0x23ee1ee83db0be1 0x23f62df83790571 0x132247fc53d0995 0x16c42e34901895a) (w 0x241623d84209207 0x5a483c22d00e9 0x1e62484c289050e 0x1d32485c30d061e))) (q (q (w 0x6b403a490d861e 0x7840b081e2921f 0xda41b580749223 0xc3418087889227) (w 0x245e2ec83d0922b 0x1bcc30149198bae 0xdc415c463f8c7e 0x247612380749237)) (q (w 0xbdc17d8127120d 0xd7e1ae835e920f 0x212e2ed85e11095 0x107248fc1eb05f5) (w 0xdd403a49218b3a 0x16fc15c492386e6 0x249e18187dc924b 0xf0a494c36d05e9))))) (q (q (q (q (w 0x12c4265492b8d4e 0x24a60f48928925b 0x1d4078836f05ed 0x16342f549299252) (w 0x16d41a882aa925f 0x159412785809263 0x221e443828c9267 0x174c16f49358986)) (q (w 0x181c2c28604926f 0x14cc2a189168b0b 0x1bb2302c5f90bea 0x172c2f446078dc2) (w 0x24e625384c0922f 0x24ee13583010519 0x24f6044822900e9 0x24fe3af842f0eb5))) (q (q (w 0x2506132825100e9 0x139247bc5d511ed 0x1d24a1c5610362 0xd241c24945849e) (w 0x25260b6828c928f 0x10624a5c0c100e9 0x17c24a6c4770806 0x11fc30b494f8a7a)) (q (w 0x16ec2c0894106d6 0x30c20e49518ac2 0x255623d860e92a7 0x138c307847b0769) (w 0x255e2b085bb10ae 0x5a4acc32b0be9 0x19324adc199030a 0xc053862f0dc6)))) (q (q (q (w 0x97c1698394814f 0x111c07d464d82aa 0x14741e840998132 0xc4c146495d87c2) (w 0x17cc1ed891892bf 0x13ec0e546058c0a 0x6940e44919834a 0x17a24b1c4f512c3)) (q (w 0x20e24b2c4c10b16 0x170c2e288310846 0xe401d82ac92cf 0x16e40d282a892d3) (w 0x25b606282ba92d7 0xeb2455c1451155 0x132c26783dd004e 0x22624b7c19303be))) (q (q (w 0x13024b8c30704d6 0x1bb436085ed0b16 0x19fc34086390c76 0x12bc43c85f08c73) (w 0x4ac07e45f18b36 0xf0c31a86aa8257 0xc0c1c246358d66 0x1ace06c81d88d57)) (q (w 0x24ea43cc2610b05 0x10bc40d48e791ce 0xae24bac5d512e7 0x17e24bbc0c50596) (w 0x16b442449798672 0x25ee06282b89093 0x107a04dc09b0255 0x1af4334412b818a))))))) (q (q (q (q (q (q (w 0x1aa635483c292fb 0xaea3e6c5b10f99 0x141426540c98192 0x26060cb829e92ff) (w 0x260e0c882cd0531 0x19aa4c2c1b1056d 0x4bc07e463b8c76 0x17544ba8834930f)) (q (w 0x262e1eb85829313 0x1b024c6c64500c9 0x92403a46c191e2 0xec426f48f184b2) (w 0x19ae46e866a8763 0x23b2446c3091119 0x9a44af48dd82ea 0x12a4255887691db))) (q (q (w 0x17b436084c08957 0x5a360c58d0b1e 0xa8243bc0af0152 0xc24479498f8652) (w 0x2646202809c91e7 0xaec15c823111c5 0x264e13482ac91c7 0x13d44b1897d0981)) (q (w 0x68c15f4995894e 0x9ec18d829e932f 0x266e35683c29333 0x23824cec2cd0541) (w 0x158427148e1858e 0x1b7c320499f8b76 0x1b8c31780028c83 0x1640a481128007)))) (q (q (q (w 0x268615981e08c5f 0x8224d1c1eb02d5 0x132a4d2c17d03d6 0x147c0f849a78326) (w 0x19fc45b85fe9353 0x181c2f548b788de 0x9841ca46078cfe 0x267a4d6c2c71357)) (q (w 0x2e420e49af895a 0x1df427c883e9363 0x160c2bc82610ac2 0x110424249b389de) (w 0x167c06280c10c26 0xaf62df82b7057a 0x74c19e810501bd 0xae41ca83910502))) (q (q (w 0x6b403a80c10286 0xd9c2df864d057a 0xf1c23449b585a6 0x52c4d5446988da) (w 0x11b616985e708d2 0xb7c2f681ff11d9 0x1bd434986ed0cf6 0xaac34486850dc2)) (q (w 0xe5c08280df0172 0x1d42e8825f00a6 0xd841b4836b0fb6 0x16c4134846d067e) (w 0xa2c16989b50f8a 0x1c9c18981f9089a 0x179c234814b1046 0x1a2628288b088db))))) (q (q (q (q (w 0x16ec41e88b18ac2 0x17b40d1883f0a56 0x1a1437682a912d6 0x19ec33f86f50dc2) (w 0x9c42e889710b62 0xd841b387db0f8a 0x22c24dac313067e 0x68c458c83f0b76)) (q (w 0x38a4dbc2a912d6 0x20fa4dcc6170266 0x15d42b089b312c2 0x108c41b49618472) (w 0x25844dc85bd106f 0x208c39383951282 0x37c02381c69373 0x1f1415e80c10346))) (q (q (w 0x17b429189411372 0x1bac37086690dda 0x17444b8867d0cfe 0x8e418c81050fb6) (w 0x1c9c18983950722 0x179c234814b1046 0x11b43be89b502e2 0xf641fc42bd889a)) (q (w 0x208c0e489b307f3 0x16ec34449b98472 0x26e40d181a5107e 0x694458468992c2) (w 0x120c41b48b18346 0x40c34483928907 0x52c0338483026e 0x22c415680b908d2)))) (q (q (q (w 0x15fa081c5b104d2 0xfe603a856507f2 0x23c4d980470395 0xf0c21c846507b2) (w 0x19432586970d5a 0x1f6c1a783f900ee 0x25041c98319020e 0x148c29685270206)) (q (w 0x1c9c41087ff0e4a 0x179c234814b1046 0x1bac334844d136a 0x22c415681210cfa) (w 0x1bd434285b1136e 0x9a40b888ed0cf6 0x1df415e82c90f8a 0x79417c404788da))) (q (q (w 0x8e44a0820101e2 0x17443ed83190726 0x208c39385ed0b92 0x14ac023883c8207) (w 0x11a40a583130206 0x1bb422689b50bce 0x23b433f86e10ce2 0x5c415e82c90f8a)) (q (w 0x1fa43a3846d0efa 0x64c00b40478862 0x37c0f18911017e 0x1602081c25f00a6) (w 0x267a100c3f107d6 0x21cc08184ad076a 0xdac1b3836900ea 0x142c10082d3072a)))))) (q (q (q (q (q (w 0xfc06f410384c2 0x41408182018082 0x40e1698261072e 0x1f82023c42d008d) (w 0xf2443a42bd885e 0x1d40828200869f 0xd841b4836b067a 0x8061698395072e)) (q (w 0x15741e884590e5d 0x1bfc42b89130c2a 0xfcc24882010e7a 0xa2c1f583f7092e) (w 0x12821fcc2610bce 0x117c19e446d90c6 0x11b2241c5e110ae 0x164c30a44978aca))) (q (q (w 0x125e24b86158c2e 0x15fc0ea895d046d 0xe5403a85651266 0x125c249844108fe) (w 0x108c3a241d584c2 0x219c0ea449788f6 0x7563a086ff0e7a 0x125c0ea836908d9)) (q (w 0x7e41fc86ff0e82 0x11b6029808e83ab 0x1fdc2bf81030aa1 0x11b410083f10796) (w 0xd8419e845f020e 0x5641698395072e 0xaf413083f903aa 0x10c40fc85e70516)))) (q (q (q (w 0x1c8c03a4103808e 0x12841f7847b08fe 0xfc07341d58846 0xfbc23f80750082) (w 0xde403a42018942 0x97c46d43cb86ee 0xf4422f872e87f3 0xe4c24186110aba)) (q (w 0x124c220847f1282 0x1cf40fc85e70516 0xe4a249c7410dfe 0x159426488630ae6) (w 0x1bb42f6852b0e92 0xf844b8867f0dc2 0x215c241873907b6 0x184c2cd85c90bc2))) (q (q (w 0x1d041b384930c2a 0x1cf439d87310dfe 0x7e422685e70516 0x40c02384310626) (w 0x240f844938b7e 0x26405b828105fa 0x41404b833d069e 0x80404280e901ce)) (q (w 0x1844248847f0452 0xe441ca85bf0c26 0x2161b382c902b2 0xa2c24187171281) (w 0x185204cc1f90bce 0x30404c83f107de 0xe44042859f0572 0x5641648367072a))))) (q (q (q (q (w 0x16fc0fc85e70516 0x2160238493057a 0x26638285030e35 0x2504489847f0c29) (w 0x13bc2c082650132 0x1ddc281880c816f 0x244c30a40b7816e 0xfac1fb84910132)) (q (w 0x22843ba4099816e 0x2642b0842f016f 0x806281873e8133 0x2dc28184f70f01) (w 0x1dcc452874e816f 0x3dc22f83d085fb 0xd842f0831905ee 0x1edc13387bb0ea6))) (q (q (w 0x5c44b8889911da 0x1dd217ec31305fa 0x16f4482434f885e 0xab421180b91022) (w 0x16c413481a5076e 0x1c6c3de88170fea 0x1bd4342834f085e 0xfc42ae82fd0cf6)) (q (w 0x10642ce860e85fb 0x108c40885bd08f6 0x203438d87f5076e 0x9a444c4483885e) (w 0x125e3ba87bd0927 0x255a17ec2fd0905 0xe8c1f6895107e6 0x12b4272899f0086)))) (q (q (q (w 0x120e2b085bb0a0a 0x15ce0bc81710efd 0x10bc40a852b0c71 0xa3230bc31311da) (w 0x14ac325c6c10c72 0x120c2b986170f8e 0xc4c04c844d05fa 0xbf619f896a8133)) (q (w 0xaf404281030131 0xd8c03a4047808e 0x16ac424408586ca 0x110c22084188133) (w 0xcfc2a986008207 0x52c0ac84688887 0x120e2e5860688d3 0x1d408383f708d9))) (q (q (w 0xd6c1b18365067a 0x25ca083c26102b2 0x304487433d8c36 0x76a2b9c2b9056e) (w 0xaa40b684ef0346 0x1ef413488ed0b8e 0xe5c1ca8107067e 0x1c6c409846905a6)) (q (w 0x10bc216880d0e7e 0x7e42f3828b04c2 0x1b9c37a86850b56 0x17ac37886a10d06) (w 0x41e22683130b96 0x125e189842f092d 0x314149809f01c5 0x204423482c902e2)))))))) (q (q (q (q (q (q (q (w 0x10bc211873f0eea 0x41c24b83130bce 0x17ac37886a10d06 0x113419e89730b96) (w 0x11c21882bd0626 0x41e2a08582808f 0x16c080890905f5 0x258c33582908203)) (q (w 0xcf633581c88523 0xe5a24bc9210c25 0x14d42bf460785a6 0x22943aa46178aba) (w 0xd841c9466b8fa2 0x180a33ec3170ce3 0x151c2bf46858b96 0x1ab602c81088d13))) (q (q (w 0x1c962d785b10f85 0x1116222844705ed 0xe4a3bbc26912d5 0x1f323bfc25b065a) (w 0x167c17947818b56 0x21dc08442f385f2 0x3c417981eb0406 0x172c2f5420380ea)) (q (w 0x106c2cb842085f3 0x1a403383808837 0x15040c684d28843 0x190c37186588b2f) (w 0x1f1e27e87748c87 0x1f36217842d1025 0x134a321c64300c9 0x26a430847d18a82)))) (q (q (q (w 0xbcc17b8599050e 0xc64128894101e2 0x4023fbc5e106c2 0x7b42f1820f0642) (w 0x229438d8535114a 0x406217880d0fea 0x92412c835f0405 0x1fd438d880d0202)) (q (w 0x11a43ad8317085e 0x382080c42f0bce 0x16c01381090136 0x205429c84cd075a) (w 0x5b42c884a5097e 0xa34277809f0812 0x1b6434185c7111a 0xcb445286f50d42))) (q (q (w 0x1b9c378845f08b2 0x174418488f3127e 0x20343fa81010fa6 0x11342d88269085e) (w 0x179c15e84690f9a 0x40621787bc804f 0x10c439f4027804e 0x9e0138203885e)) (q (w 0x244c1b4805902c5 0x102619688a51012 0x185c42a83f71225 0x1fd440d88a504b6) (w 0x20a2252c42f0e36 0xfac035807303aa 0xbd2035c153094a 0x1ac49f40738b32))))) (q (q (q (q (w 0x1f34013861b057a 0xc643fb8670804f 0x756217878c80d7 0x1842013c047004e) (w 0x178c28d851d00e6 0xf641f0857e80e7 0x1cc40ba8748894b 0x13362ae8610897f)) (q (w 0x19c62f181ed05e9 0xc8433846d98502 0xb1c1cb46718502 0x15fc28f820e8fef) (w 0x14d428fc05907ee 0x1f54388866b010a 0x82a335c35b065a 0x28c0b684bf0a82))) (q (q (w 0xb7c446828d03ca 0x1bd4350868f0d06 0x174413586e70de2 0x147c04240a38612) (w 0x1cb41ad832d0812 0x186c291882906ce 0xb2405188f30bda 0xd9c19f844d072e)) (q (w 0x17440a9832d0fee 0x28e42a866b0612 0x28a204c0c50835 0x9c3e682bd04b6) (w 0x1cb42df82be8147 0x83a28fc0410086 0x184a335c3e107c6 0x10c43a246838b3e)))) (q (q (q (w 0x28c49f47118846 0x3b400081e68147 0x191437286550cde 0x87408f843f00ca) (w 0xb8430086850a32 0x1bd434786f3126e 0x9ac18488f30dce 0x1dc2e5861b0b56)) (q (w 0xd6c042879b0f12 0x1e3c383833f06ce 0x38a000c7910e12 0x11a416489410182) (w 0x41438487910bce 0x11a416483950722 0x622680010bce 0x1d4400084310e65))) (q (q (w 0x11c01380a30f16 0x19dc368865a8003 0x43c1768208804f 0x168427240478642) (w 0x1b943674077883a 0x28e1e185570d4e 0xbd20f3c3f70945 0x7ac17a435b8bc6)) (q (w 0x974125807488d3 0x168637a88a28497 0x92a2bac5750c29 0x11bc31f464581e2) (w 0x1b8c366852e8c7f 0x83a1e1c3c30d4a 0x166c272452f8a8e 0x196e258816a8cab)))))) (q (q (q (q (q (w 0x20f2113c089044d 0x1df4481895b09fe 0x79c337c7c51002 0x11c0548607085a) (w 0xcb41af80590c5e 0x79e37a868e808f 0xc2444682e10cf6 0x1f143ed82690ba2)) (q (w 0x1124216849d0cef 0x27c05480eb01fa 0x19c02c862f021e 0x3f6023833f065a) (w 0x171a352c32d0c0d 0x79410546a789fe 0x2a4347866f05be 0x3ac33d810d0dea))) (q (q (w 0x1f141348677111a 0x1a520f2c7db0612 0x1bc4170866f8d42 0x103c08688f301d6) (w 0x17a2075c309013e 0x19fc29186e10dda 0xc24075888d03ca 0x210c3ed82690b96)) (q (w 0xcfc196842d0f8a 0x1a9407e8913008e 0x1f4a0f2c001057a 0x18fc40d4677885e) (w 0x2234217867b093a 0x9ac2e880eb0ba2 0x7943c0833f0cee 0x402380fd1226)))) (q (q (q (w 0x72a023c2bd065a 0x11c1c940eb834a 0xe5a023c2bd065a 0xaf419680470592) (w 0x10b424d8822808f 0x402383eb07de 0x13e02781d8808f 0x11e49f80470405)) (q (w 0xe5207ec47b0939 0x129c26e41e586ce 0x126e11789a887d7 0x15b21dbc3a3076d) (w 0xe8c1da44dd87e2 0x12161f78484876b 0x59a244c3ef0911 0xfbc2434167874e))) (q (q (w 0x6f602181bc87df 0x6e20dbc043036d 0x10c0dd41b98086 0x121e115888a8377) (w 0x342066c0410199 0x10406740d18082 0xfe01f8054819f 0x24f202ac3a10759)) (q (w 0xe405d43ad87e2 0xece01e83b28177 0x11d2025c0370095 0xfa42ab43f187ce) (w 0x155e1f4855888eb 0x69a200c39d0801 0x13f442941a78076 0x15b616388de8ab3))))) (q (q (q (q (w 0x24e231fc2711261 0x96c33e467f89e2 0x17c61d385f08cfb 0x12aa302c3a10c09) (w 0xfa405144ab873e 0x1a3e14089288147 0x15ca34ac00b12dd 0x19f403545738596)) (q (w 0x191e323806480d7 0x1002032c64900c9 0x1b6c2c844018d5e 0x164636e85908c93) (w 0x1a4233ec6d70d91 0x1bac32446918dd6 0x19b6350866c8c93 0x24aa329c6e30ca5))) (q (q (w 0x1b9420046a18dca 0x1a8e36f86a28803 0x1982328c6df0ca1 0x1ae435b46618dbe) (w 0x197635c865c8d4b 0x195a032c6b900c9 0x1a5c33246578d2e 0xe9e1d380168ccb)) (q (w 0x5a1d0c3a1002d 0xe9400b43c5878a 0xe8e1d18016874b 0x5a1e6c3cd002d) (w 0x1dcc00b46978fea 0x1ade40280168d5f 0x5a35cc759002d 0x1e8c00b46c98ffa)))) (q (q (q (w 0x1b3e3ef80168d9b 0x5a368c7bb002d 0x201c00b46d78e7a 0x5e40080168db7) (w 0xf42009c01307a1 0x541e8400b8016 0xf4638b83d0802b 0xece1f2839b0765)) (q (w 0xed21dbc3ed076d 0x10c24343b587da 0xe8e02283a287cb 0x1a5a1e8c71d07a1) (w 0x1c1435743ed8e36 0x1a5e39486b6890f 0x1b22357c7010d71 0x1c843fd46b78e46))) (q (q (w 0x1b2638586cc8d73 0x1b42366c7150d9d 0x1bfc36b46cf8e1e 0x1b5e39586da8da3) (w 0x1a3a00bc727002d 0x2c0d0468f8642 0x82429a8541002a 0x14a40bd41a1841e)) (q (w 0xc318865f0d52 0x5ee00986b88007 0x13aa294c0f90799 0xaa2273c4e70b2a) (w 0x9a415544eb84d2 0x1b6e14382fa8cbf 0xd7c03a80f105e5 0xc5c12482590dbb))))))) (q (q (q (q (q (q (w 0x3c41b782f28dbf 0x179429482f68dc3 0x9b413786308a53 0xa2414383cc8dc7) (w 0x10742e083b68dcb 0x10cc39f46eb8836 0x10dc40946f3886a 0x1d1237ac6f30e8e)) (q (w 0x1cfa37fc427086e 0x112a37fc6ff10e2 0x2174343444b8bca 0x7ac1ad80148e03) (w 0x1c16190889c86b7 0x1c1e19080590411 0x152384c5b50551 0xf7626784cb07ba))) (q (q (w 0x1c2e3a883030ea9 0x1aba0bdc01502f5 0x230a38ac0150026 0x1b4238bc0150026) (w 0x1aaa38ec0150026 0x2b414d46ab847e 0x217444c472184fe 0x2c36647238d36)) (q (w 0x1b22393c0150026 0x1ca600a80130016 0x17e234bc0130d2d 0x1cb6197872b8a8a) (w 0x137a38bc00b0e2d 0x8144c54733894e 0x1cf61d484c2840b 0x1b3a3a3c2310371)))) (q (q (q (w 0x1efc00a800b0026 0x1dce0b984c08eb3 0x1302394c7a70e51 0x1c523c0c4a709ea) (w 0x1f8c39347158016 0x5ee005817a8e4f 0xe121c6c33f0719 0xd944a0478f8d36)) (q (w 0x1e6e2a984e48f23 0xe761ce839f0b41 0x1e8e1f483e70bfd 0x46608c811b0c05) (w 0x169a35ac6b507e1 0x1d423d3c3a5074e 0xa6a3a8c335066e 0x1aaa3ddc2790582))) (q (q (w 0x176438e47bf868e 0x265a38ec7410bae 0x2d446147df867e 0x1fd637186a88fc7) (w 0x20523fbc5b10f39 0x24fa3fdc4ff0a06 0x2c34b47fd8662 0x14f44128543002a)) (q (w 0x1d04005871c8d2f 0x5ea38ec5d90bae 0x11bc301417b903e 0x203a3a0c8b9093a) (w 0xcdc3af47ff886e 0x20163ff87429003 0x1b5a403c503101d 0x209c00a800b0026))))) (q (q (q (q (w 0x1d3421888329013 0xe5c3c883909043 0x100c2d347918582 0x209621887309047) (w 0x2492413c9690e19 0x18d422a482986ce 0x20de1a886008c6b 0x1e82424c27112d5)) (q (w 0x1cfa429c3050612 0x215e3a18855885e 0xa8413f827d0fc5 0xd2c1c247e38532) (w 0x96c023423d847a 0x15742ee860e90c7 0x21c610d80a290cf 0x1d7a439c11505c1))) (q (q (w 0x2b435c48758666 0x10c43ff4877816a 0x2276194875e9117 0x21ce1a28873070d) (w 0x215a450c9030e6d 0x96448948a39116 0x1a12452c391072e 0x12b444948b188de)) (q (w 0x237e2d5881a91b7 0x1682479c329127d 0x2d41f645158a2a 0xc9c45249058eb6) (w 0x3b432b899a914b 0x195e16f82e10a26 0x1dca484c3290535 0xc9c1cb47738a56)))) (q (q (q (w 0x1bbc2f4490f84b6 0x1bbe3b9852b110a 0x1a222b4c5690c21 0xaea344c25d07ea) (w 0x252a488c279058a 0x21415b82b9036a 0x19f434549218592 0x6944b584e1124b)) (q (w 0x33609280cc9253 0x24ae1d986a30d51 0x24c613483490555 0xbda131c2631289) (w 0x11a2499c28901e6 0xc143cf4469850e 0x142c47f4939861e 0x24f60c8899c91ff))) (q (q (w 0x1baa4a2c989129d 0x13a2375c0b908de 0x166c264494b895a 0x254629e85f30c0a) (w 0xab24abc5a10cf5 0x97c1cb47018e02 0x22424adc14f04bf 0xcc02a489184d2)) (q (w 0x1e060ba878092bb 0x160c2bc822909b9 0x13764ae84c88453 0xafa4aec8f1071d) (w 0xafe14185c30366 0xae24b0c3110709 0xbc0ef46838d06 0x2144ae49698046)))))) (q (q (q (q (q (w 0x1a0a4aec14f027e 0x137a094c1250252 0x16e40d289190776 0xaa40e0828c8777) (w 0x21f4430863d070a 0x22bc15741c184d2 0xf5c02a46838c02 0x132426585830332)) (q (w 0x251a4b7c25b0a82 0x149c2f449478c3e 0x95c2bd45278b9a 0x25ce134828c8b9b) (w 0x262e2d684f90b8d 0x16ec30781350c21 0x14144d749978ac2 0xe3c09483ac9337))) (q (q (w 0x4a61b385bf0722 0x1f8a1d6c14b0c0d 0x1e7c3aa82cd0322 0x132a3aac2ff0626) (w 0x1f8e2568541031a 0x13924cfc13f00e9 0x267a4d4c55b0966 0x141446d499f829e)) (q (w 0x131e0ba84c691b7 0x23da4d7c5051201 0xb2c15b48f78b76 0x191a4d9c1b10b86) (w 0x30407349b58cc2 0x170c49049b78596 0x26e61b3838e9243 0x233e13f82cf119d)))) (q (q (q (w 0x208a46bc18711ad 0x5aa411c5df0b7a 0x20224ddc22d0462 0xad24dec5db0bca) (w 0x1d7438a42b591ca 0xa342c685ec8e2b 0x3223aec85d0dd2 0xa0c1d140c9850a)) (q (w 0x38c01180e691cb 0x270601f80e6937f 0x18142f9859b09a1 0x17408546058a7a) (w 0x31c15c49c3815e 0xccc15040c780ea 0xa1404280c6938b 0x271e2b28610818f))) (q (q (w 0x8b40f849c986d2 0x1eee19487ba9397 0x23624e6c31111e9 0x64c0f148d984fa) (w 0x76c01281e0939f 0x10402182ba93a3 0x275602b810893a7 0x275e15d8131056d)) (q (w 0xec627984a70761 0x276619080f30221 0x1392399c4f30e65 0x6f24edc4b50356) (w 0x78c2678225095a 0x2401189690062 0xe44126899e8047 0x169420c49dd871e))))) (q (q (q (q (w 0xcc423185f893bf 0xed602283b493c3 0x252a4f1c5370be5 0x256c042494b8a0e) (w 0x11c4495495b93ba 0x62c027447188e6 0x6c42e1894a809f 0x24ae2ca84ca88e7)) (q (w 0xf3c29489cb05f5 0x3e41448011000e 0x129c27984c081f3 0x14c06880e68983) (w 0x7b417d40d180ce 0x14a6041803e89e7 0xa72399c6c50e65 0x25224e5c0b3031e))) (q (q (w 0x1141db494990ba 0xede2f189bc808b 0x26ba38bc7d50e2d 0x171406447d58a7a) (w 0x25fe256897e8193 0x2552095c5c50255 0x95402749558b7a 0x3e62f280f8809f)) (q (w 0x238a3aac30b0ea9 0xa1c1ad48e393a6 0x1b7618c86dc86b7 0x256a3f1c5050fc5) (w 0x34063495b858e 0x11c61f38470818f 0x2572494c5b91251 0x13ec1dd495d865a)))) (q (q (q (w 0x17742ef87168777 0x3407c49af8bc2 0xe6e1cd847081f3 0x1482225c0f70895) (w 0x11c60f685350ab6 0x26f62a385351011 0x24c23cdc1a30f35 0xeec26149318b6a)) (q (w 0x1a2c35e863b0cfa 0x16e40d282ad0d0e 0xeee0ba84a704d2 0xa1c25a817d1345) (w 0x190e321813a9347 0x20224eec2c90571 0x17ca4f2c53f0a62 0x14c426549e78a66))) (q (q (w 0x1b6e2f186da93d3 0x1f024f5c42d0f81 0x27ac3e249ed8002 0x13362ee84cc93df) (w 0xe5c1c882651225 0x19603286d293e3 0x88630182210bfd 0x228a369c5610c29)) (q (w 0x14cc2fc49f3859e 0x27de0c3829e93eb 0x19fa4fcc1010f81 0x17844e4467f910a) (w 0x27ee2cf89c8910b 0x3dc2f286e5123d 0x9ec14d491f8642 0x1ba4497828e93fb))))))))) (q (q (q (q (q (q (q (q (w 0xd44384492f90ba 0x17cc1f085f493ff 0xe1446488909403 0x15362a680149123) (w 0x68610785470341 0x14ee2a7853b0029 0x1b6c4dd812d00e9 0x1c1c02f8015096e)) (q (w 0xc84143817d134a 0x7ac0078009123e 0x8d410385209407 0x4b4347837f1376) (w 0x248c25b86db0bc6 0x17c02c801506be 0x2448f8321050e 0x2242103c1eb001e))) (q (q (w 0x1eb43e287e9061e 0xdfe420883d0efa 0x68225bc5390a99 0x2448f824b1406) (w 0xbec0968207001e 0xa1c0f5832105ea 0x21144ca88468a9b 0x1a6a3d6c7830f96)) (q (w 0x1d7618783850eba 0x1e743b489950f61 0x1d763d6875d0f5e 0x12de0c284b70421) (w 0x3c4d282551239 0x211e0d589a28f5b 0xc8402f820706b5 0x81e0078009123e)))) (q (q (q (w 0xbca1adc30f0f71 0x188c48146458c8a 0x212c3e587ef09fe 0x176c2a64891908a) (w 0x81c19082110306 0x1b84448491d83d6 0x24743c1824b0a9a 0x83c0c1817d0dbe)) (q (w 0x7ac10384b70422 0xc840078009123e 0x224429d89bc9123 0x14ee0078009123e) (w 0x682448c3e1021d 0x211c10382090306 0x2448f81eb0dbe 0x180248ec321001e))) (q (q (w 0x13fc41749958dee 0x36c06749a38ef2 0x6cc00882bf056e 0x81c0d040cf8b86) (w 0x211c0078009123e 0x6cc0b581830642 0x92c14381eb096a 0xc8400781eb0dc2)) (q (w 0x1a743148384857f 0x2696187829310da 0x27c4d280010fc9 0x89c0b68109021e) (w 0x151c1798211067e 0x8e4125801501e2 0xc842a681a10bc6 0x7ac0078009123e))))) (q (q (q (q (w 0x211c145853b040e 0x162415349a5923a 0x187c48b42a7855e 0x247c29a8014855f) (w 0x83a4ddc00f0012 0x1b6c07889bb0496 0x247c0f58207002a 0x83e190800f0012)) (q (w 0xdfa0ddc2250375 0x179c3f488430c3e 0x180c215839a86ff 0x199c36288b909be) (w 0x129c27a81a512c6 0x24bc3c7439b8b66 0x14941cd442b861e 0x1e743d487af0f6a))) (q (q (w 0x18ac3ae842b0f62 0xa421cdc1bf0bce 0x1fac3f687b904d2 0x27c1bf839b0f42) (w 0x43c084844d08be 0x15342e485e105de 0x81c25b816d0306 0xc84004891f03d6)) (q (w 0x6fc10783d30a76 0x3c1138239067e 0xbbe2a382108523 0xc840f582070522) (w 0x81c2974291841e 0xdfe107832103d6 0x3c1bf82910c89 0x14ba148c1eb0642)))) (q (q (q (w 0xbcc078837f8496 0xc8400781eb040e 0x7ac297439b841e 0xe14464887e8857) (w 0x187c04f8769061e 0x8443c281090306 0x92c2a3892301e2 0xcfc3b7876b04ba)) (q (w 0xa4421582270472 0x81c0f5853b041e 0x976007839b0642 0x1eb410880f11121) (w 0x10ac113825d02fa 0x3c0f582070736 0x14ba0bec20f0642 0x7ac103817d0dbe))) (q (q (w 0x5f61078321001e 0x83c0be86e106fd 0xc8400781eb040e 0x60e0c182ee82fb) (w 0x83c0c189030f39 0xafc19081eb040e 0x1ed212ec17d134a 0x9740c187a10c3e)) (q (w 0x7ac103853b041e 0x5f44d2891d0642 0x1ebc27f876884bb 0x81c25b825d0306) (w 0x3c004891f03d6 0x2694423820f0642 0xdd41bf417d82fa 0xa1c0be85e105ea)))))) (q (q (q (q (q (w 0x3c0f58207041e 0x68c34f417d8642 0x81e314898a8307 0x83e0ba88870f01) (w 0x171a12ec4f11111 0xafe2d882918c36 0xbbe40f842f1019 0x171a1bfc5ad10c9)) (q (w 0x16cc278839b8c46 0x12de430893a8857 0x240a292c67f0d01 0xd24384452f89e2) (w 0x18a4481453b84d2 0xabe18782ae8a9b 0x171a315c1750395 0x2c43dd46458b5e))) (q (q (w 0x1a7e13889fe8cff 0x266236dc1a5054d 0x190432346df832e 0xc942fc404b8096) (w 0x25ea370c4610c83 0xb1414d47098b8a 0x13e4481475d84f2 0x9e4162829c8f03)) (q (w 0x5a60b481b68f0b 0xa823c7c0b1131d 0x2bc08947ad8166 0x2c43ae47b180b6) (w 0x4423ddc3330f6b 0xeca3f6c0b500b6 0xa044bb43b38d46 0xd041c246a38b8a)))) (q (q (q (w 0xe1a40fc303101b 0xa0415d48438602 0x210e1a3884290cb 0x112a261c97d0985) (w 0x178c23848918806 0x120c14644718966 0x21c04681e08907 0x1fbc189878a810f)) (q (w 0xd6c3e544b39216 0x1d6177807486b7 0x1a3a1afc2ef06bd 0xbbc483468f85de) (w 0x22ae17788aa920f 0x25022f8c2ef0be1 0xbbc471491d85de 0x92e177824a91c7))) (q (q (w 0x1aa2b9c2ef0ae5 0xbbc489406b85de 0x247e17789229227 0x89a1e5c2ef0795) (w 0xbbc042422785de 0x561778014810b 0x23c236ec2ef0db9 0xbbc00948f185de)) (q (w 0x2e177800a8027 0x98a3c8c2ef0f21 0xbbc490426385de 0x248e17789509243) (w 0x267a452c2ef1149 0xbbc4ae494185de 0x256e177895a92a3 0x1812063c2ef018d))))) (q (q (q (q (w 0xbbc4f8460585de 0x68617781a092bb 0x5f21fcc2ef07f1 0x1584272417d85de) (w 0x2064465878c85df 0x25ee22d817a92ef 0x25f641684610ebd 0x263e02080430569)) (q (w 0x169a094c12911d1 0xd6c3ee884b0502 0xfb21adc30f0602 0xdc447b45a7802a) (w 0x246e140891a9333 0x23da4cfc56112a9 0x158447448f786ce 0x2696219881691d3))) (q (q (w 0x1ada4ddc8e90e49 0x1ade0058013002a 0x2392369c47b0da5 0x6b403a48e5850a) (w 0x27fe2ae861893e3 0x280e0d888e51295 0x14242b083b509cd 0x13a44e888e4940b)) (q (w 0x23a24e8c5a30362 0xb1c15b8a078b3e 0x16bc41c4a0986ce 0x153c38248398b5a) (w 0xc04461470584aa 0x282e18087dc9187 0xd6c3f788530f9d 0x166c2ce85d50bc2)))) (q (q (q (w 0x1c14005435b8516 0x5c07b868f0316 0x211c17b86d90a3e 0x1f6c1b882811266) (w 0xc043b188410f2e 0xbfc1ad830f061a 0x1f5a1adc7c50fd2 0x1fba28fc8330612)) (q (w 0xc3c3e7468f9416 0x1a3e145868f10a6 0x20aa32ac65512a9 0x142432a46d98e22) (w 0x175430746558ac2 0x1d8e486873a8e0b 0x14062c385010e79 0x1cf61c287df038d))) (q (q (w 0x394113802f03b1 0x1a523edc051137e 0x89c06f46958a0e 0xad415d89d112d2) (w 0x89e02882cb0362 0xae40da80c100e9 0x1f7e4e983cb056e 0x1fa62c385891269)) (q (w 0x15ce4e983cb0ae5 0x106a423c1b309d1 0x214e062847b008a 0x1072486c26310a1) (w 0x167c2ce82b90c16 0xc8e19185f28c17 0x1d249ac14900e9 0x38c07480c300a6))))))) (q (q (q (q (q (q (w 0x274e00986d092d3 0x282e2ef84810c1d 0x1d22e6c5090b99 0x24ca506c1550286) (w 0x30447e4a0f8bc2 0x23a6474891d0b3e 0x23f616581b10569 0x89c4a588e50575)) (q (w 0x20d24a5c2cb0362 0x16ac46f8a11885e 0x1854159860a91bf 0x1584282895509ca) (w 0x16a425686f508f6 0x6fc14582db11be 0x16c439b85af0e8a 0x266439c42db9116))) (q (q (w 0x2184146893b0ec6 0x1cdc39d88df0b12 0x1cfa2c4c88b0b62 0x12fc2c486c30a02) (w 0x222c16d8749037e 0x203a16dc88b0e86 0x140641684bf8866 0x2bc026814901c1)) (q (w 0x14063e685008b13 0x1f82305c5b113d5 0x118c00546c38866 0x255621788108ec7) (w 0x26662d7882b0b5e 0x314469859d133d 0x237c4cc89eb88f6 0x16c416d850113f2)))) (q (q (q (w 0x2c00a89d285b7 0x237c47b82da9333 0x182e30587c491ef 0x133a3e2c5b111ee) (w 0x26ec46f40318062 0x270c3b049bb85b6 0xf1441585af0002 0x2f404d81550366)) (q (w 0x277449082b70d6e 0x167c2f085dd0bbe 0x16bc2d4883b1376 0xb244c787c50706) (w 0x237c16d83670dea 0x1e6419687648367 0x31450389dc878b 0x237c2d483670366))) (q (q (w 0x16c430586f505b6 0xf6422b87588367 0x1c14250849d0ace 0x1c9439b847b02b2) (w 0x16c444585a911ee 0x182e16d88df0366 0x263c0ac88e90729 0x27b407e47058592)) (q (w 0x1c9439b87cb02b2 0x6cc1c185b11116 0x3f630582db11be 0xd9c38286d30e89) (w 0x222c16d81b301fa 0x1de207ec8df0b5e 0x1a5450141b3885a 0xbba16dc5a30362))))) (q (q (q (q (w 0x5e43cb460b89de 0xea41e587e9009e 0x204c00b883d000a 0x16ac2d4835b105a) (w 0x5e0d888df0b62 0x1ae400280511219 0xde400b842d0596 0xb6c30582cb11be)) (q (w 0x32415d85a30506 0x6c450288de802f 0x13e2d780fd0ef6 0x3f43be80fd0365) (w 0xb2c00b88fc8577 0x237c2d486f5018a 0x282415d81b1009e 0x237c2d482bb0362))) (q (q (w 0x276079809c802f 0x5e2d8801713dd 0x222c39889eb0ef5 0x5c07e88df0b5e) (w 0x13c0d886548577 0x16a446f80170576 0x8c44a98074809f 0x195443486150b3a)) (q (w 0x11ec2b08509133e 0x1c9439b876b0e1e 0x237c07e8017009e 0x5e2d8888b0b52) (w 0x13e00b85ad1349 0x20e42d888530f91 0x20fc04c888b0e96 0x5e00b85ad009e)))) (q (q (q (w 0x1efa027c4b5108d 0xd204cc93b1192 0x5c404c40358756 0x2a405786d68133) (w 0xaee464893a81fb 0x88611080a30bfd 0x49c06f8025007d 0xcc4bf403f80ce)) (q (w 0xd6e3ea853d00aa 0xde649c868f0f65 0xea6231805d0225 0x1e1a2d4c8c30d91) (w 0x182e48a879f0606 0x19563b4830f0f05 0x242c3d983110f0d 0x1b4e02d86b88d2b))) (q (q (w 0xd6e3ea83db06b5 0xe121c4c23f0711 0x43237ac30d047e 0x92c109470588b6) (w 0x3cc35680748e1f 0x1e43214745801a 0x1d6622d876280f3 0x4223b0c53d0bed)) (q (w 0x90c3214763827a 0xc8a121c385070e 0x150438743238bb6 0x155432489948efb) (w 0x1d1c48845558952 0x263c4f882b48e8f 0x1e5e09e89348f0f 0x1f16029814901bd)))))) (q (q (q (q (q (w 0x1f1406f813d00e9 0xa723e2c051015e 0x63c35c47c98166 0x8ec32147e982fe) (w 0x204e1c3838500fa 0xe2215dc2bb1085 0xedc4834839861a 0x1694472812a876f)) (q (w 0x38c04188e2907b 0x20e2e280c501ca 0x1dce25384f50ee5 0x1d8a41fc6231315) (w 0x10b4403476381e2 0x214e21988a6908f 0x21a605580b30745 0x230e237833f0c05))) (q (q (w 0xdf246fc00b00a9 0x1b4037898f10ca 0xf72020c0410086 0x644285829d0166) (w 0x9b413780a68087 0x1be202809c80db 0x2761a483470f6d 0x121a053c19b0d9d)) (q (w 0xc8a136c19b030e 0x2c1f6454b8a96 0x3dc38248658026 0x239611f89608e0b) (w 0x1bd618687230de9 0x1be14480bf00dd 0x1c8e19285db0be9 0x29a0e0c30f0381)))) (q (q (q (w 0xec15340a7830e 0x2a4037403b8072 0x23a62cc89de80df 0x9ec03780a7053d) (w 0x268c2e340a78162 0x242e0ca829e91ef 0x99c2d289b10555 0x1a3634686aa921b)) (q (w 0x1a7a355c5991219 0x6941f5490d834a 0x3cc279801287d7 0x14cc0bd49158512) (w 0x28042f9845b126b 0x30c20d49398bea 0x3ee09680fa92a7 0x4b61fe83ff0175))) (q (q (w 0x2e40d1855300ed 0x1bdc32f84eb0c02 0x13fc42f40778d0e 0xffe219881887fb) (w 0x1e224c7c4330f49 0x1a123c4c799060a 0x21ec45c82ab0dd6 0xbd407d82fa8dd7)) (q (w 0x1e663e6882c81f7 0x1612382c3250e09 0x1eb21f3c3e907ce 0x236446886b90fd2) (w 0x2c449f458585a2 0x1f360c482a08f5b 0x20b644b888f11e9 0x60a447c9a700a9))))) (q (q (q (q (w 0x1440f181df0472 0x2ac14e4183831e 0x22bc49841e384fe 0xe1c40981170232) (w 0x103c17c48138692 0x225e33d86e710fe 0x168429d84d90c01 0x9a41a4887b1172)) (q (w 0x164431e853a89b3 0x114c00184ab02ba 0xbe400d80a1089e 0x25cc43f8813055e) (w 0x136433d86990dce 0x9a418783490aaa 0xa72001c61f0b96 0x2c44e244ab8b46))) (q (q (w 0x14ee299899889b3 0x24e21adc35b129d 0x1fd22aac5db064a 0x2174497828f089e) (w 0x1c9a2c8c6e90a4e 0x17da2d0c46308b6 0x63c36845498a92 0x116c448417f82fe)) (q (w 0xe642628802831f 0x118c2a44399873e 0x12941178162873f 0x1b5a0b1c66b07c6) (w 0x1df2117c0ad016a 0x86c34143e38332 0x65c14c4549842e 0xb402a45f78636)))) (q (q (q (w 0x1a0e0c3892c8cd7 0x22e434f879b0c01 0x170c4c246d190f6 0x9b60c8826c8f37) (w 0x76a3fac44f0bd5 0x275c064826302fe 0x23fa0bfc5c504f2 0x1362401c53d0be2)) (q (w 0x12c402144d98312 0x102440840438d5e 0x227c43746af808a 0x2ac1d248138976) (w 0x4ac02088ef0166 0x9e42e280c50106 0xe944778868874b 0x9e42e280c50106))) (q (q (w 0x14f42f884c8874b 0x23ec44745f18a16 0x1654285853d0be2 0x64440145938b26) (w 0xe1c08d82428b2b 0x178c009411b847a 0x116422f823d922a 0x21fc20585ea8487)) (q (w 0x3cc121810c8817 0x57e0af81a68487 0x46c34245f185be 0x1b9c37888b910fa) (w 0x8be11787648237 0x1c8a026c04d011d 0x115c38a486988c2 0x17d4500853710df)))))))) (q (q (q (q (q (q (q (w 0x11844bc45378be6 0x5cc2618962911f 0x169a261c4a7047e 0x14da2d3c0130016) (w 0x14de17f85db10d2 0x25b2191c5450645 0xdc03c48918b8a 0x1e61ec846a806f)) (q (w 0x1362053c31d014d 0x9bc147446b85a2 0x8ac0b440a18142 0x8ae29e89e482d3) (w 0x1e3a137c5451379 0x170c027428f859e 0x13662df891a809f 0xde23c7c5bd1415))) (q (q (w 0x5c27543798706 0x197e00b865e89d7 0x1fb244fc61f1399 0x166416d47ed8666) (w 0x22be2ea85f485b7 0x8f247dc2d11395 0x16dc1d8423d8642 0xeee27d83ba8763)) (q (w 0x2742067c283019d 0x170c3ef45b78b32 0x15ce16585728fbf 0x1f121f5c4f507d5) (w 0x141f144f5800a 0x90e190824287c7 0x252a011c1930045 0x1411345078a0e)))) (q (q (q (w 0x1f1600287da844f 0x1d1201fc131007d 0xb141d241318642 0x70600b81c0874b) (w 0x1da0c1c2d10305 0x9ec2fb40778b82 0x15ce2df85728bef 0x141a1f5c5b907d5)) (q (w 0x170c11345078b86 0x16461898590844f 0x1a7a03bc5b500ed 0x16e613885d30be2) (w 0x45c08c858d0555 0xc41ee458d8c86 0x1e9a2f8c29f0063 0x1e6a3a2c00b002a))) (q (q (w 0x199436a47a78586 0x87c28c85b908ea 0x22e434f89370c02 0x87e138887b03ce) (w 0x205223ac5ab0735 0x11d4332c4f709e2 0x9b405e80e28fb7 0x1d3c058814d053a)) (q (w 0x10a3a7c2790a02 0x23ec14e80b10156 0x9e43ed874f0322 0x2062021c855107e) (w 0x188c35340ab885e 0x80442f474f8b56 0x5fc38842018b56 0x80439885090362))))) (q (q (q (q (w 0x1d2c3a685c30082 0x2042020c5fb0706 0x140c21180b10106 0x16ac13c885f127e) (w 0x66c14e40418082 0x104055417f8166 0x80621788168083 0xaec33d81390e81)) (q (w 0x174c1a4801712e6 0x170e2a2888e8577 0x1164388c45f0015 0x19ec373840a8e97) (w 0x172c00b83fb0dd6 0x85c2c643fb84d2 0x251c1c384eb00fa 0x5c34d86870dee))) (q (q (w 0xe82205c30f0c3e 0x132402780338066 0x13e256850512fe 0x1d402989a101cd) (w 0xdbc1b682631156 0x12bc4f4436d8596 0x187e0be8876895f 0x217445c88b100ed)) (q (w 0x1de2e580170cf6 0x1bae0be88770dbd 0x1a12368c5b50da1 0xcd439547db8dee) (w 0x223e46488388e57 0x1c22262c58f0989 0x171a2c7c279058a 0x22c640788ab89fa)))) (q (q (q (w 0x16ac455c8ab0e7d 0x1e9e3d3876c9193 0x13f440b89b30ee9 0x1ef414084f109fe) (w 0x232423a84fd0fa6 0xd241a3833f0c46 0x1a8435a82209193 0x10bc41742218f46)) (q (w 0x1ad646486a1902a 0x10616280430081 0x10402187a70401 0xd1c19f8279058a) (w 0x1e8e21788148087 0x1d22353c6a70e61 0x1d262d586231156 0x9e12280270275))) (q (q (w 0x324477822707d9 0x156440b8811018a 0xb2c27e84f109de 0x13f421189670eea) (w 0x16ac2e384f109fe 0x3263d187490c46 0x1e32113c53310dd 0x22aa2acc75b0b86)) (q (w 0x28a2e1c5ab0c46 0x28e227822100c6 0xfb402d874b0225 0x2c40be824308e2) (w 0x1f4c3c68817029a 0x1ef2121c75b0f4a 0x16ac31185c709fa 0xf9c2c640c98192)))))) (q (q (q (q (q (w 0x1b9c43d88b90076 0x1f42d588f50476 0x8ee3118385070e 0x180408c821b004d) (w 0xccc121402780fa 0xa9a1f3c7a50f1a 0x19740d3813b022e 0x91433a86790cc2)) (q (w 0x193c32c41a780fa 0x18c2a4813b0176 0x19241398275034e 0xbe448b8407097a) (w 0x1bec37b863d0dd2 0xe1c03e823b004e 0x171c27885cb070a 0x9e31185ab0846))) (q (q (w 0xbe4207887f07cd 0x87c42e86e9113e 0x13f401386990d36 0x172c2e3893f09e2) (w 0x9e2d5848b0c46 0x18e2e384fd1031 0x9e2d58623004e 0x11d427884fd0485)) (q (w 0xbfc1888305061e 0x14043118063004e 0x1ad43a785c30b56 0x1f1c2e340278192) (w 0x2192031c5ab0c46 0x6bc2b189a913b6 0xfdc1f985c100ea 0x204438d847708fa)))) (q (q (q (w 0x118440b849d0946 0x13c427e8423029a 0x18c2e3893f09de 0x170c2d585010c46) (w 0x9e3d180270e9e 0x22c2031c4fd101d 0x9c41785ab0c46 0x2ee2278220804f)) (q (w 0x103c14981770b21 0x1ba448b82f90a5a 0x1b8c0b7895e8193 0x5dc149413b8c62) (w 0x2042052c13b014a 0x10bc3e987bd0d46 0xd1c19f88550846 0x108c4aa413b8692))) (q (q (w 0xdb20bbc6a302df 0x5de0bb842f0e36 0x102c064c85d0191 0x225c1ce887b0076) (w 0x172c2d5862304d2 0x9ec409829c8077 0xec3d288c505a2 0x10bc40541a78f7a)) (q (w 0x5dc21781a70477 0x215425d85010916 0x4ec013850b037e 0x32423787da82ef) (w 0xe9428387a50d5e 0x1c643f9871b018a 0xe0c211842f1022 0x16ac01386230bf6))))) (q (q (q (q (w 0xf720d3c23b10aa 0x60c16888130956 0xec13887a5118a 0x10bc11d87bd0fa6) (w 0x122c3118177034e 0x6fc42a84bb0a02 0x4ec2d580270a16 0xdb4351403b8156)) (q (w 0xc3f1881682ef 0x202c3f9848b07f6 0x16ac3118719037e 0x142c38d81770f7a) (w 0x5de2808855004e 0x5dc3d282d10bed 0xfb20bbc855004e 0x23bc07189bf0152))) (q (q (w 0x87a0c1c2cb018a 0x1ef41fd88970006 0x122c49f814d0306 0x1c6c21188110b96) (w 0x1c640df880b0fe6 0xe2d58623085e 0xb4444988130955 0x5dc3e980030f4a)) (q (w 0x1e342a0818d1256 0x1404211842f1022 0x9c28581bf10aa 0xe055803b0276) (w 0x19a441c80370e79 0xee0b8823f0d36 0xd1c04e80430f3d 0x1f0c02087aa8087)))) (q (q (q (w 0x3142e2803a813b 0x1ef440880c90502 0x202c38c87f30fa6 0xd1c3118423085e) (w 0xee1a5834d0692 0x29e3a980a70f39 0x104064c42f0f49 0x10c211809d014e)) (q (w 0x9c24583490076 0x140442a8003069e 0x262c29680a28077 0x180448b82f90a4e) (w 0x1a6c3f988b90dd2 0x2394211842f0d32 0x122c311834f0076 0x172c00185ab0a02))) (q (q (w 0x106001834e8077 0x53403787b107d9 0x1d6c408832102fa 0x1c441f640438f1a) (w 0x1bc1408043088a 0x1ef4338832102fa 0x1e343ad88110fa6 0xd1c1a48423085e)) (q (w 0xec42a8501067e 0x9ac4ab888c813b 0x28c44987a48147 0xf0c25687d30a22) (w 0x101c27780b70086 0x11342278453081e 0x46c48b82f90b8e 0x1e3440587190fe6))))))) (q (q (q (q (q (q (w 0x10404e8423085e 0x12ec280848b0c46 0xc2d58855004e 0xe055803b0b96) (w 0x5b40c182bb0f79 0x53423087d30f4a 0x21a42ca88030b26 0x10bc40887750eb6)) (q (w 0x9c28086230846 0x11d201dc00310aa 0x1061a387d30a06 0x1041c287410d31) (w 0x1184370894f0b92 0x21542d58623029a 0xc28080270a7a 0xee49f803b047e))) (q (q (w 0x140401d842f0ab1 0x137426540038006 0x1061ef866a8077 0x63412b82130fa2) (w 0x195434a850b0a82 0xc44493404385fe 0x1c3a051c789013b 0x29e002805b032a)) (q (w 0x46e4ec805f0479 0x43402f8059076d 0x178c279413b8222 0x60e29e85f282ef) (w 0x17d45008869044d 0x1fd20d3c5db0be6 0x14b42f742278b9e 0x66c14f424388a6)))) (q (q (q (w 0x9ce2a380a6848b 0x22ea13ac0b51215 0x112424242a78892 0x17843ee42bb825e) (w 0x117c420434b8baa 0x4c3a2434d8eca 0x9dc076436d87a2 0x9de093837a81db)) (q (w 0x1eda1cec5330d2d 0x18421d2c26904d6 0x16fc03a83cb0ad6 0x98c0438580876f) (w 0x271a043c5610a12 0x4221e1c075123e 0x120420e43d18892 0x1fc08643df8806))) (q (q (w 0x157429041118222 0xfee16187cc87cf 0x2a203c18103b5 0x10a4415440b8a6a) (w 0x113e29f8582888b 0x1961f480650aad 0xfa613c82c1056d 0x1fbc3c5830b0f9d)) (q (w 0x161c37740a38146 0x2392229c4ff0b8e 0xd0442444818c52 0x12ae2958964890b) (w 0x12f62df85091285 0xbba083c50b020d 0x137628482ef8b76 0xd4c16f821d0c01))))) (q (q (q (q (w 0x1afc262828c843b 0x23d437886ed10c2 0xc1c14643538a56 0x180a183c26b02f2) (w 0x47e1aa82e1023e 0x9a40d2833d12bd 0x21dc3af433d82e2 0x131613c808286ab)) (q (w 0x20da279c3131059 0x17742b445118ba6 0xe961d2828c8a93 0x33606b80970199) (w 0x130206bc32f0be5 0x27021d8c3b10d76 0x5541af44c1937e 0x107a2acc397071e))) (q (q (w 0x1e6a202c405017e 0x261a20fc5090b6e 0x253428045698892 0x90c11386a88ad7) (w 0x5c2e342278a4e 0x131616284c48487 0x1ba435e81730955 0x14c429f800a8957)) (q (w 0x2c416789088b0f 0x10c4001458d8b3e 0x7144da815e8007 0xb7c439821700fa) (w 0x19bc40683870552 0x9c42d8887d0c7a 0x123c321415f8682 0x85c03e80d5022e)))) (q (q (q (w 0x18a42f5880d070e 0xaa415585d1060a 0x3561a082710b62 0x474049843d0cad) (w 0x35434c81e705c2 0xf541a082710556 0x57c37885e90bd6 0xc1431485b110be)) (q (w 0x123c31a45918ba2 0xb7c1c3843d0a26 0x21ec348869905c2 0x17a41ea85910d0e) (w 0x217c0af86f10bd6 0xd0413886290b62 0xae22c9c5d1060a 0x9e400880bd0e8e))) (q (q (w 0x8044184595858a 0xe441b283f88403 0x9441c745b7872e 0x173e2de86108b87) (w 0xa8414c85a30061 0x87c37388f48063 0xd44148861b09fe 0x22ca10fc5b10ba2)) (q (w 0x6a420345e38ba6 0x17be02889ce880f 0x193450689fb0ae5 0xb1c13081e50b7e) (w 0x190e132835e8bef 0xe5a324c54313c1 0x170a321c3910c86 0x190c0a7894106be)))))) (q (q (q (q (q (w 0x9641af45c38632 0xbda12cc3970722 0x193e0088287054e 0xbd41798289054d) (w 0x1844309864f0936 0x5c1fe42a78bc2 0x18e4360889885e7 0x5e41a943fd8a56)) (q (w 0x126e21886b886a7 0x3435c842f0e35 0xe4a002c00f000a 0x124075400d84c2) (w 0x9842858582801f 0x22540bc85248093 0x17842e740eb84d2 0x1414100452586c2))) (q (q (w 0x173e42882008a0b 0x802022c4d50089 0x13540b344ad895a 0x15862b0820082cf) (w 0x802271c4e30401 0x139410044e989d2 0x139e273820089cb 0x6f2276c4ed0401)) (q (w 0x13540dc41bd89aa 0xf9626a83e48373 0x802286c4d50a19 0x170410045098a12) (w 0x16ee2dd82008b83 0x8020d8c1b10401 0x156c10044b5896a 0x159e2b382008ab7)))) (q (q (q (w 0x8022b1c5630401 0x6bc10041ab8356 0x6d60da8200835f 0x80205bc4d5016d) (w 0x266c10046399242 0x19564cb82008c9f 0x80232cc7d50401 0x26a4100465d92fe)) (q (w 0x8a626a82288cc3 0x802335c8db0401 0x33c100447188e2 0x6ee26a81ba819f) (w 0x802283c5070401 0x23f410046719202 0x17362e682008ceb 0x80216dc2db0401))) (q (q (w 0x1f7c1004679916a 0xd6e1ad82008d2f 0x802351c4d50d5d 0x1e6c100447388e6) (w 0x13e02782008d53 0x80203bc0770401 0xedc10046af8da2 0x21e0438200876f)) (q (w 0x802177c2ef0401 0x12f410044dd89ba 0x80620f8200897b 0x185220fc4d50b29) (w 0xa4226ac56506d2 0x118438545958b56 0x13442fc8537032e 0xc25d839d05fe))))) (q (q (q (q (w 0xe841e686b9004e 0x1424d8501074e 0xbfc0d385a8873b 0xe7428086b90006) (w 0x31416489be834f 0x8940db439d907a 0x1d60028074836f 0x241a1afc00506bd)) (q (w 0x1448e43cd800a 0x92e002824a8937 0x244a035c00500d5 0x1448f4501800a) (w 0xf2e00283ca8a6f 0x11a042c0050109 0x1436e4047800a 0xe9e00283a68b53))) (q (q (w 0x23c21d0c0050741 0x1437246b5800a 0x1b0600287908d77 0x18e2131c00504c5) (w 0x144524639800a 0x1b7600289408da3 0x256a370c00512a1 0x144ae46e3800a)) (q (w 0xfe600283f88dcb 0x4a2283c0050a0d 0x144b44129800a 0x1c2e0028a0c8ddf) (w 0x13a387c0050ef9 0x1409d404f800a 0xede00283b68277 0xf0a043c005010d)))) (q (q (q (w 0x142ac43c3800a 0xce00280328ab3 0x17da388c0050f2d 0x1432145f7800a) (w 0x170e00285c28c87 0x16da12cc00504b1 0x1443145b7800a 0x7ac0be80fa800b)) (q (w 0x1ec02540118022 0x4844b1862b0432 0x9a400b82ad0eee 0x22403a404b834a) (w 0x2261c88225024a 0xad207dc443056d 0x99404241258182 0x8961648391072e))) (q (q (w 0xe5215bc3670bed 0x14c0424443810a 0xd8c38542018402 0xbda1b1c225071e) (w 0x1c2c07342f786be 0x1c6e2b0860e8bef 0x5fe162827902fd 0x91239ec53d0cb9)) (q (w 0x50c24d40b38166 0xc24435414386c6 0x16ec2b08610848b 0x141425682ee8613) (w 0xc4c29580ea86c7 0x1d0625883a681d7 0xbe23a2c61b0905 0x1b7403542f98c36)))))))))) (q (q (q (q (q (w 0x71c01b83888e8f 0xd0c1a2863b0d3a 0x25c437a868110da 0x8fc0b8831304d6) (w 0x71e2818594806f 0x15621a1c61b1315 0x5542804345862a 0x13721c4c6e5071e)) (q (w 0xa420d5c4b50356 0xa9a25ac5ab09e2 0x842153c8850e8e 0x223226ec1ed0a72) (w 0x1a1c2f5885d081e 0x57c2c885930de2 0xf34086440f8ba2 0xc9c42741118222))) (q (q (w 0x8042e743cd84a6 0x6b435988e08403 0x91c03a45398e16 0xb3c1c4424784aa) (w 0x13e415f455984b6 0xc3c2078242857f 0x164e00b885e881f 0x1b7435a835d071d)) (q (w 0x96618b8259027e 0xeea0b3c1671045 0xd4435745cf8172 0x138449282ac8d5f) (w 0x159429282ba8d67 0x166418c814f05ee 0x1b7426a85e11392 0x16a2035c06b02a6)))) (q (q (q (w 0x1e62038c07100ce 0x11843cc415382a6 0x5460a887988577 0x1e620a6c14d0f31) (w 0x117c3cc42f788ba 0xfce1f9879888bb 0x1e6222fc47b0f31 0x11fc3cc446188f2)) (q (w 0x11ee23e879888f3 0x1e6223ec4910f31 0xfdc3cc447f892a 0x5660ac879887ef) (w 0x1e6222bc4570f31 0x11dc3cc445988b2 0x51e0a3879888ef 0x1e620a2c1450f31))) (q (q (w 0x56c3cc41418282 0x55e0ab879882b7 0x1e62248c4a30f31 0x12743cc44958932) (w 0x127624f87988933 0xfba24fc4a10f31 0x122c23243ef8916 0x119e245846688cb)) (q (w 0x16da245c50b0b2d 0x16d42f142c7858e 0x128e2da85108943 0xa9a0a1c2c90285) (w 0xb4c10042a786c2 0x144616985388403 0x3a043c067010d 0x174c08f400f89f6))))) (q (q (q (q (w 0x8762e9821c823f 0x121a9c31306a5 0x5c41fe40058706 0x13ee1a885b887fb) (w 0x1d424d85630b01 0x4a616081288a4b 0x219a29cc2f70bf1 0x12522cbc5bd08be)) (q (w 0x1402045c4990116 0x6440f1449587ee 0x16d623c861483c7 0xa7211dc23b1039) (w 0x84a066c0db019a 0xd9435a40db8496 0x1b842dbc391072e 0x50e0a182248b73))) (q (q (w 0x1d7a112c53d0bf1 0x2c0d345e393c2 0x69e3938013002a 0x171a36ec59b11fd) (w 0x16ac311873d016e 0x1f9236ec6dd1312 0x1b7636e86e1857a 0x1b7636e87fd0c09)) (q (w 0x19e239ec15b0109 0x11ec24e47478362 0x5860b081b88e93 0x1ea23a5c42d0a71) (w 0x1d2c25f474f8192 0x1d2e29e87fd0a72 0x5ec3a9c42f07d9 0x1d9600580150026)))) (q (w 0x1d2e3a585d70bb2 0x1df6001818d0c15 0x203a3c4c7d70eda 0xc2e3878b89ee) (w 0x176c41f87890602 0xa2c2d586230dba 0x7919312 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,995364242830393397),(1,69824693149756),(2,58337054090501678697193525),(5,128657491853445),(6,869299194304995488),(7,89464311009554755215458329),(8,75565907353110007013286051),(9,128657491853459),(10,128657491853475),(11,974901),(17,70126146975196649444515973),(19,125352848924696),(24,8560320677882342318244),(25,108312969625746),(26,69218567076679453313663109),(27,174245342998259092847672324266146421587992),(29,1062977070778040524),(31,57732997045113125986312340),(32,1613965),(33,9298190436424690933800),(34,1630311),(35,435807185773686822540839223349),(36,1062975420101042345),(37,231996578817230496323125107838576020989261883807678468),(38,62870636594534725597626501),(39,8707894635969509474406),(42,13691822212),(49,7047258196),(50,38085258972452033805811718),(53,140200686084253),(54,207993875831552096154192756740),(55,968376734759198867),(56,869297543829512349),(57,9408906959908926619835),(58,11678236816),(59,51346137388573329983425090560742318133),(60,1135028616763678876),(65,7932928714643803938964),(66,106115691372688),(67,9408668232843181301862),(68,58337681405931764204232855),(69,122060555821152),(76,38690311993429270745948201),(77,119859250946199),(78,1135009365041324077),(80,1387155418501259283),(81,1135012671697289277),(82,65969186582495076837594343561932980230),(83,71333560148281487013421189),(85,16912449621),(89,8449455562006669238405),(91,11275149415),(93,2341748979016445502591555051906748120965521141447317274654),(99,74356059178275094559613072),(100,12080291892),(102,55012803315551214738022551),(103,64684541936379023288680550),(104,529893954117221069737363128465),(106,7708108024709140461944588378497030),(107,1139548160517480621),(109,8707709974639616966796),(117,4612149944718035689517),(118,10404369013977666273307),(124,986391685037916307),(125,519992335264015870857258479414842137460854),(126,9297888682611179692156),(128,12214509622),(129,1108007019066613958),(131,1031438675689709737),(136,619036517499586984766352867476),(140,115457138711704186634117151),(141,66498963701488990584733843),(143,7748657933629921552881087796363295),(146,7010591510957521100953),(148,9408965483614203994293),(149,968389381894627481),(150,10256772556582583205911),(152,463042169349179571497212215443),(157,4462595634781988683334969405374588),(160,88521357631584),(161,106115490046105),(162,88521357598816),(163,106113677910112),(166,88521223381088),(168,88521223315552),(169,106113677893728),(171,88520954880096),(172,106113677860960),(173,106113677795424),(175,589390329629711947256771387579588233584646),(176,783718705347731559),(177,584378428857531167428916412589),(179,631420150608693100144670056551),(180,100067035119783),(183,1753173),(187,8670816494189718904986),(189,128657491853396),(190,102815948365981),(191,1031424932129742981),(193,139105000005820),(199,9335052420825262547101),(208,539798683283568282616250826892),(211,9335106463470297022591),(213,140199075274854),(215,96218610196582),(216,100616656707686),(217,11275083816),(218,100617059360870),(219,819752450236145826),(220,783718705347706983),(221,819752450236145767),(222,819750800901554279),(224,1072094764259345772687951044649),(227,69827377569833),(234,11543420972),(241,8449437547607555776659),(242,9408708773487305949344),(243,3383611),(256,7121267467952061620326),(257,1245269),(258,71335183569859560730894501),(259,68726389481513),(263,32644797613770723155132457),(270,7748657933629921552881087796363311),(271,314474552673940234574508777517),(272,34894779011851728648353300423902981272930318041118),(274,139103590645948),(275,8032775076166156673427449531826221),(276,9372008967614943068263),(277,130307497607292),(279,1135006622772535420),(285,79),(286,8043699253277296402579),(289,8590786613),(290,14020102025498287628341),(291,97318390276254),(293,11879686302),(300,869297544769151133),(302,68726389776449),(303,7121289990348245041297),(305,11879653534),(310,1031423831544315944),(311,130306759041148),(313,61964385046268110909448325),(314,6936791021115491459205),(315,7084410014100092207265),(327,869294244891959449),(328,69827377938536),(339,9408947469215694545068),(343,14020097521898660306997),(346,855785096552431766),(347,1148524020133863577),(349,139103053258848),(350,12885598272),(351,572025879065452585),(355,869298094457823392),(365,8449437548707738624102),(375,1148545463496261734),(377,563005483121025065),(379,139103053652064),(380,1711437685778513980),(382,11437841569857289994281),(387,1387164214527172653),(388,140204511314022),(401,16980074669),(414,309516445692932055387276156969),(417,69827377815593),(418,7121285486749423108249),(421,140204577882170),(422,1135028615890567264),(423,11274985512),(425,38690312263668339139059757),(426,99516675170388),(429,139105000005734),(431,106115691405456),(433,140203101831270),(438,9224480051020600803506),(444,1135009372758876221),(447,8590778469),(452,9408708775686396313753),(454,7121289990348714803263),(460,1603406818917769252),(461,69826908061761),(462,7932969247040517439641),(463,9335178527111715979421),(464,108312768168068),(465,109412279795844),(466,11364032118995359801380),(467,124805442584708),(468,76472122102460217629507717),(470,7121289985950198505625),(472,32644797613785567904186404),(473,218258830065735),(474,1753287),(475,9408965478114632269926),(477,31133566426172603503026198),(481,9408965512751194816656),(482,1135013221654036524),(485,140200551833744),(486,869299193835266217),(488,67405694964184562686656652),(494,1044961022799282308),(495,1148553159608295574),(497,8449455557607280443525),(498,100067035111527),(499,9408965507256858460330),(500,9076667383459068944550),(501,13208364209366676987945),(502,89070240825416),(503,1144036915529629793),(504,12913153249393756520478),(505,14027432032),(507,14026940512),(508,106114751733918),(509,6936800029964013740180),(510,309516445619311716127276900393),(511,16912449633),(512,14499546213186808733714),(514,1108003719121936531),(515,70126146975197199670255779),(516,999917328065290393),(517,1067472972145860741),(519,21270183486322454928226951863948713990),(525,122060220711062),(527,74355690229874573739974759),(528,1144019321196298385),(533,69825901404225),(545,7121271975400449507472),(546,14361985049),(549,8191345281055680061597),(551,1044961021591658672),(553,38690238463181244881805353),(555,139103053766752),(556,121510732996704),(558,121509793472608),(559,140202699579488),(560,140202699612256),(562,1135028616763637857),(563,995415378107793505),(564,9224227824150619988131),(565,815246651652546713),(566,62870636635070971071570060),(568,129205167038566),(569,1031433178601300070),(570,8523677761),(571,122610245099616),(572,140202699120736),(573,122609976205408),(574,122610379268192),(575,122609573568608),(576,11806479192865823367209),(577,316951038063930497432484724772),(578,11437445232199628939305),(579,756693807639068712),(580,1144036915530088606),(581,125907236135081),(584,120960239009888),(585,11363464595622852927529),(586,1148532816898154592),(587,9408947485160425111702),(588,122060555944032),(589,12953460894),(590,999920077515260000),(591,122059750637664),(592,14093889002891697938487),(593,14093889002892771680311),(594,130856716443824),(597,1032480683002389265717458739241),(598,15369789542),(599,129208187396260),(601,1135012670756855861),(602,69827377815653),(603,1950094376739184676),(604,8707894628272794050705),(606,1148542162075721830),(607,794708),(608,6789158511833712345232),(609,257522661737762757282076401705),(610,968374537346556052),(611,107598382910851808959569961),(614,140204243247294),(618,140202632290479),(620,1148520721666203798),(622,71032841357924768882655372),(625,9076870068534930620518),(626,9076870068534930358374),(627,1071984267951915110),(628,9076843043636752203878),(629,1396149973036736550),(630,9076870065234516426854),(633,38690312263668338132402221),(634,55617007930405251917725829),(637,52178487109482210287288256334559297576),(640,140200686117008),(642,15638241382),(643,8449433037409784873062),(644,15637749862),(646,128108406833255),(648,58337423097463289532391577),(650,124826092412250233525387314),(655,1135009366316392501),(658,8560226105037201473638),(659,14020102025498220527661),(660,92369782382724),(663,70375657218103),(667,140200551866512),(668,1139540461855670368),(669,9335119974269178806296),(676,1148553160681832623),(677,139103590375597),(678,68726456590391),(682,139100771557460),(683,1648386740300103726),(684,9408708775686194962585),(685,16040943718),(688,17114718310),(689,16040452198),(691,140203773485158),(692,122608030015634),(693,135254628819142),(694,8560158545546373832840),(697,9408663734191557648528),(698,1148539964797468849),(706,846776247090618452),(707,130307497607301),(708,707149264204210309),(710,1130509621490065561),(711,968378385771700377),(712,6287856492972325566014228819009542),(713,68726456590389),(714,8523849832),(715,140203504885856),(720,9335106465118758871104),(723,128657491853384),(724,7121285481251126616208),(730,1148548759615168608),(731,7121289990349184671904),(732,7121289990349184671901),(733,17114783846),(736,16577650790),(737,106115422945437),(742,1071986465297473638),(743,45640750174635133743046697),(753,1139540461855711316),(759,70126146975193350909665413),(760,70126147164351133134504100),(763,7121271970451103596680),(770,139103590383780),(771,7121289985950198530201),(773,837768498280669245),(778,140203706269886),(779,1148547111555825837),(783,6899897530218219479124),(789,89464348029142592689324040),(791,66497856833785376866992273),(792,14647012050793696116740),(793,1148555358832369736),(794,262472305979671137239970709570),(795,15089787958356128956422),(796,7121267469050499432550),(797,3481897),(798,3547447),(799,1396185707433091094),(800,1139540462862295197),(801,869298094726381728),(802,8590786647),(803,14610172612439680614406),(804,139101979811997),(805,309517654655852345188011122724),(806,869299193029795985),(807,140203102093414),(808,3252503),(809,3186971),(810,140204511060070),(811,28683330126454147512456834814838543505086860214290),(812,139103590449254),(813,8449410519962276364451),(814,129757741351014),(815,1396149973036736534),(816,1108014716520022118),(818,15301681255),(821,125906229502054),(822,3547433),(823,3547451),(824,1062977070777794662),(825,193133457167108237248782532614),(826,7010586999660439847014),(827,12482945082),(828,9076870066881837711462),(830,3481959),(831,869295345544437913),(833,1062977070777671843),(834,115457138711705835902058558),(836,130855642439825),(838,21270224100671354094196826823434018857),(839,1135012671696379957),(840,3416379),(842,1135006073687121981),(843,77075810226508333615022182),(847,1396185707433091110),(848,1867876),(849,8191178611578402160712),(850,3318111),(851,6198790626286433509400),(852,7010591510958326489190),(853,93699942342874822175342647),(854,56825896815999337094086801),(855,68626385329631267509746511711729836087),(857,2393596711475411548228010010525718),(858,106114751766686),(859,1053962173935091798),(860,89070240825428),(861,120409074065540),(862,3416421),(863,3449189),(864,869298094457921696),(865,12885696576),(866,3383655),(868,810737003167514676),(870,864780198695960640),(871,819744202422255670),(872,9408708773487171707040),(873,6383303118964600709204),(875,1134996176338190460),(876,14362542166),(877,11437445230550092947478),(878,139105067114660),(879,1031427131153162388),(880,1572928),(881,869298094457823389),(882,1148524020469530784),(884,3416445),(885,8449451058406706356308),(887,64986551989824697889136788),(889,1245281),(890,38688024583650033143226409),(895,1753240),(896,11400619292548458135574),(898,9335038892430503157908),(899,56523776100114064710279313),(900,7932955736791659724953),(901,106114550341785),(903,8449455557607683244172),(904,95668317429913),(906,128657491853468),(907,1053962173263855674),(909,1148555360443547750),(910,1139548708125474840),(912,846777897163399315),(913,139102986395805),(914,14362787959),(915,1053962173263904832),(916,1053962173263806516),(917,139102986346669),(918,139102986444973),(921,124825944770738149598478374),(926,869299743725199456),(928,125909316288644),(930,38388006873147058308923428),(931,9076870066882777260134),(932,8117535780712035377248),(933,139105067114689),(935,1474612),(936,139100905971756),(937,89070240825429),(938,69218124453912419951419437),(940,1139539363417530501),(942,846777347407552660),(944,1139548160047939772),(945,56826413320329801267052684),(946,15705260236),(953,13134644787066249257001),(955,11437445230550093045801),(958,567032759684905311751119740993),(959,869299193298288797),(960,70375656841257),(962,824258248618221716),(963,57430765657765662059315344),(964,567032759684887276457728360488),(965,7047274580),(967,140203706245335),(968,9335183030704497238069),(982,12147957909),(986,846777347407585433),(989,824258249222234265),(991,96718788507646094385455145),(994,57732997049617274966818949),(996,6789217068525211033733),(1012,815244452360765524),(1014,8117382639083049926789),(1019,100067638698036),(1021,15301681193),(1022,16980123837),(1023,688153),(1024,139100905971796),(1026,1245268),(1027,7047118889),(1028,1135035763589218428),(1030,96718788228420168709496880),(1039,96718788228419618685190189),(1040,16912679036),(1042,92369177976872),(1043,1396215947962236935),(1044,9408708773487305965718),(1054,968374537212338308),(1055,69825901109289),(1057,96718788507646094385520672),(1059,7047225385),(1061,138001259675772),(1062,1753185),(1065,97),(1067,1245208),(1068,712776),(1069,14020592919508079820860),(1070,3416373),(1071,68727396433985),(1072,3547445),(1075,140204243247326),(1077,14020102025498287636539),(1078,3449141),(1080,33551602663466231138893873),(1081,6491148538203333280464840870477855),(1082,103915996946516),(1083,815240603533221972),(1084,1062977069368484009),(1085,3383607),(1086,3547457),(1087,1387141674270367764),(1088,2150158270771006118235229424582662),(1089,8590786663),(1091,1607818055877279780),(1092,68726456901697),(1093,25),(1094,1387177408666705940),(1095,93394242224476089248718880),(1096,7932928714643804045465),(1097,1044961022799421613),(1100,11363464594523139973161),(1101,14361993288),(1102,106115557138516),(1104,819738703655927832),(1105,152),(1107,794696),(1108,886400735498763035597200613417),(1110,3449143),(1111,140204712886460),(1115,93397747389617557686108270),(1116,3383679),(1118,2548009),(1119,833265447134036008),(1120,1071986469257093289),(1121,115460643881311866740228214),(1123,64878166155329),(1125,1139548160047677613),(1126,97318120980524),(1127,869298094323474579),(1128,846777897163366547),(1129,1148539965200285846),(1130,139104999669933),(1131,1031427681110368419),(1132,846777897163497635),(1134,11363649243207575085076),(1135,128657491853509),(1136,869295345141883030),(1137,74355727132375418508853392),(1139,257522057164172485525500239908),(1140,122060220711091),(1141,1603338098971279396),(1142,11363757329598632009764),(1143,9076626847213192241302),(1145,12953559221),(1146,114852675801898520173576237),(1147,1026913082608107604),(1148,140204713017564),(1149,815249400431583365),(1153,8590786615),(1154,815240602996326472),(1158,11437553339481406758953),(1159,869295895300382880),(1160,9076622342513851834518),(1163,14020102026598940508220),(1164,89464311009554755215458312),(1169,139103792046268),(1172,272378244514438206082985115689),(1177,9224227824150619857043),(1178,1139541012484030548),(1179,94905362591999278646181930),(1181,1387144423317872676),(1182,8449478083853298245780),(1183,156),(1186,139103590645886),(1187,96718751605150747778801712),(1188,1878091758349754418),(1191,139105000005852),(1193,999917328065093785),(1196,1139548159443738805),(1200,96718788498638895332065325),(1203,16577388646),(1205,11437445230550093021225),(1207,1044961022799519917),(1208,1387141124380270633),(1209,1387141674270367780),(1210,139105066270805),(1211,9224403464531858751532),(1213,9335106465119564177492),(1214,139103052759124),(1216,8449455562006669402260),(1217,8449478083853298319529),(1220,16980598910),(1221,8590778409),(1222,14462598659850004201478),(1223,12080390196),(1224,7932901677101242024083),(1225,11437512780696078565398),(1228,1053962173263577112),(1230,7121289988698977632404),(1233,125355600715860),(1237,869299194036560032),(1238,869299193969451168),(1239,140204578537530),(1243,6752269527286323290248),(1244,9408708775686396371120),(1247,828750302635278469),(1249,66498483964537087903080581),(1258,56825417187140972093513861),(1262,74356059205296692592320662),(1265,1139548160450666684),(1267,139105000054972),(1273,12953526453),(1274,139103993299132),(1275,8449455562006669320340),(1276,1490998),(1278,846779546632364180),(1279,9408965512754416566462),(1280,139104999809212),(1287,9408695264887715373203),(1288,17046683721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2632323c23b0c8d 0x8ec31b47978476 0x18d611d86348c6f 0x195a3ccc23b1101) (w 0x8ec33946578476 0x89e11d82268ce7 0x57a2c8c23b0b21 0x8ec025415f8476)) (q (w 0xde11d80368097 0x103a06ac23b01a9 0x1464438423b8476 0x180c3008385087e) (w 0x22e434e82df05c2 0x19ec43687f903ce 0xd1c180893b0006 0x188c0b6878904d6))) (q (q (w 0x248a207c28b0b56 0x6742828659040a 0xa2c3c8840f037e 0x14f436e85db0b92) (w 0x175c2ec81a707a6 0x1414491419d9312 0xcdc001875e840b 0x26243a7820505fe)) (q (w 0x1d9c1818002840b 0x6440cb876d0ef2 0x1ea43be87688607 0x20fc10243038606) (w 0x6742ed86dd0606 0x1d2c37089890e96 0x81605e8910833b 0x132427784750dc1)))) (q (q (q (w 0x69c29e859b0756 0x175c2ec89890e96 0x1de404c87928607 0x182c00187a90fae) (w 0x6040c286e10c46 0x1d2c181819d030e 0x26636e89890bb6 0x15f20cec6310c8d)) (q (w 0x201c42f40818102 0xcde2dd871a8607 0xf4e0ad82650725 0x1c82207c459127d) (w 0x9ec19d45198652 0xcee0cd87c90062 0x15f641a89a30b29 0x14960ad81470a49))) (q (q (w 0x206a2e4c44907dd 0x15543af45db9422 0x180e22b817a8aab 0x442305c5ab10bd) (w 0x1f92088c5e501ee 0x17ca23ac80708ea 0x18c41745e59002 0x44c07986d28c63)) (q (w 0x29a32cc17d021a 0x1fb409182730816 0x44432c811b0d72 0x5f4190827b10ee) (w 0x46e4b38746814f 0x48e298853f02f5 0x98c3c986f50ef1 0x117c30942738496))))) (q (q (q (q (w 0x22243f2440b8b7a 0x15bc1fb86150a02 0x8b611680748cb3 0x219c34485df02f5) (w 0x18542df83cb0c1e 0x1b4e213882a8d3b 0x20ac36ec427101d 0xfdc24f871b88be)) (q (w 0x15fc2a3817a8e43 0x1354230847f0c2e 0x96c0a380750aca 0x151c29a817a88ff) (w 0x1d1e3bf875e8c2f 0x12723a5c50108fe 0x1d9e3af815308b2 0xaa23bec86702f5))) (q (q (w 0x694138800f117a 0xc640a98392801f 0x1e260a5875e8eff 0xcb449f47478e8e) (w 0x96c3a382d7071e 0xcfc14582a3037e 0x155441947478eee 0x5c44b888ed0fae)) (q (w 0x12a42fe85568aab 0x18dc26f84e10daa 0x171c10c8241077a 0x1a0431d81c91232) (w 0x1d1c3c981710aaa 0x16b438f87770242 0x1b1443d81a509f2 0x24341a287d68433)))) (q (q (q (w 0x117c23d88350936 0x10cc3a1841b059e 0x12a6022880f086e 0x234405988d70d71) (w 0x137e13d8315059e 0x155e16787890729 0x60a254c0b90951 0x1ea20c1c32b0132)) (q (w 0x21ec40782190952 0x12a621b87428433 0x9c43d487d709be 0x16b410c82ad04d2) (w 0x86643d880f034a 0x127a26fc5951069 0x117c3a585fd87ee 0x20cc04c80d68c6f))) (q (q (w 0x150431b88350b2a 0x1d0c0ac85550f26 0x13e43d48433086e 0x35e10c867b101e) (w 0x127c194840300f1 0x117c37284190932 0x222c3a182cf02b2 0x1e62de880f0866)) (q (w 0x60c4198595106a 0x35e02284f901ae 0x1e420d85cf0f51 0x20cc2be843308be) (w 0x20bc022880f037e 0x14cc2bd407981ae 0x86603a817b0abe 0xfcc1fb84570936)))))) (q (q (q (q (q (w 0x106c24f84990186 0xfdc10c432982b2 0xbdc49a421987e6 0x126c10c84910b06) (w 0x564194847b08ee 0x203c219888b0e86 0x11406b850d00f2 0x12d410f4079837e)) (q (w 0xd7c41a87c10fae 0x1d7a06bc501010a 0x240c3e04219875a 0x812194c62904f2) (w 0x10d422c420592ce 0x28042998602875b 0x19ca25ac5f30bea 0x46403e821b100e))) (q (q (w 0x18041c3838510be 0x1b9c37888b910fa 0x16ac3f286290e3e 0x45407645558b96) (w 0x144c32982e305be 0x123c22a86350d62 0x3b61ea86fb0cde 0x464287821b0f31)) (q (w 0xe1403e80ed0c02 0x18a438f87f9070e 0x3b61ea85cb0b56 0x143c08ac48d0c69) (w 0x1a6445c86850c02 0x245c2f583d501da 0x1f9431487f90aaa 0x1a32076c5cb0b56)))) (q (q (q (w 0x46631185ab068e 0x253a171c5431269 0x222c01344558132 0x180e41984550b9f) (w 0x9d613a8a0f0d71 0x1d206dc61701b5 0x9a31bc14702b6 0x21dc3564653886a)) (q (w 0x1ab6125857e8d1b 0xc0a342c5ab0d09 0x2012181c7e50b56 0x1d0a2c2c31b0b0a) (w 0x62423580db075a 0x16405383750636 0x1c4434640a78a6e 0xa8438382d905da))) (q (q (w 0x36e30f817d0636 0x52416cc4350e85 0x65435c813102a2 0x5f430f80a701b6) (w 0x92c1b8853706e6 0x29e3af836106ea 0x29c23482750ebd 0x29e13d831b0bc2)) (q (w 0x16141c183030ef1 0x20ca06dc0a7106a 0x36e06d82758646 0x1bac12c82cd0af9) (w 0x36c3f28275014e 0x11ac16c40a78ebe 0x56448740db8ebe 0x1d0c01382d10fca))))) (q (q (q (q (w 0x1f9206dc0db1116 0x13c432c854d0ece 0x185c2ef8461066e 0x20bc06d8835097e) (w 0x1d2c1fb876681b7 0x1564379861708c2 0x15f42a687e5064e 0x20bc06d877909fe)) (q (w 0xccc16085b881b7 0xc141a380ec84b3 0x7e43af82590fca 0x20aa076c0a70fae) (w 0x171c2b085af0f1e 0xc9c0944259840e 0x18a427f82588253 0x21dc1bf81aa84b3))) (q (q (w 0xccc12c877907f6 0x4a43f286290ebe 0x20bc07688350bbe 0x36c3e086170872) (w 0x20c058875e81b7 0x9e422f86f3058a 0x36e2a080da8163 0x36e06d85451065)) (q (w 0x17640bd84630ebd 0x3b62f985f90bae 0x1d0a094c33501b6 0x49c11641ab8ae6) (w 0x9664f98396845b 0x84c105807f0459 0x54c0a586f280ff 0x96c19382590ebe)))) (q (q (q (w 0xe4c1e9847e845b 0x2c4415425984b6 0x15842e3869d0b5e 0x164441a89a30f82) (w 0x6fc10383030cd6 0x1b9c43d871f0ff2 0x1f9431483050bd2 0x4a441985d1045a)) (q (w 0x1732058c0a70fae 0x1e2c44142078ac2 0x1552103c20704eb 0xb663f28305068e) (w 0x7e416c82071069 0x18a418285e901b6 0x20cc2e8822d0fca 0x1de405387d70252))) (q (q (w 0x123c31a40b18162 0xe1c1ea843d0a26 0x1a642f582df05c2 0x1a1c43d86f10d22) (w 0xd042e3859102be 0x9c42e88629060a 0x186c30040db8b62 0x36c11687e48253)) (q (w 0x1f5c3fc871f0162 0x1bcc12c40db814e 0xcfc007880e840f 0xc9c2ac8743040e) (w 0x153415f87e5106a 0x65c0c487791346 0x16c405387d702da 0x10d4390400f81b6))))))) (q (q (q (q (q (q (w 0x1d0c15f88350a02 0x243c16682cf0ef2 0x36c058852300fe 0x20d2007c25b001e) (w 0x155c3bc8207057e 0x3c12d80db079a 0x3c2a687e4801f 0x21d43e080db0f16)) (q (w 0x1d7c3dd84a8801f 0x3b2007c00f101e 0x148c0078833066a 0x1a941f8400f8162) (w 0x13ec1708663087e 0x20aa03fc2710ba6 0x562053c1b11122 0x22744dc40b188ce))) (q (q (w 0x9e441480cb0936 0xbfc371875e8197 0x1ba43b985e90ef2 0x102206dc52b0d7a) (w 0x10dc3a1858f1186 0x186c2e580db0dee 0x20bc2d6800f0f26 0x36e213882b008a)) (q (w 0x20cc19581430951 0x20ac065883501b6 0x10ac41740cb884e 0x59a06dc0cb0fca) (w 0xa642f982e30a66 0x36c41a89891002 0x109c41582791066 0x3b60d1889081b7)))) (q (q (q (w 0x32c3f2825d01b5 0xb1425440cb905e 0x1ccc33340cb8196 0x130c11f81c90772) (w 0x13c42d68173034a 0x12641ec849e81b7 0x1fa420180cd02f6 0x219c47484190836)) (q (w 0x20d42de845f080a 0x10dc2198743004e 0x3c3c980db0ef2 0x109c4158045105e) (w 0x21aa066c0cb0f82 0x14e40bd40db8616 0x12d42eb85d905c6 0x98444e821882cf))) (q (q (w 0x1f9403c87790952 0x20ac06587c1019a 0x189c1bf40cb884e 0x32e065880e819b) (w 0x62622b82f702f5 0x1d7a103c2f70ef9 0x1104171421988b6 0x175445783370be6)) (q (w 0x59c4008832845b 0x8b20b3c833086a 0x8b641980cb1002 0x25642f9821905c5) (w 0x20d401387e50656 0x8660b38833045a 0x5ec17185e30fc9 0x26242eb85d9004e))))) (q (q (q (q (w 0x59e41981670432 0x9940aa81e509bd 0x59c06582790c72 0x170c3eb41e5859e) (w 0xa9a10cc30b0ebe 0xe2c2da422d862a 0xf842a842598936 0x1b4a12ec867093a)) (q (w 0x15fc12e829988be 0x155c06b83f7101e 0x240c372862704b2 0x20d42dd85610f12) (w 0x7943e085b10522 0x20bc2f380cb1346 0x1e4c0b382cf0432 0x22741c441e5801e))) (q (q (w 0x1f043eb821f106a 0x7941308201068a 0x3c3c982cf0432 0x7960b380cb105e) (w 0xfd4252815b0939 0x219c30a817b01ae 0x1bcc222845f0f1e 0x16ec3a1882f0f26)) (q (w 0x1bcc23c40d78ac2 0x35c24d836b0c2a 0x158411687d70616 0x32c00787930b76) (w 0xa4206bc1e502ce 0x20d40f2c5ab00c6 0x35e0b3882f01ae 0x3b20f2c1e5105d)))) (q (q (q (w 0x1f040e4882b058a 0x12ac4818669084e 0x18a41888173047e 0x16bc05387c081db) (w 0xb44314885f1206 0x1e4c40780ed0ef2 0x59c3188329001e 0x32c41780d70fca)) (q (w 0xf5c01d40a7900a 0x12b428286710af2 0xd6a065c561014e 0x14643af40d78132) (w 0x29c0cd81870d72 0x3b63ff8743059e 0x1d7a0b3c461066d 0x1ffc3a180ed051e))) (q (q (w 0xed43c7812281db 0x29c32785610196 0xcec0a680e88197 0x10cc0bf802300a2) (w 0x1de40c882d107ba 0x14f441982910a06 0x16ac40784ad0a0a 0x64423a87788247)) (q (w 0x141400781230996 0x1ffc3a180a7095a 0x32e065883501da 0x48e40784f70521) (w 0x16cc053853d1066 0x23ec40242018196 0x8a42d183d700aa 0x142c26984af0996)))))) (q (q (q (q (q (w 0x29c10085fb0322 0x102441542198196 0x21ec48687c1084e 0x4643df846f0d32) (w 0x17ca08cc6230ba6 0x20ca10fc099063e 0x1f5c10f82298b2a 0x8643bc88050232)) (q (w 0x1e4c407804509ee 0x1f9410080cb001e 0x16cc091400f814e 0x3c0c188330196) (w 0x2642f2400f814e 0x153208cc8330a7a 0x3b43f280cb0f16 0x81a091c0a70232))) (q (q (w 0x8062de845708be 0x15e2103c2c30971 0x32a10cc4c907ae 0x3b43f286291316) (w 0x222c10381aa843f 0x20d413c821f0ef2 0x29c09187c1001e 0x32a007c0a70232)) (q (w 0x14f441986291106 0x3b43f280a7001e 0x1ab2007c0cb0f16 0x80436940cb88f2) (w 0x188c41a88f9101e 0x18a441985450c5a 0xa6430740ed84ea 0x46640788350baa)))) (q (q (q (w 0x203c08c85bd0da5 0x20d431488330c5a 0x203a08cc2750c46 0x239c36284db0772) (w 0x129c18381790cf6 0x6244a2882f09e2 0x1e4c08c85530aba 0x188c419883501da)) (q (w 0x5c13a862d0c52 0x3b600787a90fae 0x15842ea871b0c1d 0x25f430141198b76) (w 0x4662f38119106a 0x1f410a81fd0ce5 0x210c49b8873048a 0x21f433786e9070a))) (q (q (w 0xc0413586fb0dee 0x7920d5c3470ba2 0x6ac30085530236 0xd1c3bc823b0f82) (w 0x5c38f87f908ea 0x18a400787a90706 0x6ae08c88330ba2 0xb2c2d180870d2d)) (q (w 0x8ea043c4bd0362 0x21c40241e58c52 0x185c2bf40878ef2 0xfdc37a82730f26) (w 0x195418483b7067e 0x8062b0800f0f52 0x32e30b80cb0d39 0xdc0d1836311ed))))) (q (q (q (q (w 0xde0df8629002e 0x17740bdc3f302f5 0x1a7423082010196 0x21c44580370f26) (w 0x20d42b081e50f82 0x46441986290356 0x1ea4135871f0ff2 0x1f5c07684bf001e)) (q (w 0x1e4c37587d6806f 0x21e18883050ebe 0x78a050c0a10149 0x7414940a585a2) (w 0x93c0de401d803e 0x1442f7817f03be 0x7e0c882d10012 0x32e28481b10cc1))) (q (q (w 0x139208cc0171325 0xfcc02a41ab895a 0x6f60ac839480ab 0x1cc20efc4ad0995) (w 0x78e45f873b059a 0xa60868029021d 0x126a0f2c24d0e15 0x6bc0ed420181e2)) (q (w 0x76e12882d30a12 0x432103c4271031 0x17040d542018402 0x68c277855309ae) (w 0xdd40a481308357 0x2a4499853706e6 0x9da098c5e10642 0x12641e58537046a)))) (q (q (q (w 0x16f4205860f0116 0x25d404c8026843f 0x284113422d8862 0x51403a40a18dd2) (w 0x14c221414582ae 0xb2c0ec8511044f 0x8ee054875a83b3 0x1d20f2c1e50a21)) (q (w 0x8fe06082b30c9a 0x7641fc838b0249 0x7660f282c70596 0x8fe0ec81ad047d) (w 0xb2c02981d30885 0x39a0e9c1d903ca 0x74c16581e5047e 0x14c04282b483a7))) (q (q (w 0x73e0e982cb039e 0xb2c470870b01bd 0x79647085f683b3 0x5640de85fd0109) (w 0xb2c05e81e4847f 0x59444886d2848b 0x74c0e882cb0d72 0x76406286d282cb)) (q (w 0x203c1228165005e 0xb2c0f2402f83a6 0x784159864c82cb 0x5944db83f900ea) (w 0x7462b6870b0596 0x742092c3650249 0x6b42fb402f805e 0xacc1ca41d18596)))))))) (q (q (q (q (q (q (q (w 0xb2c0d6870b03a2 0x12420e6c1d3039a 0x1224220808507ee 0x56415b823f037a) (w 0x734165812507f2 0x592017c02f085a 0x89a017c02f018a 0x75c16581cf01b2)) (q (w 0x7ca017c1d3005e 0x30415a836f095e 0x101c111826304ae 0xa0c0d481810cb6) (w 0xc40740d98596 0xbfc302804282cb 0xbc3f081bf02ca 0xa142b9881b014a))) (q (q (w 0x14c02880d907da 0x1e3418681648087 0x15cc40d8043031a 0xfb405282850f4a) (w 0xbc3f0805100a6 0x8ec072404381b2 0xb2c2778043017a 0x10e27b84f1102a)) (q (w 0x93c06084f50eb5 0x10c1f685ef04c6 0x13dc278881501b2 0x231a021c2cb09de) (w 0x229c22f41658b5a 0x60642c88110d46 0x16b40c0839b1035 0x60601787e10086)))) (q (q (q (w 0x1f620d4c42f1055 0xc043ca883b0a96 0x7363f3830d061e 0x20a0d4c1a91021) (w 0x14407240838596 0x20a0e7c0c50596 0xbc0e786cd050a 0xb2c2e280c511de)) (q (w 0xbc05487568107 0x1d5a0e7c1a90106 0x20c0e786cd015e 0x171406288ef005e) (w 0x602041c1a90596 0x6a406286750866 0x11ec0ab8786839f 0x73c41e841d137e))) (q (q (w 0x31416587090b4a 0x238a0e7c1a90b8a 0x26fc3e281570562 0x73c2e280c50596) (w 0x55c07341d18352 0x11420441d380a6 0x76603a813503af 0x22440d681b103a6)) (q (w 0x31416581d1107a 0x6c20e8c1cf0352 0x20f444881ad03b2 0xb2c07389bf00a6) (w 0x6b60e781a9018a 0xb2c15887c51079 0x74e0e781a9018a 0x6c2076c42d01d9))))) (q (q (q (q (w 0x6a40e98891008a 0x136407641d98596 0x764095840307de 0x31409381d10106) (w 0x6a40e988910362 0x75c0e781ad0596 0xb2c0e988910362 0x3b621280838352)) (q (w 0xad415c816112cd 0x4ae31b8394824f 0x12720b0c4230105 0x126a0d6c4d50c6e) (w 0x2241c741cf828e 0x73c1c740898572 0x126c3bf41cf8722 0x74e24d839283a3))) (q (q (w 0x75e2d884f91151 0x6600c801b0395 0x7661fb85010815 0x5560aa8265011d) (w 0x17220f0c6e910b5 0x2bc35d412f825e 0xaec2fa41e58e0a 0x7560ea879283e7)) (q (w 0x195a113c431004d 0x474049843d07aa 0xc1417085e90bd6 0x1ba40f386290ba2) (w 0x1a6443d82ab0d36 0x24e2d8834104e2 0x278a08ec5170a29 0xe7c4bd823b8bae)))) (q (q (q (w 0x392112c099044a 0x36a072c0e30a52 0xcbc3ee423f8a56 0xecc3234245862e) (w 0x93e1b982f4849b 0x17f20d0c24b0341 0x9661b98537028a 0x39212ec25b03a9)) (q (w 0x14dc30c40e58172 0x10dc3d242638bc2 0x1ebc27e87a484e7 0x6c416d80fa84eb) (w 0x1aa207dc11b12ce 0xaec38a411b85b6 0xbdc1a641b19012 0x6340ea41b18362))) (q (q (w 0x9de04c88ca831b 0xa1640784511031 0xa4628183631029 0x1e9414cc89303a9) (w 0x21f40e08961054f 0x13bc0d586010df6 0x12b42e58349038a 0x4c1d141c5834a)) (q (w 0x752155c0150016 0xcc0ef4185830a 0xce34188cf0ce2 0x3fe07f80f103a5) (w 0x140c0e9c0d71031 0x1c2c16786428563 0x1440742b38ac6 0xade47682b583aa)))))) (q (q (q (q (q (w 0x10ec24683d50441 0xc4c2938745122e 0x1bb415a861b0b96 0x186c2d882b710da) (w 0xc5415942218fe6 0xa9411087a50567 0x18042ff87d306b2 0x16c40e188b90d5e)) (q (w 0xa4440d861b0b96 0x158c38581ab09fe 0x13bc25685c109ca 0x222c0d281a30e7e) (w 0x66c07242218a06 0xcc0ef863f052e 0x36c37d85230c7a 0x75415987d30946))) (q (q (w 0xce25682cf1126 0x1b9c01982b70f49 0x158c38582210cf6 0x6ac27287e10e7e) (w 0x70c27781bf0b82 0xa4440d861b1116 0x140c0d184ad09fe 0xce2818811034a)) (q (w 0x16c401981c51021 0x13fc148881b0c36 0x74c0d181a50a06 0xce28181a50ff6) (w 0xac206dc4590361 0x120415340e5834a 0x4a437d887d0382 0x186c2e585b10692)))) (q (q (q (w 0x48e21181228357 0xc4c3a2844d0931 0x23b445b81c184d2 0x71630d85cb0b62) (w 0x1e940e2896f03a9 0x6ac3f086370246 0x139c21285530ac6 0x140c0e183b51036)) (q (w 0xbbc07280330826 0x69425681a309de 0x117c10f40338ff6 0x48e2a081d481cb) (w 0x7520d5c72b03a9 0x117c19b4197832e 0x71634481d48387 0x3520efc53f0431))) (q (q (w 0x1a4c0f388ad0dce 0x21cc10a86728433 0x203403e821905be 0xc142e88093070e) (w 0x24e13883410c52 0x1cb210ac085071d 0x153c197825b02c6 0x1cbc324871c82c7)) (q (w 0x280429d85f2843f 0x1cba110c32b043e 0x88410f895908b6 0x88613e89f6843f) (w 0x75212dc4f90a99 0x54c49f42918646 0xcbc44c81d4852f 0x6402542a585fe))))) (q (q (q (q (w 0x12e00787a88033 0x24fa158c4230db9 0x81c41d42b38576 0x19b400c88dc840f) (w 0x5d436588610c7a 0x6a200cc1a507d6 0x243c0ea41a98562 0xade0ac82cf056b)) (q (w 0x3a215cc423001d 0xdb204bc0e7012e 0x40c2ce80e78b2e 0x13841d788e90832) (w 0x16f427c868b0cfa 0xcfc24b42c388be 0xb0c156896b0172 0x117c24c849f07b2))) (q (q (w 0x6a40d285b10b7a 0x228c429815904d2 0x1ec1de824c8587 0x18ec27081c90396) (w 0x124c33d86810d8a 0xbfc12281d502e2 0x104c0d284f90b62 0x11420d407b8352)) (q (w 0x1ec1c9849b08f6 0x2e4090833f06ae 0x209c156896b121a 0x6a40d285b10546) (w 0x228c429815904d2 0xe4a0e5c7810c36 0xcfc1ab835900f6 0x11bc23d86090936)))) (q (q (q (w 0x1be445181590352 0xf40eb858b115a 0x72c345867d09c2 0x186c2d884f9034a) (w 0x75201ec8530f02 0x1ee17f82450926 0xe4c1ae86770fad 0x30c03a849b00f6)) (q (w 0xf424f841b07ee 0x228c42981590352 0x1a1c42e87810c36 0x1a2c33e84e1075e) (w 0x16c427c81a50396 0x6a42178078807b 0x205404c897680f3 0x1e0430d80791032))) (q (q (w 0x1a1c42e803d12e2 0x1e616185db0396 0x9a403c82a50789 0x21744b887810c36) (w 0x176c0e5803d0d0e 0xaec3ab403d8586 0x424c407988aa 0x1d5c03dc14d0fca)) (q (w 0x1fbc30d87f108be 0x6a401e87eb00f2 0x1e63c088a310a6 0x18ac47583bf0031) (w 0x18f433686bd104e 0xfac0ba86cb0d8e 0x69427c85b10546 0x6613488a301a6))))))) (q (q (q (q (q (q (w 0x121419f834b0815 0x6c407241cb92d6 0xebc20c856b0b3a 0x72c345867d09c2) (w 0x176c2de845f0b2e 0xf403c86230c52 0x16c413487810032 0x214c0d481a509f2)) (q (w 0x2e426040198e9e 0xd1419f84210db6 0x5640df82a3037a 0x30c260403d859e) (w 0xf4132849b00f3 0x228c1678159037e 0xf600c81a910a6 0x7240b6828f127d))) (q (q (w 0x23cc1cb41cb8472 0x1a2c31d81cb03af 0x13e40ac82cf007a 0x644518853034a) (w 0x188c15e800e807b 0xf43c080190bb6 0x178412c840a807b 0xf422f88a30f9e)) (q (w 0x7620e5c8530352 0x127c24c83d9135e 0x117c45181cb02b2 0x72e42981a9007a) (w 0x17b40ff81fd0391 0x1a44374863b05be 0x6944b586870d16 0x72618585d104e2)))) (q (q (q (w 0x72419f85750379 0x127c24c81d5089a 0x117c0ac82cf0da2 0x2e41d786b28393) (w 0x7662de88d30832 0x24a41bd83af12a5 0x102c307833f046a 0x9c40e481d90b3a)) (q (w 0x16f40d282a305ba 0x217c0e541c988be 0x228c27c85b10392 0x214c0d4803d0032) (w 0x2e41ef80e68033 0x117c2de86db0d56 0x40c07341c987b2 0x19f427083af11d2))) (q (q (w 0x16c40e480e78d16 0xf6419f81a509f2 0x8d40a28499093e 0xd2c20585bd0c1e) (w 0x6a401e845f0032 0x39a00cc8531146 0xf640d284f90b62 0x8d40a28499093e)) (q (w 0x117c20585bd0c1e 0x214c45181a9007a 0x7642ce840b05fa 0x13e42d8801904e2) (w 0x6a401e845f034a 0x904032401990a6 0x1961398734807b 0x752073c20903a9))))) (q (q (q (q (w 0x9dc0ea410383d2 0x197c1fc838c8353 0x7520e4c0b90186 0xc840ea41cb8666) (w 0x7a619681d483b3 0x7520fec25703a9 0x6640ea41ff84aa 0x6560ca81d48333)) (q (w 0x7520c5c18b03a9 0x151c0ea42098a8a 0x93629a81d4848b 0x752109c21303a9) (w 0x7e40fa420b8416 0x17e02f81d483eb 0x752106c20d03a9 0x7e40f842118422))) (q (q (w 0x1860fc806083e3 0x7520cfc1f9033d 0xce40ea425384a6 0x7ae0f581d484ab) (w 0x75202dc05b03a9 0x9240ea41ed83da 0x16602c81d48493 0x75212bc62f03a9)) (q (w 0x11c0ea424b8496 0x96639681d4808f 0x3e2139c6b503a9 0x9bc0ea40f983f2) (w 0x9de4c081d484df 0x752147c6df03a9 0x7e4259417d82fa 0x8f611e81d4854b)))) (q (q (q (w 0x1a52156c70f03a9 0xf8c0ea42c383f2 0xb6623581d4858f 0x7520bbc17703a9) (w 0x122c0ea413b8276 0xb8646a81d485b7 0x752051c1f90145 0x17340ea4107820e)) (q (w 0xbb633581d483f3 0x752002c00503a9 0x16dc0ea42ef88e2 0x91e12381d485eb) (w 0x752008c01103a9 0x4c40ea42f789ba 0xbf635681d48263 0x7520d0c1a103a9))) (q (q (w 0x142c257416382c6 0x1c4c017870283ab 0x1192180c6fd0e1a 0x56c321430387ea) (w 0x9a44fc430586be 0xc2e1f9844e860f 0xc562b181af0cf1 0x29a18bc5a10ead)) (q (w 0xc6e3a881a90862 0xb3c2c680b10569 0x17640d58163043e 0x8243a885f30bae) (w 0x29c11683170636 0x1d442f981a90bae 0xbf2053c2090356 0xcfc09540b187e6)))))) (q (q (q (q (q (w 0x172c2a985630252 0x18a411f412b8b56 0x6a618281ce82c7 0xe0c16988bf0ed1) (w 0x82633f893e8357 0xb1a053c291014d 0x24fa10fc05b0ec6 0x53449f41e983d2)) (q (w 0x14c04b80d0845b 0x34611382bc812f 0x176a11fc5db0976 0x9b414e416782ce) (w 0xa7624d81bc8523 0x1dd215ac34f0ef1 0x10d43984305884e 0xc6e2af8710862f))) (q (q (w 0x34c2c380270d85 0x14841e7814d0296 0x7bc2cf85a30636 0x14dc2a441ef8e22) (w 0x5242cc81ef0bb6 0x142427241ef8e22 0x6be2cc85a3035e 0x268a18dc0170fed)) (q (w 0xc6e18d85c7085a 0x166431283c30bb5 0x9c2ed431f8b3e 0x40c0d0432181a6) (w 0xc7c18d432383b2 0x9ec0a4813d029a 0xd2437a431b8502 0x2262193c7c10ef2)))) (q (q (q (w 0xb0c3a781b3111e 0x76402d82c68367 0x99c18f831b0366 0x53409e813904f6) (w 0x52c0a686c30292 0x7bc2d087228273 0x1d820d9c1390296 0x167c1cf800b08b6)) (q (w 0x4e609c832503de 0xc842cf85990785 0x6cc0a4813d0272 0x7bc3ac87228273) (w 0xd602e80348367 0xc54022856b1099 0xd400587110b32 0x4e405780510326))) (q (q (w 0x6ba0f7c14d03de 0xc7c29741af8ac6 0xa0406687cb0fde 0x334216882e819b) (w 0x4f40a581ef035e 0x4e40a48711029a 0x62c07340cd8366 0x4e60d080e7848e)) (q (w 0x111c178827b0ec6 0x2bc06681130212 0x27520a6c1d900b6 0x14dc172818b85d6) (w 0x44c174810a835f 0x167c03985f28367 0x14742f94073835e 0x91e18c807283df))))) (q (q (q (q (w 0x91c1f781ef00e1 0x167c0f283a90016 0x2bc06686e10632 0x110402e846483df) (w 0x4ba123c0290212 0xc640f7824700d6 0x1ae05780cd0dc2 0x4cc3b1802101c1)) (q (w 0x3fc084412f815e 0x3842c4802106be 0x38618c80cd015e 0x3741af805702a9) (w 0xc6424d81a90726 0xc640c5835e81bb 0x4bc06e80e081ff 0x1b84035831908fa))) (q (q (w 0x3c40e840dd819a 0x1ac07f80dd021a 0x33405786e10632 0xea44f3800a80d7) (w 0x2bc2cf832503ca 0xb41e840dd819a 0xd40ea84cf0016 0xc9c0c9850b00a2)) (q (w 0x2bc06980270006 0x3862ed8383054a 0x2c01684410215 0x14401a81d5099e) (w 0xc19381930a16 0x188c07082e9004e 0x99c2d180d30bb6 0x1d3c15280cd015e)))) (q (q (q (w 0x9ec0358383029a 0xb5201ac0dd0502 0xb407484cf0a16 0x240a010c0210056) (w 0x3862d184c909de 0x3841d583e711bd 0x42c22080e18b0e 0x167c2d182e905ce)) (q (w 0x110417880e081d3 0x168c07481130212 0x117c3e140e18b3e 0x3a63e0842d0846) (w 0x2bc2d1802101c1 0xe0c01a80e9019a 0x86140827b00d6 0x20cc41780eb0611))) (q (q (w 0x117c0b740e18b3e 0x3a401080e1085a 0x2bc0668035035e 0x9ec0a680dd0e9e) (w 0xba408940218502 0x2c0d8805d1386 0x18b431484cd08c2 0x6bc03585990042)) (q (w 0x8605780cd006a 0x184a01ac53109a1 0xc25f406b835e 0x176a070c383054a) (w 0x1d3c070806b80d6 0x2bc13d859f0b32 0x386010814d019a 0xc941d480730015))))))))) (q (q (q (q (q (q (q (q (w 0x33407081e5015e 0x176c11d802680e7 0xea400580d300e6 0x3840f280af064a) (w 0xc940f94073819a 0x98a070c0730b3e 0x166401385db0aba 0x6cc02e800b00ae)) (q (w 0x2c01a85a50896 0x6cc02e802b005a 0x2bc2d180d30896 0xd62d28021019a) (w 0x188c193819303a9 0x1ac1c182a50006 0x2bc2cf859904ce 0x3843a78021019a))) (q (q (w 0x2c140827b029a 0x1cc01a845908ba 0xd4013806a806b 0x2bc2cf859901a6) (w 0x27fa01ac021019a 0x15e2cf8599035e 0x1fbc3f2842d00f5 0x4064405d8f42)) (q (w 0xd4010827b0932 0x5c40e0406b819a 0x1ac3d487c10ef2 0xc6407f839105a6) (w 0x33402b85db00ba 0x5340108035015e 0x211202bc28104f6 0xec40c80b90776)))) (q (q (q (w 0x14742bb81370cc2 0x168c2d4807505e2 0xa1c0db83c90b32 0x9ec3d982810f96) (w 0x2341c882d30f06 0x3fc1c98021093e 0x9440668319015e 0xc6407f839300ae)) (q (w 0x8401a80af00ba 0x80202bc0cd04f6 0x3fc1c9805708ca 0xf3c1e4805d0632) (w 0x2bc0668021006a 0x4417405784f6 0x7c4038406b89e6 0x15c0a681d104a2))) (q (q (w 0xc6405780ff0726 0x15e2168287019a 0x5c4241844d0401 0x20cc3bc861b0626) (w 0xe4c2ed80570f52 0xb5418c80ff0c26 0xa042cf859904ce 0x53406680af04f6)) (q (w 0x3fc1c882d30042 0x2bc13d805d0632 0x37401a8021019a 0x843a986b88043) (w 0x282010c289050e 0xacc47c403590ba 0xacc29988f880af 0x1c601b87e480bb))))) (q (q (q (q (w 0x23e2039c4570361 0x24fa03dc6150ade 0x394415408d84aa 0x18cc213842f0312) (w 0x1742ea888b10ae 0x1adc21385a68143 0x28405cc45f08c2 0x23e2050c54300ba)) (q (w 0x23e2066c0a108ae 0x3342f381b10142 0x179c03940a180ba 0x125403d407380ba) (w 0x2e403980a1035a 0x15e02e80570a86 0x150c171842f0b4d 0x179c0d885f880bb))) (q (q (w 0x6f202ec05d0ffa 0xcc44fa40738356 0x564303407b8576 0x2e61ce86388143) (w 0x17602e807b127d 0x1ee3f58227105d 0x1902066c1450ddd 0x376038893f12fa)) (q (w 0x374070c057047d 0x15c2ed853300f6 0x176c070807a81cb 0x150c06e805d00ae) (w 0x176c02e80e5034e 0xacc22a405d80ae 0x50449f405d80ba 0x38611f87e481bb)))) (q (q (q (w 0x24fc36c8477031d 0x89c01b80d30852 0x176c03d80e1004e 0x17422b845500ae) (w 0x43c0148060804f 0x112424c40298662 0xf1c24883f70052 0x115c013815304b2)) (q (w 0x7d411b402780ba 0xa60678563036a 0x24fa01bc5630af5 0x11dc24c4027804e) (w 0xfdc0a8849080af 0x1ee18c893e80bb 0x1cfc21681590009 0xc4c24940cf9116))) (q (q (w 0x105c26b807e81c3 0x47c10e84a30942 0x1fe1a8863f0d3e 0x203a072c14b127d) (w 0x33e3d2861b019e 0x203c14284230175 0x245c29381210a5a 0x22e437681190552)) (q (w 0x19ec436848310f6 0x13e4019849302e2 0x172c2f380170fe6 0x1e94134861b0626) (w 0x8d423d80748067 0x24fc408849900ba 0xa1421188c1037a 0x1cfc16985e7101e)))))) (q (q (q (q (q (w 0x148c130844d1116 0x13bc17c891701ca 0x1cfc30d83130b2a 0xc640e4405d9116) (w 0x1fc40880e30fa6 0x10b4211893f02b2 0x218443f809f101e 0x1bc443d81e71172)) (q (w 0x1dd4169805d0dce 0x9a406783130066 0x186c445873f002e 0x2e2019c7a50b2a) (w 0x204402ec49107ee 0x4216842302b2 0x13e43de880f0706 0x1fe14585950066))) (q (q (w 0x20641878311054d 0x140c27788070006 0x20542ed84f9095a 0x205205cc4ff0a06) (w 0x140c05c85e703a6 0x206205cc4f909fe 0x36c49f40bb804e 0x3a63da893e819f)) (q (w 0x3fe01d85310b4d 0x126c29283db0e91 0x14fc18583f30ce2 0x103c14b80568217) (w 0xae4408810b01fe 0x13bc27c84ad0a06 0x15e28188a70ff6 0x176c445807f0e7d)))) (q (q (q (w 0x140c42380271032 0x1f8428180570f4a 0x73a02bc5030172 0x1fe16086c10e7a) (w 0x2141c583f70b05 0x158c11884e6810b 0x3fe089893e8173 0x176a085c2610141)) (q (w 0xb74038411988be 0x9c419411f8706 0xc941128652825f 0x20cc49f811f0fae) (w 0x182c08fc833004e 0x85c0ae819c8267 0x1f4048801b022e 0x21fc4b9865f09d6))) (q (q (w 0x218431e8947070e 0x6e1a4862310fa 0xf54287843b0229 0xabc2f581290d0a) (w 0xd2400d86f10df6 0x6e2e586230b56 0x16ac37d804301f5 0x141a03ec2cb0c46)) (q (w 0x17bc35c80bd0086 0x36431183850472 0x1f0403e887d0596 0x1fe4277804b0036) (w 0x17ec02b87790e3e 0x46a03ec11f0b96 0xb2c03e833f0086 0x1fe438f801b0f82))))) (q (q (q (q (w 0x15c3bc804b023e 0x6e42b81330bf6 0x15e18780870f51 0x47c02b888b0035) (w 0xb6449f401b8b9e 0x18b4314812e80af 0xa4c036828c80fb 0x21e081824e80db)) (q (w 0x20bc02580630485 0x1784038404b80fa 0x18e00d85db0706 0xed2038c5610bb5) (w 0x12c25f864f0386 0x6e031801b0bb6 0x24fa025c31d127d 0x222400d406383b2))) (q (q (w 0x203c27b80271066 0x246076807d8036 0x24fa06cc6f300f9 0x24406c40b5816a) (w 0x13e40b2807c8123 0x24604887790036 0x240a06cc3e50419 0x18b400d880f09ee)) (q (w 0x6e04887c100fa 0xb7c37881fb096d 0x9c410c881f01aa 0x13203ec5d10682) (w 0x1d412580f70606 0x1c4402d87630212 0x246216801a809b 0x1c4402d804d0225)))) (q (q (q (w 0x212c09880870dae 0x3f40ec80210bb6 0x76410f404d82fa 0x1bc21281cc810f) (w 0x89c00180870dae 0xe0c0be804d01fa 0x6c218874d127e 0x9e404483e8809b)) (q (w 0xc3c410406f8582 0x1b5c02d8138810f 0x7b40bb823d01e2 0xbfc14583c9079e) (w 0x84187830d02fa 0xe0c347893f010e 0x17c19180748113 0x95c09d880901e2))) (q (q (w 0x840be80fd0222 0x17c02680da80bf 0xc3c18682ff0516 0x21c1c1868f127e) (w 0xf64404404d8112 0x7fc084808f01ee 0x16402982570292 0x39a029c17d01fa)) (q (w 0x1b5c03a805b0206 0x17e0be80f301e2 0x17c09d809101b5 0x84044804d00a6) (w 0x1a3c0be808701fa 0xc3c18682ff0706 0x2440134021927e 0x11842ed40218042))))))) (q (q (q (q (q (q (w 0x11cc20983b4809b 0x15343c140538106 0x21e01387ee80bf 0x1f92044c1cb127d) (w 0xc00d408f8036 0x6e4b380ca8007 0x41a065c2c90249 0x10c05b40d583fa)) (q (w 0x4614380108087 0xff200fc50b003d 0x86c01e40db8626 0xd61898034807b) (w 0x176a073c5e10bb5 0x16f42ed40ed8b7e 0x3ee2ee85da81e3 0x176a07ec5df0bb5))) (q (q (w 0x18342ed41038b76 0x4462ae85da820f 0x176a089c5650bb5 0xd842ed411586ce) (w 0x46e1bb85da822f 0x176a08fc3690bb5 0xdd42ed412586d6 0x4be1b985da8253)) (q (w 0x176a098c5670bb5 0x18542ed413388f2 0x4e630885da826f 0x176a09dc6130bb5) (w 0x17ec24441418c1e 0x52e2fd83808293 0x24fa0a6c5fb06f9 0x3d449f40f381e6)))) (q (q (q (w 0x3be077893e81eb 0x24fa07bc0f7127d 0x2a449f40ad815a 0x53e0a7893e8153) (w 0x24fa082c105127d 0x16c49f40af815e 0x16602c893e80b7 0x24fa09fc13f127d)) (q (w 0x117449f413d827a 0x436086893e82a3 0x24fa087c10f127d 0x18a403e41098212) (w 0x54e089813880fb 0x1c9a0aac24d05f9 0x37403a415d82a2 0x5aa045c4990116))) (q (q (w 0x3cc0bb40dd8b36 0x4407b82fa82cb 0x131a008c06303d6 0x1f9a07bc175110e) (w 0x5ae21184990232 0x42087c059021d 0x21e206ec1eb01ba 0x3941cb41758a12)) (q (w 0x229c013417785a6 0x5f4219802682fb 0xde128803682fb 0x3f407d82ab09c5) (w 0xf4a0c4c1030b36 0x19e03480670296 0x1a63d6803f0541 0x126a03fc8f300fd))))) (q (q (q (q (w 0x23cc0e7839700d2 0x47c03a406982b2 0xa5c0eb418b824a 0x62c31b85fc831f) (w 0x11042d34193823e 0x44c0a2842f093e 0x69e130818e833b 0x80c00741a9859a)) (q (w 0x4c1d384ec835b 0x2e00582ab002a 0xb3c03482cf034d 0x1a200ac1ad0027) (w 0x3c40a04069859e 0x10bc41941418232 0x62c09b41a79032 0x46424f856f07ee))) (q (q (w 0x1d0c415808f02b2 0x6b64458427085e 0x6be07e80fb0b4d 0x50428d856f0339) (w 0x203c21182031022 0x6760d683e1035e 0xaac08c80f10831 0x3b408d8138835b)) (q (w 0x4dc099849a8237 0x169c29885ce8363 0x6ce047842f0fc2 0x4183801b1345) (w 0x934332827500d6 0xe0c00a87650a62 0x103c30d85950366 0x1ef200dc3e1033a)))) (q (q (q (w 0x6c0d3406b8066 0x6de2bd81b3804e 0x70616480cb0539 0x41a0e1c027034d) (w 0x127c2bf84410292 0x3cc08641498366 0x16c05780fe8393 0x72e0388138815f)) (q (w 0xed20e6c2650729 0x1b220e7c4e30282 0x4ea0e8c289050e 0x4cc4a941d38232) (w 0x5142fe807483ab 0x75e0ad825e828b 0xe3c1c882490c6d 0x53c139821483b3))) (q (q (w 0x1ba09fc2f5027e 0x1c2037c11501da 0x15fa0a7c5530032 0xa7200dc49d0036) (w 0x12720f2c1370266 0x49424d4107820e 0x23cc0728391072e 0x52424841e7859e)) (q (w 0x4614380108293 0xe4a0f6c13304e5 0xfdc23641ef84ba 0xe44092827283e3) (w 0xa5c08a89ac83e7 0x6f616481bc83eb 0x54e073812f02a5 0x4a611a812900e9)))))) (q (q (q (q (q (w 0x322008c0e70021 0x2042064c6a105e6 0x10bc3de84c50c8a 0x1eb427f86290a9a) (w 0xd3c37080c90d42 0x9c3c140c9811e 0x7fe01380aa83f7 0x23a064c0c9011e)) (q (w 0x32606482018406 0x502106c59d0281 0x2c2088c0fb0222 0x107413781ad0186) (w 0x3c40a0859d01fa 0x1daa058c1110232 0x1c40fc405f80be 0x504094813a8187))) (q (q (w 0x39e08c80f101ce 0x3f631487250b8d 0x7f4116805903e1 0x6bc0b385a68253) (w 0x13f4061824d048a 0x20ea061c0fd09e2 0x23c0b080c30846 0x1b64211808e8187)) (q (w 0x24c38b40c38186 0x1c643f9840f02a2 0x4a424c80e70f7a 0x20c08c81bf045a) (w 0x17f207ec1110826 0x10bc07e412982ae 0x75207ec0c3011e 0x44c0388075008a)))) (q (q (q (w 0x3f408c80b10252 0x1a8406486e10186 0x13c40af40b18402 0x58c2a685d10de2) (w 0xc443de87190fa6 0x10bc09480e70c52 0x20c08c86e10d42 0x2ac064816f0826)) (q (w 0x23c10180b1011e 0xb2409f4083804e 0x2a42b4808a8163 0x30e02c80ff021e) (w 0xfdc0b481550015 0x103c0a881a1029e 0x1641cb82d70186 0x4940c5811f04e6))) (q (q (w 0x7a414b82a3022e 0x7a414b81ef0206 0x62c08f80c28017 0x3260f48297022e) (w 0x1da4398800103de 0xe0c00580e78ef2 0x6da005c1e9052e 0xe5c16b80c90a1a)) (q (w 0x7a414b812504e6 0x7b409b40c98106 0x642a980c90726 0x20c0f482a3052e) (w 0xa5c1c1800b01ce 0x2662005c08303d2 0x7140aa801b009a 0x63c167814f07ee))))) (q (q (q (q (w 0xa5c092818b04e6 0x3260f4829703de 0x3240f181f3031d 0xe0c14b81e90016) (w 0x4640a4400b8106 0x62c1fb81290193 0x1262073c159024a 0x4c409c40fd819e)) (q (w 0x69a087c10301f6 0x32400d400b8016 0x62c0a783f70936 0x6e0418297024a) (w 0x1264248804d02f5 0x43c22680f7081a 0x3ac13480db0626 0x1d3c026c4ff0a56))) (q (q (w 0x20c14b80690d42 0xe4c0a781b08193 0xa5c026873511e6 0x2c041801b0192) (w 0x126c073401b8d42 0x109c3bd404d824a 0x4dc3ba80c98232 0x1da40758071009a)) (q (w 0x1a8400d873100d2 0x20ea005c00b0106 0x4dc40c8119084e 0x20c3c1804d029e) (w 0x27e2005c00b10ae 0xb244fc401b822a 0x20c0f4801b03b2 0xa5c0f483928037)))) (q (q (q (w 0x1cdc08a80db84ba 0x6e00580830036 0x32c0dc828313b9 0x13404140c18182) (w 0x39e034879c8197 0x3ae3e184270f79 0x46407582c90539 0x192c22684990266)) (q (w 0x20c0ac852b0626 0x3ae350817309fe 0x1c43d283b10f55 0x7340f281a300f2) (w 0xe4447981c1053a 0x2c07580e70592 0x5cc04181590a56 0xad406586a10036))) (q (q (w 0x126408c86fe80f3 0x9ac10780288197 0x4dc39c80fb0232 0x126c08981530236) (w 0x113406581470c6e 0x13fc29583130c96 0x1cc408a80ed02e6 0x1be479806e8053)) (q (w 0x1e439b80290e6a 0x6c00580830d42 0x25a005c88b0386 0xfdc0a4401b85a6) (w 0x62c0ad812507f2 0xa6041800b0232 0x1e606681050115 0xa601481930105)))))))) (q (q (q (q (q (q (q (w 0x19406580011009 0xa5c16982cd0706 0xe52032c0830016 0x20c1308065052e) (w 0x2082014c0290016 0xa4041800b05a6 0x22e07881d280cb 0x208400d811900f1)) (q (w 0x62c0eb815b023e 0x194041800b0052 0x6c14b89aa8037 0x7d4041800b00ca) (w 0x2e01380830016 0xb8200dc0910d85 0xa240b24029811a 0x20e13e83a080cb))) (q (q (w 0x1c2c0e680c100e9 0x236164811501da 0x1f0204bc2510729 0x2a060c779005e) (w 0x167c31c400b90a6 0x424223809a8197 0x9401580df01fe 0x27f4150827d033e)) (q (w 0x23cc07287ad0536 0x94c0bb4025859e 0x7a4058402b83d2 0x2c60be83fe8137) (w 0x9a06fc2cd062d 0x2c40e140e7885a 0x3ae18984528163 0xd4c1498411011d)))) (q (q (q (w 0x23d4378886102f2 0x1a84189800b0c36 0x74208806c81ef 0x1bc443083530526) (w 0x23d437686bf0732 0x5e4189800b0c36 0xc0400ec6a10a56 0x23b406980f70706)) (q (w 0xc4c47a86f110c2 0x172c30d80eb02f2 0x72036c6a10016 0x2c4036888b0dfa) (w 0x1ecc4c78026803b 0x9d42ca406d803a 0x76036801d0016 0x38a036c7ad0e85))) (q (q (w 0x394212882b017e 0x267416687430fd2 0x1a9a036c8f300da 0x18842d5806d004a) (w 0x6c21686a10016 0x215a012c435003a 0x173c043801d0026 0x72009c00b004a)) (q (w 0x222c009406d8352 0x23c068800a8027 0x1b6012806d0163 0x9405880690039) (w 0x1fc45040d180da 0x1cc427f800b0c36 0x1a84009806d01a2 0x222c00e80250162))))) (q (q (q (q (w 0xadc0d488248027 0x15c101401d8026 0x7400985cf0ede 0x284451401d8016) (w 0x7a4013825d0f06 0x10c439a40258026 0x97400283970356 0xa5c00981e9003a)) (q (w 0x1600580250c36 0x9600585cf010e 0x2334023822d0405 0x143d0876f0026) (w 0x9430d801d0b9e 0x16540ff40058016 0x1a8400284ff0016 0x65405a829e800b))) (q (q (w 0x960028804803b 0x1401382290015 0x7a408580248017 0x143bc808f0026) (w 0x1427f800a800b 0xbb4002c8530d42 0x1da40e387a48017 0x960c880048027)) (q (w 0x12023c50b0009 0xa6400240578246 0x1fe258800480db 0x12050c4d10009) (w 0x61c00240b18756 0x3460cd8004816b 0x12071c4cf0009 0x24f400240eb9306)))) (q (q (q (w 0x3ee3aa800481ef 0x12011c0230009 0x8ac002410591ae 0x46e1478004821f) (w 0x12091c3dd0009 0x9b40024125855a 0x4c62f880048253 0x1201dc03b0009)) (q (w 0x354002413385b6 0x13e027800481ab 0x1209cc65d0009 0xc4002413b8a0a) (w 0x4fe25680048063 0x120a0c17f0009 0xbdc00240b38166 0x2960528004828f))) (q (q (w 0x1200fc01f0009 0x77c00241498306 0x26604c800482a7 0x120aac1850009) (w 0x9dc0024157832e 0x57e0c6800482b7 0x120b0c1990009 0xa440024163862a)) (q (w 0x59e110800482cb 0x12024c0490009 0x1d04002405380a6 0x1606b800482d3) (w 0x5e00b870111d9 0x41413f80230741 0x23cc16680eb01ee 0x35e0aa81228047)))))) (q (q (q (q (q (w 0x1242010c0210005 0xd7c1fb81750366 0x214c03d8297001a 0x52c09a8078801b) (w 0x33203cc5c102c6 0xe9404f816d03b6 0x109c4158077111a 0x1f0440787d706a2)) (q (w 0x3ec30d82d30a12 0x4d424c402b8056 0x1e41da80b90296 0x14240858261072a) (w 0xac00082d3052e 0x228c3a781c30706 0xa006c853001a 0x8415e402b86f2))) (q (q (w 0x34047874f00ef 0x4fc03881ce801b 0x54c0c440798206 0x1c603c813f00e2) (w 0x364298509001a 0x1e620781510e51 0x1eca03dc13f01ad 0x71c40740138026)) (q (w 0x2e64198779013f 0xce080842f0065 0x2ae00680b90156 0x2ac04780770025) (w 0x4ec038400d801a 0x3600688530027 0x1c604780030579 0xbfc051827b0261)))) (q (q (q (w 0x94284813f00e2 0x142407180230016 0x8e0068025027e 0xea034c0691145) (w 0x4fc08681510366 0x2b40e4403b852e 0x2e005800c80e3 0xaf403bc3110005)) (q (w 0x214c00780690016 0x3fa005c023001a 0x4c40188041052a 0x4fc09c80e30366) (w 0x8e09d88f3052e 0x19c087803700e9 0xec07980f501de 0x2d4068822f0dae))) (q (q (w 0x8e479813b0046 0x1842ad83f70101 0x4240878151019e 0x1b5c07980f900e2) (w 0x8b413d81670166 0x4ec036809d0f5a 0x1fbc410800305fe 0x214c09f800b0046)) (q (w 0x2b40ad400b801a 0x2c009400d84fe 0x2e429802710a6 0x13a011c09f0181) (w 0xb241328571018e 0x4fc27484e30466 0x1bda018c13b12ce 0x6f4095808503c2))))) (q (q (q (q (w 0x1741da84e30062 0x4ec0a180230002 0xe0c4b382a3027e 0x172c30d80e50592) (w 0x214c0d3809b0626 0x8e451800b0e9e 0x259c0e581cd0195 0x39401181150592)) (q (w 0x722011c00b1146 0x2bc03d86c90152 0xbfc09d82ef00f2 0xc0158077045a) (w 0xc63d987a10036 0x8c01880210dc1 0x6c00940319146 0x532011c0310046))) (q (q (w 0x2f40da8127007e 0x2d400186cd040a 0x1e1417f88f30096 0xb140a087ad0eba) (w 0x8c13c88a300a6 0x1bc00d40318016 0x4c00580230062 0x264014400b8062)) (q (w 0x16002800a8027 0x2e13f80ad0535 0x168c03f801d074d 0x262c002401b801a) (w 0xbc04b808c803b 0x8e00281150592 0x16434389490425 0xe4c19f818b0eee)))) (q (q (q (w 0x9a40f4805704ba 0x10dc3984029800a 0x1ac27b85948063 0xde01781c3000a) (w 0xb2406283f70981 0x1de400080330922 0x9c1c180370f06 0x186c121403382b2)) (q (w 0xcc408883b09ee 0x1d3c42980271146 0x104c37f4033800a 0xee21380ba806f) (w 0x1aa01bc0370065 0xec182802f084e 0xd0c4298033006e 0xbe42981c3000a))) (q (q (w 0x1242c0819d020d 0xce130818b07ee 0x6fc023826100e6 0x13409b403782b2) (w 0x53c21387ab0232 0x1e743d280370ed2 0xb4c01989aa806f 0xa2019c159008e)) (q (w 0x30c00087790a3e 0x36c08b818b023e 0x5641c181e913f2 0x512000c0330bce) (w 0x32409b402983aa 0x1dec08c80288077 0x1dd401d8113084e 0x100201dc005008a))))))) (q (q (q (w 0x194420a8095025a 0x1e5c32383c1023a 0xe43bb8121007a 0x86c120801710f6) (w 0x69400c81710cf6 0x9a42d680e1067a 0x34c05b803b000a 0xcc000804d000a)) (q (w 0x228c01789f9006e 0x9c41d400190a6 0x3c41068418802f 0x154c21380170232) (w 0x1f2a00cc0050032 0xcc0fd8019004e 0x9e00280450176 0x3c420c859d0115))) (q (w 0x401340338232 0x8c42988a3005e 0x214c01788a302b2 0x236400589048003) (w 0x447982cd01ee 0x47 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581236),(1,8523358268),(2,102),(5,103366442524819),(6,103366240919596),(7,1482836),(8,102815276974124),(9,2072620),(10,12953493600),(11,117656066457686),(12,59846477208929854206435369),(13,124807187701804),(14,1048617),(15,815244451555352679),(16,8523358261),(17,12953395272),(18,12148088997),(20,67103315980372008303050848),(21,1135009372759384129),(24,92369177878568),(25,968382784287522912),(26,1032480683002303678082615451654),(32,1613965),(33,100615582457959),(34,1630311),(35,1908905),(37,12685107381),(42,114912186630240),(43,1941548),(45,9463439404),(47,9297978760647752032296),(49,12685107244),(50,1058449279075639340),(54,127558516908076),(60,1053963820919947316),(62,53175407687878424013772543971270434822),(65,887308644407984260),(67,105561438552128),(68,12685058092),(71,1572948),(72,794689),(73,309504959495711182305943158790),(80,129757540286628),(81,1135012671696379949),(82,99517144965267),(83,16980025388),(84,10268876947),(87,8117414157133347332140),(88,13758931077),(89,846776247694598277),(90,12148056227),(91,11275149415),(93,8322285640),(106,13960028204),(108,584362711161498060632718368812),(110,6899884015571516547116),(111,7121276477898954121256),(113,127558517031076),(115,2072661),(116,103366375415961),(118,16577388670),(120,16577650814),(121,12550627475),(123,869298094323605652),(126,1053964369333813344),(130,103366442524835),(132,846764701211852940),(134,990895282853200020),(136,129207045701728),(140,122609975935072),(141,102816485113900),(146,846766900503478316),(148,99516876472360),(151,105015911243902),(153,13154721836),(158,10805829785),(160,100617461899397),(163,8670816494188779110444),(164,16980123829),(170,11074297900),(171,12148056108),(174,8634071641873372151872),(175,11342749740),(176,11074052140),(178,6789217068524137234472),(179,103366241050772),(180,15234908292),(181,66498004349174125131636800),(190,253),(192,824251650809847880),(212,106115020169312),(221,819752450236145767),(232,842272098378350644),(243,106115020038270),(245,102815814148140),(253,92367299018792),(254,11879653420),(255,8322285653),(259,16913186940),(260,106115154485401),(261,8707709976289287110700),(264,8707709972990349377580),(265,8707709976288884260908),(278,10805780576),(301,563006582632669225),(338,1135012663307706413),(344,87),(346,1376296),(351,572025879065452585),(353,1135006066506440749),(417,69827377815593),(423,11274985512),(426,99516675170388),(464,108312768168068),(514,1108003719121936531),(519,14832853088),(527,74355690229874573739974759),(562,1135028616763637857),(579,756693807639068712),(591,122059750637664),(610,968374537346556052),(678,68726456590391),(692,122608030015634),(713,68726456590389),(865,12885696576),(868,810737003167514676),(870,864780198695960640),(871,819744202422255670),(875,1134996176338190460),(880,1572928),(889,1245281),(935,1474612),(960,70375656841257),(962,824258248618221716),(982,12147957909),(1065,97),(1071,68727396433985),(1092,68726456901697),(1101,14361993288),(1105,152),(1145,12953559221),(1221,8590778409),(1224,7932901677101242024083),(1276,1490998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x4a4150842d06a9 0x4479800b020a 0x9e00080df0017 0x401382cf0015) (w 0x9e3c080048017 0x2e30e800b13f2 0xc2011c0230ee9 0x8c00580010352)) (q (w 0x1eb407b82b48017 0x262c00088f30016 0x2062005c0050c36 0x3a011c0010292) (w 0x2c0118001085e 0x2c0f380008017 0x824000400b9146 0x2005c6f30016))) (q (q (w 0x6a000c00b002a 0x572005c06d0112 0x1ef2007c001081e 0x5645180050302) (w 0x5a40b2808301c5 0x7c012804705a2 0x7e00288a3014a 0x164a011c0010d85)) (q (w 0x2ea012c00509f2 0x404740198032 0xb406c81dc805f 0x228c002815f00a2) (w 0xc602a80d4805b 0x7f40998853005a 0x1ee2016c057008e 0x214c043876f057e)))) (q (q (q (w 0x1e201bc0050002 0x8b402d80af028e 0xac00186c905fe 0xb442980370042) (w 0x437040379146 0x1405b805e8073 0x262c31480188077 0x1f2a00cc005008a)) (q (w 0xec00cc01910be 0x16b401b80b70072 0xde002802d10a6 0x1b34367825b0dad) (w 0xb401b8161090e 0x1dba01bc001000a 0x400280870686 0x3740dd820a8077))) (q (q (w 0xac0e881eb00c6 0x214c02b803b0042 0x2600281550012 0x1dc404980110ed9) (w 0xe40fd876b0e06 0x13e400c401190a6 0xdc00480390022 0x142d6802d10a6)) (q (w 0x10c44440098026 0x214c0ff88a3000a 0x2601780390012 0xcc014812f0fa5) (w 0x226c00a807d0232 0xd4217869b0d0e 0x228c31480450042 0x1c62008c005005e))))) (q (q (q (q (w 0x1fca009c02f085e 0xbc0098011085e 0x46408880fc8023 0x7fa009c8a3045a) (w 0xbc15280118022 0x941a740158002 0x5400cc1ff005e 0x243a780390122)) (q (w 0x2601780e7005e 0x8b405480790219 0xac03180f300ca 0x4ca00ac8a30042) (w 0x3c420240218062 0x2dc44440259146 0xe404880070042 0x9410380050012))) (q (q (w 0x2440048015008a 0xba003c0050072 0xb0c3a780190022 0xbc01c8091000e) (w 0x43f7400782fa 0x4627c80048013 0x1dba00ac0010f71 0x43f340198002)) (q (w 0x962d680048043 0x12014c0bf1145 0x4051402b816e 0x228c20f8004805b) (w 0x1615f80048063 0x228a019c1411145 0x131445140358166 0xe63c288a2806f)))) (q (q (q (w 0x228a01dc22d1145 0x1eb4451403d827a 0xbc000816a807f 0xbe05788a28003) (w 0x127a021c0e91145 0x29c1e7856908ca 0x15dc0fb802f0212 0x84c0588223007a)) (q (w 0x1041d08211024a 0x46c02b800b0142 0x22400d800d02ce 0x2e0038157007e) (w 0x1c0df803f003d 0x84088800e801b 0xec00282b10002 0xdc15880208003))) (q (q (w 0x8c0048001002a 0x1c01f800d0032 0x94015885e8003 0x2642002c001001a) (w 0xac442980170052 0x59c00286d701e6 0xfc13d804b006a 0xac2a64005800e)) (q (w 0x18a400e800d0ed6 0xac400b40098002 0x1f2c013862d0026 0xb400180090f06) (w 0x4006800b000a 0xc442f86d6800b 0xbfc008800301da 0xe402182b5016a)))))) (q (w 0xfc00080050066 0x5f40068007004a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h60 h100 h106 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4090,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1098,Z2086,Z3233⟩,⟨(R u71 Z363 71),(R u121 Z1274 121),Z2420,Z3568⟩,⟨Z687,Z1501,Z2663,(R Z3898 u14 14)⟩,⟨Z894,Z1605,(R (R u120 Z2910 120) u128 128),Z3994⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4118,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1149 7),(R Z2221 u108 108),(R u60 Z3270 60)⟩,⟨Z450,(R Z1340 u122 122),(R (R Z2486 u108 108) u128 128),Z3620⟩,⟨(R u7 Z722 7),Z1534,Z2748,(R Z3922 u106 106)⟩,⟨Z914,(R u101 (R u65 Z1692 65) 101),(R u121 Z2942 121),Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4151,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1194,(R u101 Z2304 101),Z3353⟩,⟨Z525,Z1421,(R Z2563 u58 58),Z3780⟩,⟨Z788,Z1554,(R u120 Z2792 120),Z3950⟩,⟨Z971,(R u37 Z1885 37),(R u121 Z3039 121),(R Z4041 u106 106)⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1226 120),Z2371,Z3501⟩,⟨(R Z594 u108 108),Z1470,Z2619,Z3861⟩,⟨(R u65 Z840 65),Z1583,(R u120 Z2837 120),(R Z3972 u14 14)⟩,⟨Z1021,(R u101 Z1939 101),(R u121 Z3144 121),(R Z4067 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1123,(R u44 Z2121 44),Z3237⟩,⟨(R u71 Z368 71),(R u121 Z1280 121),Z2434,Z3575⟩,⟨Z699,Z1507,(R u120 Z2680 120),Z3902⟩,⟨Z901,(R Z1632 u28 28),(R u57 Z2922 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4131,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1165 71),(R u60 (R u44 Z2233 44) 60),(R u60 Z3277 60)⟩,⟨Z467,(R Z1363 u28 28),(R u57 Z2499 57),Z3665⟩,⟨(R u71 Z740 71),Z1538,Z2770,Z3928⟩,⟨Z945,Z1726,Z2999,(R Z4025 u106 106)⟩⟩,⟨⟨⟨Z161,Z4161,Z161,Z161⟩,Z1210,(R u101 Z2317 101),Z3388⟩,⟨Z535,Z1426,(R Z2588 u122 122),Z3789⟩,⟨Z795,Z1560,Z2796,Z3954⟩,⟨(R Z992 u28 28),(R u101 Z1892 101),Z3105,Z4045⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1239 57),(R Z2378 u106 106),Z3509⟩,⟨(R Z598 u108 108),Z1479,Z2644,Z3874⟩,⟨(R u65 Z849 65),Z1588,Z2847,Z3981⟩,⟨Z1051,(R u37 (R u7 Z1974 7) 37),(R Z3180 u58 58),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4106 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1127,(R u44 Z2132 44),(R Z3259 u128 128)⟩,⟨(R u1 Z389 1),(R (R Z1312 u28 28) u58 58),Z2463,Z3591⟩,⟨Z703,Z1515,(R u37 Z2706 37),Z3908⟩,⟨Z905,(R Z1655 u128 128),(R (R u57 Z2929 57) u58 58),Z4007⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4135 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1172 71),(R u60 (R u44 Z2239 44) 60),Z3321⟩,⟨Z478,Z1378,(R u121 Z2523 121),Z3742⟩,⟨(R u71 Z748 71),Z1542,(R u120 Z2780 120),Z3940⟩,⟨Z952,Z1773,(R u60 (R u57 Z3003 57) 60),Z4029⟩⟩,⟨⟨Z181,(R u120 Z1217 120),Z2341,Z3425⟩,⟨Z545,Z1434,(R Z2592 u122 122),Z3823⟩,⟨Z799,Z1566,Z2804,(R Z3961 u14 14)⟩,⟨Z1000,(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57),Z4052⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1248 57),Z2385,Z3530⟩,⟨Z628,Z1490,(R u60 Z2649 60),Z3879⟩,⟨Z875,Z1592,(R u120 Z2889 120),Z3985⟩,⟨(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R Z3205 u122 122) u128 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4112 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1137 7),(R Z2217 u108 108),Z3263⟩,⟨(R u65 Z418 65),(R Z1336 u122 122),(R (R Z2482 u108 108) u128 128),Z3614⟩,⟨(R u7 Z713 7),Z1529,(R u37 Z2716 37),(R Z3915 u100 100)⟩,⟨Z909,(R u37 (R u1 Z1666 1) 37),(R u121 Z2938 121),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4142,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1182,Z2276,Z3333⟩,⟨Z493,Z1390,Z2537,Z3756⟩,⟨Z758,Z1546,Z2786,Z3944⟩,⟨Z966,(R u44 Z1820 44),(R u57 Z3014 57),Z4035⟩⟩,⟨⟨Z287,Z1222,Z2359,Z3469⟩,⟨Z577,(R Z1445 u124 124),Z2607,Z3833⟩,⟨Z803,Z1572,(R Z2830 u56 56),(R Z3967 u14 14)⟩,⟨Z1017,(R u101 Z1933 101),(R u121 Z3137 121),Z4057⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1265 121),Z2411,Z3550⟩,⟨Z644,Z1497,(R u60 Z2656 60),Z3883⟩,⟨Z882,Z1598,(R (R u120 Z2906 120) u128 128),(R Z3990 u106 106)⟩,⟨Z1076,(R Z2059 u100 100),(R (R Z3210 u122 122) u128 128),(R Z4085 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4091,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1105,(R u121 Z2102 121),Z3234⟩,⟨(R u71 Z365 71),(R u121 Z1276 121),Z2427,Z3570⟩,⟨Z688,Z1502,(R u60 Z2667 60),Z3899⟩,⟨Z895,Z1606,(R (R u120 Z2911 120) u128 128),Z3997⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4119,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1158 71),(R u60 (R u44 Z2226 44) 60),(R u60 Z3271 60)⟩,⟨Z456,Z1341,(R (R Z2487 u108 108) u128 128),Z3645⟩,⟨(R u71 Z733 71),Z1535,Z2753,Z3924⟩,⟨Z917,(R u101 (R u65 Z1698 65) 101),(R u121 Z2943 121),Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4152,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1199,(R u101 Z2307 101),Z3382⟩,⟨Z526,Z1422,(R Z2565 u58 58),Z3783⟩,⟨Z790,Z1555,(R u120 Z2793 120),(R Z3951 u106 106)⟩,⟨Z974,(R u37 (R Z1888 u5 5) 37),(R u121 Z3040 121),Z4042⟩⟩,⟨⟨(R u7 Z314 7),(R u120 Z1227 120),Z2375,Z3505⟩,⟨(R Z595 u108 108),Z1471,Z2641,Z3866⟩,⟨(R u65 Z843 65),Z1584,(R u120 Z2839 120),(R Z3973 u14 14)⟩,⟨Z1022,(R u101 Z1940 101),(R u121 Z3149 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4103 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1124,Z2124,Z3253⟩,⟨(R u71 Z369 71),Z1288,Z2435,Z3577⟩,⟨Z700,Z1509,(R u120 Z2686 120),Z3904⟩,⟨Z902,Z1634,(R u57 Z2923 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4132 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1167 71),(R u44 Z2234 44),Z3280⟩,⟨Z469,(R Z1364 u28 28),(R u57 Z2503 57),Z3666⟩,⟨(R u71 Z742 71),Z1539,Z2771,Z3936⟩,⟨Z947,Z1757,(R u60 (R u57 Z3000 57) 60),Z4026⟩⟩,⟨⟨⟨Z163,Z4167,Z163,Z163⟩,(R u120 Z1212 120),Z2325,Z3390⟩,⟨Z538,Z1428,(R Z2589 u122 122),Z3792⟩,⟨Z796,Z1562,Z2797,Z3955⟩,⟨(R Z994 u28 28),(R u101 Z1896 101),(R u57 Z3106 57),Z4048⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1242 57),(R Z2380 u106 106),Z3512⟩,⟨Z599,Z1485,Z2645,Z3875⟩,⟨Z859,Z1589,Z2850,Z3982⟩,⟨Z1054,(R u101 (R u71 Z1988 71) 101),(R Z3181 u58 58),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4107 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,Z2170,(R Z3260 u128 128)⟩,⟨(R u1 Z398 1),(R (R Z1314 u28 28) u58 58),Z2465,Z3593⟩,⟨Z704,Z1518,(R u37 Z2710 37),Z3909⟩,⟨Z906,(R Z1656 u128 128),(R u121 Z2935 121),(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2240 44) 60),Z3322⟩,⟨Z480,Z1384,(R u121 Z2525 121),Z3746⟩,⟨(R u71 Z749 71),Z1543,(R u120 Z2781 120),Z3941⟩,⟨Z958,Z1787,(R u57 Z3010 57),Z4032⟩⟩,⟨⟨Z184,Z1219,Z2346,Z3441⟩,⟨Z546,Z1437,(R Z2593 u122 122),Z3824⟩,⟨Z800,Z1568,Z2806,(R Z3963 u14 14)⟩,⟨Z1002,Z1905,(R u57 Z3118 57),(R Z4053 u100 100)⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1250 57),Z2388,Z3545⟩,⟨Z631,Z1494,Z2650,Z3880⟩,⟨Z877,Z1594,(R u120 Z2892 120),Z3986⟩,⟨(R Z1073 u69 69),(R u120 Z2051 120),(R (R Z3206 u122 122) u128 128),(R Z4079 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4113 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1139 7),(R Z2218 u108 108),(R u60 Z3265 60)⟩,⟨(R u65 Z424 65),(R Z1337 u122 122),(R Z2483 u108 108),Z3615⟩,⟨(R u7 Z714 7),Z1531,(R u101 Z2729 101),(R Z3916 u100 100)⟩,⟨Z910,(R u37 (R u1 Z1672 1) 37),(R u121 Z2939 121),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4145,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1184,(R u37 Z2278 37),Z3335⟩,⟨Z515,Z1391,Z2541,Z3775⟩,⟨(R Z780 u14 14),Z1550,Z2788,Z3945⟩,⟨Z968,Z1822,(R u121 Z3036 121),Z4037⟩⟩,⟨⟨Z290,(R u120 Z1223 120),Z2365,Z3472⟩,⟨Z578,(R Z1446 u124 124),Z2615,Z3835⟩,⟨Z804,Z1580,(R u120 Z2833 120),(R (R Z3968 u14 14) u100 100)⟩,⟨Z1018,(R u101 Z1936 101),(R u121 Z3138 121),Z4058⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1268 121),Z2414,Z3563⟩,⟨(R Z647 u69 69),Z1498,Z2657,Z3886⟩,⟨Z887,Z1600,(R (R u120 Z2907 120) u128 128),Z3991⟩,⟨Z1077,Z2064,Z3211,(R Z4086 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1113,(R u121 Z2106 121),Z3235⟩,⟨(R u71 Z366 71),(R u121 Z1277 121),Z2430,Z3572⟩,⟨Z697,Z1504,(R u120 Z2674 120),Z3900⟩,⟨Z897,(R Z1628 u28 28),(R u57 Z2919 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4121,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1161 71),(R u60 (R u44 Z2229 44) 60),Z3274⟩,⟨Z460,Z1352,Z2488,Z3661⟩,⟨(R u71 Z736 71),Z1536,Z2758,Z3925⟩,⟨Z926,(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4156,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1205 u56 56),(R u101 Z2310 101),Z3384⟩,⟨Z529,Z1423,(R Z2566 u58 58),Z3784⟩,⟨Z791,Z1556,(R u120 Z2794 120),Z3952⟩,⟨Z977,(R u101 Z1890 101),(R u121 Z3041 121),Z4043⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1228 120),(R Z2376 u106 106),Z3506⟩,⟨(R Z596 u108 108),Z1474,Z2642,Z3868⟩,⟨(R u65 Z845 65),Z1585,(R u120 Z2841 120),(R Z3978 u14 14)⟩,⟨Z1023,(R u37 (R u7 Z1971 7) 37),(R u121 Z3150 121),(R Z4070 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4104 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1125,(R u44 Z2128 44),Z3257⟩,⟨(R u71 Z370 71),(R (R Z1310 u28 28) u58 58),(R u44 Z2436 44),Z3579⟩,⟨Z701,Z1511,(R (R Z2697 u100 100) u124 124),Z3905⟩,⟨Z903,Z1653,(R u57 Z2925 57),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4133 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2235 44) 60),(R u60 Z3283 60)⟩,⟨Z472,(R Z1365 u28 28),(R u121 Z2516 121),Z3670⟩,⟨(R u71 Z745 71),Z1540,Z2773,Z3938⟩,⟨Z948,(R (R Z1760 u100 100) u106 106),(R u60 (R u57 Z3001 57) 60),Z4027⟩⟩,⟨⟨Z178,Z1213,Z2329,Z3412⟩,⟨Z540,Z1431,Z2590,Z3810⟩,⟨Z797,Z1563,Z2798,Z3958⟩,⟨Z997,(R u101 Z1898 101),(R u57 Z3110 57),Z4049⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1244 57),(R Z2381 u106 106),Z3515⟩,⟨(R (R Z621 u5 5) u14 14),Z1487,Z2646,Z3876⟩,⟨Z864,Z1590,Z2858,Z3983⟩,⟨Z1058,(R u101 (R u71 Z1997 71) 101),(R Z3183 u58 58),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4108 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1132 7),(R u44 Z2174 44),(R Z3261 u128 128)⟩,⟨(R u1 Z402 1),Z1317,Z2470,Z3596⟩,⟨(R u7 Z707 7),Z1527,(R u37 Z2712 37),Z3910⟩,⟨Z907,(R Z1657 u128 128),(R u121 Z2936 121),Z4009⟩⟩,⟨⟨⟨Z87,(R Z4139 u106 106),Z87,Z87⟩,(R u71 Z1175 71),(R u60 (R u44 Z2242 44) 60),Z3324⟩,⟨Z483,Z1388,(R u121 Z2529 121),Z3752⟩,⟨(R u71 Z751 71),Z1544,(R u120 Z2783 120),Z3942⟩,⟨Z961,(R Z1813 u100 100),(R u57 Z3012 57),Z4033⟩⟩,⟨⟨(R Z190 u100 100),Z1220,(R Z2351 u14 14),Z3443⟩,⟨(R u44 Z553 44),(R Z1442 u124 124),Z2594,Z3825⟩,⟨Z801,Z1569,Z2817,(R Z3964 u14 14)⟩,⟨Z1005,(R u37 Z1913 37),(R u121 Z3132 121),Z4055⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1251 57),Z2404,Z3547⟩,⟨Z632,Z1495,Z2651,Z3881⟩,⟨Z879,Z1595,(R u120 Z2895 120),(R Z3987 u100 100)⟩,⟨(R Z1074 u69 69),(R u120 Z2053 120),(R (R Z3207 u122 122) u128 128),(R Z4080 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4114 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1145 7),(R Z2219 u108 108),Z3267⟩,⟨Z436,(R Z1338 u122 122),(R (R Z2484 u108 108) u128 128),Z3616⟩,⟨(R u7 Z716 7),Z1532,(R u101 Z2736 101),Z3920⟩,⟨Z911,(R u37 (R u1 Z1677 1) 37),(R u121 Z2940 121),Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4147,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1187,(R u37 Z2285 37),Z3339⟩,⟨Z522,Z1392,Z2542,Z3776⟩,⟨Z785,Z1551,(R u120 Z2790 120),Z3947⟩,⟨Z969,(R u44 Z1827 44),(R u121 Z3037 121),(R Z4038 u100 100)⟩⟩,⟨⟨Z291,(R u120 Z1224 120),Z2369,Z3473⟩,⟨Z580,Z1447,Z2616,Z3841⟩,⟨(R u1 Z814 1),Z1581,(R u120 Z2834 120),(R Z3970 u14 14)⟩,⟨Z1019,(R u101 Z1937 101),(R u121 Z3142 121),Z4063⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1270 121),Z2415,Z3564⟩,⟨(R Z651 u69 69),Z1499,(R u60 Z2661 60),Z3895⟩,⟨Z891,Z1603,(R u120 Z2908 120),Z3992⟩,⟨Z1080,(R u57 Z2067 57),Z3220,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1121,(R u44 Z2118 44),Z3236⟩,⟨(R u71 Z367 71),(R u121 Z1279 121),Z2432,Z3574⟩,⟨Z698,Z1505,Z2677,Z3901⟩,⟨Z899,(R Z1629 u28 28),(R u57 Z2920 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1163 71),(R u60 (R u44 Z2231 44) 60),(R u60 Z3276 60)⟩,⟨(R Z462 u14 14),(R Z1362 u28 28),(R u57 Z2490 57),Z3663⟩,⟨(R u71 Z739 71),Z1537,Z2762,Z3926⟩,⟨Z940,(R u101 (R u65 Z1704 65) 101),(R (R u121 Z2945 121) u122 122),Z4024⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,Z1209,(R u101 Z2311 101),Z3385⟩,⟨Z531,Z1425,(R Z2567 u58 58),Z3786⟩,⟨Z794,Z1557,(R u120 Z2795 120),Z3953⟩,⟨(R Z991 u28 28),(R u101 Z1891 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188),Z4044⟩⟩,⟨⟨(R u71 Z320 71),Z1235,(R Z2377 u106 106),Z3508⟩,⟨(R Z597 u108 108),Z1478,Z2643,Z3873⟩,⟨(R u65 Z847 65),Z1586,Z2843,Z3980⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),Z3158,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4105 u100 100) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,(R u44 Z2130 44),(R Z3258 u128 128)⟩,⟨Z386,(R (R Z1311 u28 28) u58 58),(R u44 Z2448 44),Z3589⟩,⟨Z702,Z1513,(R u37 Z2703 37),Z3906⟩,⟨Z904,(R Z1654 u128 128),(R u57 Z2927 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4134 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1171 71),(R u60 (R u44 Z2237 44) 60),Z3317⟩,⟨Z477,(R Z1366 u28 28),(R u121 Z2519 121),Z3699⟩,⟨(R u71 Z746 71),Z1541,(R Z2776 u56 56),(R Z3939 u14 14)⟩,⟨Z950,Z1765,(R u60 (R u57 Z3002 57) 60),Z4028⟩⟩,⟨⟨Z179,(R u120 Z1215 120),Z2335,Z3422⟩,⟨Z541,Z1432,(R Z2591 u122 122),Z3820⟩,⟨Z798,Z1564,Z2799,(R Z3960 u14 14)⟩,⟨Z999,(R u101 Z1901 101),(R u57 Z3111 57),Z4050⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1245 57),Z2382,Z3519⟩,⟨Z626,Z1489,Z2647,Z3877⟩,⟨Z869,Z1591,(R u120 Z2888 120),Z3984⟩,⟨Z1064,(R u101 (R u71 Z1999 71) 101),(R Z3184 u58 58),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4109 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1135 7),(R u44 Z2177 44),(R Z3262 u128 128)⟩,⟨(R u65 Z415 65),Z1331,Z2476,Z3613⟩,⟨(R u7 Z710 7),Z1528,(R u37 Z2714 37),Z3914⟩,⟨Z908,(R Z1658 u128 128),(R u121 Z2937 121),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4140,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1177,(R u60 (R u44 Z2243 44) 60),Z3328⟩,⟨(R Z491 u106 106),Z1389,(R u121 Z2532 121),Z3755⟩,⟨Z754,Z1545,Z2784,Z3943⟩,⟨Z964,(R Z1814 u100 100),(R u57 Z3013 57),Z4034⟩⟩,⟨⟨Z284,(R u120 Z1221 120),Z2358,Z3449⟩,⟨Z573,(R Z1444 u124 124),Z2601,Z3830⟩,⟨Z802,Z1571,(R Z2829 u56 56),(R Z3965 u14 14)⟩,⟨Z1008,(R u101 Z1932 101),(R u121 Z3136 121),(R Z4056 u106 106)⟩⟩,⟨⟨Z334,(R u57 Z1254 57),Z2409,Z3548⟩,⟨Z635,Z1496,(R u60 Z2655 60),Z3882⟩,⟨Z881,Z1597,(R u120 Z2904 120),Z3989⟩,⟨(R Z1075 u69 69),(R u120 Z2057 120),(R Z3209 u122 122),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4115 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1148 7),(R Z2220 u108 108),Z3268⟩,⟨Z440,(R Z1339 u122 122),(R Z2485 u128 128),Z3619⟩,⟨(R u7 Z720 7),Z1533,(R u101 Z2742 101),(R Z3921 u106 106)⟩,⟨Z913,(R u37 (R u1 Z1678 1) 37),(R u121 Z2941 121),Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4148,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,(R u37 Z2291 37),Z3341⟩,⟨Z523,Z1393,Z2545,Z3778⟩,⟨Z787,Z1553,(R u120 Z2791 120),(R Z3948 u100 100)⟩,⟨Z970,(R u44 Z1833 44),(R u121 Z3038 121),Z4040⟩⟩,⟨⟨Z293,Z1225,Z2370,Z3488⟩,⟨Z593,Z1469,Z2618,Z3854⟩,⟨(R u1 Z823 1),Z1582,(R u120 Z2836 120),(R (R Z3971 u14 14) u106 106)⟩,⟨Z1020,(R u101 Z1938 101),(R u121 Z3143 121),Z4066⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1271 121),Z2418,Z3566⟩,⟨Z682,Z1500,(R u60 Z2662 60),Z3896⟩,⟨Z892,Z1604,(R (R u120 Z2909 120) u128 128),Z3993⟩,⟨Z1083,(R u57 Z2074 57),Z3232,Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
