import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2446757 : Store4 := (node (node (node (node (node (lf 286727) (lf 2072763) (lf 1013431976714698912) (lf 3522861)) (node (lf 46731190509587) (lf 48933166964805) (lf 128108608659657) (lf 3359079)) (node (lf 29140078338083) (lf 132505178579145) (lf 110621361574202983892762670) (lf 15435874328)) (node (lf 3288719399) (lf 14967070931) (lf 16846250171) (lf 116560715481146))) (node (node (lf 11074183301) (lf 1432179320012783646) (lf 1876069) (lf 3178821)) (node (lf 5972959257) (lf 8560262142083443769480) (lf 15906726059) (lf 3391859)) (node (lf 99517145063557) (lf 1794259) (lf 13577312604388730732592) (lf 126454307012636)) (node (lf 62125695688749) (lf 68725718556701) (lf 14093884496544902529086) (lf 16107724912))) (node (node (lf 92368641532036) (lf 1630403) (lf 108203214782563847118798886) (lf 3293515)) (node (lf 10478164982626875768844) (lf 1053962173398220994) (lf 62129722466349) (lf 3506557)) (node (lf 11745419427) (lf 990909030104334484) (lf 811091) (lf 131952670539816)) (node (lf 11879653521) (lf 139103053717661) (lf 3326211) (lf 15034081376))) (node (node (lf 1187857) (lf 125907571875973) (lf 7584161895) (lf 3178845)) (node (lf 10625756950164884619280) (lf 778319) (lf 139104127590605) (lf 16107044871)) (node (lf 32438747504683) (lf 53332287234073) (lf 2056315) (lf 102266661453876)) (node (lf 99517749035156) (lf 1144037465621479630) (lf 3408153) (lf 139652204838996)))) (node (node (node (lf 1597603) (lf 1482909) (lf 6913040483) (lf 3391797)) (node (lf 46731190542357) (lf 57729796874249) (lf 128108608430249) (lf 3506535)) (node (lf 55528894341157) (lf 132506252353737) (lf 132507192058031) (lf 92369446043676)) (node (lf 4228243495) (lf 53332555817045) (lf 1711436586065690716) (lf 131953878499386))) (node (node (lf 73735) (lf 17114325167) (lf 13134568224772871192612) (lf 3211591)) (node (lf 32437539397651) (lf 745551) (lf 16846250155) (lf 3424633)) (node (lf 125906229502117) (lf 12544200349672429731908) (lf 1085498367919587536) (lf 94569274638376)) (node (lf 11215841098488869093392) (lf 139103322218715) (lf 140204578693311) (lf 13422420040))) (node (node (lf 24740957888517) (lf 55530505183301) (lf 131407277777063) (lf 3244369)) (node (lf 6375612447) (lf 6241755205) (lf 132507057873125) (lf 3408255)) (node (lf 1384489) (lf 1777863) (lf 2056419) (lf 102266124582956)) (node (lf 3959857203) (lf 9298167940976811278492) (lf 3514795) (lf 15436734566))) (node (node (lf 11879456909) (lf 125908377182341) (lf 7047274537) (lf 3342687)) (node (lf 123156108116112) (lf 1827023) (lf 8855504637150434525356) (lf 11274616856)) (node (lf 1053944579064430763) (lf 14564368585) (lf 8389615675) (lf 12080242740)) (node (lf 434201) (lf 12986944728738600517664) (lf 3195163) (lf 138553498501216)))) (node (node (node (lf 4630618117) (lf 2072733) (lf 6913024035) (lf 3522869)) (node (lf 99516339626117) (lf 99135754527527676485861384) (lf 132506789159081) (lf 3285391)) (node (lf 99517145063587) (lf 8265082710607389065360) (lf 140203773452463) (lf 10469531676)) (node (lf 12819243183) (lf 68725718605853) (lf 208915598770268) (lf 1597519))) (node (node (lf 40133852209157) (lf 1564849) (lf 128108474179749) (lf 3375433)) (node (lf 12483526811) (lf 1679555) (lf 62129722712109) (lf 3539321)) (node (lf 8412490009117514285188) (lf 12544200349672429617172) (lf 1085497268139327664) (lf 13087604776)) (node (lf 11879702697) (lf 123709890928845) (lf 140203706269886) (lf 125357748158536))) (node (node (lf 918828892453732493) (lf 55531042021381) (lf 1044962122311188646) (lf 3227987)) (node (lf 18144022470681) (lf 14027432133) (lf 130307900350637) (lf 10469212167)) (node (lf 89464347790445215167578120) (lf 1777753) (lf 1859763) (lf 13892943916)) (node (lf 12148170915) (lf 69825498701915) (lf 3211529) (lf 16913129596))) (node (node (lf 11879587985) (lf 8412670172895966150788) (lf 7047258185) (lf 3490145)) (node (lf 11208532131) (lf 62128917192781) (lf 1957999) (lf 548888)) (node (lf 59926403964965) (lf 1794139) (lf 8255135803) (lf 125356405981236)) (node (lf 11585104751532957909034) (lf 123710025179297) (lf 3277089) (lf 138553766936676)))) (node (node (node (lf 10000343173) (lf 1135009372759752860) (lf 15772475619) (lf 3391803)) (node (lf 98966516703364) (lf 8560262142083443769540) (lf 109412288176133265261609002) (lf 3441009)) (node (lf 125906229436579) (lf 5704933395) (lf 62129856946257) (lf 13892812828)) (node (lf 16040452263) (lf 53332555702301) (lf 139105000063196) (lf 15302418532))) (node (node (lf 92918464454789) (lf 581699) (lf 1062975421309026468) (lf 3162443)) (node (lf 51129505521691) (lf 1925327) (lf 62129722662989) (lf 3391869)) (node (lf 11342766243) (lf 121510330671253) (lf 974899) (lf 116559507521576)) (node (lf 97318390276241) (lf 123709890863261) (lf 3195139) (lf 139651399532616))) (node (node (lf 647215) (lf 125907840344261) (lf 62129454243941) (lf 3473749)) (node (lf 53328528777241) (lf 15906480325) (lf 132507057823917) (lf 14227767303)) (node (lf 1044928033423917192) (lf 5973385289) (lf 974951) (lf 126455380754476)) (node (lf 1482805) (lf 15101321435) (lf 3211535) (lf 125358553464916))) (node (node (lf 1812111379) (lf 15503794375) (lf 7584161833) (lf 3424613)) (node (lf 15235080355) (lf 101553310987325458780586000) (lf 62129856897071) (lf 1695768)) (node (lf 90673421184014633310388236) (lf 14967087323) (lf 16980598971) (lf 139650057355316)) (node (lf 9224227823600260169882) (lf 123709622460577) (lf 3309863) (lf 139653412798566))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550840493) (lf 1013431976446263456) (lf 3178801)) (node (lf 46732801122323) (lf 48933703852101) (lf 128108608659625) (lf 3408231)) (node (lf 55528357404707) (lf 114912724066449) (lf 132507192090855) (lf 16107044888)) (node (lf 4228259887) (lf 16846151899) (lf 16846119099) (lf 123157785346106))) (node (node (lf 13221666949) (lf 1564859) (lf 13134568226422340206660) (lf 3195205)) (node (lf 10330573015638421438472) (lf 8560262142083443753096) (lf 16040943843) (lf 3252619)) (node (lf 125906229469349) (lf 1744981) (lf 132507192107217) (lf 131951865233436)) (node (lf 26941055115281) (lf 68725718491165) (lf 14093884496544902398014) (lf 16912449603))) (node (node (lf 109960827576452) (lf 1728707) (lf 108203214755541699262988326) (lf 3342667)) (node (lf 14832378013) (lf 5436448837) (lf 68726792429613) (lf 3539325)) (node (lf 15503515811) (lf 990910679573102740) (lf 811059) (lf 138549740404776)) (node (lf 16174686377) (lf 9298167940976811344076) (lf 3350935) (lf 15301640271))) (node (node (lf 5435957261) (lf 125908377247941) (lf 62129454243913) (lf 3244383)) (node (lf 10805813393) (lf 909391) (lf 139104127590573) (lf 16912449543)) (node (lf 32438613270563) (lf 6510288921) (lf 8523849851) (lf 12080144436)) (node (lf 1564839) (lf 1843297) (lf 3473689) (lf 125359358771296)))) (node (node (node (lf 13020446852) (lf 2072757) (lf 7181475939) (lf 3424565)) (node (lf 29139004465157) (lf 99135754527527676485877828) (lf 132506789388489) (lf 3359083)) (node (lf 55528357404677) (lf 123709085524113) (lf 140203907735727) (lf 94568469331996)) (node (lf 7449468967) (lf 53332555816989) (lf 208915598884972) (lf 138550948364346))) (node (node (lf 319495) (lf 12819325103) (lf 13134568226422339960868) (lf 3227975)) (node (lf 50031738724379) (lf 876623) (lf 1941613) (lf 3449251)) (node (lf 125905692565637) (lf 12544200349672429731860) (lf 1085498367919587504) (lf 98967321215016)) (node (lf 11216124826914795094032) (lf 123709890977949) (lf 140204511707358) (lf 13893173320))) (node (node (lf 42334217805837) (lf 55531042054213) (lf 131407143526567) (lf 3260753)) (node (lf 6375596059) (lf 5167947789) (lf 139104396091627) (lf 3441023)) (node (lf 7046766631) (lf 1827027) (lf 2056403) (lf 13087637548)) (node (lf 3959840803) (lf 9298154428528259072156) (lf 3522821) (lf 16107044943))) (node (node (lf 10805715081) (lf 8412670172896167502018) (lf 7584161893) (lf 3375457)) (node (lf 1335331) (lf 1958095) (lf 9298240007368015970476) (lf 11543085080)) (node (lf 1053944579064422562) (lf 15101272265) (lf 8523833435) (lf 13893009460)) (node (lf 335897) (lf 12986944728738332016672) (lf 3277083) (lf 139653010145376)))) (node (node (node (lf 2483200005) (lf 12148121757) (lf 15504023779) (lf 3178809)) (node (lf 117108525670533) (lf 114912455614661) (lf 1049465172316979368) (lf 3309935)) (node (lf 125905424130211) (lf 8855446076609906966672) (lf 8855513644349823500462) (lf 13087506460)) (node (lf 16040468655) (lf 53332555767885) (lf 139105067180253) (lf 14228676692))) (node (node (lf 40133852274697) (lf 1564833) (lf 1062977070778040516) (lf 3408201)) (node (lf 14631010459) (lf 1794253) (lf 59930565189677) (lf 3187075)) (node (lf 8412526040113556504708) (lf 119311307530437) (lf 1007735) (lf 109962437656616)) (node (lf 132503030849705) (lf 139103322218709) (lf 1148555359906676926) (lf 126457259802696))) (node (node (lf 918828892453707908) (lf 97926090784102505085681668) (lf 1071984270166769830) (lf 3277139)) (node (lf 53328528793629) (lf 14832771277) (lf 139104127639725) (lf 11274616839)) (node (lf 128104447402149) (lf 53332287332425) (lf 1728691) (lf 116559775957036)) (node (lf 1532083) (lf 69825498701855) (lf 3227913) (lf 17046683727))) (node (node (lf 14027071633) (lf 1630279) (lf 7047258153) (lf 3514795)) (node (lf 12013838499) (lf 62128917192777) (lf 62129856929895) (lf 1597464)) (node (lf 59926672416805) (lf 6376104027) (lf 17114833147) (lf 126455917625396)) (node (lf 11585104751532957909018) (lf 123710025113761) (lf 3424547) (lf 139653278580836)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 15504007331) (lf 3277119)) (node (lf 116558702747780) (lf 7969930299079227113608) (lf 16040960235) (lf 3457393)) (node (lf 99517413531813) (lf 12470404363979179180050) (lf 13577312605488510992464) (lf 116558702215196)) (node (lf 16040583343) (lf 68725987057693) (lf 2089087) (lf 15435874371))) (node (node (lf 110510650499205) (lf 680003) (lf 1062977070777794724) (lf 3195211)) (node (lf 10477894764999764770828) (lf 1794243) (lf 62129722662957) (lf 3416479)) (node (lf 127004935774371) (lf 990910679573217476) (lf 1007715) (lf 123156577386536)) (node (lf 132503030833321) (lf 139103322218653) (lf 3227907) (lf 14227767375))) (node (node (lf 9961593105864873607174) (lf 112713432342661) (lf 7047274597) (lf 3490133)) (node (lf 53328528777233) (lf 15906611405) (lf 139104396091597) (lf 15033171975)) (node (lf 1044931881915957384) (lf 48933972287513) (lf 8523800679) (lf 131952938975276)) (node (lf 3557072917) (lf 140202833862875) (lf 3244303) (lf 126458065109076))) (node (node (lf 5570207763) (lf 1035941177416278210) (lf 62129453998121) (lf 3457381)) (node (lf 8338730055520019054755) (lf 101553901283135817486237712) (lf 69826572574767) (lf 14227767320)) (node (lf 11068532859376786243596) (lf 14832853203) (lf 17114816747) (lf 109963645616186)) (node (lf 1532085) (lf 1013431976714764496) (lf 3522857) (lf 138554572243056))))) (node (node (node (node (lf 1335429) (lf 12550840477) (lf 1013430876934635680) (lf 3326257)) (node (lf 15944596496389) (lf 57729796874309) (lf 132506789404873) (lf 3424615)) (node (lf 55528357437477) (lf 132506252353741) (lf 140203907735787) (lf 16912449560)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 9372081034554964132026) (lf 125356808634426))) (node (node (lf 13221798021) (lf 1564847) (lf 13134568226422340206628) (lf 3227973)) (node (lf 1269787) (lf 647245) (lf 16846282987) (lf 3375481)) (node (lf 125905424130181) (lf 46734814781461) (lf 132507057856721) (lf 138548935098396)) (node (lf 62125695672361) (lf 105181121517887267174711324) (lf 115457101795695841518534718) (lf 16913031292))) (node (node (lf 109962438189188) (lf 1859779) (lf 108203214782563847118569510) (lf 3457357)) (node (lf 14832345229) (lf 6241787981) (lf 59930162339885) (lf 3359103)) (node (lf 15503581351) (lf 14967054535) (lf 679987) (lf 139649252048936)) (node (lf 132503030800529) (lf 8265136760400524181660) (lf 3416479) (lf 15302516836))) (node (node (lf 5436088337) (lf 117111747289221) (lf 62129454243881) (lf 3277151)) (node (lf 15100813469) (lf 1712335) (lf 139104127393965) (lf 17046683655)) (node (lf 58827831877675) (lf 5973286937) (lf 8389615723) (lf 13087703092)) (node (lf 12752142502) (lf 53332690018385) (lf 3490073) (lf 126458870415456)))) (node (node (node (lf 1089541) (lf 1417373) (lf 6778806307) (lf 3473717)) (node (lf 46731190509573) (lf 99135164195684672269221896) (lf 132506789388457) (lf 3441003)) (node (lf 55528894275589) (lf 132505178546321) (lf 140203773485287) (lf 98966515908636)) (node (lf 7449600047) (lf 68725718605909) (lf 208915598884956) (lf 139650460008506))) (node (node (lf 581639) (lf 17114325179) (lf 130307766132963) (lf 3293511)) (node (lf 10404224882845128286226) (lf 12175328519692063703106) (lf 62129722712165) (lf 3473785)) (node (lf 125906229436549) (lf 12544182333624451366932) (lf 1085498367919390896) (lf 102265856147496)) (node (lf 97318524526761) (lf 139103053766869) (lf 140204511707326) (lf 116561655005256))) (node (node (lf 9887797112474236461060) (lf 55530236715013) (lf 1071984270166999238) (lf 3293521)) (node (lf 6375858207) (lf 7315628109) (lf 132507057873069) (lf 3506559)) (node (lf 7046766629) (lf 1827015) (lf 2056371) (lf 109962706092076)) (node (lf 3959840787) (lf 9298167940976408625308) (lf 3547567) (lf 16107823216))) (node (node (lf 11879456905) (lf 7822338331541218279556) (lf 62129454227529) (lf 3408225)) (node (lf 2617548835) (lf 1712209) (lf 9298226494919463764140) (lf 12080021528)) (node (lf 1417261) (lf 123709622493385) (lf 8523833403) (lf 116560312827956)) (node (lf 171527303921688) (lf 12986944727638820388896) (lf 3522845) (lf 126459138850916)))) (node (node (node (lf 4630683653) (lf 16980025517) (lf 15772459235) (lf 3227961)) (node (lf 117110136348821) (lf 119310502125765) (lf 1080992019110232232) (lf 3375473)) (node (lf 99517413499043) (lf 1728595) (lf 9372022478413690945710) (lf 109961632350236)) (node (lf 11745452199) (lf 68725987057749) (lf 16980599021) (lf 15033983072))) (node (node (lf 79790579942186610048679940) (lf 12752126112) (lf 1062977070778040484) (lf 3457353)) (node (lf 1286173) (lf 1925325) (lf 68726792478765) (lf 3219847)) (node (lf 1368103) (lf 121510330785989) (lf 974947) (lf 11274936360)) (node (lf 16174686383) (lf 123709890928797) (lf 3162371) (lf 131954818023496))) (node (node (lf 647185) (lf 97926681079912863791333380) (lf 1071983720075411622) (lf 3391829)) (node (lf 53328528793625) (lf 15906513101) (lf 139104396091621) (lf 12080021511)) (node (lf 792726454291169416) (lf 6510288981) (lf 137454121795762) (lf 123156845821996)) (node (lf 1466531) (lf 12913153249393756454942) (lf 3178765) (lf 17047347326))) (node (node (lf 14027202705) (lf 12027628456416746422278) (lf 57731139051561) (lf 3375461)) (node (lf 15235063971) (lf 53331750363153) (lf 69826572574827) (lf 13422362648)) (node (lf 59926403915789) (lf 6107586587) (lf 16980599019) (lf 131953475846196)) (node (lf 11585104751532957843482) (lf 123709890961569) (lf 3162407) (lf 131956831289446)))) (node (node (node (lf 13221568645) (lf 69823216705583) (lf 15772442787) (lf 3350935)) (node (lf 116560313417877) (lf 8560226109437932765320) (lf 15906726115) (lf 3482023)) (node (lf 95119098552453) (lf 1745107) (lf 13577312605488510992432) (lf 123155772080156)) (node (lf 1450033) (lf 68725718556749) (lf 69826438225983) (lf 15436636262))) (node (node (lf 110512261111941) (lf 811075) (lf 1892455) (lf 3244363)) (node (lf 10478164982626875818004) (lf 1925315) (lf 68727060930637) (lf 3441021)) (node (lf 11745435815) (lf 990910679573217428) (lf 1007699) (lf 125355600674856)) (node (lf 11879686289) (lf 139103053717709) (lf 3252619) (lf 14228774996))) (node (node (lf 1433745) (lf 125908377215173) (lf 57731273498697) (lf 3539285)) (node (lf 53328528744465) (lf 663631) (lf 139104396091565) (lf 15301640199)) (node (lf 1044931881915941000) (lf 5973385241) (lf 860249) (lf 138550008840236)) (node (lf 1387137825643986964) (lf 17114603743) (lf 3260687) (lf 131955623329876))) (node (node (lf 1220629) (lf 1646665) (lf 7047028777) (lf 3506533)) (node (lf 1351717) (lf 101553901350691461298487312) (lf 69826438324327) (lf 15033171992)) (node (lf 15906218149) (lf 16846135515) (lf 17114816731) (lf 12482895930)) (node (lf 1532077) (lf 8302034753247350751392) (lf 3309867) (lf 139654083887216))))) (node (node (node (node (lf 1597573) (lf 1482925) (lf 1859683) (lf 3375413)) (node (lf 29139004497941) (lf 48933703852041) (lf 132506789404841) (lf 3457383)) (node (lf 29140078338053) (lf 123709085556881) (lf 140203907735783) (lf 17046683672)) (node (lf 7449468971) (lf 1810525) (lf 2072701) (lf 126456320278586))) (node (node (lf 7231862348606289805445) (lf 2089151) (lf 13134550210374361710628) (lf 3293509)) (node (lf 32437673631771) (lf 745549) (lf 16040943787) (lf 3408249)) (node (lf 99517413499013) (lf 51132995510293) (lf 132507057660081) (lf 139648446742556)) (node (lf 62125695672337) (lf 123709890978005) (lf 140204578824415) (lf 17047249022))) (node (node (lf 24740957921293) (lf 1613893) (lf 128108608643239) (lf 3211601)) (node (lf 4228128799) (lf 5436448781) (lf 68726792233005) (lf 3383707)) (node (lf 1035923583082487970) (lf 1827033) (lf 13651140118577370775602) (lf 98967589650476)) (node (lf 16174686353) (lf 9298167940976811344028) (lf 3449251) (lf 15435874383))) (node (node (lf 5436219409) (lf 125907840311429) (lf 7047274569) (lf 3318163)) (node (lf 15100813457) (lf 1695943) (lf 9298240007368016167084) (lf 10469212184)) (node (lf 10994736881380318601250) (lf 15101272277) (lf 8389615707) (lf 109963242962996)) (node (lf 434217) (lf 12986944728738600517712) (lf 3522841) (lf 131956428636256)))) (node (node (node (lf 4630585349) (lf 2072749) (lf 7181492323) (lf 3506485)) (node (lf 46732801187861) (lf 99135754527527676485877768) (lf 128108474212521) (lf 3457387)) (node (lf 95119098552483) (lf 132506252353681) (lf 140203773485231) (lf 102265050841116)) (node (lf 11879702695) (lf 51133398294557) (lf 1711436586065690716) (lf 13423370312))) (node (node (lf 1122313) (lf 17114325167) (lf 125909316706469) (lf 3342663)) (node (lf 10404369013426501148690) (lf 1695949) (lf 68727060930667) (lf 3506553)) (node (lf 6641602578041397330052) (lf 12544200348022960848916) (lf 1085498367650955440) (lf 11274838056)) (node (lf 11879702701) (lf 121510733455517) (lf 140204511576254) (lf 123158724870216))) (node (node (lf 112709673787525) (lf 55531042086981) (lf 1071984270166999206) (lf 3342673)) (node (lf 1318945) (lf 100344827939109294114897932) (lf 139104127639781) (lf 196615)) (node (lf 7046832169) (lf 122060287918278) (lf 1859795) (lf 11543371820)) (node (lf 1482931) (lf 1826911) (lf 3178761) (lf 16912449615))) (node (node (lf 14026940553) (lf 8412634141899923931268) (lf 62129454227497) (lf 3440993)) (node (lf 87650737709102135901454371) (lf 53331750395977) (lf 9298240007367613317292) (lf 12482723864)) (node (lf 26941055131685) (lf 123159866671304) (lf 8255266875) (lf 123157382692916)) (node (lf 11584834533905444192282) (lf 123710025212065) (lf 3178785) (lf 131956697071716)))) (node (node (node (lf 78582687194285503361908741) (lf 16980025501) (lf 15369789603) (lf 3359035)) (node (lf 117110136283269) (lf 114912455598217) (lf 1925227) (lf 3408241)) (node (lf 125905692565667) (lf 6107603027) (lf 1974385) (lf 10469629980)) (node (lf 16040452267) (lf 53332555767837) (lf 16980484317) (lf 15301640259))) (node (node (lf 79791760605864921497911300) (lf 565315) (lf 1044961022799544484) (lf 3490121)) (node (lf 18143888236565) (lf 1794255) (lf 68727060930661) (lf 3375485)) (node (lf 10846892702916925472774) (lf 119311307415701) (lf 974931) (lf 13892911144)) (node (lf 11879686313) (lf 139103322218701) (lf 3187075) (lf 138551887888456))) (node (node (lf 647199) (lf 117111747322053) (lf 1908841) (lf 3424597)) (node (lf 18143888220177) (lf 14832738501) (lf 132507057823949) (lf 13422362631)) (node (lf 1044931881915957412) (lf 53332287332377) (lf 1040503) (lf 125355869110316)) (node (lf 12550824099) (lf 12913288357382577569822) (lf 3162383) (lf 123159530176596))) (node (node (lf 7674638256168252833928) (lf 12027736546106338197510) (lf 7584161865) (lf 3391845)) (node (lf 11476983971) (lf 62128917192721) (lf 69826572574823) (lf 647192)) (node (lf 11068532859376786292772) (lf 104576584825608357357961242) (lf 16980599003) (lf 138550545711156)) (node (lf 11585104749883086422042) (lf 123709890896033) (lf 3227943) (lf 138553901154406)))) (node (node (node (lf 10000375941) (lf 69823216705567) (lf 8634112179769926238370) (lf 3547567)) (node (lf 2214797321) (lf 8560262138234951729288) (lf 16846266603) (lf 3359091)) (node (lf 125905692598437) (lf 14698586323) (lf 13577312605488242360368) (lf 125354795368476)) (node (lf 26941189365801) (lf 51132995575837) (lf 14093884496544902529118) (lf 16107044931))) (node (node (lf 110512261177481) (lf 1614019) (lf 108203214782563847118798918) (lf 3260747)) (node (lf 10478164980977407000588) (lf 1925339) (lf 68727060930605) (lf 3473789)) (node (lf 15503532199) (lf 972894631594852500) (lf 1007667) (lf 126455112319016)) (node (lf 16174686381) (lf 121510330736797) (lf 3285391) (lf 15033172047))) (node (node (lf 13825851536) (lf 117111478853765) (lf 57731273498665) (lf 3359067)) (node (lf 10625473221738958618640) (lf 647239) (lf 132507057627309) (lf 15435874311)) (node (lf 1400875) (lf 6510288969) (lf 206716105719896) (lf 139649520484396)) (node (lf 12148056213) (lf 17114587355) (lf 3326223) (lf 138552693194836))) (node (node (lf 15944596496403) (lf 44535120453701) (lf 132506789404901) (lf 3539301)) (node (lf 55528088969251) (lf 123709085556937) (lf 69826438291503) (lf 15301640216)) (node (lf 15906218125) (lf 14832853147) (lf 17114816699) (lf 13893058618)) (node (lf 1532061) (lf 1013431976714764448) (lf 3457325) (lf 139654889193596))))))
set_option maxRecDepth 524288 in
private def p2446757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f942b18066918f155c47945df818607a41f1827d070e12fc2c886b90d761a5c35b86c70d8a1c1c36786f70ac6079c3748067118e1c02033c55709ee11842cf85a10a36147406680670342016c2ef861d0cd2193c1ea82a705f1231e1b586f90de6122413c88cf12da248416084a3118d25b616b82d3053120e62788838865f122413c829f069e091c18a832e92d7089402f496792ce11f4233873e92d308fc120829892cf1ccc23487b28187030c404c1e90773079c37440c3818607a40b6858703b21bcc37c822712ce16bc2bf8809077208624b3c3ef046a21d60e0887492cb16c42d782eb0a9a12940f2813f0a25258e08486fe8c170ad430548e585d60b9429743c3844e08d2061c3c303ce161c19183c703d21ba40e18227018608d21e1c587064605b44a983c3070e253c1aa81e703d21c0c37484bf0b221ae435e86bb0d561a9c32b867910ee258437f88e508ae120c2af85590e012586235895f884a14d42af48e586aa2574194824711ca10ea4aec5370abe118423b8701129a1bd243bc6bd0d56195c1aa80fd0212255c37f84570876091c0ed83308cb7196c43b859092b71aa435386ab0d761af432a89598b1a14f419449578d7a1aac32b86b90d761a9c2af81db0a6e0caa4aac4c3097e1fba1e1c2b105760f0a4a9c2db09d60afc1e1495185e614824a7c1e90df90f362458432878f0f3415983c691b300f446c494d827e238a4a5c4131271252620984150a29251e0928434928b07144a1c03f02b525060e481dc927f158c2d145b58d6616d400146258d46189249ec46b0abd24ee35486ab0d31174e35185d29273141c226493789b6166249ac06b0032010a499c31d068124c62b4892f87361632321c643055924b618e892b86d20cf2494c3ad0709249e0f08553067d249633d842492470e54195492184f2233c22684190581247e29e832a923b092c480491b85e60a4248cc247095610e248bc58f122b22b419549138b1606f64248520835f06f40d7805e922319ec211490f81b20fb2442c5890cf7221433d490386c2240a2f2c8770bc9179e25b858a8b9b17342f345d98bb2016a476c57311da082c3bc490d881210fa40cc81903b9242e1b58404921304fc0f249078abe19dc45c490588fe10d2481c2f307d91d1648187448c7b18f4156490383d61c1a403c7a7100d2406204842291ff092c236842a91fb023c47dc39711ed23e62138541065923de1a9824b066123d610d81e491e715643fc48f1891e10d2477c483086923b62b988eb83d21c1a31fc4910a6116fe09c81e4832b0ab42df863e82d7152c12b8369067503de0ca80f702d523a61308436919b104c24188cc91cf23440928159086a10dc16c801d04d92396092886c91c7104c13c848108a12386241815691bf109429d858a8c730bc417b82ad009a18e435985d481670dfc059461b8bba1a4430d48dd88d612dc2af88db901a162a46cc12502b1235e038805e91ab098c19d48d388260974240843691a304941348436919f0f64190834e919b044c21a41b38366017a465c4c91193105421948c7827e1142462c507027e113a461c227089a23062a485ac917f141c43e48bd838e06d402f48bb80e2064c02f45b78b6e18e415648b98812109245bc2f70a4122d62b1858a916715b40f848b18a7214fc2d148af8332064c0ad48ad8d7a22ae3558656913706dc44d48a984ba10ca453c4f70a35229620b84348c7718ec15648a38ae616ba450c83503b9227e0ea800a913b09e43b9489b821e055244cc31d0679225e42286b690a708a402f468190a61a020ebc1d70015225620984329127135421a4891818212ac1c38598911f0b6416b8598911b15cc2cc45c58b8a222e353855e9113158c261858a910f15a42c645ff82f617fc2c548858d3a1afa441c25d086d2206204845b084d21fe2b9887d844e16b243dc819084d21e633d869d0cb121de33986c08323064402f480b836204f40ad45ed8b9a17b22ffc6bf0d3a17fa33bc80b0ced21d60d8805e90e7148421588718d2e21be35d867690db044c005486b84f21142434c39706aa0cc22f4c6b50bd1212e425865490cf0cc4432c8150d4d218e08d87568f271e4c00548618a9e0cea42fc6ab0cf121760e1852a90b71dc4245877490b3070c29748578642155242ac41d0aa9214e363869490a3016c15685d90d6a18ea199c54f066610da338c6730ce1213e1f4884d8d72212e35d866c9093209434b4847908a1a52342c6ab0d09211636386c490871a1435586ca90831aac354483f8826120c227483d888220ee40f86a490730f3c2cf4837863a155241ac5cd0c2120ce18e834e90630e842c6469f8d3e151a2e7c05b006e175c35985ce905f18bc2e1c05b0b86177a416c39b07d120ae071805e9053039c02f482789b204a421a45c98b92196a412c6bb0d71208e091881c904319d440fc6c70d01207624681c502ba01bc298481b818202f402480a9014e16f6001805b0b721ad42ec45bb800616f42dd48198c1a205e34e867a902b1aec32a481380060ab42dd86a30c79182e15f83ca8b8f171c30548118ad2162a407c30f038a14ba406c6b910171aec35346098d761822404c57b0afa0b02403c1110242002a402c487027e056a15ec2bd0015200e178839907d9200612e833a8feb1fd43f684610fdd1fd6235845b0fe9) (ReplayFast.packedGroup 6 0xb842cf49878ada0f4c4c347a58a42147417887a4932b15b410e84fb0b41264e256842b049e188a4c7c737131d2646105872a931f001c004865092a311ec4a8490b8612242a4c6c3cf131713dc2ad859e8c8b0be432285f8895b12b4205842493130c5c1c4832a930f087c2d143cd84b20f324c2c3df0b55260e12c848108651c4e00387128e63001c398498190de18ca4bfc67f084d25f627084cf0f231dac3c8497b820a10924bcc49b0a2521c6438851c92bb0d5c04483970655255e2b687a090e7069425d82f310e524a61258426905f082c37647a785ea0bbc3cc47a589ea188a3d0c55b09ee16823cec08904121c923ccc3d107a621420d1c1a3008e05ea3cac31906551e4600480070d0d1e3e17888508ecb09e4226854f069d1d2e004868a8e630024333471380121e4a2dec1610b791bce0d285208d8f0b7c41782768d77143422646b58d1e0d8c34546b38e0e0d943dc46ab8d461bf41b287ae8d470d8c1af86f48d4310542aa469d85b60b641a0469b807201da348c54b067d0b062bb892884f70b9c13d427785be09da13ac2df04e909de11c827684eb08e413a400980120b02003c0070581002e3d0800a8d1f1e54005468d8f4a002a345c6f300151a1e3b2800a8ce71e7400546678e26002a32fc7990015194e3d3800a8ca31cc4005464d8e96002a325c78f001518763c8800a85770aec00542418482002a121c24300150ac6158800a847f08fc0054245848a002a001c61d0005181630e8604855b199c15646278cce189a322c6670c9918b6333862c8c771a44325431b8d460c6a30ac6a30c2917de35185f68c571a8c31546238d6a18ea2dcc6b50b71187e35a862280b71acc02d45f58d6617d200bc61f002d17ee30f85fa8c03187c30040ef8d5603ba2a3c6bb0a8d186635d86188c6f19cc31b45d78d3a175a167c69d059d190634e869a8c6b1a7434345f38d3a18d22edc6c70bb50dde36383768a8f1a842a344998d1a12622edc68b0931175e347849886ef197c1bb431b8ca20c6a2e5c65306350b3e32282ce855b190415640ef8be603ba02dc5d700b517062ed805a802f172c00b40038b82000a33cc8e50cf118e616e863891cf001c47345cf8052173a4a2c491128924a618f89289173116c45c4137805604da18dc23b06350bee16e82fa84ab08dc12a450185c614021ebc2e107ad0f5617083d484a708dc1294037805200da01ac029006909de016827684eb00b413a42f985ba0be217ec2dd05f9252617589488c3708b430d48bb85d622ea46bc2e911ad09b611f826c86230b94188431385ca0c4a289c2eb0a250f8617483e084d708fc135426f847e09ba20fc245083d1456175851484f7090413d492189ee1aa620484408cab1aa435386ab0d761af432a889f923e1632414c1e90dcd203e13c844c8bbb177402d461b8afe16ca110c61b04411b160af88b28b7316e400146b98072055234fc47308f21fba30bc6ad102e10aa0c8c6c70c2d01c603881908c23105c07d43cb8a8610921e3c6c70d3d06be42286a480cf019c0d781d6865f0f3c1a741d783d21baa0d7c3230b0e08341e581af065e161c19183cb078e0e1c0eb859b03fa24840f481e70d861b9c37786f30dd2187c04781c90c22077407e8235105204f40aa815708ae255c1ac889f0de9075e404832f0b0e0c8c1e381d711d608d41f789650b5e04f432bc54d03c9075e197858706460f2c1e3823503ae23aa197c8090446089c10d858706460f2c1e3838712421adc35c86bd0d8e1aec35586c50d4e195c47585630aae168449f84f1079e25ac407895d06a20d641ae86f50dce1c0c01f808f09ee0cbc380495d8aae157c0f486e70e06023c235832b12ba1bfa407c0e7061e203c201845706a2157a4bbc50b0a5925d648a858c92e720342c44971844e1faa2f7c55908c2157a061c0c30651037e02d80df0bae1acc2f749698a1a16b24a9c80d0b1924861c388870f1a233e2b1858c87970abc15b83ca8c37186c02d45dd8d221772460c507118224e2457c35506ba1bf233cc9690cf109c611f827090db1214283852e8b8b02d41e543258a0a133429641d787de039c41488530a1616c2061c541064a109a033c1e90186019c0eb87070772238c37a83870ac616342ab86b90d761a9c2af845708ce11c40e186f30e021bfc09f880502ae006c43643ab85d60b9c229437f8b8a1ae20ebc8cf03ae0e1c35486ab0d7a16342b1870683af05b4383892107720c241c385630b1a1adc36386c50df21bcc2c381d90922070c297867909e20eac1be837f0b42086c11a88290432065c45781f9007a075a490c6f90de60c8c2c386fd06aa079c2af86e908ae254c0e183c700be038c4a2830d03c624824b7c96b03c9254e112889f10152486062889f101601dc02f489f807e00f402f889f11e704f40f246798a5e14c416d849b0581019e0f48703018607a41c380670cf2238e1ac86f48cf319e4467c5570e0d19e625f85910d721aec353855f08ee1bd22efc21b09e21682033c1e90bbe019c1aa86fc80cf07a42ef86fd070e07a406185df0b0e0c8c033816d12a619e243bc37b06f20d3a33cc1e7097e164435c86bb0d4e1af435586790dd221dc4b087bf827e238c37f406784fa12fc2c886b90d761a9c34b86b70d8e1b14463806706aa157c230870080cf12fc36d87bf0fd6)) (q (ReplayFast.packedGroup 6 0x2abe1078746955b0794555c553069d2aa608484bb14c92a9e0e0803902b92a9604488fa912f225c4ab487990f223fa551c41b0276113a2edc1650bb52a86090868e92531174204892885eb0bd41f54a9f849209344094a9d8ac6167a54dc53114c214ba54cc57f045a16b224cc4f302ca126200ec01d02a92a5e08881210d19206625d81091032299254ac58f0d7a22ac42f814e952704240ee4a918a66162a547c0970d151a06340851a951b2a342a981e0951b044409082429517078c2d94959902a20944ac4a89867e0cf412383871432108a543c33f067a0b5c137436185e60d845104a85822204840054a2181b20e6c51083ec950704f411781e494cf12dc4898a669503055c00d815a94ff128c2aa45bf83aa16fa53ec03d04c20a7253dc4bf116929e60e0896a94ef07940ad803f12d520e613c880f10720d3a53ac03d024a0572539c11102421a2a538c4b713c5196e04483a10cb60caa537c089074225d2536c279053d29ae17683e69057089c0f28235027a20aa534c2290a1616b2533c4b714cb102422c84249243156c4904a6385d60ba42d545e58bca028a530c49b0a29297e20484590881297601f815c94b7225c49f43cb87960772138c01d04e129660ea824094af055c036815894ab023c04386fa94a70e6c427492f8ac624ba528c413024a044c12084508e631c64398484b90960f9a51ec4891479215e2be8856949f001c04c491f923e1622526c32d0a82108a525c38b07a20fa2524c2f307cd1c462058710948f07a43774925924a2222522c38b07a20f9a310c50510f916d62da862104a519de33b8424830306140c08440948711fc44a4a418a0610644074a3f8386055a51ec27908a5252e23f894a94770bb42974a39912e16822b2c565096a162a51bc74909861e122f1c8170bc526062118981051528d603e89fc946706940dec1bd0b2128c629d8588945f079427889ac945b091c1a04a2b89f613d4428484f909e1632514c845127d289e00c802102b128961798463114d20b606c882c944721142cf4a21909a164250fc589109a0f9a50ec4590ab613dc486492188b2248250dc5350a7625ce4b9855e943319ec2c84a178536091c2114a1589ee278a45dc529117614c2501c2f307d517565018432809b016c2ea804c9097212c1944a13851610fc508c81f0c61283e18e833a941b1e643638a0b84920a2a504c4190aa9281e1d6833c940b15ac2cf478f85ee1e3a214c5410851064e298852903262522501c02504d91a06340843e940309a4010843a93ff0da440049fd81fa034208bc11702560af24fcc1e1124e07444fc49fb88261142449c48d112527e6134823e922b02241d08915106127de09184368b7314dc18c84430b7218a413a41b3838a06ca4fac1cf03c927ce19d833d13e3008c13749d38966274a4f7c1d5047d1746129861f0ba127ae12e89eb086d27b61ee883293d7153c19f49e984121c3a4f3c54b069d211e2cf88470a35143e28785ac93c722d44d5c8490a3926a641384c31227205c35f858a9217162c424851a90d302241d089e31061209e261897a829f108c2a08328829b12fc0d2891282971c34106874681df1c84048867281a3073c0f0408d814e034405e40699352063c4dc806908f211f44c881eb0dea1c0c10486e7011a242c37e408d90621af445586c30c021adc42283a108f21c0c23986ff08ae11a43808413104e1bac23e86f50dee1b3c378856906aa26ac3838557130e052c0a6814f13ce27a425584c7096a10cc31e824710d20ca404685450a8202042dd816301dd27a62b481770bfe068c0b08165009621424f3c0ab0191279604483a11062091c4f1c6bd11560cc24f0c4f10b3d01a603489a893bf0c6419649d3881625ea034c069031f07ac4d94069932207ac37d86f900d20d441ac88af080a1bd4185805f039e25ac0f2818f046901a637d80690e06274c35388251062082437349d38df2157c2ab89df0e0d01a62b48069097e2752034c6f90b161af4455885f1082157c2f785350a6e155c3808707039e089c0f28209046a050c0a286e70d16017c1d0806900da245c194807d048e274c01349df917a0f0a2a3c1cb081a151a418c56910612776205842293b714142bd85aa93270b8c16f84070826264c3e347118c7a10342dd46d18da21c4442849d98c7a18ac13a49d78836050c22749d5840e1baa4e9c0fd025a109437f49d186ca1eb24e7c209040e1c2a094c12d0252046432649cd85ba0b841f349cb85ba0b8c28d40ff881a03fa4e0c7c30f2e1b744284991938226424e4c1190ca12646374874303d226424e3c4f3087d271620b82449387105c21c49c1936a26fe0f587049327156421f44b9895a264c25c8622937b073c11381e493771f4400480070d1926e60f586fa936f0f3c2d147138f7a1c4a4dac1eb13691d2e2bb85750df2001c3a549b583ce20ba4d9c8090dd9139626a859889bb137427289b18f9a0024003800a935f1dd426a8770935b04d422049ab8a0e203a07fc0ff084926a60f586ee934f02d404d474b8df215d42bb874a8f4b14843d282f70bb10b1616282c30661269612182450aa9268e16e82e107d52686178839307cd267e18b80ab071e26641bb499d93320f524cdc23b046e0cb24ccc31706e60caa064c31707120f441bb40c7818e03242d1499785c6) (q (ReplayFast.packedGroup 6 0x298e00380090d1d293e23e84730f6127fe003812e93e309a413189cf801208fa4bdc009000e19ca4b5c50d10f923fe20b8554918709e428384851185239612f823e914f15fc45348bd8012192a453c1d30aa921d623e84790f69214e3f1891d0fc920ae283844e8fab15f44c747d1895203ea3e6c31d13fd080e10188fe81db080c07647c98406229a3e2c203149d1f06101882a8367080c0d940078406001a004c20300111ef6101896a80e3080c03847ab8406214a3b5c2031179017e101805e8e6f00f412d8a6c8883110447042eb89060baa38cc33b00460cf237cc20310e9175e19d833d111e27c21d5c81708450bae209844103020562174c06f00ea056a172c53505c90b9e237842485cb12ec237897a8573008c4f742b787820eb41de873084071be40f482030ed50abe27a85d68407080c10587d084070abc55b876b04120adc37c835d0e6e2adc3b583230aae158c10187190742073c46e88cf0f8a1af4091884103c2157c172809a856f1ef417387c5056e0bac10142b7863a166c2c38737056e0ae409181fb0b0a073c2aa81e1082e025c12242e7863a155c10182e705d211ac3d5876b07561af44208aaf0abd1eae10181d905d70bac37c80d50f811cde55a87368ea3048c06842e588ae2ad439b820305ce0b944e78a270f5604fc23187c889b312fc2c544d3823204b412144cd849612dc19488ad0b110bae17382e906ce20ca101c2030f9a0b941758ab50e6e070c29643ab840e22243a84203956a080a157c2e905d61dfc3ea42038f9a0abc15b84d3099a1cdc10184d90f8a12ac1d587c908b615640dd82e505d614bc47284910f56162c35e88411575080e3e682af056e134c26687370956080c55c48e58ac2158c531477f844e16c2101c8e50d4e209410188110efd23960dd82eb05ca14bc24887ab08ae239455dc2e705d2157c1a8835910661ef2472c55911c90abe157873691cb04fc3e442af8f9a2aec15c82af11ca13b255ec48d024628fa55dc20b1571298e53187d48757121c1d548e5891a070c4724ab98ed62ade0f486f8956b07ac37c48ff8456017a34cc8ff08da217c34c82f30a35299634f87408c7318e453245c78c1a171c40b86bd11bd2abe1a8834e865f207c4228a1d131609cc1974a9f8b02155254ac7750f421dca53ec25f01260cfa438c025047d18e627b887082f318e40bc447b849611ea53cc52f05aa14aa53bc45b0abd29d61ca835512e5297e10d893e94a3092c1ac8a4c8bff130c08285fe831b168c0c6859e948715242d74a418986092c54a4a2b899210d24ecc9a5057a0aec2c245b98c6e0a2a266c4df099a26ea277c3ad0b3108ee11d85b888f7041423d42f784720bda273c4e7056a13ba2dcc5410b7121ce531805e88f711ec439499f846e2a7a3d3c2e10f4d239e1718a2a8f1f0b743c745718ae2267a3ccc2e10f310bde17082f68b6b08dc2da46d18e2e1b420c0c18111cd11062418a50837306e4220491d88ba24724e7c48f14f9271e2478a74920b104c48240c98ad603224c1c41313050f3626b83cc8d8f00b4363496f83d62ad24a6c4851481137626a8a428297273c0a544d389a6137235dc4190d75251e18b8319000618bc3218275138d236603780409193097419f48a7874e0ec4004410d849a0434213486b8812117421240d583d2035235cc13f13f518b60e08a5c8bf3070435c432d84960cb20c1c2230305110608e86b88307074c0f240ed90ea110206ac1eb156a03543b380ed03062abc3b84441827e1224464886a85ef0f444ec41838956229c2ab8363091e25343b984610bf217bc09a81390d4a207c2208407128e1a1a076c767114e155c1b186d50ec61da40768771129a1dcc23085ef0d4a1ab440f88450c8217e428d851d026a0bc417b84410a76103c2cf85a103061e622fcc181091e1dac34385bf0226295c4b54181891e2362076c767114e155c3b5846b0abe1ab4320851d033a03b43b9813f091229dc54081d50d0d03b623585570abe1ab4320851d0d4e21bc352881f0812297c21f88b9030203b409b85f90c5a09d2464c551027e122453b48a78ed613dc46487730aa204fc24488a6919313c427b8773027e122422748a783ca29e453b42cd891e10ca164c4bb0342147206ec25d091e232206ac36303d62ad416480d501b2027c06e870d059a229c1088777097e052a453c47705e6229c34c88cd908217ba166c6d503fe1d8423b82f30aae157c35286af108a18dc4ca86c7051d0b2623b855706c61b543b18769059a23343b8855f155e25bc13982c8955f12dc25d8a0d955e1dda466c77304fa23342558a0c919b04fc2418413119a239c3434a0d88ee155c1b186d50ec61da44b782730abe0b2617986af0d5a18dc3388641051e0a2c1f683eb0a3600cc16483d107a628aa4b7c773027e11dc17985570ed61b543b1876913f61dc42af86af0d5a18dc338864107d6146c1e984f109ea13ec22a8a0d0aa201844b742cd88ee0bcc2f784f70aae1a9435786ad108a19c432083ed07d6229c28f82cd07a20f4c55b8777097e0e6c0a54ab78daa1d8c3b48201041e1d843a38995034e12c442849fb890627ea55ac1e90e5506c6405813d03622ad400d8156956b0174021880a82b3295c021815895632ac43bb422b83a604f411581e49567024c34349ad935a0792558c2110e19) (ReplayFast.packedGroup 6 0x3ec10d86c496970c7438081cf03c20cfc4388111169307ac39f4b4788ae220c4b348b1843e22c25a2c57d0af625ea46fc82510de041446f4b43896e11b42114b4194361092477c41311dd0abe2b68165055d2cfe0928aa6967b121c35d890895c30e6c598488584d204b457084388b7b221422f40a78ada07cc45980a7015216f223ac475110b130c4424a7f8af629fc2d649cf84be273a287c57b0a1d128620e84a101f52cee0048007167308fc121833a966f13140bd82cb08552cd61d085890d8202242e483309537141c54c49df8916277a036c06d053921ee036805d061a2a6a2c0c87b03b90a3e2c0828e922324442c44b33897e2ada598c4bf0b2118963128648913f2054412889e965f0c342974b2d863a15540e88b0091330d4444c40cb843e07cc06585a2965724ec2af4b29841626ca263c35106b2131c37d417382e6147a568c3ad15a12c9e10e81f1030e168240dc0210131067e06c839b098615a42c786c30bda18040d1881b02c2067c0bb4b2585660afc2764b2387660cea590c36305e92ab640f8845124228743d0898b026a09cc10d83cf155911d623a882696230e6c56a48c5890e231246fc4c311bd03d601280f4901b157c4068a369273115c5048947000e00245608549048211ac49c8b10946f16342c88569146d2c7e4698119025a0902504c57b14112c76091848d02b9254e4a985ee81e703c407981e4927b0d7449e4b1b827e24242a8845096331d9c25b8360960727c45814453827e114a58bc11302ad27b616d84ea90d715cc2724547821221aa193c36713d908f61c98389064e08f212ac54704a92c5608882bc85cf162429d82e6934b2694051463f861a18fa589c05f0f5614442d6488f864202c41c244a7911e138444a4197894e065c289432b862e0caa588c57b0afa001c566800a8c77048406845eb8c7617aa4cbc9970ac61f3a11ec23d084d058e0e58163116517562ea8434961f12442974b0d84ba123c091843713d6152420b869896171c6419d89cf84ae273a020c25d053e0a640378041003600644f54b098a9e106c5804afb8ac6179a458c56d014e0f4c45881f2898f152c2ba857715f512d626384b50c852c1e1c6831712e92c1608489249607135c2194583812e1a3a147c58313e100b609a8920805300b4014828e96030cec38c823e95ff025c0054afd8e320262492c4c3124928ae20a8a2a95f727c419d4af981261a2a57bc46708b61ec2015c02d0056110a4d2c6630ba600da4a3c00700122692042c3230135005e04280168633069418c40c386a6030a24cc4b109311c4629b8946802f093400b423d847a1c4224cc56f093101a60a4806895cb0f8c5724a638766298a57ac4790dd11efe23b87010f7e1bd2579c4ab0a5122f600388bc95e315d42bb8730846f08dc11e84228633119418c4aef83be2bb24bfc52f0a62132c28a40178092042c018801712fd2bb624881b314ba04f40ab4a5d892206cc52e805e94e304f402f49c98272055a0acca2702b103d607a8244835f1e840d785ee8cf70d642af4239847208f421f464d807a1a2a31cc4f708b229c21bac4bf14290c6608284bb0c71049e44484c30cf622e208dc123139102be1ba8319015d045608a811b0222048432641158e52049c08a48a582322292048c0910e49045608a8650812302443464aeb8032026a13bc28d0522119c13b426d89ca09b426e40bb808e02ea334c66907a92ba62658ace95cf15ac1e885a295cb0d8c45786fa89a7134c19f4ae38c6e0a3a570c55103c1281e18f8a0693f7078409189fa93bf105c441442990be22ac2148328921b116c48640838106277a56fc3ad13e11e56041879494c70eb453143ab8cb214ec1d549c9825a2722543ca87004a0cfa2f9c5f30d592b761f48adb9576157a41dc83b0abd2b660af80fa88bf102422f882695af0974245829895ab0dfc2c64ad3827a0552550c11115412b2e22d837e958b04440908792957719c435748f789b61e4217ac4730abd036e06d82f484db0b5c13640c3849621bc40a80c311ed09b626e84d504da009448249fb83c2048454349d188362aea34cc0971349169e0f485590e022b2c2d3880907ba1cda2d3c5a7159607a42998809027e089c0f289d101da15442a686fd0e0a1bfc37a8699117e1c0c25b82f3121613c4562482b83d21ba234cc45710562ad20c0c551027e06044fd45a7959615cc0f381e903b21bf437488bf10fa1c0c278820f13a203b437586ff0b4e1bd425d81090d321bea568c3bd159f001c004868a959b15ec2be80089597155c4754ac98ed608d24b4c57b12d12b1e0e38530958b11541a685b2825709a40958438930b15f44c24ac384b210da560c0070012197a55fc25f067d01d603a852a9577050c2284ab98d4227c255bc9ab0b1506062418180947b06c402f49d1827e03b4175496b8f5616c239bc13f044e195c2d745d786ba2742229c4870a0e114a2d3c13f044e1be40f2854d0b7e169c18e8211041e25ac2d7823501d20f7c1a3806b0bae05541de800702651aee2a8813f08a22a0452c45a7827e0c741b48279091228f41a784510d760f7c2d385510836269439b8006852b0cf414a8340955f120c20988d1155d298e1de8a62956b2ad43f784710f692ad623b846b0f612abe2aa89fb827e29644fd4a6d93e210da4b5c57b12d5)))) (q (q (ReplayFast.packedGroup 6 0x22e43f3824706820e1c3cd8b408fcf22e426c842b0f3711c433bc9450f5d18964a7876f0b060d44355831d11ca0cfa161c2c304a6189417c44d989b2253c3b78aa1155d14f6299853b0cee157a26cc4d90fd2253c3b787e70eaa12fc37e88af154e07ac39d8b230f3615645a587d706ba0e8432d853d15a92d2e2c181e08f372a9c3f4813f11a6060c11387bd0f061be43f58a570ad21e6c2ab84890fc61aac46e4b2388ae118458fc13f11a6295c3de4aa7929e073c3b7497189e2115226cc7e709b21ebc355894f0ede2a9c39d847703a21fa43aa84bf03f61e0c2b4858b0d7a21042f7855f0276155c4b881e489b3253c3b786fd09b22a845a444d989b222be38e894f04121dba26cc94f0ede074437e84d903d61cec09c862d0f7a079226ccb1f0fc61f9c37e8b49164612244a7876f115e1f5c18e83510fd21d540fd87830ad2136435b813913ea0cbc4b84b23929e1dbc3f486fd03d61cec24485591646237258fc6fd163e123c5a4c1eb0e752c7e20b894f0ede1bf43f484371106091c3eb835d10d22c7a5a3c48f11d12d162c887e8967b1fa42c58b238ad22c7e0fd878296370bd458bc8df0d4d2c4e22d84091609251609f81c3128a1ef44bd4b0b85ae0b4c1514b0990ae27c2199c25d13d60ccc1a04b078a0e16b257ec871067d29061d08a40866f0cdc0f0468f83a21a3a557c73b154f07ac37e4aa38a0e16aa3f4c94f0ede082c3f44a6394c62c2a54dcafd0679110609f844081bb133c06e4a95890e070c26585030a5529860b180a694a7138408989c2805b234c01681e48ce7106c3394a338f7a08d23edc1430fb6177e2ef81e489cf05b42734a0993a21dd24ebc3bd075a26c24e8c1e90e05260e1e980c707d124461b4834e8d6b073c4a3446d834a147221ec68b047e090c1a8835d0d6a2c8c3c942298a1608a42d84353872a11b412584b706a614f42a08910833710f40cd463b887a18ea4bfc43d168d21ee21e887a832f10f40cb40ef953603ba49cc93901dd23be47780ee92f72cf40774979963e03ba462c8c501dd25a650480ee92cf10f44bc494d962603ba4a5cb1b01dd114e22980ee894f129c0774909961203ba482c43d12fd1d963b280ee91c32a8c07748d3921203ba35cc6b901dd09b613680ee907f20fc0774181830203ba429c43d10a51aee35d80ee918f10f446348c392d203ba39bc73701dd225644a80ee91832abc07748bf918603ba43cc8bf01dd21b64e880ee8883110407742eb85d603ba076c0ed01dd20e621e8a94901f20e40774805901e03ba3fcc8c101dd1fde4a680ee8feb241407744dd89ba03ba3f6c94b01dd1f964c180ee8fb7275c07747c9887a259a3e3c86d01dd1ece46980ee8f3723840774145828a03ba09dc13b01dd050e0a180ee84f309e407745098a1203ba224c44901dd144628880ee8a1b143407745038a0603ba20dc41b01dd04fe09f80ee890f121c0774483890603ba244c48901dd124e21e8492890312040774485890a03ba0a3c43d028d144e21e851288ab1154077444f889e03ba228c45101dd113622680ee8a2b10f43fa45078a0e03ba225c44b01dd111e22380ee883f10f420f4419883203ba209c41301dd133621e851484f710f413d4495900a03ba23fc47f01dd0eae21e849486a7092c1a98395099a0eac194478783861234298432b871a0caa3b9c3a115a91d6623b867a8e0315a426c419b83361452077c0ef0ee607a4380473f8ae6089c2d742e78d8219f41734721872a221a0cfc397033d159e2b38b068dbf12fc51946c5882e19ce0ea85548c770c3402e84910a5e298431f44a982722c5a193c48b11510a2625f86f284c721e4552419f81a60fa2079c397121d03be380819f0fb60d740e787c70f361b7c07781e1041207ec10582070e421e1c3fb8759074203cc10d82270f7a1fe403088cf03d6245443486b70e7e15140c8812302c61fb412880a681e703bc0e781e10e0203cc3398121169103be07781fb0f0d03be380826301de0a2410587f7169215a40cf87db07421c041ae89150a6e2b5422b832713ea04f43398aa700bd0c9e3de8aa70ce50a2613180210ce5098e0cf80050137082404d419f83f61e1c0cf820b0fed067e0cf83670fca0824390839b0e0203641b483510ad224c436186c10b9a19c41f6826315aa231c0f582270e7e16fc339826f812e18ea131c7b308e2259c14487ed014601f43a8419f9696025c339807d04121c8418e8701039e07ec105820703be1e1c3fb875904c6283c13788c7033e1fb420b89c30aaa0b6c1be849f12f5067e0cf87e50f9210742aa84a901f604e45a4419f8ad203ac3e3879b0dbe0d8c0cf8b110e7e115c09c86f902ad09be04b867301d601f41048721063a1c040e787c70f361b7c11389f50b7e03e439f8555168a0b6c1d884390fca1fb40cfc105033d098e10587f703f61e1c2b482070eb22d2c0ef80970ce608243908701039e091c137825704c609ec3d987ed10660d9423883cf0d8a1fe419387e501b2294a137cb4b012e19cc18e81cf04de1fe41138b4513ea03e42aa426f848e081c3ac820b0fee07ec3c38b4b03be025c3398701039e2d343f6826f0d8a1fd42398aed0e7d2d362cd831d082e09742aa827b106607ac1c1873f0b0a04e43e846c58986222435b86bd03d6064442f873f084604e42df84070a86) (ReplayFast.packedGroup 6 0xe0622d8380813f239404f8583051a115c39b85510c3a04b421b47378e6e1ea422b876f012e04b41b489ea8edf1cdc3d4876f08d21cd41b48b0c8edf2a843d9473788ae119c23e841313ee1cd22c1c7e700e10a3648b87cf00e20b8416e855f0d5e19c41f3838707361c5c04a8932813f01c416f82dd048e097413487a906be027c3e9861d0ede09743d484670b05027e038825d0f520d7c12389170f9e0b8417182df05ba2a7436686370ce20a344d1809f0ded18760e8861c8b070c744b4841316110c9648b87cf05c60b7425b846b0a3501c603888e481f31214184836d07b209e43fb89cf053101c6038832501f21f0c48b87cf07ba1f4c4cb86c9104a081c444874e870310242c140f980e203e43e588d9064a1cdc3d4836d04ba0e043128769122e1f3c18e87cd07ba0cfc1d887d3012e1f8c37e861d082a12ac08c84388e6f18943b483250d06048c3c186cb85c60b7c16e855f0d4a1abc356881f0c6e19044c9828b1232146a07cc0710d9603e43d446cb86da097424588cb07021f8c1d8886107990e061bc8381067503e607c86838e6a149e0f586f6864b155c1ee87d281f30d9c24686250ed2048c13e82e305be0b744fc809702b21bdc30e813501f204ec1b284370ab2119c222824714220a2a038c73706ce2a3403886830c4a1da419287e3063e0e9c1ff83fb16020cf449a86f703d61cd42468b1d0a4e2292192c0710e6e1a0c3128769155e245c4ed87d30aae265c36588410abe115c1928a2b02461cd2557c7830f512a8608c861c8d0b276c3f1468380e21cdc1b38a8d0612097424583fb11960e9c3f1432588d211f445487a880e32a841b3807104f620ca038c917154215643e1845b0812160c34286cb132e1f4c341886f0e6e0d9c54687cf06120fec11d83a70fc614142d88071064a14bc3a7849108be1cd2550c73706ce2a34550830907f60e9c3fb87e295431cdc1b38a8d1542155c3e989db154f141c4c287e295430d9c39b8a8d154227ce18e89f295431cdc1b38a8d122e1f3c1c383a70fc6276c3e989970d9220944674a8d860a0ec41fd4a23861e1eaa454c4811151236646c846b0f85236623084570c4a1da445484770f5122a61b6897904ba1ecc14f8299024604b446c48478902104c45447378f9618943b48367063a0aac15482a500b2015c02a883314461cdc13d85590d0227043e6825d07620e9c19f87e3012e105430e81d102321a8424f84388d03245c3e782e305be0b7434047378f96288c3128769108e1f4c37b81eb0e6e1cd2423c9170f9e0b8417182dd0ac6155c42384bf040e1d3a531c2791221288e230847704f21ea2509c3ff00e60fea4f2c3dd13b5272e20183e309961662291c5230b55253e1848530922f189410587688be70d6416f82dd08e2092c14585f30cf523963128768915f2424596485387ba16aa3f5c0e700be1dac284852e85cf12dc17347e98ada2c9a065c56d01951ebe1598b0288070db453143e386da1eba1b7c3e306dd03a61f180e887930f8c1e443c587c60f12188c3e306210c4e1f1831287c30f8c1f0423b880608ea1fec3fd04751006200823a87ff0ffc11d43fb87f608ea202c4050475039e073823a87b30f6411d43a9875208ea1d3c3a704750fd61fa823a87e30fc411d436786ce08ea1b5c36b04750fde1fb823a87f30fe411d4307860e08ea187c30f04750fce1f9823a86170c2c11d4309861208ea1f7c3ef04750f6e1ed823a87bb0f7411d4305860a08ea1d8c3b104750ede1db823a85ff0bfc11d43b5876a08ea1ddc3bb04750ece1d9823a81cb039411d436d86da08ea3f3c3630ded1f8e00480070c391f5e49d851a8f5f152c2ba857714c5114613c84508f070d9437b476f8abe17cc145475586be11dc59589ca8e3b0e544e646fd85c20b8c16e8563108d1a0625b84090d01117617182df05ba102422e824b14251b6e51186a48d571eec1ae86f68cef0d7c2f7462583d21bda2c1c2df05c610fa020c48b008113660028098847708ec37e81e9040e1dba214c57d0aa908ee37e8b49129e1dbc11d84d9090e19dc09f823b955e10a403e86fd129e1dbc2c187d706ba13643f487550db6077c0fd82090f061c742b483a10fce189435589170d7a1a0c2a088ab10be0cc43f587e310a6116c21282510f5e040c11d8491026a28fa3f5c583129e1dbc1048429155e13640e18aeb16391f9e4a7876f04121c740fd87830852077c26c86fd0b061f5c1ae87550fd212ac26187e3091a279421d46ab904a20541d0891e8d1f03f45764677954228fa312c7e904121c741d08b4488531bf45a4894f0ede082438e80d10fd2253c3b785830fae0e843aa86fd06ba136407e81230fc6130c5a286bd10be10a445c824b0ced160e37e858316921fa43aa84c30fc612ac26c894f0ede123445286248b0713642c1868f155e070c24684a88d1f160c26c86fd129e1dbc3f1868f0fd61aac5a4873b822204ec2438a3e8d571fa445a86bd1082217c2ab84d90eaa116c22f88b90abe1cec07e8aed0d551a3e2c1894f0ede2abc088868f027213640e18155147e124449a83c28f37050c4de468f83a204440f0462589b2253c3b78123091a2d2c2a888d10d1d160e4a7876f0b0618943cd87e30dfa253c3b781eb0ea21cea3cdc94f0ede1bf40f5873b167a1af442f89fd129e1dbc54684d90fd2)) (q (ReplayFast.packedGroup 6 0xaaa133c20b013e15dc2ba87910a9225f421c82590ece04bc3b688ed0aae10d422b867b0d4a099c2b0828d091a0aae171872a851b211441c828d0755027e04f854909c210e416b81e904b21bd4263826711da1584404889311de1c0c0d7828d843616fc158412f8aee15d42a489f1056e0a342ba857713e20aac16f82e1060204bc39543018aea15dc4f882ab05be0b84146812f05c707ac37642e182320ac216fc5750aee0a3409782dd84161e42155c5770aea152c0108007077a0d02146c5750aee27c42a58549055610cc21b88d10b26048c1468340855715d42bb89f10a920aac15bc59508710a36146897c855712340928113024623b42ba82ab0766275c06a8ad0855715d42bb89f10a960d04343828d851a0a9605a8098825f04bc146c8090aea15dc4f8854b056e0d042a4821115e2138452984390042199a097c5750aee27c40ec828d054a02d409785750aee27c40ec828d08ae15e42a585490b4e079c396898f06be072427083bd0abe10e41a086b101fa01f4450412f8aea15dc4f8854b0a920ecc1a087c509b2138421c8021041e04ba152c5750aee27c42a582a506820ef400480070c96123c40442a58a9215d42bb89f103b20a9405a82ab103610e2155c5750aee27c42a584e10b26001c04c8340854b0a94154c1e90de90a962ba82b70f990a362bb85750a9210cc21b84e109c600244ff409f83d21d2a048c3dd154501c631686f48017089c00540598246218a02bc4f90342147a005c6f900b2002c4fa81390ab20d5402b820b0ea201f403687050ff6024434680d9072e271c2af87b70d5e19c4481406d86aa0e5432a855e80af01640058559039e2a0c1aa820712ca08d43e083cf019e082c0fd80570e4a0e5c56e40598016073c541855903860f0c10387c1041607ec067805f00d62c7402b8705152e1fc43ae87250f3a29741cb87b7154a197432c85ed102e030448e81751251015e1aa83951019002e22b846108b627d409c81cf1506017c0e0800b078601ac58e815d0242197a005c7ef167e002a02ac2dd05c2015402b8059054a0aa415589170f9e01c43dd806d0c4a15643b4809f072a0d542dc83e708ae116c234866d13821cd440a882502461a0412384370876154425581e100fa247a04fc06d0ab2245c04f83dd0fa6265c36488250c4a1da403887bb122e1f3c0fd877d10621cda04fc28d0f521a0c155805500b20a94154805700e21eec036855906b211744e084670c4a1da417182df05ba048c04f87cb157a070c09a8b1d088a00bc5718688851b0dac31287690a4e1cd4135805f0f7a04f44fa426b8616039c11d4213822204e42df87bd0df200fc0aa406d922e1f3c14687c300da1f2c19284b70d2e20941098a9110c1084e03886aa80db0a3403887bb00da0d441aa83590f5209e42428309084e0a8413882d705b222ec202406d851a1f0c03887bb122e0b7c16e806d0f5211c4125828b0c62211410987d30aae265a109c28d0f8601b43d480710f76092c1098681060a141c1ee89850d0901b610980710f76245c3e782e105c60c04184871d0d0219ac123884500da2a743fb8aa70fa5084e14687c300e21eec48b87cf042609ac1c085f30f52187423987350c661f4c4cb86cd085219c438e463383661f1a2f9c381051a1f0c03885f30f750e061358213051a1f0c03887bb05be0b7429a855700da1f4c3d4850708e2092c579898084d7121c3414213851a1f0c48b87cf00e21eec15582a9054a016402b805505be0b74123868104d6115c24284870f521cd4312838105161da408286330e9e205410986d107420cc404486f68d970f741fd4681922e1f3c03887bb072a1c744ac866c84d70a34038868104d609c41b5827905411a0614687c300e21eec16b82d90a5214c428385090fa6155c2f987a906d6101446b83fa80db12142ab87d30a0e09e43fb89850ff21f8c3d5830100da29e2213c48500e21eec1aa84268c3b16e42c1c3090b0516e648b87cf00e21eec56d871c8b071214214c27906d60a62213c27906d60c2414c438180e21eec16f82dd06b211c4125828b0c6621bc21385350be50a3631287690d06095e0e7848302462c7a04fc4770d9501c603885a70aae15643b487d3039e089c37b88d303d61cd2038c07105be0b7404f87c304ae1ea4312835f08e21da42af828d0d5e091c2dc425784ae15442a78549013e1f0c1b48381067e18943b48583051a1a6422d841a8703095c04f87c300e21bdc1b188610f9610a422d883b070110a61b484291211095e04f87c3122e1f3c038876f04ae1f2c25b846b0eaa189437e86810f521da43e9825f0c3a215c18e8969139d095e03887e704ad10a613c87f710ee273a12bc8e50ede027c3e189170f9e01c417082e30f06115c239847108b61cd43d4825704be18744708717139a19ac4228a9d0fa610a449c471780e2245c3e7838707361c5c04a892a91c3097c18f8243139e140c47047838ede091c04f87c3122e1f3c17082e305be0b742af86a50d5e207c422863707022a7414587d30f061ea246cc48510091dbe04f87c300e21dbc3d4862506be11c446c476f8dee027c3e1807106c621843e5876f0c4a116c46cc28d0ed121862358b2b06491dbe3b787d30f07121428388048edf245c3e7807105c20b8c54e86cd0ce21bdc0f48363105a1da439bc2090e2d) (q (ReplayFast.packedGroup 6 0xd2228c13f03050e7e1af847115a90dde09d841b08a107c624788828157082410587ff03f61c9c3c6839f0ad2073c05587fd0386081c3af81f106ee1ee428c852501ce208c18782350fe614c42968471090e066c52084a3094a20dc3f045258f7a23cc02f451986ee14641878525147914660f8837703861464246838f04ae06c4266852e8a331ee43af8587039e1fcc2388a410fc20c741b389fb100e025c32985bf027208cc20283b1094213b21bbc1c3039e12444a283090c4614bc24d819b11e613320f8c70706ba1acc3f08aef06ed02ae0e787070a2e081c3af84bf01560d441ae86b30fc22c3418e80ed0fe6145410984091512025c32940ab8ad2081c3af87010d7a210442f86b7032212fc0e786e50bde095c46987f3043611ac46e89610a7214d408181f303e2108c07680ab015205942c987b8873f14641cf82070ebd14663fe85690e0e0d8c28c87b90a8204fc2438807147d15064638467162114663838363038612444a288c71622116c3f989c70952194a1cfc70715c212fc35e836110821ee41b185ef01d90e3e0918a2a86ef1c1c1a886b306c6226418483a70bfd02061768519142d004e1ac84710496108c528842b13ba1504206801301020ca4001838f073e1172163c4870c65053e40a886f029d0a0e1d98598813718f404d87dd06ee081c3a981fb0f021c0435e88410bde2b9404d87dd06ee081c3a981fb0f021c0435e88410bde0d4435f86410d6e21142b484bf08c20a0c16387e10c160bb428d84f107ba284c4b5460b86a21b2a163c4f71316146c1e782ed07f50a0e141809b0fba0ddc23082070ea626e439c81fb0f021c0435e884104121c6c2f786bf0c821b0c2f686b7108a12fc2ac86d9070e182c3f084f7132a28544ab851b033a069c10d821f046a109c3a880cf0c9e01f437d80c106ca0b1c17c460b844e081c2c3809b05061f741bb875313721ce409181fb0f021c0435e88410412182c4f685ef0df208d41f786fb148623c42eb442990e222521b7c42904f20dba287c569029910a614189b90d721ce2168c43305a214a2053c36b014d026e141809b0fc2089c3b58235085201ac58e86608853026c3f0876b0412089c11a828300be142c2878a690afa10a4389852d01d20c1231dc5630abe2b5458886a5070e0c3c42289b7080116761c3840081371bec321828304161f7c1bb855b0b36048c2468abd038618ec25588b50d7a210404d87ad08ce167204dc2830246070c32a89c70136078231dc4350a5606644a443778df60a0c12b864285070ddc14186fb03d61ce409f8487158a28fa319c4190a0604fc22743778df607ac1bb40a787ba09ac05343778fb2116c2ac873906ee18cc0e783c30f822a0c105871b03f6017c3ef878101ce15a433546338e7206cc141437786ee1ce2313c1c50c750dde3f083770f5a1f6422d84090506081c3a9868f041624943ef45ff8922070c33c450187520dbc43b43778fb2116c2ac828306ee1f8431e87d908b6156410387530ac61404353859d8abe0d9437d4501898620942c543778df61dac1b283c303f6082c10487810fbe1c6c2b48b1107ba039c053c22900bd018e1db8598809b21140c88563097604140d2846f029a26a42ff82e513a603fc59b842b13c6150c2a08063132a004406588e7009a029c34183910b3a0dda129c50104a6189c3494283850607ec3c042838fba1f6410387530c660694082846b09760824105871b0fbe15a438085ff11be26a40a686bd008e0124353853510be0bd4215828315ca0b0a319c7dd0c661ce43ec846b040e1d4c355863d0e021af44208ae50abe155c34246ab839e11ac103875311a61564572855f0d4e2094380863d84161f7a319c7390fba1f641038753097618f410587df0ad21c0435b86bd1082073c46985ef0d56067411a80e70df6017c54186328d5711ac55b863909e21f84344c3dd0b6118f63ec87dd040e1d4c10587df0ad21c0435b82270fc2155c31e88dc8d0b089c3f04683815202ac2db468187ba0d3a335cae5162119864dc87388bb3176421246558aa207445a387928c8707ac39c463d8df618ce1a887e103d6175c39c8aad01d918c613c88768c4b039c02f44e3813e13921d2c3a509c619821fcc30f07f228ca311c491129d18761ee85ae8853132426b871284db027c1364271861212141b582790fd610a420282a112da09c22f9ca2b14d9177618f83a7100103e618e827901f224422ecc4070b9d1746054807f0179173e0e785548b870f3c2e0c31d14c500de2e880368b730354376405580aa2982053c055014d08f602a823c896b015425a45b780aa204a110c0550441037e02a80de8b2b0154388459380aa267a026c055009915e602a87a48a4f015442844b980aa12e2156c0550559138e02a85b6832b01540ca44c780aa188a22ec0550c85109e02a85c2875701542ee438180aa176202dc05500b50c9602a863c860301542e0428d80aa173a04fc28d013e063e0a4818e81e303c40a342df8bae238a166c3050809027e16f809e825f04fc41f409f825e165404f88ed0aee15d42b0854d0a921c4c0048007131e21c421982cd090612340a9864b13620d6447a81ae85bf027c16f812502260ac216fc28d056f2024395428d813e046c04f8119025a099e0f5868a813f082c04f85770a9225f421a82670906) (ReplayFast.packedGroup 6 0xa6c0f18ae50df6169c376812f0a6e14cc1b786ff0f8a1cfc38241e3828a09e41b581e300be16cc01d830b08920a82181c29b0ab21efc2d386ed0aae1c1c0e7812f0a6e14cc1ee88370df62b9418187050f8a1bfc1b7c12d090223a2181c5a7105d0a6e2ac87bf08a605142d386ed0aae1c1c13c812f0a6e14cc2a585730af615f4382800704b61f3c40284810dfe1f441ee805f00760c0c14d835106d21f141b747d18ab2169c3768279025e14dc29985c1069e1bec1a887c506d51f3e2bd857d000e096c0a282790892017c01d87c786060a723e2c395096e162435e88ab10be248c51a8b408f7f15642d386ed0aae1c1c3cd868a88a7169c3768557137a1c1a097c559025e1c0c23587bf15e904be2ab87070ab2141c22982790dea11c423e86ff025e1ba2229c5570e0e15643f684530dfe11cc374477d8826173a3bcc31d11811c5e47587788dfb07ec37741858a42061428d46db86d60f7413546198ab224322f8c3bd11190eae36d855e81c30eac2f880e089bb13742718adf04d9169630c86c90b49002600480070481106e2be83db0e2d091620d824486eb06941ba411f823e016232ac0ed0de9177e23c8b31109214fe25f851c89331e3c28d440f881e1262201c5590ca906060c088d287c704bc09f81810bbd0cae2ab8acb11110ae623b810c85271dc4238876682d70cac251899c81330d441b1835d0eda0d943b3809905720f8c1d98599095605ac3bc87cd0ee21f145078247063a09cc44e829308120fec21183d90cea272c40f8a1d0ee90ae61d98a0f125a0f8c18e834f07b22a6c15c840310aa1bf20b5c3b3141e0f74419829307f502661b2876706ba1db41b180990ef21ca42bd857d0f220ec40b5409986ba1db418e83650ece0d8c1a8853f0ee2097408a8801067e0ed41d88791082a07ac395863d013114fe3bb835d0eda0c741b2876706c60d443e3877d0eea1dac29f84ab0c461f2e0f5872a8a7f22d44b786bd15da217c29f477d8ac61df23e3c3650ece03b44b747c588b603e42358774831b0634032838085d704fc17547c3837e01623e0c4cb11ed1eee1de893683fb07f402c47b9870e10123d4cab30e191e963d581e48f3b18ac1804793841a01623c6c4bb0f07083c02c45958812092c12785948a731c7c3c087250ad220a438685390dce23741a8835d06ca1c6c38a831d0426177433347819052082c386476f86ce20ca3b4c3670df51d7e25984c5098d1d6e3ad83ec8ebb0f44502475b86e60faa194c3890651081610286ec8623062409b40bf84960d64198865d0cb217b440b8929123a042c08184c502ea1a0c05f407580ea0c421e5c6b10d4e20d443783ca8eaf0aa43b34755834e22da3a3c46b0e8d1d4e0f4880915f2044e08984168e9f1db43a6c1e90df51d26260851a8e8f0424215472986d60f7438bc61d04d61eaa388c39b121d1bae43b892c8bbb097c04b833e83af0c741b3833c822b0db42ee40c388e2043406186a680b31bac02c871103ae1d1c0f5811480b31c5c02c471180b21c4410d822704461ef43af87490aae15b411881d70e8e052c0e7820b0eba20c41d08ad50d6e21142d084f10e9a1d6c59184790e511d3622b852f061a01bc3a6815d08fa1ca2388c7110dd6073c3a788d30ed11d3e02c81d90296082c3ae81fb0e9215a41d089530eb61dac2ac820b0eba07ec3a4856900b207640a583a1039e07ac56a872908ae119c0ae874d007e1492385c31d15f9016602c874f0e51016637c81d70e8e082c3ae81fb0e920164353882504121c2c49881cf0ea61b96359805d0a4901660eb8747039e14940eb8747039e1d4c46985590ede1d340e0803f0eaa1d5c02c86e48eab070402e81d70e8e073c3a988d30ab21bac22d855f06c61aca3a9c75303ae1d1c104870b039e089c11187bd0ebe1d242ab856d04161d543ae874f0e520c743b7874d06d219e458686270eae1d6c3bec5e7065e1ada3b7c6eb06ca157c238846704ae1d5a3b4c1eb0e511d5610d85570ada1a9442285a3079e1a9c412820b0eba1634498838706ce284a33cc13f091219e21f0c36907c11d3e0f586ea8e6f2a0c37c86b2845308a431284008c4315ec31046a9826a1aa409f427f881213dc50e842304fe146a39ac367141d062e21f8443031604da38ec1cf106d0dde2448376882f105c0f8471786ba1baa388c1d70e8d1bf61e08b0087c309e41f088328def106454f404d95f61adc36186bd0c02217c02646e5891e057236cc4e3120a0ef418846d186d20a8a366c6270f791b2e204824b0b011ace359805e8d73084411a80e901620f641c2458182121602359c0e704690fd61fa82348d57225c38046938a5e14c424d819a8d0b08d40728218883b10743e885548bcb03642f2892e8d030d9c457401d804a007233cc7bd0df2250a335c6b71169186e1ed83a9080114fe07e88b8847b150c29d81f283df07bc29f81f48107020c11e41ad861e01da0cbc1ad15a503de0cb85b30c3615ec07b46658392206215ec6a7104a1c02158c2bd05760ac41e48b3a8cab157c29d883c8ca70e8444f464f86ce0c743404333891e0cca102c6ef040a1b9a321c1fb13d118f60928b4680cb01941f44633890611fc3a0416182ca0584293406580ca0f9a305c097056114e60e785570ab21c9c28cc22711a5128e0ca8664821b0d7c2af4035821a))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc4ca878300720bcc36786f109760844512851b0a421b9c27a81a7148a1b1c2138a0b08b901ae37f8007007215cc43e84f1041e016403586f5037e11c438184bb05e61f5c15c406b84161bb437f820f00b204242b9887d09e2089c10086ef000e01ac381846b097603bc2af86a50d4e1ab440f886f0c821aa445c851d03ca12240ce86ba81df16fc1a880ed063a1994345807d157d01ae11385bf041e082c2b981c30c4229a424883c315a221cc316831d00e601ac0998021004a0a5414e408b92c6016201dc5730b5a00e40e78a8311a6085c2d7803b0a0a017c2df83df06962b3c539855509b6207420f403b8ae616b42898967056a0afc53f8599063a0f1201cc20b0dda00ec10882010116166401c86ff09c2133c0778ace83bb19e40c040ef87b2223a01cc03b01161664255820f00b2202410086ef04221b9c2d380390e061084235810901de0d440ee8665128204fc303860d108a205c21282d1080e14ec16a840507f6039c1e7894d0e0e0d344b8859e85a3202438184e9093621f4383856d05a203b44f986fa81df00ec10886e701de077603e81d714a903be1078059021200e4381846b0076022c2cc84ab0b4e0f2c2af408b841e016440482010dde0844373803b0b4e00e4381854d0a96027c3a586ff08d612ec084808b06a2157c35383cb10de01f452a8a2d0e8d022e10780590116199446982330f7a0c1c202403b8b2e0eec373803b041e01641d98a550df60e1c10086ef1012072401c870301de1c1c2b681dd08c20b9e23b865483bb20242d382d103ba03f408486ff082a10d421c848f048e1bd41ac88670cf50b4640485a70c0e182442286a70cf6157c37a835101da2ab43d086ff0436105431e85bf0d15022e03e8a5507660cf201cc20b0dda202402781c3011608d401c82658d9a19e2045c1c304020994073823305ce15342a98599126e1ae457440398dea013c3838265041e082c27186ed05a2070c02c86ff0212080437782110dce1b3c3788401080a08d410d87bd00c2022c1818345092a04fc243886d007204cc0ab430384ca082c376820f00b2138c37f810912521da2045c1c90cea19fc0c8883500aa022c0ee42e781ce1492168c1c3061e0c241fc87bd046a25ec1f9829b84f62aac2924265905e0ee401d84cb0386188c37a803b0996125c1d986fb07761b9c1db83870d9e1bc4100820f04161bbc02c86ed14aa0a6c05f8265082a1bfa14dc03b152a2ca2132c20b0dda295437a86fb0d9e1bc405f8b290dfe083624685d4809f099444684db09962b3c1ed820d07f615cc27286ff009e0dac37a420d89b6132c56783db0ae6148a097c123158500ee1d4803a809f013c0df8704809f089c14d8007009e119c13e827b025e1a9c41282e709860164168820d0ddd0b46003804f08ce09f413d812f0d4a207c20482d085cf001c233827d04f604bc35388250d4a207c20488110dde0b460e98a2f15310a8637382090dd90a6e003804f044e18742bd857d159e0c142b081bf0e0a119c13e827b025e1a9c41283dd04520e1c2c6428987ba08a2097c12f0abe19ec1a888330df509961d483b713ca2b3a0dfc73f0c4206fc1ef8ace837f013c23384db0422082c2f886e70dda1bec52a81bf10d6083c37f80590402102412586ef039216020dfc4db0be20844373820b0dda295437d804f05a6136c2338201041e1bbc02c81c91652070c298848d0d961bfa077c3dd0e7d013e003850701de1bbc027870510f215242bd857d118a2b3c37482150dfe1dfc0df84df00b20f7423e8b17021906fe374857b0afa2b3c23e812f0d4e20940df88df00b106fe0df852d060a0836498820d0dcd085623f820589ae0b42097c471021a0f72027c50710fd00ee1db8ace800f155c2ac8707000e1c0c283803b10fe1c1201dc5590aae1c1c00387030a0e14cc01d86fb009e236437a8359044e1dfc5648689079e033c1ca884e809f001c38185570e0e1564027403b8ab2001c38185570e0e00ec027c54910f100ee2ac85570e0e001c38185070076236437a403b8aae1c1c2d386ed04121b9c0e78559106e001c38185070efe155c38380070e0614cc1e783dd0b520d7c1cd884f019e2b22003c5570e0e169c37680070dea00ec02783cf07ba0d7c179812f0e0a081437d8209063a1b9c453839b0dde0f9c4268930840b0bcc2d386ed0a6e14cc1ca83531096287c37f8247025312ac25f8129087104be2ab8707009e00ec2d386ed0ae60d2c2e7404f8aae1c1c11385570e0e16c42d386ed039e156446986e9000e1bd42ab8707025e013c179873f0e0a085434b882504ca01642878ae1040909962d382070dd9085614489d483c70d6437d404f8aae1c1c2ac851109e2169c376812f0a6616bc2b98705040e1acc02c819d166500ee2d386ed0aae1c1c2ac803b137a15242258a8a8077169c37685570e0e26f42ac82450ab204fc37485570e0e051402f841907be2b3c00386f507ba0bcc1af83cf08261bfc2a785a70dda013c0f1809704ca00ec00d80d083c7156409f86e9000e1bd41af84130dfe169c376812f0a6e14cc37d87c508f61c1410a80588077169c37680970682009c1c383bd01fa0f9c382867105cd001e2ab87070ab209e43df8453028a078c2a484190896111c54583df00be001c01d825b0f8d078e2ac83030b82155c38387bf08a6) (ReplayFast.packedGroup 6 0x1a9435886a707220e8c0c888450b9a209445a856512aa18440af800301961fa40fb8527017200cc051400381b604043da80f7019227443ba8aff03be082c3fd87fd0f121c0c1b285570272056422b855f0d4e209445a84ab040e01644aa89c3048e02b4391856d15aa0e8c3cf83910aca131c3238629096a1abc31b80eb0dc20734001803104ee149403082fc8203036c38181e90eea084c57f40e9824627e206dc1010ab202b439187dd0e0603a407b80b703d21dd404480db04161fec03680c881b71e2438181e90eea0d743fe856d041602b406d872282031e243ee870301d203dc0f487750fde234c33c87b50496082c1ae80ad0e4621a43fd40f781ee1c0a074c70301d203de0e7808081d31f743c480ad0e461c0c1ae80e90ff615a41d089150a6e07a456a877508ae149409182570c5a03be23387b481d31c0c105808081b71dcc3fd40c9844e1cda05bcab50a2a19e446940b38eea2a1406840ad93a208243ba40998cf22ad2040c1e90ee901c62ae81e706c60d7c1aa83510b4e1bd437d880901da003438280710dde07fc111822b03061b9c02f85bf07361be434589c70dfe026452e8703096e164435f88170c6a2aa4040409984be00fc0e9800d0e0a0474010815300b20d0c34882a3053e2c4c05981f9061a0d3407b870680e30d8c006870506be1bd440480ed06aa1bec2ae81e706a2169c2b480ad0dce0e6c49886b70d861af440f883510be01c437f80b700b20264040811d0d15020637a8059013219340db80ed0812065c0aa815d026a1aa424884430e0609cc13a84b709f2020431781bd00be181403081a880e30c7437a81d91192123c03e84d91282193407e880b00e2017a056c00d0e0a15a440480ed063a02b402c80b70dfe1d4c46440b78986042448988b8815b0c7404c8af914fa08fc19f409983aa04e4292803f113501e6006870480cb18ac2fb8275026e111200ac31707a215ac15385570756157c27d86a50d4e1abc42280c9102a19c44c1818d13120ca404c806507d20c0430f85e9002a02dc03c85bb04aa02b2061c55709ee11841d5409986be2922047c0990dd9022e103805881070c2424585308077026c3b64035876226ea006c0390d9e1bc400380350df62b9406d870316520804377808b011e0b9c2af86a50d4e2114437803b0e0e15b44ca898707c61bfc006821b0f7a2b9c03084b907010036003855f0d4a21141f186ff0d4e21bc40a813f0d9e16fc4fa80ed0dda1bd4345824b0186003404188f88077001c01c803515ca1bec06d87031652023c173855f0d6220d4045820100761bba047c08b16520804377803901b61c0c01a86fb15ca17bc358883501d21c1c01dc2270076084404786ec81d3036c3818039006a2b942f786ad0c821a94422884108c2080437780070d9e1bc42b68995130e13dc4c5875d0f06103c3c784990a3e13040d38798811f1b9c047894081172ca410086ef0072036c38180350df62b9400386cf0de2022c2f786a50d5a2104422864101d226544c384f70eba1e0c230840f0f1e05cc24c40e980722b9437d808b0bde1abc33886a7102a210410086ef04161bb436786f10e0e1cfc1078211079e016437389a103b6041c080840f072e26243ca85b68117082c37682010dde00e40748707044e083c0c0808a81d30b9c2b6813f01fa001c2af86a50d5e211431b83e30dfe042402c81b702ae0554244802f0dea092c48d40db9652084437382010dde036c37f80350df600e457280070416083c3768059011e04244a0860f0c12172435388fd0dea29dc4a240db806a00e426a84e30422036c1368b2904f6070c246853105a614041e240db806a135404f821109c600e424580db04c20b5c4f783c506f60de42aa873f165210bc0c981c3052e057206dc48b09aa10cc2a88b29038618fc29240d383ce1bb2035c59b07c1015e25d86f2806b2ca401c8035013e03a437a82eb00ae1c0c0e1848d09c606fc0d886d900d62b4459f833513de1a8202bc039006a03a437a800705721ab432086af0ce21a9440f884108ee0d7c04f82010dde015c383856d09ee06bc512831d043612ac362868b04d2049421c84070aa226b202bc03905e6027c36786f110fa1cfc108820f09e20f3c37380590a36280c06d83e700ae103c26080d30716149a074c0dd15a21f32035c4e311962b4201ac2010dde1bfc0358707006a1bd40748a710ada1ef407685bf13ea079437685530d1600f412f815b0e06085c1a880ef067e017c02c8021032d056e0e18491150103a601a86f5038200fc074813f0912056a074c06b006a1bd40748703007e070410086ef0e0e15b401c86ff000e085c1a88aad0cea1a543c684f708d622e428d80fd07ca05542cf88430d51085e23580070abe06bc352821b103e00b42a98369065d03a63138944806b0804377806b0e0e15b401c86ff000e0d7c238855f0d4a1a9c3578191108a21bc31b8671042e1c0c0e182110dce03a40308035027e121c35d8a8102ae1f6c107820b026500d601c89870ada052436786f108120a5410d8ae70b46168427f84fd0f4e0c0429385d30c2a09240f6803505210a5601c89870d9e1bc4107823500b2082c06786ed149607242a3875f0fd20e02074c1c30f7a03a411a4217800e01ac383803904021bbc37f847106be157c3528845130e1ab432086af0ce2)) (q (ReplayFast.packedGroup 6 0x1a9442281cf015607ec105831d03ae2c043b781df0d8a0f3c1ec876b0b0a24fc20e821b02821aca012c1dd0156155c0fd872d04161d0c04580250abe1a9c4128811111212ac39e811b0fe9009639981dd0156155c0d481fb0e5a082c3a18569011a1ce422b84710e7a0af41c382150d92209440884ab112a1fd4452802516710af639984710e7a115c0ee80ab0aae07ec396820b0e8615a40468739110e1adc4228215842a02aa12ac1dd0156155c0fd872d04161d0c2b481f7011a1ce41af839b12621504588839f0d6e115c39e8845042b073c3ed817d04a9077637482bd0e6607ec396820b0e86022c0fb836505a2141c0ee873d098620443608671044e26f40a2877f0ed60f3c41686b283bb141c28b81a9041607dc05a808d0e72104c3198985042a0c740ee85f30792077c19e42d18e660d940fd872d04161d0c2b481f7011a1ce42ac87c904f62c4432742bd835207ec396820b0e8615a404581f7011a1ce40ee89310d8219c445f85590dd20d8c41681b916220f3c39e82271486046c4bf42b988b624020eec3dd13ca07745518a8d0fa906a6046873903520d9a14bc70108ee0dfa0d4c08d0e7207dc045820b0e8607ec39686e906a215a41cd80d9110e213c36083cf0ce2073c1b487331206063414b873d053a104c319811b03510a762ac87c915a90a5e2b4839f0372155c05585070efd0a5632780aa85230c741b488c8851b0d8c37440ad8e66029e1b286e8811b082c045820903f61d0c005872d0dd20d742b483a1051a0a4404680ad014e254c0c6408d852209f4146859b01120d742b483a101b21c8444f8567109e1b0c2f085ed011a03041eb804700922692148c08906ba15a4399829101b21c84456827685231ccc1468569038f0f7411389bd0b620664278805f0d6606740e3818d097e11dc55b428d81120d742b483a10156155c4678ad514de21a444f86b708ae0c542a282470d4e1b240c880cb0fd20a3439987c904961cf4209811b086d0a3605588cf0d8617b42ab8ad508ae09f4146836b032606342f7880f0826237439e419386d60c24151876b0b0621ec0c9852f0f7a06644fa428d81b203040238049050b0a342f24277872e194c4ba866d0d4e14dc1f6855f050a0cc212fc05f02821e9212ac11b03c1054607e8150847f1e4c005422b87ee14ba0ffc1ff001502ae055871684330ed40054217834a12fc4a8420f85e61b7a072c0e5001502ae0558744840f12fc1b041f78412002a0eec64f014e09ea0e8c1d111fd06fe26980d08017002c0df414b88e62c6a005c00b0dcd0326238810c80170324414870d04161c94321814b06c6002c39187010a721af44668256801703241b188290e1a082c39286430296002c38f84c30372204409f8487128a1af451f871510be210407e847112bd002e0e1800b0e3620a43868751091a025c254866683731564261845b06fe2042064c8290e1a06e40648726837306fc3c087250296155c0dc871f03ba1af442f86b7108a130c414870d0c8614e43738723038607dc06880fd1172121c0fcc2c703b6217453c813083ef070c005871b10521c340a5809703be199c39d81390656055c1b284910e2906e63c087250296002c38d88290e1a190c0dc870902461b9c12b8751012e199c20b81390e2a2af41b284670e460af42af414b9052052a0eec4c310521c34408864283a71094211810b020616d2096c12d05c106ee2ab899480171b9c0dd870f001607ac2288708837720a438681bb00161b9c0f5870904ae14e20ddc00b0e4606e438484870386074c393850714f206ea0edc5570ac613c428485a104361aca0e9c5570f021c942b181b90e121c8c0e1800b090e114409f89450e1e2a0424a897b0086086c17485310a5e12ac2788a39102106ee1138b07118615f43984085904a21bc41384c31461008e0ee82ea80171b9c414870d06ba008c3c087250016156404588b506561af438f81eb10821c242af85ef0246115c2338723147e1c5409e862d00bd008e414870d0f021c9404584c30e3e008c068811903a5008e414870d0f021c9404584c30e3e12fc39184ab03be021401186e7087612340dd41d3825a199a005c6e70e4e074c414870d001606ea0e9c8290e1a03260e780c9037f1b9c0ddc1eb0e1106e60f586e6836f070c24681b10d6506a619b8436832f1edc1cd82090e2901ee03d85ca83271a4c359418d80061d020c1c48d145506060e7831d0ce6176434c89fc82ff09442ca417d812e27620b9c2d905b60cea0b6c20b0ff504ae0b6868480b304ac02c416982da27b20afc16d164905760b68a3682b706e402c4117822e0162029c16d00a505660b684ea82a705fc02c413389a20162098c16d09d904760db8058821f05b4098405182da0142083c16d02d104060b6813281ef05b410c40ef82fa016206dc11d00b102e60878058816f06ec02c40b38e06000c0f58740815b0f741b5827913ce1ca2019c35908e2092c4ad867a80071c0c00181e903f61dd2018c62d0a49000e50487030f1202b4391800304161fec49886bd108203dc1b180310abe155c2ac85190ff900c606d80f7016e1d44091825715fe105c07740038006274405940038e06036c3c480ad0e461e7c370807d02021ed41b280f701921ff42ab856d13a21dd4105820715fe077c3fd80590272056422b855f15aa) (q (ReplayFast.packedGroup 6 0x2a049c0930015038e071800a85b30f0400542118422002a16bc3bf00150b562cd84cc815716cc05542d18b5602aa165c5af01550b062d680aa857b16c405542b98a1a02aa117c22f01550ad628880aa844f089c05542b38a1602aa158c50501550abe28380aa854f15f4055429d8af602aa147c57f01550a36412859082d7266c0b542898aae18ea142c1d50fb509f62ab83aa84ef11941ba4271834a177a132c47908d903061cb80c081f303e413841ad8ade06b202bc46f00ad097e1138264806f12ec3a3400f801e00da079c35701e5095625882ae8483155c49e423d88260dba116c48d071d025e04b8884838b071431f4059882a0162114c1cf11a508560018a6480830d94020412f891e04ba106c52d0a5206cc24942098c161a720fac51f0a3a0bcc25f87b6835706ac00541f387b602aa060c08901b203020efc2b50f5d07760f4876c839b0f7c05541cb845a02aa0e3c11506da0974184848b063a2b5c46581650011024604880aa83570ed439a4015871200520b0c1eb0e7900462b1835d072a163436086710aae1adc42289830d7a22ac36185ed032207ac4348a6f011203642a2827701821fa4008828480b7073c3ec835d0ac6155c28b86dd0f2e082404581fb00161e141d0883114de2b5435b86c30a8a0c5c0f584570322211430080cb0fd21cf4292806100b6109c30184b50356058407e8aed14ae2bdc09f41bb83d21bfa03ac0750a5106b625985da83531ef4118830f0a6104ce1868ac680b304cc02c419b81ce06b20b0c17b02ee012c0b0419383d21dda0bec1eb0e0504ee23e813a81d31ecc12e8413079a232c567831f0dda04642e78a8f01d104ee0f586f481d7082c3f840e986fa0d02032c3af001501060c9819b06c6175c02083a7117a019420a81a90f6e0d440f58733024603a40c183390f6a10dc000848280cb03ac03283630bae01040cd83a7117a06a418e835103761bdc0f481eb011e1ccc4fd817d022204ea0ddc7b103521edc03280ab0aae0d8c2eb804104f61dbc1e783ef03d2023c00087b501161dac44482350d6e086c51440eb8a9a15442eb831d03d2173c0474041808201940554041837603ac0d487b70336175c18e86d706a207a404789f306761b14147877b03d61ccc045813905d6010455e87b48377175c18e83510e32192a0d4c19b0bae0c741b18351076627cc38c809f0d8a10f20cdc3510bae0c741b181650f620ec415a82b300ca02ac0cd87b703d2023c19d82470352130c44486bd10be07ec2c282b90d0106a60f4808b011d066e105819383d2023a0b2c3b111a904ee09d841c80cb0d941b1835107ba01942eb864f04f605940c983a7076222f20c9ca1307fe1eac31285110b6105962bd850d10a501961b183dd06ba0d44394841b0a9615ec1a7806500120ec40f4803a80cb0fec17f8b3b0e2500060ec836506c600040b280aa800311842ac856309ee022c25f8375142a162c03281a703421adc0008411103e211421f898b0f4209d4066879c80cb13dc2b1808b097e2854485858b034e068435b881f108a01944c587a10c92198c06682f9054e0f520b2c08f06ba0d8c1a8803b063a193c13d87290bba106c2bd89cf0e6a0ec4566824081630f74055404f809e0ea4190857707b20e1410882010161021e04480870ed9058e2a181cd0396005c2dd40a58ada0dc40b185a3079e0b0405281f3047a07d40e6842302ca164a08dc45b08d21cf2027c04f092e132c2ba82830422002c10087830072066c0d4810f032607a4141810f041600ec3b186d50ec21d9c3b88089017e0e1c08d8525061e039c2008347080906a601c820b12dd066e1058a9512dd064e26582b5082a0832087c1c30c4502b620584b3084902860448570809f013c0f58038809f082c050804f021e0edc18280ad0e56070c298852d090e066c266819903ca046e2a68598821f1e44056c1e90071028601c84db03d20b72027c3dd009e08a451188a2809f028426d89e5009e0ea42b981e90d6a1e42050c0ad0512013c05680a10c4a186c10589e5076e07a43c840ad8ae60c3c3d5861c814306d44bb409586a20ff2046c08b0e55009604a800a803707dc105808b03f61d0c39685690036063438086bd108200943998477015a157c2ab80ab097e071c1b086e8804b082c3a1801b031a022c0fd872d0e021af442086b7108a06a40468739039e0c742ee80250bde1ba41b1865104fa063436980eb008202ac36d825e808311842ac87010d6e211440f84bf0d5606ec27b8a15043e01940d38300804b17041e786510f36050c05589f50aae297a00dc0250352023439c80a1003625e4020401b8142073c012848503ba02ac2ab81a903f61cb410587430ad2022c0fb80b5011a1ce439e88890d6e21143ed817d01a2043c43885dd00360d0c18f82a316160f2418440a1804a06a40fd872d04161d0c04581f7016a023439c80a102361cf414681b88237082c12e81bf012e077c4ef82b0814300940ee80ab04161d0c0fd872d011607dc04687390da61cbc08d873d098606e4444845b08121b0c35e89250bda217c07e810b0206108c068824700fa1ba40508735070e0ec41d380c1017a263c16584970d05046e12e848b032500960ee80ab0aae06a40fd872d04161d0c2b4808b011a1ce43998255015a00943e4827b06560a742af873d070e) (ReplayFast.packedGroup 6 0x5d6261839b1432117a03fc409154a092c32e86590bda205c494842302ea0302007c40908d612ec1b180d90bde0b6435286b10d4e1abc3568103103e173440a886f0ce2190421188030eaa05fc0e9800f00fe028a0bfc17f12b90c5603882d8860b130c1cd81d085df0d540e842d988b6156448342cd8abe14f446d414f849e053a151c2f314060a8c28d42c18c82015a15dc2b505810856000846b042906d607581b48573291c3b0420383d61d0a0dac1b50406006c4b7422385661aca101c1eb036b058415c80010dd2089c0da870310121bb40fd89f503ee1bbc2b48ac90c4a080c1598223028a050415e854b0b7a0fc41d08b010df506d611384730986079c0d286ed03f61bbc2b48ab709e206d215cc08b136500d601a83fe851f0a7415c82c085130ec4166427381a20d9c38541cb851e072a10ec219004a0cf20f9c35105be051e18481470c45078623584b703a106761ae865b074214dc0e841738d4e20544378012827b04f4198416180721c12078c485043a29e417740eb81e2089c312813d0cae03aa0a3c00b07f5048607280f082370b6418e892d00d6024c2bb86730575044627881ba81d702c416740a58aee13ba000c001014902660f982ce800303ac00086fe80b7118427b85ef127614fa002c6790451000608881cf000a0d44020835d0fb20c740f5873d0a4a03b4109826b0616000458083d90bfe1fba002c1eb000a044439e811b08ae0264114851515ee070c02d862306da0a6c18e800b1601026622b81210a2a0262090c08b0b0e016c12f81a9064205ca08dc55703f61e140fb808b0abe1a9c41287010fde046c10d823305121ef208dc73d0386073c37240058222089c4fa80050e7a04f431280f18df20c52002c11103f61e142b481f70116052408d81210162089c4fa81cf059e0af414e82730332144c1828625028e03c4200800503c20ec44d34121844e27d40a28625062a067405882bd09e20abc3f78955156d046e34f876b023504460fd87850ad207dc1b1839b01b2213c1e78121059e089c14e8657057a06640b082290ab2144c5888af702222bb2090c1f703f61e140e78363073608ac0f584570e7a149403081c100220a6c3ec826f0cbd038e071805e82230484088865e866308bc0f2411b8292115c527811b06120abc297432f853a0b2a194c33504d227bc55c42ef855e04ac154831680970bbc02543218016139a18fc0b1059500d61d38034862f0abc1604315844e08d2186c777060f07a4382417386ce05ca163c369115e18c403542a189221a3414dc111139108ee005852a844708bc16042038c4a08bc10141cb83960b2a101c3ef040618920dac0b10579055e2ac87670076119c33d412b845e017a062c4910612216200fc56312e5002e09581b505b60e1c02781c305420a6c10d87bd044608cc12f830f001604c406283cf003e054e2ab80410e0a296c4674131890e04fc0ab40c5836a04ac14d82330f7a0c3c11d8351009e088c005825f03860a8416d8387003f04c409c82c68017070c34d800b02a6007c06880c4858f192c34682bf88ce08aa098c1c30bf2055c22b848d04561c1434681e903aa1ddc04584a102610a6e0e182f907ea08d407383ef15da0a6a095c1b5038604ac150c227046a1acc1f7820385660af2095c1b501de070c16d804f054204c40918441091a070c0278231046a04ac0738202854306d407780fd05b6013c15f84c9058e0a340f482a1007617141ae81f7014a0cac3bb42a1836a013c07e80ef09920b1c14681e909560e1c15088cf0d7a217c45c877104de2c52150c1b5009e2a5c3bb428d8e0a049e09386fe84e70a9c14e8ac08457155c2b18ad483a30a34445408588e6021435382f4836b013c15082bf06f20df41bd81b512de073c167808b02be07442aa8413085a08c44fa81470ed606641158234836b0a841bd837d06f20afc40484ab070e013c38286ed0dd207ec0e780070dde022c2b4815f0b1e1adc40f82cf0aaa06d4209842d04631ef41128231061e0b5429741b5839e07442aa89f5080e104c09a814708d2110c0da827307ea0d3a167c22705950a8640482db009e0b3c18385c5054207dc4b74307893a127c40483030e3a1bb2181c96f05ff07ac00d42cf931e07ac56742a98a920a9c14e8009089909b603a88ed055e06ee11382c080eb0bf410586ed041601d44b740a583761dc203ac945009e09b417e855700ea080410587610ece0a4c08686a5014a21143e082a90555012e26283990096092416742a98ada121c0e1852b09e2168410d82f880eb013c04f84dd09aa11fc253850300e909b617e82ff009e0aa401d826d0aae082c3b88211060323ec43280c885ff00ec1088089105d0aa6154820b0ecd0bf60f4800c843b121459740a58d4a21141d6857704021d8402781910f06084445885570b3212ac271877106e21a9c43786b10c021d8c36a87670526029410d821d05f21cac08289d3034610ac124852685f3070c4bd42eb94ee1dc2174c557130e11cc25d81a5132a00542bc42e7895612fc08f8434853f0a3c0e582c085330a7c14c803f06250b8655686b682e70c740b989f285a30c7440742a389e20f3c168425b85fe096c15142dd861601da0d9c1b3161d03de15982c0816b02d41e440c5816a03da029c0b500a5014605a8050813b02d404e400b818a)))) (q (q (ReplayFast.packedGroup 6 0x1e8c37180010812116c0e7802f0f6e005c29280010496116c204806100ba039c18786b304360154211808509660f3c2ce80be80ab008400086750cfa06442e480550a8a0cb2042c00108b61024010856d0aae108c44084ab098a12cc0818171041a1a0c27885a503dd00be0e181f701120d74087849104be12ac35982351016033c576802f01fa028c2f188b880eb0584008c0b30042155c000807f0156004403a8563073624bc1cf86bd0d8221043388085015e0d8c590832b105a1ce42e18732815f02140008021125e1adc422839b0aae158c1cf86fb015e1ba4239814b13520d4420386f5090a0b42057c1750dd1021600080210736155c2b1839f010a0d8c195873b015e2514137864a815f25143d64085800200841cd85570ac60e7c37d80850e762a3c056c0210dea0da403582790dd502160e18001004224bc35e885f0736155c2b1839f0986102422d832b1172108c1a880fd048e249c37a8a8f09220a6a03ac07f00f201d40f5807b84161d0a03ac07900fe0044055802100f601d439d833080f703641b180210aae0004204845b0abe1a9435886af0d5a207c42285ed0ce200ac525820b0f461f7c0fd878b130e021403d87b6810b09bc0e182a0802302ac010855700020d541cb808501b2022418080ad0986158c4978b350cb6213c51086c3049e0f4c2f680c1017a011c00882fb0bd602ba056c001015600842ab808501120c0403f820b0f6e080c1058491039e149454b862c810b02ac1cb83550042155c00080790ac602141cf832b0caa1ba2055c1f700ff0084000855700fe04043ba804f0eee222435e88410dda023c054c55f02f60c0a03fc1770042155c00080ab0eea01fc2b1839b073e1d9c376808f12de0cac4a2407f81561dd43b186d5004205dc2ab80010eee09b4204845b0dda023c06c896f0abe080435286b10d5e1ab415c88450bda19c44c38a4b015a01fc03dc04b01e200842b6884503220004192819502c60f1c3f4831b00f6149c05480ba815b09b40e1876709221a3c01085570002116c2af86af0ce21a9c43786a5103e0b6405684ab098a14c429582ed09e205bc1f540f189fa06b2055c1770156079c0c680010042155c2b1839b073e079c0f48b1301e105de01081770002130c08087750aae1bb4047896f02f6157c353817f904a22d20bdc00108b62514149417782022ac20a7c393098a053a0b7c2f70c3104060108557000202ac2b18b1311121adc42281e7031a20240e18487027e0a140988a81020103c637489450de9034e0f4816081570bf41834049854e073416540218042022c05581eb01e206d4024839b01a602ac047802100021cac0b7877503fa0ae458c856912a603b20b7c021023a0124069808f01e206d4000822712f6116c2ac81fd162215a415c416d905a1d841e781ca81a707a4055c0d301e200840da800100920e6c376816f031a02ac2b481fd057102ae2d3839b073e1bd4055845b02d905be2d3807103c105b60388ad482bb0acc29540f18042022c078413d844e16fa078c30d00421e0a055c2af0f8603c2039c2fd0ed9012611f8021836a0004039802102de057405581f7034a11bc25d810507362b840b681bd04e21b0c35e82f10c02217c0bb817b05ca12b42158187009204f412940ab82de02ac4df416d88e6130c082835f0a7a0e6c50d847482bb02cc0da816d0002130c0b78473020a008403982af053e03dc0fb839b02ba1af442f86a3168105b6010816d02de01cc13689be82df008400d80730042089c11440ab841600860b782e3015605bc36a800100e606d439580210eee130c1cd85910d861af42f6885f011e1bb451080d9044e114417c82b90eea08542e8836105e2286c0ce81d2804302ac0b78073036a0004476826d0eea12ec3768227027e234c2df82cf0576154c343805f0bf20d1c07680fd00422a1c3b38263007502ae0b782e3036a05bc10887770002130c039872b02fe1dd410a808f044e04fc0ff88d30b7e195c3b085530d0e15a440888dd0d7a14d442f842501da03f43b386f902aa17e41a9801900be1db454482b5068e02aa0bfc073044e0be20b7c2fd000204242d38073036a07a403888090e0a089c26182f9042a0b3207bc2af0ed603c2039c1b5000203dc0bf807303ee05d44df40738ab2000422d817f01ee10240da8073031a12ec117800f060a0d441b1835f15ca0a8c374400f8976116c20486e30e0a1e8c1b180d9001e17bc16c82f3002e1a9435786ad020606443388641009607ec501875b0eaa146c29081850f1613cc0b786830a4e03340f7413d872a0bba039c55908b607dc1758363060a1d0c0e1855908b60d8c1828227039e16fc4fa813d046a017c0398335038a12ac0d943358f6e01fc198c09b064309bc34641b38ab2116c57681b301fa13c445c88210d510bae0fb855908b61024374870509860c141a8835f15ca0a8e37a831d1512084c547422f83ee03da0bfc20b01ef06d4000845b0ab203dc0bf808f0eee0c140dc81ff0ec105fe183810900e205fa07bc18f11da1564000845b036a084417e86d50ec6023c37680d901ee063425d800f05d61abc35686710c820a8a07bc2fd11da06ec16782b101ee1db43dd81cd0f2103de00081b504220bf437680f70e5623b4167805f08b601fc3b381c5039a1f0207bc8ed045e03da0bfc4c305b1) (q (ReplayFast.packedGroup 6 0x8400785630022155c00088dd0026008400785630022145c10a800109760d440478109160a0c742e385430bce2a4c35e807d10be00dc123833e80270014010800f0ac600442ab800111ba0d940f140058026006c010800f0ac6155c008800111ba004c00a8017005600b40028040805b004c00a80170056001437a402b86460184007401780260054010800f0ac600442ab8001002e23741b186f5015a0ddc54740178042003c2b180110a2e08542ab8001097613dc204802f103e211450e89210056262c3d0827503120f4c3178427034e278a00ac01300420044000800f002a1ce4374855706ba158c46e4015802e1eb400280170042004428b80010976085400780150ac600bc02a83511559005e01080110002003c2b18557002e0b7c46e4017800a008400785630aae000400888dd06a20b842f34013802e0adc1918757006a004c0164017802e0ada016c36d0912008400785630022155c00085e711ba1adc35e808f027e19e440f885f005a252c01b855314b2091c513833e806b008400785630022155c00088dd00e2023a00bc021001e158c2ab80110002237400b82df0f59005e010800f0ac600442ab800111ba023c58980ec802b158c2ab8a750135004e007802100022c4c0478054801f004401085570002003c00981eb02c2032417982c10d59004e00780130022008428b82150aae000425d80570dc61e8c3a1870506ca157c35286a700d621144378017002a1f7c0fd878b0ada073c114813f030209bc18e821b0a9216842d184f1079e11541a48a970d1a10741198034802b00540fb40178042155c0088517042a003c02b870506ca157c35288450f461b8c00981fb0f16261c0fb80110042145c10a85570002157c356864109760bcc28d84f50eaa005c3578671148a012c29340178022008428b8215002e0002035c6ad0c821a9c43786a5103e00440108517042a000425d827e802b05cc33d400f801e00540f58160802b004c03d800f0026015c3db81cf000a058400a87df04de0c741b6821d0a4a084c07381c1061600fc58080770762014a00ac0010812008400884f70a2e085425d824106ba1a9435386ad05b2207c437864102062484211851d0a360b2409b824f034e1912007c01300220084000800f063226d437187a30f6e005413c809b06d220cc0358383058d003e00980110002015c3a187b7000a003c0fb40578416004a00bc4fb0591004e00b80750eee015c3b186d500261db41d9821106ce0c7403fc07f03ad004e00880210a2e08542ab8001097619ec353881510de004c10840578ec61b5400880210a2e08542ab800109760d7c06482f30d4a1abc35688450c6e19c43208a250eaa015c0c2851b0e5613d42288761130e028c12486c70515028e2938a45042101d60698001002200842ab81090a2e085425d835f01920bcc29e86a50d4e1abc356884510de19c43208237006e12b43aa8185049207a417986cf0f32280c06380df148a149a00bc0a305c6028c3b380170e5601d404780ed00ab00842ab80010022145c10a855f0d5a1904353886f097613dc20482d90a3a015428d407581461cac01087670eee1d8c00b80110a2e085400084bb04021d840b0808f0422090404486a50d4e1ab440f8845102a21bc03a8571149a093c19285f701da0044010800109760b644ab892102060c42051c0d3002f00440108001002e0c640f386d50ec61ddc3b380150eda046c18e806b06d20eb4503807f8e320a9200ac011034a000408280210a2e08542ab84bb06aa005417a86a50d621a9c35786ad108a1804437814f0ce2190417480ff13a610ac15682650eaa015c12885fd09f6239c3cc8167033e05e200bc0170ece0bf43db40178022008400b85b880eb004401080010816095200bc011000212ec084831505fa005a030c0210ac6004400085e70d7a217c25d84f708121164533863912160156211810b034e0b0a01dc563127e16841e784f10ec900be0008011004212ec335401781da1d0a008c0b30002005c26185870022008402a802f0aae010445a832b0d6e1af442288410abe0c0c22b81c303f100be02a807f03b2018401d802f060501860008017004201541ae832b128a0c0a02ac021002e158c00084c3002201fc0ec855700c21b3c37886e9020a11cc03a86f500aa00ec05588df111226a40a586c90d6e1b0c35e84070a86102c2068351032217b4300885f039e07ec41b81a308561bbc1238249049a032c3f487350d221a0c070838700fa02f203ac01101f2000403086e9020a005c093802080c3005c010801100fe076400081490386222435b884500c200ec01786f50ed20c7403a84870e7602160ed823b160101d601085570002005c44486bd108211c42af885f0d6e207c261858700fe0764204828d0846040c140818b03da17d43094061802201fc0fd86ef0de21b3c00080170042070c0fb88890d7a217c45586b7108a155c2b184c30646004c37a80c5128a13c40dc859f079e07ca02ac24b0c2e19ea00bc0b300ea0c0c008804f00fe005c04d80550e760c8202ac01100fe005c04d802f04f60c7413781cf009e0d9c3b7852507b2039c54b868d051204e420e89ba805f004402780c5021e002c0af849b139e1cd200bc01100fe013c0e18017152e04c200bc01100fe070c0fb807501120d7402781fb0f16) (ReplayFast.packedGroup 6 0x28c343403586c600d200bc113006e005a01ac02f0249005e07f834100f6090a008c7df0f5a081c37d400f8126082c00880d10126033c01a8011001e022c11389f5028a006c06f801701221894059809b03f60a3c25f8479074201a40ce85c502d2001c06382df03a1037e00882270036003c572839b01be07ac00386f500f211f418b856115a9037e0078ae5044e27d40a1808b0022045407b80b315c21af4420865108f207ac003855e806b004401a80d184061c1201ac011001e19841d080d105be08ac18180350035034600780110cc20e8446786b7108a158c2ab80df022a0a1413380df0ac60a1408a80110ca1033e0fb8093802201c64b789b280c7027c0388062807f03f4029803f05b90246067809101c20abc08482a8810b12fc0e8406b847e24bc183400f801e01ac04f8129101101ae042800f80d6003a042c09f0252082c155406180c2024c499406b80222022011c0851675008602a8002801f008400780ed137e006a007c0210116008c11389f5028601ac11389f50286073c00780ed003607dc03c81eb151e09ca03cc87501160e6c0f586f5041e1c0a035c1cf001e042c08a8243027e082414e8158804700840118563039e022c0fb80ed003603842ab814b01e221d40a787030dea12fc0d28a7b029a278c35b86c30d7a13c442285fb1082157c1a88287063a05440358a8f00f2050c07d841d005607ec02e810680d70344035812682a303b400d80e1050a113c547813502a203420a7c0ed05fd052e070839b125e07ac35f87030c82085c13886f509e2037c4024001865200020a3c2e7000105064e28000827f1df4000413b89c6000209bc1650001016602c80008263071c000412f8f0e0002096c183000104a63bc8000824f06fc000412585220002091c1b70001047e08f800081bb03740004117822e0002041c0830001046e0978000823304a40004115847a0002089c1130001042e4238000813f027c0004109840a0002082c1150001040e0f88000820308b400040ff8666000207ec63d000103e6465800081e322a400040ef864e0002076c257000103a6096800081c3104c00040df8902000206dc4a90001033e23f80008197184400040c988660002063c7e50001025e04b800081831d4400040bf963a000205ecb3f000102ee4e1800081731f3400040b7957a0002057c9c7000102b6500800081570f340004005800a26ba054c6a10001029e21c8000814723440004099800a216a046c4c900010216267800080f7049400040798232000203bc48b000101d6130800080e31384000406b88620002030c2690001015e20a800080ab1234000404d89aa0002025c123000100ee12c8000806f09740004033891e0002011c00108fe158c0fb82570036155c01188a903f600cc0f5813b0dde157c1a8831d0ed600dc35b8845050a021201bc001116a005425588a5160100d623e86f48067000423f85630d4a1a9c4228825050a22d425584290fe9008e000855708fe24bc35e884103d603a437a847d0219008600882aa802f0a9c04c4015870e221a008c0230001003e000841308fe0abc0ef82a9106d00162108001800a07a403c8809002201c40ec80210aae0054000856307362c441cf845b042a25143ab4005800a1e0c0088005002e0d8c00a8021001e0e6c0f5808b0e5603543ba817b0455003e002800e804b00943d4402f81261a2a016c2d700ca2b3a015c7bd00be05044fa401180220056002823e80230054008874f0022005404d401d8ac61e84244803a802b0014045818f002a0e84010855700020044002801d031a07f415c883100661af4420875700560d740f480a880571ba408780ef15d900761d080210ac6155c000846b096e162400f86b706a20d7416f8aad01da1ba200ac00502c207a45064011802a004400281eb002f022c37640158022052440440118022001404688090023004400280d301162832009c0930d19004600880050115004601085570022000425b8563000a004c0f4811d03fa1bbc0e4881111ba1adc1a88191063a2ab409f801503aa1a2c06d801d02aa006419f4015827e0014010852511a6056c10d868b048a22cc05c8ad88027000401085570ac6023c46e401180220c0c3744011831a001405b80210022158c2ab801306da043c0628147095613c41e7859f02fe1b22009c011031a001400b808b0dda001404582930042155c05b85630082157c353882503fa004c3b08811095609ec01085570abe1a944228367063a0d3c1e7827d0b4613c410d8014802f00440c681e9000a000437a8471002609ec0fe86ef0042155c05b804f06ce0c741a783cf002e157c015821b04661ef40a9830f0f7100ae18e8367046a16fc1f787190d15005e1e780210aae158c35286a7108a20942cf85a3102213c410d84ab002b08341f98234802702dc24382f9026203bc0d44011831a013c382804f000a022c0c9400f81161dda002c0210002155c00780050296004400780050002008400981eb0de21b3c02686fc802700140f3808e800b008400785630022155c00080050026029c46e40138042003c2b180110aae000446e801500260014010800f0ac6004400083650bce005c539831d03f6073c114826f027e0894345824501f6107408340178d7a217c35b881f001e00440108001081228741408b42802b))) (q (ReplayFast.packedGroup 6 0xdcc2138668800b1cac0c68021001e013c3bb80070ece119c2ac808f0abe1a9c4128123116a12ac0d440018002002400280070d46084400680d9013e089c16583cf000e0bf40078767140619bc42086768013003c00280070d4617bc35388250012002c1868ae103fa24c4523400b801e002400280070d4615640ff800b047e07a438282970ddd00260078005000e1a8c2f786af0ce215643bb87670dda0bcc38881ff0ec20a5c11f4005800a000404f8a09027600340dd82cf05620de417e813b009a1e44169812f0f9500160078001000e1a8c0048a09000a1d5c2338307001e15641cd8b110abe079c0e885610d5e20ac25582cf0ce204bc1e78a6a8013004c4e88001044e0022009c001044e1dd4004c071000e00840e182350362038a002c00f0ab2001c3bb87670dda119c2af86a70d5e2094338893102d90006004800105fa16e2000c00100120bf4059800504221bb40078323000e055c357867101e607ac176812f0e5500260078001000e00243ab8467060e0d541ca822a8013003c0008355000e1ddc3b38395057d00063a7800900e20bf4000400b800e1d5a000c6ed01aa027c0018021000a04ec00580a500010026038801300121d3a009c00f000e1a8c2ad84f708c217bc35286a70d5e1ab440f8845104a18dc338864104721d74009801700d61d5c0fa82f3144a06840d38029097e13042588799074a292200bc92f0619004e00780070eee1d9c37682f3144a1c4425f823e8013003c003855b000600840e180db00121d5c233810d0d4e20940f48705125e233c345838700c1002601080030386036c34380bd014615442924007800e082c0048017001e001c00480390026007423085590422021c3c1809f09ee07741ae85ef0d4a1ac435386ad1082207c42285ed102a190411c802303d2080436a87610142103c4ab8995043e149c06b81a7008e224428e4023858a1d2200ec04f0101005e003809f06d602c418f826b0255004e0038063013e04141b683b300460a0a004c0090416001a004c007001a002400380170422027c06c82cf079e00740098a08803b003c57285ef0d5e19c41f4839700e5004e003804d004900260038013001201c200bc007001a0354003800d00e207a40484013806e001c03b800a80130374019803701720da41d683bd00120a62005c09f009a1eec06480a50059001e00b801d005e002c0078013000e026c1d0802700621a9c2f7808b06a20d74058826b0256012418f82bd0a920a742788acf04e2046c374403180260e844128b310115002e00e802f001e001c009800b016600fc01e808b04ee00c4374403d801e0e8423085630ab60d740d780c30bde007c06686a7095e12f440a803c807f1bec0f580310e7100f6044835d02d5002e0078563000e004c184807701360e842c686b7108a00f418186e908d208ac1a8800a807b003c08080b7018a00ee0cc82d4803b001c00e803581d601c2013c00706d602c4135812b00920c7c2a5829d069e002403280b2803b001c00980710066007401d807513de14940e0862d01ce047c07a803e803b003c0198013000e00bc2b18057006a0dac2ad809d119e254c35b808f108a07a400e821b0b7e1a2c05780bd00f600f412d811d00a2009a01ac0570ac6001c01a80b3061201dc46786b7108a002e005800f0ab60fec1e7876b13c214ba02bc02f00260e843a74035800e0daa017c00f000e0db40988105006e004c18e80b9026e0e1c03680350bba0504017801b00ae13dc232811901162cc40d289aa80af04c40be403580ce0524404800f0ab602e41c38037011e1dd43c88461003e015c2558035022e029a033c0b9070e04940c6806900cd01b61b6831d026e041414a80b104d60024095832e80d307a437481e9159e015c07e82a480cf003c04787910e56156423080570066051c0e8405f801e11840424007800e005e382830d0062080a003c00f0026005c02f803105fe1ba40038ae508d22c442b486fc8063073c019804b0061017e01b831d017204941b485dd0282173c1be80b50c160b6c07480ba805f012c0814017802e01c2012c0770266017a00bc00f002e004c01985590e9e009452a81e900da118404c4025801e156401986ed011201b423080690ee9005e0098071024a02e401b8033054a02b401e80af017a0b6c36881c30625004e0fb80128017002c3b5808280270c340c78013004a08fc00b806700e2003c2ac80e50242158c049818d08c212fc27b890b116a0bb435b86bd108a21042cf855f079e025200bc0170e7200dc0d5401783d21bec10c8017022600ba012c00f0ab2004c07287630daa023c395823f004a1db409085630126063423084bf00b6030c0d785ef003e069c0d080cd044221041c6839d081e149a049c00f0066043c0e1808d046208d2012c219002e044c012401383ee004a02fc76b02ba017a009c30d001e004c1aa81ff072a024c03881e900661bbc2b489530133000c0e180db015e1a2a049c00f00260e541aa81ff0ec215a44a980710123000c04c8069838602bc06d868680cb1524055401383ee1d3c0fb801300e100d625584bf01de1dd2016c5490aa2015c4a34013822600d40168013024900b60898033006e01940f4802f002e00b42b481ff0ddd00b60078387005a254c07c800280cb044c0198025002e0b5c032879100ae) (q (ReplayFast.packedGroup 5 0xd6c2b6855f035e09f435286a70d5a210410f88150c82103c4ce80a1002d003600280188017001400881610002082c0f58743004200160088001039e0014004c22703ca002400780b1063e0af414e81990a250026008822701620af43b58222800b003c000808b002a006c2b1800704f6119c005809b000a002453d835100250016059800f0002006c2338015039e002c04d8011000e09ec0028351008220cc18e83d9026e1dac567808d0152025c252868b0a5a0c3c0154005801e000400d8467002a002c04d800d0ab6001c002855f070e1a9c41288b50956025c02280110002022c18e8367160204dc015876b00a6066a009c6b7002620ca00dc0070dea010400487b5001a0c0a004c00f0002022c2f780090d4d0046007801d003e005400082270116001c2ac820b0e0a1edc23381eb003604f401280b30d1a0bcc13780230021007e0078001003a089c4fa8135000e1564351801f03ee00943e48b110ac2044420140258002001c0e180bf018224d411a401f801e1564000808b000e007c233810d0d4e209400a807915c2063200fc00f0ab2161c000808b000e065c02f87b4803b001c351801d003e02cc4c8800f08c200542ad8001000e082c38287b705e6008404d80238cf62aec07940218002073c292805d03f6012c105808b063a09bc3468139083a041c065401f803a0066000820b0e0a080c006c001000e012c09680b70386015405f80c1001a0064297806f00850076007855b0002001c2b18015073624bc5888953000a1b0422b87c90dea1ed433881b1009604b40e1871105aa28ea00ac1f70001003601d800e800b0afc0074001800200d40c780048013209453d4005801200140008007001a034c007855904f6158c53d86b70d7a2114420875703d2262c3ac83cf0ede1bea009c8451319003611f8783001200140068307000e00542b18012802b010416f86fa8027003c4a983a10e99003611f878300120014183800f00020d9c18e8137000e09ec2b1800d008207f441986ef079e0f644c58acf0d92016441282a5002a075a006c00f0ac60c741b38953070e01fa005c359074208aa004c18d00e2000401080070246003c118808d0351001600080050016003400784f7000e1d9c23387630002023c376800904021d842b680130eda021c0ab81af04fa1a9c3568841019a2054320840f133a266400bc0230945004e1b383b3063a1c64152833c80131b540048776801b00040058005001e00043c187770ac6001c13d808f0dda030c01e83cf0ede1db2005c00f000a001c3b384670daa08443bb823f011e002600784bf0ac6156402d81af0186007c0d081a7019a) (ReplayFast.packedGroup 1 0x2200040e78009000a00440b0800b001a0c0c007855b000a0044000808b000e082c0fd80150182000c3d187b70fbe1e2c03e84f708c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446757 : (runProg 6 (evenMask 217) (s2446757,get4 s2446757 0) p2446757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h58 h60 h64 h75 h91 h94 h96 h107 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2446757 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u96 (R u94 Z1530 94) 96),(R Z2485 u128 128),Z3534⟩,⟨Z447,Z1820,Z2676,Z3784⟩,⟨Z869,Z2049,Z2832,(R Z3955 u76 76)⟩,⟨(R u7 Z1135 7),(R u101 Z2313 101),(R u121 Z3149 121),Z4056⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1574 u27 27) u32 32),Z2541,Z3632⟩,⟨(R u28 Z565 28),Z1869,(R u101 Z2736 101),Z3835⟩,⟨Z904,(R u121 (R u107 Z2102 107) 121),(R Z2885 u64 64),Z3975⟩,⟨Z1186,Z2348,(R Z3233 u64 64),Z4096⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u101 (R u65 Z1698 65) 101),Z2616,Z3668⟩,⟨(R Z678 u30 30),(R u101 (R Z1904 u69 69) 101),Z2769,Z3878⟩,⟨(R u91 Z954 91),(R Z2168 u122 122),(R u57 Z2926 57),Z3995⟩,⟨(R u96 Z1225 96),Z2374,Z3327,Z4119⟩⟩,⟨⟨Z334,Z1754,(R u60 Z2652 60),Z3742⟩,⟨(R Z783 u32 32),(R u37 (R u7 Z1973 7) 37),Z2796,Z3931⟩,⟨Z1025,Z2241,Z3105,Z4018⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2432 u79 79),Z3433,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 (R u94 Z1538 94) 96),(R u57 Z2490 57),Z3564⟩,⟨Z453,Z1837,Z2683,Z3791⟩,⟨Z882,Z2054,Z2839,Z3960⟩,⟨(R u7 Z1146 7),Z2330,(R (R Z3179 u58 58) u64 64),Z4061⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1588 96),(R Z2566 u58 58),Z3644⟩,⟨Z605,(R u37 Z1879 37),(R u101 Z2746 101),Z3860⟩,⟨Z908,(R Z2138 u58 58),(R Z2906 u128 128),Z3980⟩,⟨(R Z1203 u32 32),Z2358,Z3253,Z4103⟩⟩,⟨⟨Z264,Z1724,Z2627,Z3691⟩,⟨(R u7 Z714 7),(R u37 Z1910 37),Z2780,Z3882⟩,⟨Z970,(R u107 (R u75 Z2205 75) 107),(R u121 Z2939 121),Z4001⟩,⟨(R u57 Z1242 57),Z2379,Z3337,Z4123⟩⟩,⟨⟨(R u71 Z363 71),Z1758,(R u60 Z2656 60),Z3757⟩,⟨(R (R Z806 u76 76) u79 79),(R u101 (R u71 Z1999 71) 101),Z2802,(R Z3940 u76 76)⟩,⟨(R Z1073 u69 69),(R u107 Z2251 107),(R u57 Z3112 57),Z4023⟩,⟨(R u60 (R u28 Z1410 28) 60),(R Z2458 u64 64),Z3443,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 (R u94 Z1542 94) 96),(R u57 Z2503 57),Z3570⟩,⟨Z483,Z1844,Z2692,Z3823⟩,⟨Z892,Z2059,Z2850,Z3966⟩,⟨(R u71 Z1163 71),Z2339,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4083⟩⟩,⟨⟨Z156,(R u96 (R u94 Z1634 94) 96),Z2583,Z3652⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u101 Z1890 101),Z2757,Z3864⟩,⟨Z913,(R Z2143 u58 58),(R Z2911 u128 128),Z3986⟩,⟨(R u96 Z1213 96),Z2366,(R (R Z3262 u123 123) u128 128),Z4108⟩⟩,⟨⟨(R Z297 u69 69),Z1732,(R Z2644 u123 123),Z3701⟩,⟨Z759,(R u101 Z1932 101),Z2786,Z3897⟩,⟨Z993,Z2223,(R u121 Z2943 121),Z4007⟩,⟨(R u121 Z1270 121),Z2385,Z3352,Z4129⟩⟩,⟨⟨(R u71 Z368 71),Z1763,(R u60 Z2661 60),Z3762⟩,⟨(R u65 Z840 65),Z2025,Z2806,(R Z3946 u76 76)⟩,⟨Z1083,Z2276,(R u57 Z3124 57),Z4028⟩,⟨(R Z1469 u30 30),Z2468,Z3472,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u94 Z1551 94),(R u121 Z2525 121),Z3591⟩,⟨(R (R Z487 u73 73) u76 76),Z1865,Z2722,Z3828⟩,⟨Z899,(R u57 Z2074 57),Z2862,Z3970⟩,⟨(R u71 Z1174 71),Z2344,(R (R Z3205 u122 122) u128 128),Z4092⟩⟩,⟨⟨Z179,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3661⟩,⟨Z656,(R u101 Z1896 101),Z2765,Z3874⟩,⟨(R u91 Z945 91),Z2161,(R u57 Z2922 57),Z3990⟩,⟨Z1220,Z2370,Z3319,Z4113⟩⟩,⟨⟨(R u7 Z316 7),Z1750,Z2648,Z3712⟩,⟨Z771,(R u101 Z1937 101),Z2792,Z3921⟩,⟨(R Z1020 u92 92),(R u60 Z2237 60),(R u60 (R u57 Z3001 57) 60),Z4012⟩,⟨Z1288,(R u107 Z2409 107),Z3384,Z4134⟩⟩,⟨⟨(R u1 Z392 1),(R u107 Z1799 107),(R u60 Z2665 60),Z3778⟩,⟨(R u65 Z853 65),Z2033,Z2813,(R Z3950 u76 76)⟩,⟨Z1099,(R u101 Z2304 101),(R u121 Z3138 121),Z4033⟩,⟨Z1499,Z2479,Z3505,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u94 Z1531 94),(R Z2486 u128 128),Z3545⟩,⟨Z450,Z1829,Z2677,Z3786⟩,⟨Z871,Z2050,Z2833,(R Z3956 u76 76)⟩,⟨(R u7 Z1137 7),(R u101 Z2316 101),(R u121 Z3150 121),Z4058⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u91 Z1580 91) 96),(R Z2562 u58 58),Z3633⟩,⟨(R Z568 u11 11),Z1870,(R u101 Z2738 101),Z3854⟩,⟨Z905,Z2117,Z2888,Z3976⟩,⟨Z1194,Z2349,(R Z3234 u64 64),Z4099⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u101 (R u65 Z1703 65) 101),Z2618,Z3670⟩,⟨(R u94 Z694 94),(R u37 Z1906 37),Z2771,Z3879⟩,⟨(R u91 Z958 91),(R Z2169 u122 122),(R u57 Z2927 57),Z3997⟩,⟨(R u96 Z1226 96),Z2376,Z3328,Z4120⟩⟩,⟨⟨(R u7 Z338 7),Z1755,Z2653,Z3753⟩,⟨(R u96 Z798 96),(R u37 (R u7 Z1974 7) 37),Z2797,Z3935⟩,⟨Z1028,(R u60 Z2242 60),(R u57 Z3106 57),Z4020⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2435,Z3436,Z4147⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u96 (R u94 Z1539 94) 96),(R u57 Z2493 57),Z3566⟩,⟨Z457,Z1839,Z2685,Z3801⟩,⟨Z883,Z2055,Z2841,Z3961⟩,⟨(R u7 Z1148 7),Z2333,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4063⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u91 Z1590 91),(R Z2567 u58 58),Z3645⟩,⟨Z609,(R u37 Z1880 37),Z2753,Z3861⟩,⟨Z909,(R Z2140 u58 58),(R Z2907 u128 128),Z3981⟩,⟨(R Z1207 u32 32),Z2359,(R (R Z3258 u123 123) u128 128),Z4104⟩⟩,⟨⟨Z267,Z1726,Z2633,Z3692⟩,⟨(R u7 Z720 7),(R u37 Z1912 37),Z2781,Z3883⟩,⟨(R u28 Z979 28),(R u107 (R u75 Z2209 75) 107),(R u121 Z2940 121),Z4004⟩,⟨(R u57 Z1253 57),Z2380,Z3338,Z4124⟩⟩,⟨⟨(R u71 Z365 71),Z1759,(R u60 Z2658 60),Z3758⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),Z2803,(R Z3941 u76 76)⟩,⟨(R Z1075 u69 69),(R u107 Z2254 107),(R u57 Z3117 57),Z4024⟩,⟨(R u60 (R u28 Z1414 28) 60),(R Z2460 u64 64),Z3446,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u94 Z1543 94),(R u121 Z2516 121),Z3581⟩,⟨Z484,Z1845,(R Z2697 u124 124),Z3824⟩,⟨Z894,Z2061,Z2855,Z3967⟩,⟨(R u71 Z1165 71),Z2340,Z3192,Z4086⟩⟩,⟨⟨Z159,(R u96 (R u94 Z1635 94) 96),(R Z2588 u122 122),Z3653⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u101 Z1891 101),Z2760,Z3866⟩,⟨Z915,Z2145,(R u57 Z2919 57),Z3987⟩,⟨Z1215,Z2367,(R Z3263 u123 123),Z4109⟩⟩,⟨⟨(R Z298 u69 69),Z1734,(R Z2645 u123 123),Z3703⟩,⟨Z762,(R u101 Z1933 101),Z2788,Z3899⟩,⟨Z1000,Z2234,(R u121 Z2944 121),Z4008⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2392,Z3353,Z4130⟩⟩,⟨⟨(R u71 Z369 71),Z1765,(R u60 Z2662 60),Z3763⟩,⟨(R u65 Z845 65),Z2028,Z2807,(R Z3947 u76 76)⟩,⟨Z1089,(R u37 Z2278 37),(R u121 Z3132 121),Z4029⟩,⟨(R Z1470 u30 30),Z2470,Z3481,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,(R u121 Z2529 121),Z3610⟩,⟨(R (R Z488 u73 73) u76 76),Z1866,(R u101 Z2729 101),Z3829⟩,⟨Z901,(R Z2086 u43 43),(R Z2880 u64 64),Z3971⟩,⟨(R u71 Z1175 71),Z2345,Z3211,Z4093⟩⟩,⟨⟨Z180,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3663⟩,⟨(R Z673 u30 30),(R u101 Z1898 101),Z2766,Z3875⟩,⟨Z947,(R Z2164 u122 122),(R u57 Z2923 57),Z3992⟩,⟨Z1221,Z2371,Z3321,Z4114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1751,(R u60 Z2649 60),Z3713⟩,⟨Z773,(R u101 Z1939 101),Z2793,Z3925⟩,⟨(R Z1021 u92 92),Z2238,(R u57 Z3010 57),Z4013⟩,⟨(R u28 Z1302 28),Z2411,Z3385,Z4135⟩⟩,⟨⟨(R u1 Z396 1),(R Z1814 u67 67),Z2666,Z3780⟩,⟨Z859,Z2034,Z2815,(R Z3951 u76 76)⟩,⟨(R Z1102 u30 30),(R u101 Z2307 101),(R u121 Z3142 121),Z4053⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z2482 u128 128),Z3515,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u94 Z1532 94),(R Z2487 u128 128),Z3551⟩,⟨Z451,Z1830,Z2679,Z3787⟩,⟨Z877,Z2051,Z2834,(R Z3958 u76 76)⟩,⟨(R u7 Z1139 7),Z2325,Z3155,Z4059⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u91 Z1584 91) 96),(R Z2563 u58 58),Z3635⟩,⟨Z599,(R u37 Z1873 37),(R u101 Z2740 101),Z3858⟩,⟨Z906,Z2126,Z2897,Z3978⟩,⟨Z1195,Z2354,Z3237,Z4100⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u101 (R u65 Z1704 65) 101),Z2619,Z3675⟩,⟨(R u94 Z698 94),(R u37 Z1907 37),Z2772,Z3880⟩,⟨(R u91 Z961 91),(R u107 Z2201 107),(R u57 Z2928 57),Z3998⟩,⟨Z1227,Z2377,Z3331,Z4121⟩⟩,⟨⟨(R u7 Z343 7),Z1756,Z2654,Z3754⟩,⟨(R u96 Z800 96),(R u101 (R u71 Z1988 71) 101),Z2799,Z3937⟩,⟨Z1032,(R u60 Z2243 60),(R u57 Z3110 57),Z4021⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2440,Z3437,Z4148⟩⟩⟩,⟨⟨⟨Z35,(R u96 (R u94 Z1540 94) 96),(R u57 Z2497 57),Z3568⟩,⟨Z458,Z1840,Z2686,Z3805⟩,⟨Z884,Z2056,Z2843,Z3962⟩,⟨(R u7 Z1149 7),Z2335,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4064⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u91 Z1592 91),Z2568,Z3649⟩,⟨(R Z620 u5 5),(R u37 (R Z1888 u5 5) 37),Z2754,Z3862⟩,⟨Z910,(R Z2141 u58 58),(R Z2909 u128 128),Z3983⟩,⟨Z1209,Z2361,(R (R Z3259 u123 123) u128 128),Z4105⟩⟩,⟨⟨(R Z269 u5 5),Z1728,(R Z2641 u123 123),Z3694⟩,⟨(R u7 Z725 7),(R u37 Z1913 37),Z2783,Z3885⟩,⟨(R u28 Z985 28),(R u107 (R u75 Z2214 75) 107),(R u121 Z2941 121),Z4005⟩,⟨(R u57 Z1254 57),Z2381,Z3339,Z4125⟩⟩,⟨⟨(R u71 Z366 71),Z1760,Z2659,Z3759⟩,⟨(R u1 Z814 1),Z2011,Z2804,(R Z3942 u76 76)⟩,⟨Z1076,Z2260,(R u57 Z3118 57),Z4025⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),(R Z2461 u64 64),Z3458,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u94 Z1544 94),(R u121 Z2519 121),Z3583⟩,⟨Z485,Z1846,(R Z2698 u124 124),Z3826⟩,⟨Z895,Z2064,Z2858,Z3968⟩,⟨(R u71 Z1167 71),Z2341,(R u94 Z3193 94),Z4090⟩⟩,⟨⟨Z162,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2589 u122 122),Z3656⟩,⟨Z652,(R u101 Z1892 101),Z2762,Z3868⟩,⟨Z917,Z2148,(R u57 Z2920 57),Z3988⟩,⟨(R u96 Z1217 96),Z2368,Z3317,Z4110⟩⟩,⟨⟨(R u7 Z306 7),Z1735,(R Z2646 u123 123),Z3708⟩,⟨Z765,(R u101 Z1934 101),Z2790,Z3903⟩,⟨(R Z1017 u92 92),(R u60 Z2235 60),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4010⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2404 u43 43),Z3372,Z4131⟩⟩,⟨⟨(R u71 Z370 71),(R Z1787 u43 43),Z2663,Z3775⟩,⟨(R u65 Z847 65),Z2029,Z2808,(R Z3948 u76 76)⟩,⟨Z1095,(R u37 Z2294 37),(R u121 Z3136 121),Z4030⟩,⟨(R Z1471 u30 30),Z2474,Z3498,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1568,(R u121 Z2532 121),Z3613⟩,⟨(R (R Z489 u73 73) u76 76),Z1867,(R u101 Z2732 101),Z3830⟩,⟨Z902,(R u121 (R u107 Z2093 107) 121),(R Z2881 u64 64),Z3973⟩,⟨Z1182,Z2346,Z3231,Z4094⟩⟩,⟨⟨Z183,(R u37 (R u1 Z1678 1) 37),Z2594,Z3665⟩,⟨(R Z675 u30 30),(R u101 Z1899 101),Z2767,Z3876⟩,⟨(R u91 Z948 91),(R Z2166 u122 122),(R u57 Z2924 57),Z3993⟩,⟨(R u96 Z1222 96),Z2372,Z3322,Z4115⟩⟩,⟨⟨(R u71 Z321 71),Z1752,Z2650,Z3715⟩,⟨Z776,(R u37 (R u7 Z1962 7) 37),Z2794,Z3927⟩,⟨(R Z1022 u92 92),(R u60 Z2239 60),(R u60 (R u28 Z3072 28) 60),Z4015⟩,⟨(R (R Z1313 u30 30) u58 58),(R u107 Z2414 107),Z3386,Z4136⟩⟩,⟨⟨Z440,Z1818,(R u60 Z2667 60),Z3782⟩,⟨Z864,Z2035,Z2817,(R Z3953 u76 76)⟩,⟨(R u94 Z1120 94),(R u101 Z2310 101),(R u121 Z3143 121),Z4054⟩,⟨(R u96 (R u94 Z1528 94) 96),Z2483,Z3524,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 (R u94 Z1537 94) 96),Z2488,Z3563⟩,⟨Z452,Z1836,Z2680,Z3789⟩,⟨Z881,Z2052,Z2837,(R Z3959 u76 76)⟩,⟨(R u7 Z1145 7),Z2329,Z3158,Z4060⟩⟩,⟨⟨Z87,(R u96 (R u91 Z1586 91) 96),(R Z2565 u58 58),Z3639⟩,⟨Z602,(R u37 Z1875 37),(R u101 Z2742 101),Z3859⟩,⟨Z907,Z2135,Z2901,Z3979⟩,⟨Z1198,Z2356,Z3251,Z4102⟩⟩,⟨⟨Z261,Z1712,Z2624,Z3690⟩,⟨(R u7 Z713 7),(R u37 Z1909 37),Z2773,Z3881⟩,⟨(R Z966 u67 67),(R u107 (R u75 Z2203 75) 107),(R (R u57 Z2929 57) u58 58),Z3999⟩,⟨(R u96 Z1228 96),Z2378,Z3333,Z4122⟩⟩,⟨⟨(R u7 Z344 7),Z1757,(R u60 Z2655 60),Z3756⟩,⟨(R u96 Z804 96),(R u101 (R u71 Z1997 71) 101),Z2801,(R Z3939 u76 76)⟩,⟨(R Z1049 u5 5),(R u107 Z2250 107),(R u57 Z3111 57),Z4022⟩,⟨(R u60 (R u28 Z1409 28) 60),(R Z2456 u64 64),Z3439,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 (R u94 Z1541 94) 96),(R u57 Z2499 57),Z3569⟩,⟨Z459,Z1843,Z2689,Z3806⟩,⟨Z891,Z2057,Z2847,Z3964⟩,⟨(R u71 Z1161 71),Z2336,(R (R Z3183 u30 30) u58 58),Z4080⟩⟩,⟨⟨Z141,(R u91 Z1597 91),Z2577,Z3651⟩,⟨(R Z625 u5 5),(R u101 Z1889 101),Z2755,Z3863⟩,⟨Z911,(R Z2142 u58 58),(R Z2910 u128 128),Z3985⟩,⟨(R u96 Z1210 96),Z2362,(R (R Z3260 u123 123) u128 128),Z4107⟩⟩,⟨⟨Z286,Z1729,(R Z2642 u123 123),Z3696⟩,⟨Z758,Z1931,Z2784,(R Z3895 u76 76)⟩,⟨(R u28 Z988 28),(R (R u107 Z2217 107) u123 123),(R u121 Z2942 121),Z4006⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2382,Z3351,Z4128⟩⟩,⟨⟨(R u71 Z367 71),Z1761,Z2660,Z3760⟩,⟨Z833,Z2022,Z2805,(R Z3944 u76 76)⟩,⟨Z1077,(R (R Z2275 u76 76) u124 124),(R u57 Z3123 57),Z4027⟩,⟨(R Z1468 u30 30),Z2465,Z3469,Z4154⟩⟩⟩,⟨⟨⟨Z61,(R u94 Z1545 94),(R u121 Z2523 121),Z3589⟩,⟨Z486,Z1857,Z2700,Z3827⟩,⟨Z897,(R u57 Z2070 57),Z2859,Z3969⟩,⟨(R u71 Z1171 71),Z2342,(R u94 Z3204 94),Z4091⟩⟩,⟨⟨Z164,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3658⟩,⟨Z653,(R u101 Z1895 101),Z2764,Z3873⟩,⟨(R Z938 u27 27),Z2158,(R u57 Z2921 57),Z3989⟩,⟨(R u96 Z1219 96),Z2369,Z3318,Z4112⟩⟩,⟨⟨(R u7 Z315 7),Z1749,Z2647,Z3710⟩,⟨Z769,(R u101 Z1936 101),Z2791,Z3915⟩,⟨(R Z1018 u92 92),Z2236,(R u60 (R u57 Z3000 57) 60),Z4011⟩,⟨(R u121 Z1279 121),(R Z2408 u43 43),Z3382,Z4133⟩⟩,⟨⟨Z386,(R Z1791 u43 43),(R u60 Z2664 60),Z3776⟩,⟨(R u65 Z849 65),Z2031,Z2811,(R Z3949 u76 76)⟩,⟨(R Z1098 u30 30),Z2299,(R u121 Z3137 121),Z4032⟩,⟨(R Z1472 u30 30),Z2476,Z3501,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1569,Z2537,Z3620⟩,⟨(R u28 Z563 28),Z1868,(R u101 Z2734 101),Z3833⟩,⟨Z903,(R u121 Z2096 121),(R Z2884 u64 64),Z3974⟩,⟨Z1183,Z2347,(R Z3232 u64 64),Z4095⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1692 65) 101),Z2615,Z3666⟩,⟨(R Z677 u30 30),(R u101 Z1901 101),Z2768,Z3877⟩,⟨(R u91 Z952 91),(R Z2167 u122 122),(R u57 Z2925 57),Z3994⟩,⟨(R u96 Z1223 96),Z2373,Z3324,Z4118⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1753,Z2651,Z3733⟩,⟨(R Z779 u32 32),(R u37 (R u7 Z1971 7) 37),Z2795,Z3929⟩,⟨Z1023,(R u60 Z2240 60),(R (R u60 (R Z3073 u58 58) 60) u64 64),Z4016⟩,⟨(R u94 Z1331 94),(R u107 Z2420 107),Z3390,Z4138⟩⟩,⟨⟨Z441,Z1819,Z2674,Z3783⟩,⟨Z868,Z2048,Z2824,(R Z3954 u76 76)⟩,⟨(R u94 Z1122 94),(R u101 Z2311 101),(R u121 Z3144 121),Z4055⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z2484 u128 128),Z3531,Z4167⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446757 ok2446757)
