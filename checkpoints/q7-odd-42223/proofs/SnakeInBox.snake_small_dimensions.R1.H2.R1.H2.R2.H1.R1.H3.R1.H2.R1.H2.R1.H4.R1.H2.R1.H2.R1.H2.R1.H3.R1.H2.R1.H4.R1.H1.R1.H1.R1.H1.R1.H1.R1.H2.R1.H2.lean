import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2446780 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16643981319) (lf 286725) (lf 286725)) (lf 1343636) (lf 16846151899) (lf 141303956185305)) (node (node (lf 1728663) (lf 12482797626) (lf 1728663) (lf 1728663)) (lf 17248542909) (lf 53332690051153) (lf 141304358904033)) (node (node (lf 8117414157133615939732) (lf 138552827412566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 876623) (lf 132506789404901) (lf 3326251)) (node (lf 1400875) (lf 46734814781461) (lf 69826438324327) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 136349643374616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1126004373065261210) (lf 53332555702301) (lf 17114833147)) (node (node (lf 14295474325) (lf 15033172035) (lf 14295474325) (lf 14295474325)) (lf 46734412161093) (lf 9445746397716005191840) (lf 3227907)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 7315628109) (lf 15906726115) (lf 3227973)) (node (lf 90673421238057828838834188) (lf 12618104422856248672326) (lf 9372022478413690945710) (lf 3285391))) (node (node (node (lf 112160656195725) (lf 136349911810076) (lf 112160656195725) (lf 112160656195725)) (lf 103916399599773) (lf 139103322218653) (lf 141304224768237)) (node (node (lf 10330320810210796666888) (lf 138551887888456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 125358017413317) (lf 59930162274341) (lf 3162383)) (node (lf 10805813401) (lf 1695943) (lf 62129722662957) (lf 3342667)) (node (lf 4228243495) (lf 119311441764505) (lf 132507057856689) (lf 3449251))) (node (node (node (lf 5435957257) (lf 16912449576) (lf 5435957257) (lf 5435957257)) (lf 1432213954964602910) (lf 69825364451415) (lf 115457101795695841518534718)) (node (node (lf 120409073885339) (lf 16913129596) (lf 120409073885339) (lf 120409073885339)) (lf 1477224663142154248) (lf 1892455) (lf 3522845)) (node (lf 55528088969221) (lf 132506252353737) (lf 139104396091597) (lf 3473751)) (node (lf 26941055115281) (lf 136903761928345) (lf 811091) (lf 3441023)))) (node (node (node (node (lf 2483200005) (lf 94568200896536) (lf 2483200005) (lf 2483200005)) (lf 1556646) (lf 9224371956933029675162) (lf 16712007896)) (node (node (lf 46731190542357) (lf 116560715481146) (lf 46731190542357) (lf 46731190542357)) (lf 17248526513) (lf 1585320401457250336) (lf 141304224751841)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 1925325) (lf 132506789404873) (lf 3178801)) (node (lf 58826892337187) (lf 12544200348022960848916) (lf 110621361574202983892762670) (lf 3359079))) (node (node (node (lf 13422952585) (lf 94568469331996) (lf 13422952585) (lf 13422952585)) (lf 33539064438813) (lf 68725718556701) (lf 17114816747)) (node (node (lf 1252047977422446598) (lf 16643981379) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 55530236715013) (lf 1859683) (lf 3326211)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 15906513101) (lf 16846282987) (lf 3342663)) (node (lf 130304007577771) (lf 119311441748119) (lf 62129722499121) (lf 3408241))) (node (node (node (lf 647199) (lf 12482723880) (lf 647199) (lf 647199)) (lf 2072765) (lf 8265136760400524181660) (lf 1153060609606910172)) (node (node (lf 720660063086346376) (lf 14362001487) (lf 720660063086346376) (lf 720660063086346376)) (lf 56630687899719) (lf 13134568224772871192612) (lf 3293455)) (node (lf 10805780625) (lf 53331750395977) (lf 68726792429645) (lf 3244369)) (node (lf 12819243183) (lf 136903762043081) (lf 9445818464107210014896) (lf 3187075))) (node (node (node (lf 11879456909) (lf 109962706092076) (lf 11879456909) (lf 11879456909)) (lf 17114325179) (lf 105784551419033653416149022) (lf 140203773386943)) (node (node (lf 18143888236565) (lf 123159530176596) (lf 18143888236565) (lf 18143888236565)) (lf 119310502125705) (lf 13208400242012121219110) (lf 3359011)) (node (lf 56627600613411) (lf 8855378520966094717072) (lf 139104127590573) (lf 3391835)) (node (lf 11215841098488869093392) (lf 9150562459341049888920) (lf 2056419) (lf 10469212167)))) (node (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 20938293272) (lf 53332555816989) (lf 8389615723)) (node (node (lf 1253525) (lf 126456320278586) (lf 1253525) (lf 1253525)) (lf 1153025970829394080) (lf 123710025179297) (lf 17249050849)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 128657491869900) (lf 136904835899593) (lf 3359035)) (node (lf 102816082665643) (lf 119311307415701) (lf 140203907735783) (lf 3506535))) (node (node (node (lf 24740957888517) (lf 10469629980) (lf 24740957888517) (lf 24740957888517)) (lf 1423171021246398492) (lf 123709890977949) (lf 16846119099)) (node (node (lf 14429659287) (lf 13893173320) (lf 14429659287) (lf 14429659287)) (lf 97926090784102505085681668) (lf 7181492323) (lf 3449251)) (node (lf 53328528777233) (lf 14832738445) (lf 62129722712165) (lf 3457353)) (node (lf 6936768500368374268044) (lf 999917878962176198) (lf 1657386792661942320) (lf 3506545))) (node (node (node (lf 1433745) (lf 1695784) (lf 1433745) (lf 1433745)) (lf 12684992669) (lf 9298167940976408625308) (lf 1153060608667254972)) (node (node (lf 972865490711117960) (lf 15302516836) (lf 972865490711117960) (lf 972865490711117960)) (lf 127008023060679) (lf 130307497681061) (lf 3277079)) (node (lf 8264866511433774596240) (lf 53331750363153) (lf 132507057873125) (lf 3391829)) (node (lf 16040452267) (lf 136904298930389) (lf 9445818463007429755056) (lf 3416479))) (node (node (node (lf 11879587985) (lf 117659287601196) (lf 11879587985) (lf 11879587985)) (lf 17114325167) (lf 140202833862871) (lf 1153061708313116862)) (node (node (lf 85837127663781805736280084) (lf 136353669906516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7969930299079227113608) (lf 131407277777063) (lf 3375401)) (node (lf 15503581351) (lf 6107619411) (lf 9298226494919463764140) (lf 3408225)) (node (lf 16174686381) (lf 6376087579) (lf 8523817079) (lf 13422362631)))) (node (node (node (node (lf 40134925950981) (lf 123155503644696) (lf 40134925950981) (lf 40134925950981)) (lf 94905178124558541550600218) (lf 53332555767885) (lf 8523833435)) (node (node (lf 1745045) (lf 139650460008506) (lf 1745045) (lf 1745045)) (lf 581699) (lf 123709890896033) (lf 17248952545)) (node (node (lf 12819112095) (lf 139653278580836) (lf 12819112095) (lf 12819112095)) (lf 7315529805) (lf 1925227) (lf 3350935)) (node (lf 1417261) (lf 990909030104334484) (lf 140203773485231) (lf 3539307))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 16980091067) (lf 139103322218709) (lf 1711436586065690684)) (node (node (lf 1253401) (lf 125357748158536) (lf 1253401) (lf 1253401)) (lf 125907840344261) (lf 15772475619) (lf 3178761)) (node (lf 10805829789) (lf 647239) (lf 59930565189677) (lf 3195211)) (node (lf 4228259887) (lf 999917328870719638) (lf 132507192074449) (lf 3252619))) (node (node (node (lf 113261375897744) (lf 15301640232) (lf 113261375897744) (lf 113261375897744)) (lf 1564735) (lf 53332690034719) (lf 14093884496544902529086)) (node (node (lf 1270046982769180699) (lf 16107823216) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1646665) (lf 1062977070778040516) (lf 3522841)) (node (lf 55528088969251) (lf 101553901283135817486237712) (lf 139104127639725) (lf 3539285)) (node (lf 1450033) (lf 136903762026649) (lf 974899) (lf 3539325))) (node (node (node (lf 1237141) (lf 131952938975276) (lf 1237141) (lf 1237141)) (lf 17114325167) (lf 8265145767599913156766) (lf 17249067261)) (node (node (lf 88521223397517) (lf 125358687682646) (lf 88521223397517) (lf 88521223397517)) (lf 8560262142083443753096) (lf 1071984270166999238) (lf 3522857)) (node (lf 22542605918217) (lf 14698602707) (lf 62129856929839) (lf 3514795)) (node (lf 12684927125) (lf 14832853203) (lf 8523800663) (lf 15033171975))))) (node (node (node (node (node (lf 1161964990027055108) (lf 16912449543) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 12617810068) (lf 14967070875) (lf 140754200363224)) (node (node (lf 115459056910484) (lf 109963645616186) (lf 115459056910484) (lf 115459056910484)) (lf 17248542897) (lf 53332555735073) (lf 17249067249)) (node (node (lf 8117414157133615939724) (lf 139652339056726) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12175328519692063703106) (lf 136904835916005) (lf 3391789)) (node (lf 32438747504683) (lf 1531274456545771588) (lf 69826438291503) (lf 3457381))) (node (node (node (lf 79791760605864921497911300) (lf 138548666662936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1126003273486385306) (lf 68725987057693) (lf 16980599019)) (node (node (lf 1237015) (lf 15301640259) (lf 1237015) (lf 1237015)) (lf 55530505183301) (lf 9445746397716005126304) (lf 3252619)) (node (node (lf 14966841503) (lf 136355548954736) (lf 14966841503) (lf 14966841503)) (lf 100344827939109294114897932) (lf 16846266603) (lf 3342661)) (node (lf 90673421238059478307602444) (lf 12618104422856248672278) (lf 1974385) (lf 3309935))) (node (node (node (lf 112161730035853) (lf 138548935098396) (lf 112161730035853) (lf 112161730035853)) (lf 139100906021037) (lf 139103053717709) (lf 141304224768189)) (node (node (lf 119307280507029) (lf 139651399532616) (lf 119307280507029) (lf 119307280507029)) (lf 125358554284229) (lf 1603340847750594628) (lf 3211535)) (node (lf 123705863938201) (lf 1827023) (lf 68727060930637) (lf 3457357)) (node (lf 7449468967) (lf 123709622509769) (lf 141303419314353) (lf 3473785))) (node (node (node (lf 5436088337) (lf 17046683688) (lf 5436088337) (lf 5436088337)) (lf 1564859) (lf 52232909938719) (lf 141304358985967)) (node (node (lf 14698373275) (lf 17046683727) (lf 14698373275) (lf 14698373275)) (lf 1477224663142137864) (lf 61029808136231) (lf 3178785)) (node (lf 15369347237) (lf 123709085524113) (lf 139104396091565) (lf 3490135)) (node (lf 62125695672361) (lf 9150593986187843240136) (lf 811059) (lf 3473791)))) (node (node (node (node (lf 4630683653) (lf 102264782405656) (lf 4630683653) (lf 4630683653)) (lf 1556630) (lf 1810525) (lf 140754200363224)) (node (node (lf 46730922074117) (lf 117660227125306) (lf 46730922074117) (lf 46730922074117)) (lf 104466222547104) (lf 1585320401323032608) (lf 17249050873)) (node (node (lf 6375612447) (lf 136354475212896) (lf 6375612447) (lf 6375612447)) (lf 1794255) (lf 136904835915977) (lf 3277113)) (node (lf 58827831877675) (lf 1531274456545656852) (lf 132507192090855) (lf 3408231))) (node (node (node (lf 13423018121) (lf 102265050841116) (lf 13423018121) (lf 13423018121)) (lf 68723570860077) (lf 68725718491165) (lf 17114816731)) (node (node (lf 1253527) (lf 16912449603) (lf 1253527) (lf 1253527)) (lf 55531042086981) (lf 6913040483) (lf 3350935)) (node (node (lf 53328528793625) (lf 139654620758136) (lf 53328528793625) (lf 53328528793625)) (lf 14832738501) (lf 16040943787) (lf 3375433)) (node (lf 130303739125925) (lf 122610110881991) (lf 1657386792662171728) (lf 3441009))) (node (node (node (lf 647215) (lf 548904) (lf 647215) (lf 647215)) (lf 12684992669) (lf 9298167940976811344028) (lf 1153060609606910140)) (node (node (lf 972865490711134356) (lf 14362992726) (lf 972865490711134356) (lf 972865490711134356)) (lf 98530627489893313900199942) (lf 1603340847750348836) (lf 3326223)) (node (lf 123705863905425) (lf 62127843418185) (lf 68726792429613) (lf 3260753)) (node (lf 16040468655) (lf 119311441666201) (lf 8892402629997261095088) (lf 3219847))) (node (node (node (lf 10805715081) (lf 11543371820) (lf 10805715081) (lf 10805715081)) (lf 1564847) (lf 123710025195735) (lf 1153061709118554334)) (node (node (lf 15944730714125) (lf 125358553464916) (lf 15944730714125) (lf 15944730714125)) (lf 128106595147913) (lf 13208400238163494748198) (lf 3522851)) (node (lf 56628003282983) (lf 1728595) (lf 139104127393965) (lf 3277151)) (node (lf 11879702701) (lf 9150593986187843141784) (lf 2056403) (lf 327687)))) (node (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 94902964506261946789871642) (lf 68725718605909) (lf 8389615707)) (node (node (lf 14295441557) (lf 131953878499386) (lf 14295441557) (lf 14295441557)) (lf 140750240481440) (lf 123710025113761) (lf 141303956250849)) (node (node (lf 6375858207) (lf 131956697071716) (lf 6375858207) (lf 6375858207)) (lf 1679437) (lf 136905372803273) (lf 3326269)) (node (lf 129205167038635) (lf 990910679573217476) (lf 132507192058031) (lf 3539303))) (node (node (node (lf 42334217805837) (lf 13892812828) (lf 42334217805837) (lf 42334217805837)) (lf 1548475) (lf 139103053766869) (lf 9372081034554964132026)) (node (node (lf 1302679) (lf 116561655005256) (lf 1302679) (lf 1302679)) (lf 97926681079912863791333380) (lf 6913024035) (lf 3482023)) (node (lf 53328528744465) (lf 15906480269) (lf 68727060930667) (lf 3490121)) (node (lf 8707709976289488486564) (lf 999917878962176150) (lf 1657386792527724592) (lf 3539313))) (node (node (node (lf 1695889) (lf 14227767336) (lf 1695889) (lf 1695889)) (lf 16980091053) (lf 1826911) (lf 2089087)) (node (node (lf 1269787) (lf 15435874383) (lf 1269787) (lf 1269787)) (lf 117661570236615) (lf 130307766132901) (lf 3326231)) (node (lf 87650737709102135901454371) (lf 62127843385361) (lf 139104396091627) (lf 3424597)) (node (lf 12819226791) (lf 123709622493337) (lf 1007735) (lf 3441021))) (node (node (node (lf 14027071633) (lf 123156845821996) (lf 14027071633) (lf 14027071633)) (lf 17114325151) (lf 123710025162911) (lf 1148555359906676926)) (node (node (lf 85837127663781805736280076) (lf 138552693194836) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8560226109437932765320) (lf 128108608413863) (lf 3408169)) (node (lf 15436464295) (lf 14430150867) (lf 1957999) (lf 3440993)) (node (lf 16174686353) (lf 6107586587) (lf 8121147495) (lf 1695751)))) (node (node (node (node (lf 40133852274697) (lf 125354526933016) (lf 40133852274697) (lf 40133852274697)) (lf 94905178115550791936065562) (lf 68725987057749) (lf 8523833403)) (node (node (lf 10537345173) (lf 13422362691) (lf 10537345173) (lf 10537345173)) (lf 680003) (lf 123709622460577) (lf 9482770506747171700960)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 6241755205) (lf 7449976939) (lf 3547567)) (node (lf 26941055131685) (lf 990910679573102740) (lf 140203773452463) (lf 3162479))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (lf 12685107373) (lf 123709890928797) (lf 1711436586065559612)) (node (node (lf 18143619768341) (lf 126457259802696) (lf 18143619768341) (lf 18143619768341)) (lf 125908377215173) (lf 128658297356515) (lf 3211529)) (node (lf 10805829785) (lf 778319) (lf 68726792478765) (lf 3244363)) (node (lf 7449485359) (lf 123709622509781) (lf 132507192074417) (lf 3375481))) (node (node (node (lf 1187857) (lf 15435874344) (lf 1187857) (lf 1187857)) (lf 69823216705583) (lf 69825498701911) (lf 14093884496544902398014)) (node (node (lf 1270064576834289691) (lf 16643981391) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 44535120453701) (lf 1062977070778040484) (lf 3162395)) (node (lf 55528357404707) (lf 101553901350691461298487312) (lf 139104396091621) (lf 3359063)) (node (lf 26941189365801) (lf 136904298930377) (lf 1007715) (lf 3359103))) (node (node (node (lf 1269909) (lf 136350985551916) (lf 1269909) (lf 1269909)) (lf 17114325151) (lf 9371954918371161129118) (lf 141304358969585)) (node (node (lf 121508719730837) (lf 126458199326806) (lf 121508719730837) (lf 121508719730837)) (lf 647245) (lf 1071984270166999206) (lf 3195179)) (node (lf 3288670247) (lf 1761491) (lf 69826572574823) (lf 3539297)) (node (lf 12617810068) (lf 16846135515) (lf 7986798679) (lf 15301640199))))) (node (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 12819161239) (lf 14698569883) (lf 17181909224)) (node (node (lf 1220629) (lf 12482895930) (lf 1220629) (lf 1220629)) (lf 17248542881) (lf 1585320401457348688) (lf 17249067233)) (node (node (lf 8117414157133615890572) (lf 125359358771296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1695949) (lf 128108608659657) (lf 3457325)) (node (lf 58827026571307) (lf 1531274456545771540) (lf 110620845065368920025317422) (lf 3506533))) (node (node (node (lf 110511187435657) (lf 139648178307096) (lf 110511187435657) (lf 110511187435657)) (lf 1126004372998013082) (lf 68725718556749) (lf 16980599003)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 55531042054213) (lf 9445746397715736690848) (lf 3285391)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 14027432133) (lf 15906726059) (lf 3211591)) (node (lf 97318390292645) (lf 12618104419007622332438) (lf 62129856946257) (lf 3342703))) (node (node (node (lf 385041) (lf 139648446742556) (lf 385041) (lf 385041)) (lf 1548461) (lf 139103053652125) (lf 139105067180253)) (node (node (lf 119307817394327) (lf 14227767375) (lf 119307817394327) (lf 119307817394327)) (lf 125358554316997) (lf 1603340847750594596) (lf 3244303)) (node (lf 10805813393) (lf 1958095) (lf 68727060930605) (lf 3178833)) (node (lf 7449600047) (lf 136904298930391) (lf 132506789224625) (lf 3506553))) (node (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (lf 12819325103) (lf 69825364451359) (lf 140204578824415)) (node (node (lf 981886983952629915) (lf 17047347326) (lf 981886983952629915) (lf 981886983952629915)) (lf 119310502125765) (lf 65427854647335) (lf 3277089)) (node (lf 15302230181) (lf 132505178546321) (lf 132507057627309) (lf 3539287)) (node (lf 62125695672337) (lf 8265118743802991411352) (lf 679987) (lf 3506559)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10201096216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1360022) (lf 53332555817045) (lf 2056315)) (node (node (lf 46731190509573) (lf 123157785346106) (lf 46731190509573) (lf 46731190509573)) (lf 140750240579760) (lf 123710025212113) (lf 141304224686305)) (node (node (lf 6375596059) (lf 138553498501216) (lf 6375596059) (lf 6375596059)) (lf 1925327) (lf 136905372803301) (lf 3309881)) (node (lf 10994736874783114616866) (lf 119311307530437) (lf 140203907735787) (lf 3424615))) (node (node (node (lf 1155085) (lf 10469531676) (lf 1155085) (lf 1155085)) (lf 68723570860061) (lf 123709890978005) (lf 17114816699)) (node (node (lf 14429659287) (lf 17046683715) (lf 14429659287) (lf 14429659287)) (lf 55530505150469) (lf 7181475939) (lf 3391749)) (node (node (lf 18143888220177) (lf 139654889193596) (lf 18143888220177) (lf 18143888220177)) (lf 15906480325) (lf 16846250155) (lf 3408201)) (node (lf 97318390243469) (lf 122610110881943) (lf 1657386792662171696) (lf 3457393))) (node (node (node (lf 9961593105864873607174) (lf 13422362664) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16980091053) (lf 9298167940976811278492) (lf 1153060609606779068)) (node (node (lf 972861642219094152) (lf 15034081376) (lf 972861642219094152) (lf 972861642219094152)) (lf 98531217785703672605851654) (lf 130307766132963) (lf 3211543)) (node (lf 15100813465) (lf 62128917192781) (lf 59930162339885) (lf 3342673)) (node (lf 11745452199) (lf 136903762043033) (lf 9445818464107209818288) (lf 3375485))) (node (node (node (lf 11879456905) (lf 13892943916) (lf 11879456905) (lf 11879456905)) (lf 1564831) (lf 140202833862875) (lf 1153061709118554302)) (node (node (lf 33537319477269) (lf 126458065109076) (lf 33537319477269) (lf 33537319477269)) (lf 128106595131529) (lf 13208400242012120989734) (lf 3211559)) (node (lf 10846892702916925472774) (lf 5839167571) (lf 8855504637150434525356) (lf 3318163)) (node (lf 16174686383) (lf 9150593986187708924056) (lf 1859795) (lf 11543085063)))) (node (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (lf 94905178124558541550665770) (lf 51133398294557) (lf 8389615675)) (node (node (lf 1286293) (lf 136351925076026) (lf 1286293) (lf 1286293)) (lf 140750106263712) (lf 141302345474265) (lf 17249018097)) (node (node (lf 10805829787) (lf 136354743648356) (lf 10805829787) (lf 10805829787)) (lf 5436448837) (lf 1080992019110461640) (lf 3277119)) (node (lf 128654538801323) (lf 990910679573217428) (lf 140203907735727) (lf 3359083))) (node (node (node (lf 9887797112474236461060) (lf 116558702215196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12685107373) (lf 139103053766813) (lf 2072701)) (node (node (lf 1761431) (lf 117661166649416) (lf 1761431) (lf 1761431)) (lf 97926681115943859833552900) (lf 15504023779) (lf 3514795)) (node (lf 10625473221738958618640) (lf 1695823) (lf 62129722712109) (lf 3539273)) (node (lf 8707709976289488486540) (lf 972895731106496662) (lf 132507192107241) (lf 3359091))) (node (node (node (lf 1433759) (lf 14362001448) (lf 1433759) (lf 1433759)) (lf 16980091037) (lf 53332690034775) (lf 69826438225983)) (node (node (lf 32437673631771) (lf 15436734566) (lf 32437673631771) (lf 32437673631771)) (lf 126457663258823) (lf 128108474179749) (lf 3375385)) (node (lf 1351717) (lf 62128917192721) (lf 132507057873069) (lf 3473749)) (node (lf 16040452263) (lf 136903762026697) (lf 974947) (lf 3473789))) (node (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (lf 12819325103) (lf 140202833862815) (lf 141304359002361)) (node (node (lf 85837127663781805736230924) (lf 139652204838996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8560262138234951729288) (lf 127008828350631) (lf 3424553)) (node (lf 26940786663461) (lf 14698586323) (lf 62129856929895) (lf 3473761)) (node (lf 1080961229026328720) (lf 104576584825608357357961242) (lf 8121147479) (lf 14227767303)))) (node (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 855787295844155546) (lf 53332555767837) (lf 8255266875)) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (lf 811075) (lf 9445746397716005191888) (lf 3187075)) (node (node (lf 12819095707) (lf 136354877866086) (lf 12819095707) (lf 12819095707)) (lf 7315497029) (lf 109412288176133265261609002) (lf 3178821)) (node (lf 90673421238059478307651620) (lf 1761367) (lf 8855513644349823500462) (lf 3211631))) (node (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (lf 12685107357) (lf 139103322218701) (lf 14020088513050138345532)) (node (node (lf 2214797333) (lf 131954818023496) (lf 2214797333) (lf 2214797333)) (lf 125908377247941) (lf 1876069) (lf 3178765)) (node (lf 123705863954585) (lf 909391) (lf 68727060930661) (lf 3260747)) (node (lf 4228243499) (lf 119311441764553) (lf 132507191877809) (lf 3408249))) (node (node (node (lf 5435957261) (lf 16107044904) (lf 5435957261) (lf 5435957261)) (lf 69823216705567) (lf 53332690001951) (lf 14093884496544365527102)) (node (node (lf 102815008792731) (lf 16644694136) (lf 102815008792731) (lf 102815008792731)) (lf 1477224663142154308) (lf 1044961022799544484) (lf 3195163)) (node (lf 24741763391493) (lf 132505178579145) (lf 132507057823949) (lf 3408215)) (node (lf 62125695688749) (lf 123709622395033) (lf 1007699) (lf 3383707))) (node (node (node (lf 1728661) (lf 138550008840236) (lf 1728661) (lf 1728661)) (lf 12819341489) (lf 9371950412022486253726) (lf 141304358969569)) (node (node (lf 6936696433977169445004) (lf 131955757547606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 745549) (lf 1044962122311188646) (lf 3244331)) (node (lf 3288670245) (lf 1794259) (lf 62129856897071) (lf 3375461)) (node (lf 1540260) (lf 14832853147) (lf 2039929) (lf 15435874311))))) (node (node (node (node (node (lf 4630618117) (lf 10200875032) (lf 4630618117) (lf 4630618117)) (lf 12752044182) (lf 16846119067) (lf 17181909208)) (node (node (lf 15944596496389) (lf 13893058618) (lf 15944596496389) (lf 15944596496389)) (lf 12685025441) (lf 1585320401457348640) (lf 141304224751857)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 1794253) (lf 136905372803303) (lf 3522861)) (node (lf 32438613270563) (lf 1531270608053633044) (lf 110621361578709332567638062) (lf 3539301))) (node (node (node (lf 10201727113) (lf 10469310492) (lf 10201727113) (lf 10201727113)) (lf 1548349) (lf 51132995575837) (lf 16980598971)) (node (node (lf 1252017190694215686) (lf 16107044931) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 46734143692805) (lf 9445746396616225063072) (lf 3293443)) (node (node (lf 18144022470681) (lf 139654083887216) (lf 18144022470681) (lf 18144022470681)) (lf 14832771277) (lf 16040943843) (lf 3227975)) (node (lf 97318390292621) (lf 12618104422856248573974) (lf 62129856716849) (lf 3375473))) (node (node (node (lf 647185) (lf 11543085096) (lf 647185) (lf 647185)) (lf 1548445) (lf 9298167940976811344076) (lf 141304224522429)) (node (node (lf 119307817394325) (lf 14228774996) (lf 119307817394325) (lf 119307817394325)) (lf 1630279) (lf 1603336999258325028) (lf 3260687)) (node (lf 15100813469) (lf 1712209) (lf 62129722466349) (lf 3211601)) (node (lf 11879702695) (lf 123709622509721) (lf 9445818464107210014928) (lf 3539321))) (node (node (node (lf 10805715085) (lf 11543273516) (lf 10805715085) (lf 10805715085)) (lf 12819325087) (lf 69825364418591) (lf 140204578824383)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 128107668906183) (lf 13208400242012121219142) (lf 3326241)) (node (lf 1368103) (lf 132506252353681) (lf 139104127590605) (lf 3359067)) (node (lf 62125695639569) (lf 9150593986187843240088) (lf 13651140118577370775602) (lf 10200743943)))) (node (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 8120508441) (lf 68725987057755) (lf 8523849851)) (node (node (lf 10537345173) (lf 125356808634426) (lf 10537345173) (lf 10537345173)) (lf 140750240579744) (lf 123710025212065) (lf 17249050865)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (lf 1925339) (lf 132506789388489) (lf 3326265)) (node (lf 10994736881380318601250) (lf 121510599237781) (lf 132507192090799) (lf 3457383))) (node (node (node (lf 24740957921293) (lf 109961632350236) (lf 24740957921293) (lf 24740957921293)) (lf 68723570745373) (lf 139103322218715) (lf 16846250171)) (node (node (lf 10671562903) (lf 13422420040) (lf 10671562903) (lf 10671562903)) (lf 55531042021381) (lf 6778806307) (lf 3416479)) (node (lf 53328528777241) (lf 15906611405) (lf 1941613) (lf 3424585)) (node (lf 130304007577765) (lf 119311441649815) (lf 13577312605488510795824) (lf 3482023))) (node (node (node (lf 1302673) (lf 647208) (lf 1302673) (lf 1302673)) (lf 16980091037) (lf 9298154428528259072156) (lf 1139548160517701820)) (node (node (lf 972865490711134344) (lf 15301640271) (lf 972865490711134344) (lf 972865490711134344)) (lf 98531217821735768159698950) (lf 128108474425541) (lf 3227927)) (node (lf 15100813457) (lf 62128917192777) (lf 68726792233005) (lf 3375445)) (node (lf 12819226795) (lf 123709622493385) (lf 9445818464106941382832) (lf 3391869))) (node (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (lf 2089151) (lf 123710025195679) (lf 1153061709118423230)) (node (node (lf 51131384569877) (lf 131955623329876) (lf 51131384569877) (lf 51131384569877)) (lf 8560262142083443769540) (lf 128108608643239) (lf 3227943)) (node (lf 10847144907794593103878) (lf 6107603027) (lf 9298240007368015970476) (lf 3375457)) (node (lf 11879686289) (lf 6376104027) (lf 16779067602) (lf 12482723847)))) (node (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 94905178124558541550665754) (lf 68725718605853) (lf 8523833451)) (node (node (lf 14295474325) (lf 138550948364346) (lf 14295474325) (lf 14295474325)) (lf 565315) (lf 123709890961569) (lf 17249018081)) (node (node (lf 10805829783) (lf 138553766936676) (lf 10805829783) (lf 10805829783)) (lf 6241787981) (lf 1117020816129425608) (lf 3326271)) (node (lf 128655344124075) (lf 972894631594852500) (lf 140203773485287) (lf 3441003))) (node (node (node (lf 9887797121270329483268) (lf 117658213859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685107357) (lf 123709890928845) (lf 1711436586065690716)) (node (node (lf 14429708439) (lf 123158724870216) (lf 14429708439) (lf 14429708439)) (lf 117111747322053) (lf 15772459235) (lf 3547567)) (node (lf 10625756950164884619280) (lf 663631) (lf 68726792478821) (lf 3162443)) (node (lf 8707709976289488437388) (lf 999917878962077846) (lf 141303419363561) (lf 3391859))) (node (node (node (lf 1695919) (lf 15033172008) (lf 1695919) (lf 1695919)) (lf 139100905906333) (lf 69825498701915) (lf 14093884496544902529118)) (node (node (lf 50031738724379) (lf 16107044943) (lf 50031738724379) (lf 50031738724379)) (lf 126458200178887) (lf 130307497435301) (lf 3490073)) (node (lf 24741763391523) (lf 101553310987325458780586000) (lf 139104127639781) (lf 3490133)) (node (lf 16040583343) (lf 119311307448473) (lf 974931) (lf 3506557))) (node (node (node (lf 7674638256168252833928) (lf 126455380754476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 17114325179) (lf 140202699612375) (lf 141304359002353)) (node (node (lf 88521223397525) (lf 123159664394326) (lf 88521223397525) (lf 88521223397525)) (lf 8560262142083443769480) (lf 131407143297191) (lf 3506473)) (node (lf 2751782949) (lf 1745107) (lf 69826572574827) (lf 3490145)) (node (lf 3959840803) (lf 14967087323) (lf 8523800679) (lf 14362001415)))) (node (node (node (node (lf 40134926082057) (lf 131951596797976) (lf 40134926082057) (lf 40134926082057)) (lf 1126004373065261226) (lf 68725987057741) (lf 8255135803)) (node (node (lf 14295441557) (lf 14362001475) (lf 14295441557) (lf 14295441557)) (lf 1613893) (lf 8302034753247350751392) (lf 3195139)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 5167947789) (lf 16040960235) (lf 3195205)) (node (lf 90673421184014633310388236) (lf 52232641372183) (lf 9372026984762365821102) (lf 3244399))) (node (node (node (lf 112711552966797) (lf 131951865233436) (lf 112711552966797) (lf 112711552966797)) (lf 16980091067) (lf 123709890863261) (lf 1711436585126035516)) (node (node (lf 1677893641) (lf 136352864600136) (lf 1677893641) (lf 1677893641)) (lf 116561924391109) (lf 59930162520133) (lf 3326221)) (node (lf 15100813471) (lf 1712335) (lf 62129722662989) (lf 3293515)) (node (lf 7449468971) (lf 136903762043093) (lf 141303419347177) (lf 3424633))) (node (node (node (lf 3288473609) (lf 16643981352) (lf 3288473609) (lf 3288473609)) (lf 1432179320012783646) (lf 69825498701855) (lf 14093884494345342271550)) (node (node (lf 12550643867) (lf 16912449615) (lf 12550643867) (lf 12550643867)) (lf 1477220814650114056) (lf 1062975421309026468) (lf 3277083)) (node (lf 55528357437477) (lf 132506252353741) (lf 132507057823917) (lf 3424599)) (node (lf 62125695688745) (lf 136904298930329) (lf 1007667) (lf 3408255))) (node (node (node (lf 1269911) (lf 139649520484396) (lf 1269911) (lf 1269911)) (lf 12819341473) (lf 1843297) (lf 17249067257)) (node (node (lf 8117288054694580748428) (lf 136353804124246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 745551) (lf 1071983720075411622) (lf 3309867)) (node (lf 10920688686960707141640) (lf 1744981) (lf 69826572574767) (lf 3391845)) (node (lf 1540244) (lf 14967070931) (lf 25233924214) (lf 16107044871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24be2088455090d 0x24c61a684210915 0x223c44482a50705 0x1f2438449339106) (w 0x1f443de47098d82 0x18e249bc7cf126b 0x185431c4939844e 0x24f6124864a9277)) (q (w 0xc0c35087b90e75 0x10f4188493f8006 0x1f443a84941885e 0x10cc22183109287) (w 0x251e3d78782928b 0x1a8600186a30d41 0x13434f87cb0d85 0xc406a86a38006))) (q (q (w 0x8024a4c0f501e2 0x1e4106494b82ca 0x1e224a7c173129b 0xf6430349518fba) (w 0x25563e887ce92a7 0x1d5a4abc1970369 0xf3445a46b58d6a 0x256e04281fe92b3)) (q (w 0x1624aec29f070d 0x121a4afc13f029e 0x1aac36549618846 0x1b2e39486ab809a) (w 0x80a4b1c039036d 0x1f2435c42038142 0x8e02680230d82 0x18ea35cc7b50bcd)))) (q (q (q (w 0xddc1ca47b58852 0x1f324b3c09312cb 0xdcc1d849698fba 0x25b62b3831092d7) (w 0x1f844b7c7c10ebd 0x195a4b9c3a312e3 0xddc2f7497588a6 0x25e622d848692ef)) (q (w 0x1eea4bdc57b0b59 0x25fe274897d92a2 0x17ba4c0c7c10f7d 0x28c10549838c4e) (w 0x1fc105498584b2 0x1f6e3ee87da930f 0x7fa4c4c0b10769 0x2ac105498b8492))) (q (q (w 0x1e324c7c259131b 0x58c0fe478d8f82 0x264e04c81fe9323 0x195c4cac7db0f4d) (w 0x25543d449978b5a 0x266e1b983b49333 0x1f3c4cec7d10ee1 0x18224d0c487133f)) (q (w 0x13541cb49a387b2 0x1de43bb49a58c02 0x269e28186048eef 0x192a4d4c50d0c09) (w 0x143430149ab8c42 0x1b0c3e58738935b 0x15d44d7c04d0606 0x1f743d349b18afa))))) (q (q (q (q (w 0x26d61df86069367 0x195c4dbc7db0edd 0x26ee03e85ee9373 0x5ca4dec0910401) (w 0x8344dfc20b03a6 0x25b62ab896c9383 0x270e1f083cb11fd 0x1e024e2c14d10ad)) (q (w 0xddc04147818f82 0x27264638058938f 0x7f24e5c5ed0725 0x1f2c37d49cd848a) (w 0x273e28886088df7 0x1d424e8c5690c95 0x274e245899d933a 0x271a4eac09103fd))) (q (q (w 0x1f4438149c78132 0x1b763e586dc8e07 0x273a4ebc41d0715 0xdb41c349cf87c2) (w 0x276e049839693b3 0x192c32886231289 0x1ac6358877293bb 0x225a4efc3e10c11)) (q (w 0x8824f0c22f0452 0x1f443bf49e384d2 0x132c4f3c7a913cb 0x24d43bf49e98b66) (w 0x1f543d78704926b 0x1b8635b86e08e0b 0x27ae19f834105ed 0x1624f6c26b040d)))) (q (q (q (w 0x27c60e489ef8232 0x1d524f9c7790fad 0x1624fac7830f5e 0x9bc336426784ce) (w 0x27e625584c693ef 0x1f524fdc6910529 0x1c1431c49fd8f5e 0x185431d47058346)) (q (w 0x28061bb839693ff 0x280e307854b0c71 0x17fa502c2d10769 0x28263578a078f7a) (w 0x1922505c5910cd9 0x94c0fe4a0d8c42 0x284613d820a941f 0x82a509c4b509b1))) (q (q (w 0x26cc3c44a1584c6 0x26ce20d848a8f13 0x285e138827300b1 0xc4250cc7db0f99) (w 0x28763118a1b8c4a 0x99a50fc45b0cb5 0x9d410f426784ca 0x288639c830284eb)) (q (w 0x26aa511c2d10771 0x15ec2d549ab8cf2 0x289e15d84d8944b 0x27ea13ac19104e9) (w 0x1f043a949fb829a 0x196a514c7d30ea7 0x8522ecc5d90bbe 0x174c32e4a2b8c36)))))) (q (q (q (q (q (w 0x18416e465d8cbe 0xdb41d1465f85be 0x154c2b08a1a945b 0x18e250dc6510c9a) (w 0xd542d94a2f8c1e 0x28ce3e5869e9463 0x197251ac4ab0989 0x281251bc57b08b6)) (q (w 0x1cdc1814a398162 0x72c02c469d8d3a 0x15841884a3b80e2 0x28fe1b28058947b) (w 0x162520c2710cd9 0x1932521c1f303da 0x18845054a458492 0x291e2f4866c9417))) (q (q (w 0x1362524c26f09f2 0x1c42525c551096e 0x2bc02c496992d2 0x162c25c84f8949b) (w 0x294612489aa949f 0x162529c0990731 0x295e08d8a5580e2 0x29662ff89370c71)) (q (w 0x1e8438a4a5b8a7a 0x8cc0fe4a5d8d8e 0x2986131822094bf 0x1e9c3adc7dd0eb5) (w 0x15ec22d85b10742 0x1f2435e4a638bf6 0xd5418180350e6e 0x1a543024737869a)))) (q (q (q (w 0x2872533c50d14cb 0x286e50d864b0656 0x29a626285db0c71 0x12d4168850509f9) (w 0x192c311894094d7 0x10bc32649418ca2 0x9244a0896d0c4a 0x29be058820c94db)) (q (w 0x1312538c34f05c1 0x29d631e8a738bb6 0x13aa53bc03f036d 0x1a9439e4a7982ce) (w 0xccc08246a58606 0xcce12781410ca2 0x41239ec1d50b3d 0x1a2c3284a7b8282))) (q (q (w 0xf7c3034a7d849a 0x2a061e6860694ff 0xe2a541c0b10415 0xa944ec4a85854a) (w 0xf144618903150f 0x17841c34a8987b6 0x10745424a8b898e 0x2a3e15284ca951b)) (q (w 0x13e427e86870e79 0x188c31085e90c0a 0x2a462b58a7c8e7b 0xb8c412801f10c5) (w 0x243c481834f079a 0x1d541c38a8906da 0x1e0c35786b30e5a 0x158426589270efe))))) (q (q (q (q (w 0x20923bfc2a50a5e 0xb8c00f8a898122 0x141c4318927069e 0x1e0c26384ab1242) (w 0x1d5435786b30e5a 0x243c2058a850ea2 0x5543bf89410ca2 0x181c0ff81fd010a)) (q (w 0x239450e868b0492 0x130a357c2a50c42 0x279437946b38956 0x2a4e4e98a848eff) (w 0x2a2254ac5d70bfd 0x218c544c621041e 0x2a5e0ff86211256 0x2a5a39dc73b0605))) (q (q (w 0x832357c6af0492 0x9244ea4a97816a 0x218c10788251533 0x1a2c3024a9b8c42) (w 0x2a6c49586af153b 0xd3c24546af8c42 0x48c0fa828c9537 0xee423d804f00aa)) (q (w 0x27541f2816300f2 0x92453681fd03fe 0x140c28682d50c0e 0x239431285eb0c0a) (w 0x1abc48c82d906fe 0x83c41246af8c42 0x24ac43189d514db 0x136a357c6210d5e)))) (q (q (q (w 0x2ac0644a9f8a02 0x1abe12486ae9543 0x24aa37ac7c10de9 0x2094431820f0d16) (w 0x1884357864313aa 0x1abe03c81fe8c87 0x2a960b38aa3841a 0x2a9e19483270ca1)) (q (w 0xe142d485e10989 0x4bc044841d0916 0x92454481fe9553 0x8340e9820a9513) (w 0x142c555c079129e 0x24ac3458aad8c0a 0x190c46181ff1512 0x28d2321c2490c42))) (q (q (w 0x218a49ac5ff126a 0x20a321c6210c86 0x59c1044a89815a 0xf6c3034aaf84b2) (w 0x2ace04a81fe9563 0x41255ac50b0c05 0x7fa55bc10300f6 0x27c0ff4ab98142)) (q (w 0x277612489dc9577 0x23d255ec4ab09cd 0x1884472864313ba 0x190c04c88f493bb) (w 0xcb41cc8abf8c42 0x251450e85eb13ba 0x2394311864311ea 0x1b0c02649dd8c42))))))) (q (q (q (q (q (q (w 0x2b061e886068d87 0xe5235bc6b70db1 0xaf452946d98132 0x23d44a28a1d0bd6) (w 0x188447286230c86 0x2b0e29e8638928b 0x1e0a36bc9f30dad 0x27f631b878393fa)) (q (w 0x130a562c12f0915 0x1c240264ac78f06 0x7ac02c41e983d2 0xb24275470983de) (w 0x2b2e4cc85b29593 0xf143034acd8c72 0xe12568c697159f 0x2b5631e8ad39452))) (q (q (w 0x137e14f852f09bd 0x83256bc2a50d65 0x17741c24ad982ce 0x144c1ed860a95b7) (w 0x2b7e20d838495bb 0x2b8625884b3127d 0x130a571c575127d 0xdb4152838713ea)) (q (w 0x2b9e3c184c495cb 0x2ba62ef85e30c7a 0x18ea575c24703f5 0x27ba576cadf1452) (w 0x27be106820b03a6 0x82a577c35105c1 0x2bce08c8af1822e 0xa23a0c7410605)))) (q (q (q (w 0x108c31d4af580d6 0x11ea57cc61515ef 0xde61da83b706f2 0x1caa358c6b10ebd) (w 0x1d7e16e83a10eb6 0x19b257dc59109f1 0x28c1d24afd84ee 0x1efc3e087aa95ff)) (q (w 0x2c0e2fa85fe9603 0x196a390c7b90e41 0x11541d04b058c1e 0x37c0804b0786e2) (w 0x2c2e29581949613 0x112a586c4b515f5 0x1362225c451060e 0x12d427c44518a1e))) (q (q (w 0x2c461a785b2961f 0x2c4e2a585451225 0xe0a58ac36d0749 0x1d4458bc63b0bba) (w 0x1ef43e087d10fa6 0x27cc31f47518f7e 0x8dc11047578eae 0x27ce2ea85fe8f7f)) (q (w 0xcfc2e74b19898a 0x1d6c3dd4b1b868a 0x2c7e05880ce963b 0x162590c5eb0cd5) (w 0xbba591c26d04d6 0xec2592c32b064e 0x1962593c3f907ee 0x147c1884b298ae6))))) (q (q (q (q (w 0x2cae2e785d1065e 0xe123e7ca090f9d 0xe042634a0986da 0x15542e643818bc2) (w 0x39c2274b2d8b1a 0x14242c885ce965f 0x226422d888a9663 0x5540db4b33911a)) (q (w 0x16445238afa966b 0x1b1e3d086c6948f 0x113a52eca5d0099 0x18ea227c3050616) (w 0x15ec2764b378c1e 0x2cee49b863a9673 0x2cf61a1833f0949 0x4d436087c90dc5))) (q (q (w 0xb6c1d046e3809a 0xe041c14b3f890a 0x119c23089ae9683 0x2d162f985fe9687) (w 0x2d1e193832f0b99 0x87a5a4c9370c6d 0x32a5a5c62f0326 0x2c41db4b4d80fe)) (q (w 0x2d46569863a969f 0x2d4e19783310369 0x2d561fd83f70cdd 0xec25abc0b70415) (w 0x1f6c3dd4b5988a6 0x1ce43e5879c96b7 0x20a2c2c3030b0a 0x1f7435c473986fa)))) (q (q (q (w 0x2d7605a820a8d73 0x27c25afc5e30989 0x1f7438849f180e2 0x1f0c4a384ca8e23) (w 0x15dc0f389ae96c3 0xb7a5b1c5ab0b66 0x1a7c0014b65854a 0x297652e825e8d3f)) (q (w 0x195c2d6811303ce 0x2d9e32c85ad03be 0x1b32339c62d0ce5 0x132366c0031466) (w 0xb4427c46c78d8e 0x2da656d863a9467 0x15ec5b5c4ab09d1 0x9bc341829296db))) (q (q (w 0x2c2e0e88b0a96df 0x11e22d0c3450b41 0xd0c23e44798686 0x167e1a2859e88fb) (w 0x167223dc34308f5 0xcfc1b4459d868a 0x295e1a18a5686d3 0x2b7251dc3451475)) (q (w 0x9dc3394add8d26 0x2a600880a88ce7 0xd5a1adc33706b5 0x541654357866e) (w 0xb3600a82cc8597 0x82167c015059d 0xa5c1584021801e 0xad614b82b48563)))))) (q (q (q (q (q (w 0x1622234c33b08d1 0xa5c1594589867a 0xd6619b83588567 0x29a2c3c33d0b0d) (w 0x4c0b640a78022 0x5be009816e82db 0xcca3dfc2630f7d 0x3c0114333888a)) (q (w 0x2b8614e8ae08047 0x1cda2c2c33d0b09 0x2c6c5954737866e 0x252611489489637) (w 0xa354c6a90005 0x1ab400640038d4e 0x1a9e362804c801b 0x132356c6c10099))) (q (q (w 0x1ba40a9404d8d92 0x54e37581528d83 0xc8a181c73f0605 0x1da41fa43238e86) (w 0xfd63b383f48d8b 0x1472364c7990a39 0x1e5c28e46e98f2a 0x179e3db85e68a3b)) (q (w 0xfd2360c7dd0d81 0x1f7437443f58fba 0x1bae3d787308dd3 0x1eb2398c7af0f1d) (w 0x1ebc191473f8f5e 0x1cce3bc87328647 0x323a1c7790ec5 0x1f44362400d8fa2)))) (q (q (q (w 0x179e3e885e68d8b 0x1c1a397c7c10e5d 0x1c6c37c47078e36 0x54e38d81528df3) (w 0x1e6a36dc7c90db5 0x1f24356471b8f92 0x1c7e3e5871e8d5b 0x288234fc7cb0d3d)) (q (w 0x1ee439347638f96 0x1b3e3dc86ce8e4f 0x1d2a377c7b90ddd 0x1db4001474b8f42) (w 0x1363b6804c8007 0x1afa181c76d0605 0x1c6436946bf8e32 0x1b9e38c86e68da7))) (q (q (w 0x1c3a380c7190e01 0x1c64389470f8e32 0x1c5e38c87168e27 0xb2a354c7190d51) (w 0xa6416642cb8532 0xb3e14c82ce859b 0xb32165c3390595 0xce416742cd8672)) (q (w 0xb561a082d4859f 0xb5a169c34105a5 0x38c11142d78682 0x17ac1cb47198c62) (w 0x16406e821c8ecf 0x12bc35c476984ce 0x7ac0f787688edb 0x18b44f14769846a))))) (q (q (q (q (w 0x1e3e316821e8ef3 0x1e5631880e30441 0x1e5e197832d0731 0x1e6607086310f7d) (w 0x1da049c0931511 0x17ba3cdc02506ca 0x2bc10547a1896e 0x8d414587090f5b)) (q (w 0x17ac1ca47af84c6 0x1ee626981648f6f 0x180a3dfc04f03e9 0xcb415f47c18a0e) (w 0xb3a3e4c4dd09b6 0x16ca3e5c3390d96 0x1a2c30347d183c6 0xe2a4f1c8970fbb))) (q (q (w 0x57c51a4a21854e 0x2cae0c186a29513 0xa9c00c815d0019 0xc42006c08d0062) (w 0x194431186250ad6 0x7c5384b718c9a 0x24041e488c096e7 0x2dde283860496eb)) (q (w 0x2aca5bcc34d135d 0xf243014b7b84ae 0x2df62a08a8e8c07 0x283a5bfc88716e1) (w 0x94c3288295035e 0x21b451e88789703 0x78401781a29707 0x61c25986c083c3)))) (q (q (q (w 0x115c22f89ae8967 0x2dc646e8b70970b 0x2e1e12685630ca1 0x13ea5c4c24d16fd) (w 0x1cbc3f044fb8a16 0x2e3612381fe9717 0x2e3e04280891086 0x13aa5c8c2a51515)) (q (w 0x1cbc3d54b938956 0x1a9c39382cc972b 0x17dc2bd8658972f 0xf2428586089733) (w 0x287e2fc8a1e9737 0x13e414f82c705b9 0x16c4297857309b2 0x12d4375873f0b66))) (q (q (w 0x2e7e2bb8762973b 0x5ca5d0caab03fd 0x1ddc2454ba389c2 0xd1c2514ba58f62) (w 0x1ee40fe4ba788a6 0x18145c082490ca2 0xa9426347b98d16 0x2ea60e5859c9703)) (q (w 0x78c2a0834f13d1 0x195c4b883a093d3 0xd1c25184531757 0x13f40ea859e975b) (w 0xdec5024baf89f2 0x14441e486089763 0x2ed630d8b989767 0x136a5dbc22703fd)))))))) (q (q (q (q (q (q (q (w 0x287a5dcc4b50a06 0x10741c24bbb8c36 0x1ddc3d84bbd8112 0x2e965d285b0977f) (w 0x2de05b847b0761 0x13124f3c9e70b59 0x27d42624bc182be 0xa9c2308ae09787)) (q (w 0xb7c1d084e70696 0x1cd43b2879305c2 0x15ec16485fb06da 0xe845d382e08e6b) (w 0x1e9c3d5875b0e5e 0x16c23b2c2c90bf6 0x5923b2c765175a 0x23641884ba78ac6))) (q (q (w 0x2f162b1856b175b 0x27943964b839706 0x2f2616f84c7178f 0x1a743a24bcb854a) (w 0x15cc27c4bcd86b2 0x2dc1da4bcf858e 0x2f461b68bbc816f 0x23ea5e9c07b0205)) (q (w 0x22425e8c90717a2 0x1c225eac50b0956 0x2f5e14a828f04da 0x16b25ecc2550c99) (w 0x15ec5da8bdb932a 0x279425484c497bb 0x114c24387710bde 0x15642b583110812)))) (q (q (q (w 0x242c46e864f0a5e 0x1f40b1891502aa 0x9240ff81fd00f6 0xf601e89568813) (w 0xc440b882831646 0x1904555820d0416 0x107420486230c4a 0x2dec4208079025e)) (q (w 0x242c12481ff11ba 0x13442f742838d22 0x265a204c07d02ca 0x102432749978af6) (w 0x1362204c1fd03fe 0x1bda5bdc2b90a0a 0xd3c0bf848b0eee 0x59c5bd88bf003e))) (q (q (w 0x1e45558165041a 0x254420812f083a 0x188c31286410622 0x21ec0f184090bd2) (w 0x242c49181550506 0x1a4434781ff03fa 0x237441088f10492 0x10260b281fc8507)) (q (w 0xc443288b710ace 0x291431188dd0c4a 0x1142141c2490506 0x97432d44518572) (w 0x15dc29885ac8c83 0xdbc206838496f7 0x14c425684c497bf 0x15ec2fb865697c3))))) (q (q (q (q (w 0xa0e3dc828297c7 0x287c48f8b9b1201 0x21f25f2c61b176a 0x57c0fe8be7848a) (w 0x26145f24be982aa 0x17e43ad87db145a 0x91c559498588b6 0xd5412d8b8497d7)) (q (w 0x16c45f286570a7e 0x1e9c3f18be1098a 0x1e2c4a8873113ca 0x12ac54b816709d2) (w 0x142c48f857b0bee 0x22ac40183c90c12 0x1a5c486861b11be 0x2ef45f5884297db))) (q (q (w 0x24041b689850e9e 0x208c34b890d17da 0x250c4f28b9097db 0xa941a782e30e5a) (w 0x2fb45f7c8c1003e 0x208c34b890d17d2 0x26143b7848697db 0x2fc65d9890108b6)) (q (w 0x15ec48f85031739 0x122c3ba873f0b62 0x10745f888c1069e 0x245c5f58843025e) (w 0x2e3c34b890d17da 0x2544214bed9046 0x2aa25f9c1ff17e3 0x1f944a189e50eee)))) (q (q (q (w 0xd3c5494aa98fbe 0x2f945fac8c11527 0x210c097841d1552 0x58c12c8917012a) (w 0x7fc145890d02aa 0x9145c7869703fa 0x2fb40ec81e310fa 0x19fc4964aa99046)) (q (w 0x7dc49f4aa99552 0x2f842f382ab055e 0x1df43ef838717be 0x116c4c286570e9e) (w 0x15ec2fb84ab06da 0x142c1e4891f1202 0x186c46f88ab1006 0x96432c498597de))) (q (q (w 0x59c2d2820917cb 0x251c0bf82e3151e 0x1d543ed86f90dd6 0x17e41c3874f0eb2) (w 0x240400f82a506da 0x24341ed83c51182 0x261630d8be9130a 0x4bc20e834f1749)) (q (w 0xdb41648764974b 0x2e9448683c51202 0x23042bd85f7003e 0x2fac288891f1086) (w 0x18144c28917134e 0x1d9630d8b8f0c0e 0x7640f18be70529 0x2f9e2858172930b)))))) (q (q (q (q (q (w 0x1504547877f02fd 0x269c0b9477f97d2 0x230400f877f122e 0x59c122887d17ce) (w 0xa4c104828f038e 0x26143b2892d04de 0x23cc55486051046 0x9b45214765912e)) (q (w 0x91c10582950eff 0x107406088430146 0x24041e2890d0906 0xb8c16f838b0592) (w 0x1e1435b87330d6a 0x7c25584c70f0e 0x230448f8be9054a 0x181c2898507122e))) (q (q (w 0x2e3c34a860514ce 0x24a43b2892511c2 0xa0e14188f31046 0x1f2a241c24d17ad) (w 0x254413476588be 0x209a554c1ff130b 0x21404481ff04aa 0x19445d381fc971f)) (q (w 0x2e9e34386050a1a 0x217a5f3c8510621 0xa0e14188610f72 0x2f8426582ab0ec5) (w 0x2fb60b0869e8f73 0x186c12d857f0cb1 0x16b41a68b9e97df 0xe0435c4b9f8b66)))) (q (q (q (w 0x190235cc159095e 0x2a25fbc61b08be 0x195a368c6c70da2 0x196a5fcc33d0676) (w 0x1902085c1090216 0x2a2088c61b0222 0x115c1fa46418d9a 0xe12366c36f081a)) (q (w 0xe1a5fdc36f07de 0x11a25fec29b052e 0x2fec1fa446997f6 0x2fee1b780d7082a) (w 0x2ffe1c2831b070d 0xaca600c67911c5 0x1aa438e81f70eda 0xe2a3b6c7410d3a))) (q (q (w 0x16c218bc317062a 0x121a601c337067a 0x58c4824c05881a 0x83c1414c0790e6) (w 0x1b0c2bc873a9813 0x20922bcc69f0d42 0xd543614c0b8cf2 0xfb25cfc5b3173e)) (q (w 0x30361dc83b305a2 0x2012607c1350915 0x122a608c2491566 0x204c50e41318262) (w 0x5cc2298c0c943b 0x83412c826b0cb6 0x1e41b688170416 0x304420e838500fa))))) (q (q (q (q (w 0x250c12481ff010a 0x17fc3dd87bd0fb6 0x17c430d86911032 0xa0c2fe8c091816) (w 0x1a8437e818e9817 0x3036107880a8dfb 0x1312608c15503f9 0x302c6064c1382b2)) (q (w 0x17d45164c0b8506 0x244c4688a3c982b 0x156c2b38bac947b 0x59251eca3d182f) (w 0x19340fe8a1d0ace 0x92440986510906 0xc42604cc0b1812 0x114c32d4c0b918e))) (q (q (w 0x306e10788149833 0xc42604c2831812 0x14c449f4c1d91c2 0x9bc1054c1f8a7e) (w 0x308e13782089843 0x1e742c44c2582ce 0x1ee429f8762984f 0x17cc27347b997c2)) (q (w 0x30ae10788229853 0xa3a604c2831812 0x9641474c2d84de 0x30c65ab8a42985f) (w 0x1dfe14a877f051d 0x9bc3384c33848e 0x30de0978aa8986b 0xd3c06080010045)))) (q (q (q (w 0xdb424580a91292 0x58c5de841d108e 0x1ee45598859104e 0x213c35386c30d9e) (w 0x554403884b0fd6 0x2612011c85317be 0x8c1aa848b083a 0x30dc0ff81fd10a6)) (q (w 0x27943bb8bef17ee 0x1f6c37086b71286 0x1eec3e387bd0f8a 0x21745c785f10bfe) (w 0x1a44347886310ae 0x201c43082490cf2 0x7945cf402390a6 0x215c22b8b8517ee))) (q (q (w 0x196422985770946 0x15ac4238c2f0cb6 0x14bc5f38313154e 0x291432886230c4a) (w 0x212c3f5884f0492 0x2fbc30d87c30e7e 0x2f9a054c7bb0fb6 0x19442b085530c4a)) (q (w 0x17fa367c249148a 0x277442e85f10152 0x21840118a450d9e 0x8e1418c091092) (w 0x233c45187fb135d 0xa0e042895c8153 0x257625a850509b5 0x16aa4c2c4af1825))))))) (q (q (q (q (q (q (w 0xe0a553c337067a 0x121214dc29b052e 0x20a25c7c3370676 0x7fc0fe8163012a) (w 0x10942a186369827 0x2bac0d6828a985f 0x30de00f82e0835b 0x20a261cc0951071)) (q (w 0x304c61dc247048a 0xa2c5ab8708987b 0x31062bb8658987f 0x6b601c8b230359) (w 0x412621c36f0705 0x304c40d4c45835a 0x204c04a8c449827 0x8ac11688051012))) (q (q (w 0x5bc0bf4c45844e 0xabc0b08a8a988f 0x304a545c9e51286 0x1a6440f853d0a8a) (w 0x106c4028819048e 0x311431c863b0852 0x304e30a87bd12aa 0x209440b826f16b9)) (q (w 0x17fc622c5f10bea 0x312e05a88169893 0x3122626c1631399 0x8c10788151826) (w 0x20b44d74c13981a 0x12bc3504c4f8fd2 0x30a44694c518e76 0xcf419c84a9096a)))) (q (q (q (w 0x1634314866a9853 0x31562f084ea98a7 0x1ed262bc4ad0985 0x179a3dac615045a) (w 0x2f5a2f3c1f7095e 0x2f5c4044c59848a 0x316e40982270456 0x18e43e989811891)) (q (w 0x151462c880898bb 0x3166409861518ba 0x205c1378c3116dd 0x17fc2f885f5104a) (w 0x30cc4024c319026 0x30c43de89550f6a 0x205462d8c59103e 0x8c609820f1026))) (q (q (w 0xa540f78a169827 0x163c2e64c31851e 0x30ce2568bc08b1f 0x30324b1c1ef12c5) (w 0x1d4c1c14c139826 0x2144ec4c598fa6 0x31764ad8ade98b7 0x317e3e987530715)) (q (w 0x18ea630c0d70d99 0xdf42f74c6392aa 0xe0c209893e98cb 0xa641a581610bc2) (w 0x315c2618aa7002a 0xb7c17189850996 0x1cbc3a987810e7e 0xa9431c87d30faa))))) (q (q (q (q (w 0xe1a633c01f0a7a 0x5542f081fb010a 0x1d4c3c084cb0986 0x9bc33f828e98d3) (w 0x16b40ba84e898d7 0x2b7a636c57b0bee 0x55404284c50bc2 0x1f4a637c1fd03fe)) (q (w 0xd3c31b82e30e5e 0x1e046374c718836 0x106c31b87d30ea6 0x31ce33f860498df) (w 0x77c0f3857b0ec9 0x29c42d985ab090a 0x1f5c397873f0eee 0xd3c31b87d30faa))) (q (q (w 0xe8c05d84868ecb 0xdb42fc845b15be 0xa9463840bb8836 0x26c2538c53d003e) (w 0x16cc2d68355069a 0xd3c09789b29363 0x35409380f098eb 0xd5409989b2824f)) (q (w 0x1ed44cf8c748267 0x9461288ab298ef 0xb8263cc6eb0ea9 0xcdc19c8c03172a) (w 0x106c62f8636972b 0x2ec605a8bb098f7 0x21ca63ecab31051 0x2e8263fc87115a2)))) (q (q (q (w 0x26e42424c818a06 0x30c61228c309373 0x320e2a281e31599 0xdbc2098c590c75) (w 0x30e661c81fe98b3 0x321626185e10705 0x2145c64c87854a 0x2ec5048bbd108a)) (q (w 0x1f343ad841b06da 0x1f5c3bb87d30ea6 0x322e2a58bc09913 0x32360f882450529) (w 0x2242148c5f0f69 0x1ae40b086a8991f 0x17942eb83810e82 0x31641c185490a6e))) (q (q (w 0x1f341528a85190e 0x18ec3e987810ea6 0xa844d746b98836 0x195a62cc38b17be) (w 0x1d6c3ed83a1179e 0x26642d54bcf8bf2 0x195a649c6391923 0x18e264ac5f908b6)) (q (w 0x152c64bc9470faa 0x1a546464c999916 0x32764cc85ac9937 0x31b42624c9f945e) (w 0x25443c08c6d8e7e 0x18dc3e687d30faa 0x223c448853d0956 0x328630785110a16)))))) (q (q (q (q (q (w 0x16aa2ccc5990cd9 0x329632b8ca3932a 0x176c2618bc705c5 0x7c29e8a71054a) (w 0x91c4154a71869e 0x32a62f68396994f 0x1a9a351c0a50d45 0xe9c350873b08c6)) (q (w 0x30ce29c8c3288c7 0x82410581711499 0xcac3db4a4d9646 0x2a145ba4cab8ece) (w 0x2fa42634b759412 0x2a141528755128e 0x247c46089170956 0x141c289850d10c2))) (q (q (w 0x225a656c41d0112 0x98c48f892d176a 0x82c281825904de 0x30454280a3122e) (w 0x1dc43ed86b71286 0xd3c245876f0ef6 0x26ba657c925003e 0x24bc274845d02d6)) (q (w 0xaac2d28355090e 0x131c5f084c50916 0x1d4c4a889470ee6 0x2fa42fd874f0eaa) (w 0x245c48084ab16ea 0x142c28883c9123e 0x22ac4018caf1182 0x1074097808911be)))) (q (q (q (w 0x24344308cad124a 0x1b2e36582ca96eb 0x13ac273816915c5 0x1a7c0ac87b895c7) (w 0xaac57182cb0e4a 0x307a656c4ab055e 0x307e261816102b2 0x1cfc274817b0b61)) (q (w 0x122c3b7877512a2 0x2f7c5048cac995f 0x25444a189e50716 0x1074044876f0ee2) (w 0x139c0b586ca995b 0x6f40a946cb89d2 0x2e145cc86a902d6 0x2f842f285dd0e82))) (q (q (w 0x279454587e1177a 0x1e4c3c5878d1286 0x115c22f845b0d96 0xd341aa8cad090e) (w 0x24b42bd85f7195e 0x2184303867f17d2 0x22ac40184ab1526 0x1074097808911be)) (q (w 0x2e920a9cb75121a 0x24b443e857b03c6 0x2304430867f189a 0x54c48b85110c0e) (w 0x245a0a9cb75121a 0x247c281850b17ea 0x1074097808902a6 0x1a543034153921a))))) (q (q (q (q (w 0x2dd40a989250f27 0x131c4fa89d882a7 0x2245678be91202 0x230448b84ab054a) (w 0x144c286891f10c2 0x2a2e0a986930a0e 0xb2e16587270e75 0x54c2708ab10a29)) (q (w 0x2402549c4bd1516 0x22435a89d9159e 0x10542f08c1e96eb 0x2241c583871722) (w 0x9145524b91854a 0x15042d4887d02fe 0x1bac1718be9151e 0x1bdc3c28b910eaa))) (q (q (w 0x230400f82a516ea 0x200c549891f0a16 0x24940a988df1156 0x2ce44964a939516) (w 0x82c106826f02ce 0x2b8e5708ae29673 0x2245048bff082a 0x28c1d2875d1286)) (q (w 0x1d7400685fb06da 0x21f459c80a3074a 0x237c4558803189a 0xdb42fd8a8b124a) (w 0x140c48f89010592 0x2a4c48b85111182 0x2a2e0a98acf0f22 0xb2458a80a31381)))) (q (q (q (w 0x1d0c56789010bf6 0x144448f88c11516 0x54c54989170a06 0x54e43081530d2e) (w 0x132a545c1cd0329 0x2a4e1528a8513ea 0x2ce60e981d50cd9 0x1ed25bac3bf12d5)) (q (w 0x2e46044842915a6 0xe5a5f4c22703f9 0x7c1714bf587ae 0x25b6443896c983f) (w 0x32b61ca832b0581 0x181a657c6eb0ee9 0x10bc4b64cb18cea 0x1942659c64d0c96))) (q (q (w 0x188c4b68311087a 0x32ce4438cb30c4a 0x80265ac6890492 0x2ac4e04cb782aa) (w 0x32ee3a187909973 0x192c50d85e909b1 0x1a1c3024a1b8ab6 0x32fe1b985ee997b)) (q (w 0x1812660c3f90bdd 0x2502661c2491902 0xdfc4994941910e 0x15641884cc586da) (w 0x1934311856c998f 0x2f544414b7f96fe 0x2b025eaca8f098a 0x27d41c14cc98d12))))))))) (q (q (q (q (q (q (q (q (w 0x278e31a89e29997 0x1e140ff86b518b5 0xa94424815f151e 0x181c44583db1106) (w 0x21946648889159e 0x32cc447852f1712 0x1a2421e82490ca2 0x221c31286230622)) (q (w 0x10bc663864a98b7 0x221c5c4824d087a 0x14bc12489409967 0x102c66249418d12) (w 0x2f543c28a450d6a 0xf6c4a0884902be 0x222c664888913c6 0x219465a888f159e))) (q (q (w 0x18143448c5b1966 0x250c3ae46898d12 0x25061b683850742 0x25b418886230c95) (w 0x278e4438435088a 0x1934328862512d9 0x93c55949e393c6 0x32ce042898a98b7)) (q (w 0x32d6171834f1125 0x1e142058733174e 0x7f40aa84cb1526 0x212400f8cb30492) (w 0x2e9e1528689111a 0x223c663c2491901 0x26d44448a9d174e 0x1a2c30383c91106)))) (q (q (q (w 0x331e6638a9c974f 0x1d5428386eb1969 0x19442058a851556 0x7c659824903fe) (w 0x1a2c344888d1092 0x331c44782a5153a 0x220c5d3852f1112 0x1a2c30389b50792)) (q (w 0x2e9c540880a974f 0x177464a4ba78d16 0x1d0c3f083a11967 0x32d627387910f1a) (w 0x1e2c20589431265 0x15cc2da84e70c92 0x114c59986210cd6 0x22241b6868b0d12))) (q (q (w 0x220c16485fb07b2 0x138428a8ba71116 0x33263ee83e1153a 0x131c16f817909d5) (w 0x1d844f286eb0e62 0x33241d08ccd8eba 0xdb42fd82c90956 0x12f44248ba71116)) (q (w 0x22241f08883054a 0x1942664c7dd07b2 0x20ac127833316fe 0xe1c205841d010a) (w 0x1a2c344888d198a 0x12f45d3888b06da 0x22241f08883054a 0x224428387dd07b2))))) (q (q (q (q (w 0x7ea199ca9d1992 0x2dfe0aa82490122 0x102c4d58b330909 0x15044328b89049a) (w 0x1dcc5bf8bd50a5e 0xccc3aa8753128e 0x22442838893069e 0x1a2c344888d1992)) (q (w 0xf644448ba7153a 0xcce3ee83e11106 0x190c599857b1371 0x17ec32589ab0c1a) (w 0x2e9c44589a71122 0x2a742868893069e 0x20ac20e83e11106 0x1a2c199888f13c6))) (q (q (w 0x22343ee83d91112 0x9c42ce49ab8d12 0x2264335866f13c7 0x78c3268a6307ee) (w 0x25b42ab88650c4a 0x22241b689ab0ad2 0x2244164884907b2 0x2e9c445868b134e)) (q (w 0x223c2868893069e 0x1a244468a9d0666 0x9243ee83e11106 0xb641f286068667) (w 0x142c1248ba08ad3 0x2e9c19985691106 0xcce54e86890d16 0x181a2b4c78909cd)))) (q (q (q (w 0x264c199468987aa 0x89c60843338492 0x25b622d84848f13 0x16b24d5c3d51569) (w 0x12ac6664a638a82 0x180e289860296ff 0x2de25c4c5e10991 0x186432b4b7986aa)) (q (w 0x2f5625c85ee974f 0x7fa664c5e109cd 0x18644d74ccd8136 0x33461b98392999f) (w 0xb72669c0b11115 0x25443954cd5995e 0xe8266bc2dd09ce 0xa944444cd986da))) (q (q (w 0x333e30b8cce99b7 0x13f24cec99d0705 0x89c4ea43af875e 0x337e12989d499bb) (w 0x338635686bd0069 0xb5215fc2bf09b1 0x1972671c2d70792 0x83412c80a312e6)) (q (w 0x48c5ab49738412 0x139a1bcc3b706f2 0x2ca2672cb990bb6 0xd3c2444b298fb6) (w 0x33a6384828c99cf 0x50465084231055 0xb5417580cf1092 0x19fc44683791132)))))) (q (q (q (q (q (w 0x225c443860715a2 0x3252175c3cd0666 0x15ec30782e11716 0x5c4468899069e) (w 0x181c06786970cfe 0x2e2e1648333112e 0xa840058ae31091 0x250c5838adf0706)) (q (w 0x1cac396875b12a2 0x17ec3f78881110a 0x106c1b688830592 0x2b8e19988971112) (w 0x2504583cc211665 0xb8400b80c9010a 0x22241a7841b15c6 0x2e2c1ef83d9111a))) (q (q (w 0xb242fd8333112e 0x1384175888b1106 0x2b8c0a489ee95c7 0x1cc46364ae3910e) (w 0x195c3ef87e313ca 0x2264599857b0c1e 0x12ac29e86970cfe 0xf84424888f0c0e)) (q (w 0x222c2fd8ae30a22 0xccc44b84e105d6 0x2e2e0aa89cc95c7 0x322c2628c6d90ca) (w 0x2d9a650c333112e 0x181a675c57b0c1e 0x33ac44c8ced8cfe 0x1df43c087db0f56)))) (q (q (q (w 0xf843f788851942 0x223c29e84ab1092 0xccc44b85fb0a22 0x33be2bd8c9e99d7) (w 0x32544b8c971074d 0x2c44458b330592 0x22642fb857b0146 0x33c623f867f15c6)) (q (w 0x226459989711609 0x82444b825904de 0xe7410788950666 0x59c16485fb08fe) (w 0x223c4a98cda92e3 0x18fa66dca670d2a 0x89c2628cf38f06 0x33d610081ff02aa))) (q (q (w 0x176c5a4cb490bfd 0x33ac6694cf78baa 0x334e285889115c6 0x2af2675c4f30419) (w 0x220a67cc5f70af6 0x18244468cd319e2 0x1ac41d04cd39126 0x183c33f88988d63)) (q (w 0xccc44b8cd319e3 0x33c444b4cd38d2a 0x103c5b14cf18666 0x339c2428109083e) (w 0x19fc44c8b33143e 0x6ec3ed873f0eee 0x2b343e687d50fae 0x220444286391926))))) (q (q (q (q (w 0x222c19988970fde 0xa2084c88d069e 0x504068810500ca 0x106c4158889013a) (w 0x121267dc40b0846 0x33ec67ec637133e 0x424113867f1666 0x21241a7853d19e2)) (q (w 0x140c4498883111e 0x334c44885070a16 0x18244468333112e 0x224c67582ea8213) (w 0x221c33f869506f2 0x42630481090162 0xbae3bb8b3f0705 0x2f3a669c2c905c1))) (q (q (w 0x250c4488cc5096a 0x26e43b787710af6 0x183c2fc834f090a 0x1a5444c8b331126) (w 0x222420d836d0cfe 0x18041ec88831116 0x223408483e1079a 0x42634b8333112e)) (q (w 0x2192662c2a105b9 0x31ba675c545189a 0x1eac5b34cf18a7a 0x32843be87810fb6) (w 0x14f4255857b0bee 0x142c44788491122 0x183c3f788851766 0x20aa5b3c333112e)))) (q (q (q (w 0x102c2118395012e 0x1fbc447853d0eca 0xdcc44b88990c1e 0x25e42488831116) (w 0x1f9414f873305c5 0x114c1fb86570726 0x15ec2fb896b016e 0x25c281889105aa)) (q (w 0x4244058849003e 0xdcc19988970c1e 0x18245b38883069e 0x223433f8899077e) (w 0x31c204bc88b0d2e 0x14f41528c7b017e 0x2f40958c58816f 0x4cc245857f0aee))) (q (q (w 0x1d4c39f87770b56 0x18dc3e987d50fae 0x2f61a7841b0c1e 0x2f205fcc7905c5) (w 0x221405b888f19d6 0x42440587ef1102 0x22643078697111a 0x2de19988970cfe)) (q (w 0x220c1e48b670c11 0x226404b8889016e 0x13b204bc88b0cfe 0x1a5444940b782ce) (w 0x31344474097812e 0x225c2a2853d10ca 0x4bc4b040bd8666 0x7fc123882b0257))))))) (q (q (q (q (q (q (w 0x32243bb88890132 0x2ae444441338fae 0x108c20d82271056 0x2f409986370c72) (w 0x1a5444981091016 0xe7434b8b33111a 0x19fc44c860f012e 0x289204bc333112e)) (q (w 0x268431d4109869e 0x1d961ea86088267 0x1fbe1b6841b15d9 0x22062bf8577135d) (w 0x268629986110c71 0x2140448b8d1055 0x19bc1d6820a95db 0x106c1e2888c9667))) (q (q (w 0x225c4ec838b1116 0x176c31b4b678666 0x1f4c638c4c318b3 0x24cc3aa8753128e) (w 0x14f425e837f0836 0x18fa499c2a505b2 0x2c8c6744acb9596 0x11e2644c1450272)) (q (w 0x2842674c6710c56 0x33ee3388ceb8242 0x16ee1378a430b76 0x219467fc1e31595) (w 0x8040ff8163044e 0x223c1a7841b1092 0xf34445836d1266 0xf8444189531112)))) (q (q (q (w 0x25c30383df111a 0x2b8a680c333112e 0x22443028d010186 0xdb4499888f134e) (w 0x254c44483cd1116 0xf7c44683e11106 0x25c19988970c0e 0x21940b189bc8187)) (q (w 0x24cc44780c30a8a 0x220c445888d06da 0xf841e683df1112 0x181c199889712a6) (w 0x2b4444540c3812e 0xd3c3a9888d1412 0x10a431f8acb0fa6 0x24ce05e8333112e))) (q (q (w 0x22341a784231595 0x225c499888907a2 0x2f404b86070666 0x2b8e03c820a9267) (w 0x78c12389331055 0x2141138c4d10ca 0x224c424820103fa 0x102c1a78aca9a03)) (q (w 0x2041e88399111a 0x21457689c11112 0xccc44b822f1266 0x30c40580970c0e) (w 0x20642481e3017a 0x21940408beb1055 0x269c680816309aa 0x20644980970c0a))))) (q (q (q (q (w 0x2bb463385db15c9 0x2b441e8888b1112 0x25c3038333112e 0x2f4061880b1092) (w 0x27dc27882089267 0x1834307889904de 0x3406122899298cf 0x22246418d0390ca)) (q (w 0x24cc446834f14e2 0x202c4248333112e 0x27d45b340c38186 0x264c44482a5151e) (w 0x7fc0fe808502aa 0x24ce05e80970c0e 0x319c49982270185 0xb64040888f0a2a))) (q (q (w 0x25c3028333112e 0x251c65040819126 0x33d40428a090eaa 0x2244445841b0956) (w 0xf244468889111e 0xf6c1ea85110a16 0x212405e80811106 0x181c19988971126)) (q (w 0x32da040c0970c0a 0x83205ec4c7010a 0x30e0b389710146 0x1e2c4f28c8b1a05) (w 0x17ec06183e509d6 0x12ac441839d0592 0x131a061c47f0172 0x1d544a38c8b18da)))) (q (q (q (w 0xa94576841b150a 0x30c44583bf1112 0x21243038333112e 0x224425585131106) (w 0x26a444786050a0e 0x2d9a061c0970102 0xa9457682df18f2 0xf4444588890592)) (q (w 0x7c061888d15a2 0x144c44188490c0e 0x141c44889a9111e 0x30e04b86050102) (w 0x2c541d080a3160d 0xdb416485fb16fe 0xf7c66d88891116 0x30c4058953079a))) (q (q (w 0x2124441888f1122 0x20428989a90a0e 0x20604b86050c0e 0x25e22e8455135d) (w 0x1d72061c6b10909 0x19fc4a9433392aa 0x220e152875e8d63 0x2892445c5030c11)) (q (w 0xa2a499c6371332 0x18ea4b8c259024a 0x32a538c40f0c26 0xb72576c141013a) (w 0x1812583c4c3178e 0x15ec5ed4b678cf6 0x56449f4bc79732 0x26dc24341598a6e)))))) (q (q (q (q (q (w 0x106c2434bdb8cb6 0x31b63c18a2e98cf 0x31e6432854b111d 0x3286308853b0c71) (w 0x18f265bc3bf0c11 0x16543364cdb8bba 0x28460578a1099eb 0x19b2681cc550741)) (q (w 0x34162c8866b0246 0xad2586c5011619 0x278c3354d07800a 0x28ea4f1c3f716aa) (w 0x9bc147828d15e2 0x17c03085b296ab 0x2cc46828a3e80bf 0x342609c8058947f))) (q (q (w 0x342e2c584b91465 0x65a684c1451a11 0x65e0db81b10aaa 0x28fa0d8c59b1481) (w 0x34145058a4304e2 0x115c242459b8c42 0x2b9c5014a0b8822 0x2c41e0899a9a1b)) (q (w 0x31462568c509337 0x121a687c34f0909 0x130a208c41108ae 0xa32688c3870bc2) (w 0x18da689c68304de 0x8a410b4d1595b6 0xd1459083b89a2f 0x2112590c3410686)))) (q (q (q (w 0x295268cc899045a 0x17845d54115822a 0x17e422d8cb50bb6 0x26742424a558592) (w 0x193c300873c933b 0x20cc188473d8ca2 0xba617482d29067 0x4ca57bc60f15ed)) (q (w 0x10a45044cb58846 0x347627982d49a37 0x1ba268fc029019d 0x82a2d3cb790b4e) (w 0x32cc1d14d218166 0x1e443c687430fc2 0x32ce22d857b16d6 0x15ec3e6895116d5))) (q (q (w 0x1b5e36b80c09a47 0x34961a283430cd5 0x349e5918d2100b1 0x18dc691c5f71a45) (w 0x34ae34a88ee9a53 0x249a696c6951211 0x2db2697c67f0d2a 0x183c6944b6d8bee)) (q (w 0x14f451a4d298a7a 0x33d61388cf49a63 0xa32699c6750c09 0x73c0ca4d3584c6) (w 0x34de34588f2832b 0x246a69cc69511f9 0x1a2c4924d3b8d2a 0x96451b4d3d8d2a))))) (q (q (q (q (w 0x1e3405187e10416 0x15ec2fc8b6b1966 0x14f46368d30946f 0x1ad43e98d1498db) (w 0x14f469887850f02 0x15ec0b389729967 0xdb42fd845b146e 0x28de19682c492e7)) (q (w 0x2d4269fc0951075 0xe126a0c0890852 0x1d5e04484290eae 0x21ba6a1c23d03fd) (w 0x14f464f4d4584a2 0x352618784489a8f 0x18dc24285a51929 0x183c3e987730fc2))) (q (q (w 0x2f1a6a5c41b08b6 0x18da6a6c60f0a7a 0x59c5b54d4f9332 0x9643d3820912a2) (w 0x15ec29e8d4d0b5a 0x31541d24d4d8bee 0x354603c839898ab 0x149c2f74d5386ee)) (q (w 0x14f464b8d308a4f 0x13ac65d83a49aab 0x355e2fd85db0bba 0x1d4c3c080bd1509) (w 0x18fa05ec4ab054a 0x4bc211848b133e 0x32b66568396933f 0xa7c2058cf30985)))) (q (q (q (w 0x2c5a6acc397072a 0x16aa58bc94312aa 0x1e0464245698ad2 0x356e31e87d30ea6) (w 0x35226aec34f133d 0x2fc5424d498612 0x2b5205fc2a5069e 0x357e1b684290112)) (q (w 0xa5414682711a11 0x15d40c5851c9ac3 0x15d63168afc8a3b 0x24fa57ec60f0cad) (w 0x2b226b1c2a30552 0x2d41dc4ac98956 0x28645da4d6586f6 0x35a620e848a9acf))) (q (q (w 0x274c6b5c0891519 0x29524e9c12f083a 0x11143284d6d8af6 0x261c5304d6f849e) (w 0x2d5c02c4d718472 0x147c15f4b579646 0x12d427c8baf0612 0x98c3138d709ae7)) (q (w 0x1e343f08bb49ae3 0x35de05180c09aeb 0x16b26bcc5570c95 0x18da0eec54103ba) (w 0x115c1654d7b92aa 0xb9c1d942cb88b6 0x102c24242e78772 0x35fe13182089afb)))))))) (q (q (q (q (q (q (q (w 0x1d6c4a88cc90749 0x88a6c0c2c91993 0xc3c3ca8195832a 0x16a42d340e381c6) (w 0x16a647283108b4f 0x192a3cac7830c79 0xaec1cb4d838ab2 0x361e345864c9b0b)) (q (w 0x88a6c4c06f004d 0x2140664d8b8326 0xb7c1c380a3002e 0x1d6c39986b5074a) (w 0xa94263877d0f0a 0xe1e164836d0956 0x11f26c6c1250195 0x92450d4d8f87ee))) (q (q (w 0x2c261208b089437 0xc4244ac0811129 0x221c1884d9191ba 0x365643683109b27) (w 0x305a6cbc68f170d 0x15645e24c178aae 0x342e2848d0a978b 0x24a696c6971a59)) (q (w 0x543e5409386f6 0x258e12589628f97 0x1b32228c55d08a1 0x12d454f46cd8c32) (w 0x33d63418cf4953f 0x12ca071c63101c5 0x1a3c36744b383ee 0x318630f8c608d9f)))) (q (q (q (w 0x2be213dc27b15e1 0xf2c51c4af9845a 0x313e4188c4e9473 0x166a6ccc67f1861) (w 0xcec165459b8cee 0x33262fd8cc88597 0x2eaa5c2c33b1709 0x187c5fd4bab8bf2)) (q (w 0x2d0e19d8b428c3f 0x1a8a4cbc5f7132d 0xcec04b46a38022 0x2de619b8b78812f) (w 0x3222440c33d1101 0xc3c4f14bfb8496 0x322614b8d6293c7 0x6b21c3c5fb070d))) (q (q (w 0x170c2dd41ad848a 0x15e619e85788b77 0x169a4d8cc031361 0x2a9c5b145a7866e) (w 0x1db614b876c96c7 0x1ab43a2857b06b1 0x1a9c39382cd062a 0x44243848500c6)) (q (w 0x714516810f067a 0x1f5c3bb8b3f143e 0xe843e987530706 0x1d6c1b685f908b6) (w 0x18ec3e687db192a 0xb2a18ac41b0c1e 0x18ac4f142cb8532 0x1d160af89e88e4f))))) (q (q (q (q (w 0x289c15d83d71951 0x15942aa8c1c93c7 0x32a639982dc93d3 0x30762ae85511839) (w 0x1d926b1c6971581 0x26c6a14d9b8a26 0x36761b68b509a87 0x192a5edc45b17b5)) (q (w 0x3841104d9f8aa6 0x154426d4da18c62 0x250c4aa8d1489b7 0x152c1528d5a9a2b) (w 0xa3c0f98a169ab7 0x1343d14da3852a 0x196c0e28656809b 0x36964c085fe8f47))) (q (q (w 0x369e2a5815f0e09 0x34426d4c41b0715 0x106c5a44d11854a 0x173c19485c89b57) (w 0x1d1615287448653 0x279a39bc737033d 0x99410e49e78af6 0x1e3e134878e84cb)) (q (w 0x115c32b85a50909 0x745774dad8c32 0x36be2e9863895df 0x36c6325832f0c99) (w 0x36ce1e683e105a5 0x287a6dac53d0995 0x14f44944db78c1e 0x351a6dcc9151246)))) (q (q (q (w 0xb1c5ac4dbb8af6 0x25443ed8cf917c6 0x70c0dd817e96b3 0x33e60428d148377) (w 0x36f60b082af1b69 0x28d237bc6b50ded 0xd3c2d549e793ce 0x36fe54787810f56)) (q (w 0x370665b876505a5 0x50446684231065 0xc2c1868305029a 0x20cc10188c69b87) (w 0x18dc113822f0836 0xc2c1868305145e 0x17dc46687cf0c1e 0x371603d81fe8407))) (q (q (w 0x34926e3c9e5140d 0x2c3a6e4c6210cee 0x2352587c341068a 0x17c42f988e5161a) (w 0x24e40fe4dcb8682 0x364c33988e49273 0xc141a286150c1e 0x19ce185830d0686)) (q (w 0x13e26e6c4e11741 0x17a41a083450a0e 0x373e472867b1a4a 0x373e6e78dcd11a9) (w 0x106c6e8c9fd15ad 0xf1416488ca9ba7 0x102c00f849d05be 0x1a4c53f86371026)))))) (q (q (q (q (q (w 0x1e0446687330fa6 0x2b5c1528dd30f0a 0x231a6e9c33f0686 0x373c3078dd31326) (w 0xf5401389ea9ba7 0x31bc46349eb80a6 0x2b7446689eb1bab 0x374c458851313be)) (q (w 0x27ae2978dcf0c1e 0x1a4c46680991ba9 0x2354283860503fe 0x9146e7860f13d6) (w 0x23641858bc513d2 0x88a4f4c8510a5e 0x12f420449eb9b8a 0x12f44f485710492))) (q (q (w 0x23424f4c30d060a 0x27a646c89e914ce 0x89c1178ab31065 0x2b76185830d060a) (w 0x28ba59ec14d1679 0x372c56e8bc58f9e 0x1a0c61a4dc590da 0xd146e288e51b97)) (q (w 0x157c60b88e10686 0x237429788d90616 0x17cc49a4dc593d2 0x10226e9c8d11b9f) (w 0x7c42b88dd78492 0xcfc18283450b9e 0x2e2c6e94dd9861a 0x376e6e384c49ba7)))) (q (q (q (w 0x23545c584f90952 0x23942b885f11ba6 0x23446ec86830d1e 0xc3418283451b8a) (w 0x237429788d90682 0x103c6444dc593d2 0x13142658637095a 0x2e2c4f28955130a)) (q (w 0xcd446685ff0f7a 0x204a5c5c8b10fe6 0x102c2518dc3041e 0xd0c3de89550c6e) (w 0x370e2ff8673067e 0x30d25c5c6731716 0x2e2a61ac343068a 0x2e2e61a88e50be2))) (q (q (w 0x30d447285f11b85 0x2e2e2848b8a9b87 0x255451a81551271 0x2354503867313ca) (w 0x30d447285f11716 0xc3418288e10ae2 0x27a446e88510a5e 0x234446c8dc50b7e)) (q (w 0x17c40af89349273 0x2a4a49acc3511ca 0x233441988c7083a 0x27ec042809b013e) (w 0x83c409824903fe 0x22c4185830d060a 0x57c49a88d50a12 0xc2c18689391706))))) (q (q (q (q (w 0x27a446e88510a5e 0x23646e285bf0b82 0x81427f45c191a2 0x19c46928b210bd2) (w 0x17d447288d51196 0xd0c1a285f10be6 0x80c47249358682 0x238446a8c351b86)) (q (w 0x305c28084d310da 0x37142df85c10abe 0x14bc42889e911ba 0xa3a101c8d90616) (w 0x20cc6c9814104c6 0xc14113822f0456 0x280a2dfc30b061a 0x102c63145c18f9e))) (q (q (w 0x5342ff84a30f7a 0x24e649a833f0686 0x20cc4f4c09b1719 0x255459b89fb8846) (w 0x24e446685ff0f7a 0x7c4472886d0b7e 0xd142e68935186a 0xc2c186833f060a)) (q (w 0x2384339820311b2 0x24d610788131532 0xc2c186830513f5 0x287c4b884869273) (w 0xdac62e497188b6 0x266c05888c70772 0x2cdc11389711196 0x1f6c4a189550eee)))) (q (q (q (w 0x17fc3dd87bd0f8a 0x239446685f11272 0x24d42e186830d32 0x204c54c88e10ce6) (w 0x23641a08343041e 0x24d661a88e48b87 0x2e3249ccd651195 0x92432849718142)) (q (w 0xd0c1a28dca93f7 0x1fcc19a8a5c9643 0x21442e188dc9717 0x30d62fa89388b87) (w 0x275262ec23f03fd 0x170c2e385cb0512 0xd1419f820311b2 0x204c10788508513))) (q (q (w 0x264a144c8dd0512 0x1a542e345c38492 0xcfc1a282890a1a 0xe9a2e5c20311b2) (w 0x2dfc1d04c638146 0xa941b6845b0592 0x19cc64c4d259196 0x7c443688510b7e)) (q (w 0x141c46a84ab0b9a 0xcfc10186950b8e 0x234414488d9068a 0xf3469245bf8b96) (w 0x23444a98607118e 0x144c45888510b96 0x23846e488e50bee 0x171c28388d50b7e))))))) (q (q (q (q (q (q (w 0xd1419f82030d2a 0x262a2dfc28911b2 0x9243288d25871e 0x144c23f860707ca) (w 0xcfc10186950b8e 0x16fc46c8289068a 0x2945c54d93873a 0x6ec1d38a1f15de)) (q (w 0x1f6c37c87330456 0x1e1464c8a550eb6 0x322c339877d0f0e 0x17ec00f815f0956) (w 0x2382339c45b0592 0x2c8447286731b26 0x235442885cb11a2 0x171c28988b10a0e))) (q (q (w 0x1a542e681f110da 0xcfc10183450512 0x19ce2df881311b2 0x221c12c861b0cb1) (w 0x2c846bf88e50412 0xb7c0b384e509c6 0x1f6c37c873302fe 0x131c3be87870f0a)) (q (w 0x232c5ba88c7054a 0x16fc409801f0ce6 0x22c40ec83410686 0x141c46a84ab0a26) (w 0x17340f8886d02be 0x171c42885cb11a2 0xd1419f82030d2a 0x231a271c8d90512)))) (q (q (q (w 0x12ac00f8d631796 0x17340f8886d02be 0xb2442885cb11a2 0x138c4668ad11196) (w 0x144c458850711aa 0xcfc10186950b8e 0x80e46c8289068a 0x80c40983df1679)) (q (w 0x236434a84e3119a 0x142c45842038512 0x138e2818b0e8513 0x1396468897311a9) (w 0xf922dfc4af0d81 0x9140ff89d50132 0x19ce12a8ccc8b97 0x107420d883311c2))) (q (q (w 0x231c1b682a5133a 0xc2c186830512a6 0x138c468834f08b6 0x1b061018d6d11aa) (w 0x4bc2d98bbf19cd 0x21b441981e30a82 0x204c1f285cb12e2 0x11fc185830d060a)) (q (w 0x1b04101834f05b2 0x35b446a84e311a2 0x116c101839d0c0e 0x142c27288c68b97) (w 0x172c45883d50a22 0x24d430386050406 0x13961a083431272 0x27522e5c09b15d5))))) (q (q (q (q (w 0x28a431b46c1848a 0xa9429e838311b3 0x28a61158c829273 0x2ac62728ab11199) (w 0x2b462728a7f1199 0x30405181730419 0xc140a388330112 0x231c1858057061a)) (q (w 0x91c2274aeb9ac6 0xd0c25182950492 0x494575444f867e 0x313435b81f5089e) (w 0x14c46a85150e6a 0x168c3f9833500ae 0x22c456788cb0406 0xcd66b188c70c0a))) (q (q (w 0x964443861b0cb5 0x28c1cf820b142a 0x1adc37580c105be 0x1d3c3ac87550fb6) (w 0x51c419808913b2 0x17e4185830d060a 0xe7e6b188c7054a 0x1e437c8ad902fd)) (q (w 0x27343ac81ff02aa 0x7640fa8383048a 0xd0c251844f0816 0x168c02b8053067e) (w 0xe7a029c8c70406 0x23441528053024a 0x22c400f833509c6 0x358c463836d1562)))) (q (q (q (w 0x2b3c4658ad11026 0x14e49a84e5119a 0x375219ac6f71411 0x313446880990a7a) (w 0x183c34b88cd0406 0x19fc472868b11c2 0x21b219fc1ff00a6 0x2384113833f15ba)) (q (w 0x253a1cfc0530d16 0x7f40ff816509c6 0x25ec46a405780ae 0x13e2227c20309c6) (w 0x2354254834f0512 0x23446a68c991906 0x18fc3ea873f089e 0x15c12388330846))) (q (q (w 0xd1443681e30a8a 0xd04185830d060a 0x183c34b88cd0406 0x19fc472868b11c2) (w 0xcfa029c39f00a6 0x2692029c053048a 0x27c4d1820106ee 0x14c10788dc80af)) (q (w 0xc164ea88128513 0x36943f042898512 0xc362f88bbb0617 0xa2647082490511) (w 0x3b607780ed090d 0x18e2077c1950441 0xd0c61a41958a8a 0x151452c433f8682)))))) (q (q (q (q (q (w 0x221c30a824510da 0xcfc10182890466 0x80e113805311ba 0xc12144c1630365) (w 0x14c46e8203041e 0xb241d0405390a2 0x106c30789328407 0x14f46d54305869e)) (q (w 0xd063548728867f 0x192a098c3550261 0x17ba1a1c68b0472 0x15045e043458802) (w 0xebc106439f8baa 0x188c3128d90875f 0x138e142820a889f 0x2132272c50b0ec9))) (q (q (w 0x140c42c46f78a16 0x1cd646c8ade8e53 0x130a3f9c53d1925 0x114c32e4813928e) (w 0x214614f839a9067 0x99a02cc05300b1 0x14c4af426780a6 0x221e0298a4290db)) (q (w 0x285a458c05313dd 0x14c4f848c780a6 0x23360298b229197 0x1da23d7c0530f5d) (w 0x14c384476980a6 0xc4602983108e13 0x1dfa241c0530905 0x14c0d6477f80a6)))) (q (q (q (w 0x23460298c3e835b 0x366246ac0531499 0x14c61848dd80a6 0x23960298bd691c3) (w 0x34222cdc0530b35 0x14c2dd493380a6 0xde602983788b77 0x2fea49ac053147d)) (q (w 0x14c39e494f80a6 0x257e0298b568e7b 0x4524bdc0531a4d 0x14c6d1411580a6) (w 0x27660298d60934b 0x21da029c0531435 0x2f9a4f7c8710bf6 0x17ec41e49f18c56))) (q (q (w 0x102c1cd4a17906e 0x28fe12c82069437 0x29360518a4382ce 0x296634b867f121d) (w 0x19aa50dc29f1435 0x16d42a98b8307ee 0x2ac62d1864b0c9a 0x19342ac84351815)) (q (w 0x253e4a788e4959f 0x257a568cb5513ed 0xa340388209038e 0x5ca56ec26f18d6) (w 0x9bc5994aeb9672 0x1cd620d8734961f 0x171a57dc50915f5 0x19c2590c5910a12))))) (q (q (q (q (w 0xd9458d4b239196 0x14245244b3383e6 0x2cf634182d10b22 0x121215ec2bd0621) (w 0x10d43264b5586b2 0x2e0e15e84dc96af 0x155c2b3c5670621 0x2efe22183109717)) (q (w 0x24725e5c5730ae9 0x23ea5ebc8ff0bf6 0x2f5e5eb85f30bea 0x2fee33c862115a1) (w 0x13ce4cd84f314dd 0x30c641285f9102d 0x2e02279c4f3196d 0x327431c4b818baa))) (q (q (w 0x30fe0128058986b 0x19aa121c2430c95 0x3642635c62b08ee 0x285264ec55d0aa2) (w 0x940674ccd8162 0x342610584e3119a 0x349e49385f911f9 0x1626b0c5bb0525)) (q (w 0x3226c9c1490276 0x221a6ccc017010a 0x5c44f64da39422 0x92c42149ed9b26) (w 0xf2c5d84dc390fa 0x2f563118bd49b8b 0xbaa6b9c5031ae5 0x1f7c3f289430e86)))) (q (w 0xc5442942eb86da 0xc544604dc990aa 0x37563c184ca9ba7 0x3226ecc6270c95) (w 0x377602781190052 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994135250518020),(6,126033652970105136648265733),(16,9740205143287027277828),(17,8117522257818525302908),(30,4787228084364564846807963481251985),(38,13540261456164526620678),(41,1153060609002897637),(43,1157562008801550489),(44,11678236816),(47,1657386792527208457),(64,16711630906),(73,118211795435673),(75,2150175607069896720337866078683142),(83,152834129723415),(84,564532698138107373520033136656),(91,13208620922792378687558),(93,7140255034235639892578951104208921),(94,15532622436356573536329),(95,279804977834523939713377796104),(97,292183169190877664491053121606),(113,120409141239980),(118,12986944728736519659541),(119,9224425982534224281754),(132,111225861386506744732852297),(133,14093884496544901898271),(136,14093884494341919203351),(138,97318457319579),(147,703177749821822150881258446868),(149,12987070831177568067609),(152,12987016787981905403921),(153,37783433305411993916112928),(169,76171514163677233965932569),(172,170159296240658023963203384199825284186116),(182,1324083581899038754),(183,1324114368627269666),(202,14020088513050473627693),(203,596743925312056704696082268300),(214,779210707002622093),(216,1153061709118496943),(221,10920972417035967692808),(238,13577312605488040763437),(240,742796666782169733297973993489),(244,193133457167108237248782532614),(257,103367511472574634396368969),(289,9445872513899807858861),(296,1417373),(306,846779546028294298),(307,12819325072),(314,1126003273486426285),(317,17114079391),(321,1531332185201221714),(324,8707894630471481794730),(333,186923151433795),(344,11953868503918762827780),(345,11953940561512800755716),(346,11953940565911115702276),(350,1053968221517553861),(351,71335183677961896250147016),(357,38387305919409498479984711),(358,179227241021511),(359,179227241136199),(361,14362935495),(362,15436677319),(363,15436792007),(371,8597182655677521797270),(372,119311374540937),(373,948297736983371661381382873161),(385,14942340130748496445506),(386,314474553079800153035560886345),(389,25703686262),(390,4686017983609290866747),(392,15705260236),(394,4686035998007800537148),(395,1531270607986597908),(401,128452353245149422426816524),(404,9445818464106941358256),(409,3121495),(410,1337619672703082516),(415,309521886523486867637536563285),(416,1472713364315619332),(417,1139548161390248123),(418,124259781009618),(427,12396644407632368042000),(428,12396716465226405969936),(429,12396716473473078755344),(436,1080978823225868432),(444,9371954914522669039766),(448,13134536690778379681813),(451,534836342184368728903346888740),(463,13134617770966043172905),(471,8560329705974532858022),(506,124826092304153396034289690),(516,15302361260),(520,12987079838376621506589),(549,1135030266232471708),(551,1139548711078690936),(552,1085493419445952713),(561,255925562459823666745485889574633388269659750064504836),(564,866660789736636187310775582740),(572,1008928926708973726),(573,1144037465621479582),(574,1144036915530088606),(577,140754468315296),(601,124825391170226766032961571),(621,8892389116999154548900),(623,1031448570488528965),(625,17248297110),(626,136904701550793),(633,1121523315238412441),(637,9187550532427432140966),(654,8518914125059426593619907929661485),(659,137454994415826),(691,1139541013557977306),(692,292188005484523999757662289990),(698,140754603065531),(700,18777597010780121137247816918254010372),(706,277332120402588647808542720046),(707,13503584177088541573166),(708,13503584176538450182190),(711,77380144848958513820860591),(716,9445881521098995515567),(717,1148557009375518921),(718,1080995317913796782),(719,1144046262788374702),(720,1144045712696983726),(723,37726371512884956802973384372658518878577282498566),(724,1144042962843959422),(733,140203907686577),(735,124825317342716425280978979),(736,38388007003783336561180717),(737,2072789),(741,11007139993),(748,1720444882952634419),(755,126035018231859363464044579),(769,1153058409979502793),(783,124834135071054884078067732),(800,25994340245071138465562628),(801,139105066270805),(814,1720444884026638398),(815,1477220814650114065),(825,16979828889),(836,140754200207561),(846,14352044320389790793794),(847,1769950939722072068),(848,1787965338231554052),(849,1764762774112797123438590556241924),(850,14794766178158820032578),(851,14610172612439680614406),(852,1842008533760000004),(853,15089787958356128956422),(854,14351918195407746891782),(855,1540247),(856,140204444393625),(857,1603340847884836932),(858,3514709),(859,3547417),(860,170161456236168507727740851050985552158726),(863,3350797),(864,1417369),(865,14462598659850004201478),(866,126035018123768025208995866),(867,14794640053176776130566),(868,130568490019389275818967082),(869,3991994022093142498183660141172383771250524166),(870,15237582615369187237914),(871,139104395952168),(872,25994783020972103023329286),(873,3350807),(875,14056563113100126093320),(876,120960776315090),(877,3186971),(878,3219739),(880,3547421),(881,193132549993065123368197554182),(883,3350817),(884,124826092376219787239112746),(885,3481929),(887,3252519),(890,3449129),(891,1121524415822626856),(892,3547433),(893,3219755),(894,262463237744553761434945765380),(896,3350827),(897,3416365),(898,309521886043610277204814233612),(899,3547437),(900,11879686302),(903,3350841),(904,3383611),(905,3350845),(907,3350847),(908,120409141239978),(909,3187055),(911,3219781),(912,3252549),(915,9445881515601102086363),(916,1121524415822856232),(919,3449161),(920,3481959),(921,3514697),(922,37783433354953238615048212),(923,224496974553724874300888997703458408766718074733953028),(924,120406859235476),(925,14610298737421724516418),(926,626472924218577085030756565180),(927,3481969),(928,15053020595190753755202),(929,3514711),(930,34155881083312061513310249),(933,3285329),(936,13909408032113662918716),(937,3449173),(939,37782916742528135302717465),(941,3383639),(943,292182262238213496642069905476),(945,14499618272979467206722),(946,136904768659657),(947,1130522268021588116),(948,842270448708567197),(950,37726371519691933227391263385283329548183045980164),(955,3514721),(956,140200350539930),(959,140753663131808),(960,3449189),(961,3121509),(964,499749),(966,3449191),(967,140200350539946),(969,16712081624),(970,13171538285659498971196),(971,1067470223769706644),(972,14698373277),(973,72845197015620544632070284),(976,137454725931218),(977,14093884496544902397999),(982,12751986841),(983,102815948341401),(986,1711436583582261277),(987,1130524467246309524),(988,7971868421698958719153862389284900),(991,1080961229026328735),(992,1153058409979633880),(996,8560320698774942449828),(997,3763523139640452431888),(999,25569468534),(1000,13577312604387119833129),(1005,3383679),(1006,16980582616),(1015,37783433305408145155653652),(1017,37783433377478384651206716),(1033,1914089222039158852),(1049,1720497661725753406),(1064,990910679572709445),(1078,15100919969),(1088,2576145827663652890332513010057222),(1089,2393574425531799634104970014957638),(1091,16174686366),(1093,136904701681880),(1098,12483231802),(1112,10805756048),(1123,17114325136),(1125,12819243169),(1126,1564816),(1128,968378386107179168),(1130,15503401104),(1132,1535796200598241372),(1134,140204444065952),(1136,140754602533024),(1138,140750106239136),(1175,12986944727088997072925),(1176,12987016787980898795549),(1177,11678261405),(1178,633902378359572664730294550702),(1179,3121529),(1180,309521886228262389718572482633),(1181,1711436585125773371),(1182,140754468946156),(1183,262470492037476332791580901380),(1184,35666780080896418228256788),(1185,3416405),(1186,139105067114622),(1187,3481957),(1188,25942680003081725013854013281011702741382419578886),(1189,15302230164),(1190,1360021),(1191,140750106239133),(1192,3383655),(1193,140754200207513),(1194,3416445),(1195,584378427639960483573290868876),(1196,9187455939787927240776),(1197,1540117),(1198,1062976521022021796),(1199,14429831312),(1200,12987070831177568092189),(1201,1062944630822379665),(1202,120960776315028),(1203,120960776315033),(1204,3121467),(1205,999917878962200774),(1206,12987079838376689066064),(1207,3449175),(1208,1745053),(1209,38387564200851428122222677),(1210,14094316844858177667182),(1211,16779067605),(1212,12987079838376689066016),(1213,1425552),(1214,3088743),(1215,13909376516813084180518),(1216,3449209),(1217,139103389237435),(1218,1603340847750127651),(1219,1556635),(1220,972895731106496665),(1221,2072724),(1222,1556633),(1223,1253439),(1224,15369470125),(1225,1745084),(1226,3137905),(1227,38387896287284599861264432),(1228,3121521),(1229,118211795796121),(1230,29319919527918515348176964),(1231,37782916796570231319535641),(1232,1711436585461702716),(1233,136904768659609),(1234,1153061708514164896),(1235,140754200355045),(1236,140754200436965),(1237,1153058409308397769),(1238,1153058409979617496),(1239,2150158270771006118235229424582662),(1240,61146779985817524696903957444972232710),(1241,12987070831176964505632),(1242,140754200223957),(1243,3137889),(1244,314473646569911886701293961296),(1245,16779067541),(1246,1343641),(1247,15436406934),(1248,1884310),(1249,977391630326628438),(1250,88520954478632),(1251,14295449750),(1252,954858789118541908),(1253,1022438076189417668),(1254,1417380),(1255,136904567234713),(1256,9445872513899338105005),(1257,30528955996469640005132313),(1258,1540249),(1259,12544222866020157857812),(1260,1153061704957296797),(1261,972894631594852505),(1262,140754468954238),(1263,136904768561305),(1264,1135009364772757533),(1265,71335183677954748685951124),(1266,3416421),(1267,38387564223370526038818852),(1268,1286297),(1269,137451571470506),(1270,127004398788758),(1271,1035945573583085612),(1272,1148555909393907752),(1273,25233924195),(1274,2924885),(1275,140754603163886),(1276,1603338098971279396),(1277,140754468831452),(1278,1607853794636169308),(1279,1711436584052031547),(1280,118761551593620),(1281,14020097521898190503981),(1282,8523368657784919367830),(1283,27918278774),(1284,1531274456680013844),(1285,12987079838376621899805),(1286,1153061709319864540),(1287,16979959972),(1288,17114063001),(1289,1062977070912282820),(1290,1532054),(1291,1035945572509343772),(1292,3137917),(1293,972894627433259077),(1294,1139548708125474840),(1295,14093884496543493054526),(1296,12544200348022356475909),(1297,8523395679382683590806),(1298,13577375657532561612880),(1299,8707908163813708046537),(1300,37783433377461889157931049),(1301,94905362591999278646181930),(1302,12618104422856248696854),(1303,1711437685778645052),(1304,13577312604388260708369),(1305,8781695141208057897161),(1306,1603340847884836900),(1307,130307430449349),(1308,1040449725517078681),(1309,131403519107230),(1310,9335119983066211024996),(1311,11141300287),(1312,1153061709118554287),(1313,10066845735),(1314,140754468946140),(1315,77380661380308928101400766),(1316,9445881514501724758214),(1317,1085496718383685828),(1318,4228177943),(1319,1085496718383702214),(1320,17114833132),(1321,120960574963908),(1322,4685968447312595968073),(1323,122607426191521),(1324,141303955308640),(1325,37783433413511580522160188),(1326,23576378033472625478598662),(1327,1532068),(1328,137451571470490),(1329,13577312605488040771629),(1330,16712081640),(1331,16712081637),(1332,114861087508179586625536036),(1333,1040457422434017446),(1334,1143997876692525097),(1335,14429765785),(1336,1711436584387829820),(1337,1603349094557589540),(1338,940942028867007173638538887204),(1339,71334187369106840803901597),(1340,13208620922791908884550),(1341,8117414155484080013452),(1342,1139547610761887917),(1343,140754200305817),(1344,140754200223897),(1345,14429962393),(1346,12544240884268099248148),(1347,12544240881519320178708),(1348,13134568225872583958569),(1349,128654404575399),(1350,102762421346442267177754644),(1351,13134568224771998818340),(1352,1139547609688023213),(1353,32644723786275776908001300),(1354,25233924179),(1355,1761446),(1356,2072729),(1357,12987016787981905764384),(1358,16980582632),(1359,1085497268072390820),(1360,87971199090824),(1361,1540262),(1362,1540135),(1363,202317723697231),(1364,12616794140),(1365,1884309),(1366,140754200109205),(1367,516135),(1368,633902378470293667068903915564),(1369,1540253),(1370,1153058409308422345),(1371,990895282853224588),(1372,14295728285),(1373,14295728281),(1374,13208400242012121243718),(1375,139105066459262),(1376,140754200305877),(1377,14020088513050473963580),(1378,12986944727638283100185),(1379,1715930838434857028),(1380,108203214751036999385817126),(1381,37783101313557162728325168),(1382,37783433377477283730128944),(1383,42540427933788688125379713754247438420),(1384,140754603163836),(1385,1715922041267961876),(1386,309521886043754412736338427924),(1387,13134568225872584286281),(1388,1228839),(1389,1531291499445788692),(1390,1153061709051257020),(1391,12544348973407935283220),(1392,31133492715770148257054724),(1393,1556629),(1394,32644723813298474989461524),(1395,1715930838434856996),(1396,37782916814591226898964516),(1397,1153061709118488743),(1398,972894628037730454),(1399,12101501001654193168401),(1400,12752003231),(1401,1319071),(1402,13423091849),(1403,14020097521897922068509),(1404,1711436584387567645),(1405,9408924972110828871878),(1406,14093884498194169970782),(1407,12618253054838091432006),(1408,3088753),(1409,25233924183),(1410,14093884498194169839678),(1411,32644723813294625893433412),(1412,8117409660681015500948),(1413,16040427691),(1414,1148550411634647238),(1415,1153061709118382295),(1416,13577312604388260913200),(1417,1080989263283986477),(1418,12618104419007823659030),(1419,15385147558010427047996),(1420,13873554891424628776996),(1421,77380144830936419401334960),(1422,3088727),(1423,972895727750684808),(1424,77380661380311127124738249),(1425,9445881514501053227169),(1426,8560284664479895593158),(1427,995415928669397190),(1428,15238087035022207795262),(1429,12961311744027297408778765592730583044),(1430,77380661380310575825158317),(1431,9298154428528259072029),(1432,77380661380308376802107568),(1433,77380144830936419401277585),(1434,8707709976289488240677),(1435,1711437685778513980),(1436,1153061709118038183),(1437,1697925787183448124),(1438,1148550411634532553),(1439,58492968690803916469930165103328043077),(1440,881516070392514679996881862677),(1441,2576128491667288936085706539925510),(1442,25233924199),(1443,9445818464106203160752),(1444,4612235524110300315740),(1445,1058450378654703789),(1446,972865490845376660),(1447,999917878962077849),(1448,37783433282889047305846804),(1449,8154384221869138354346),(1450,7140240110045289805723028817510416),(1451,9445872513898667016349),(1452,8377170021392622178190477824417893),(1453,3137913),(1454,1761470),(1455,1603340847750209572),(1456,1697916439925129252),(1457,4103509998749566658334531033603039021064503302),(1458,12101519022649973981192),(1459,140204444623080),(1460,114860497212360430753120276),(1461,13208400242012121243686),(1462,13208440776058035019814),(1463,140203907219616),(1464,77380587624851230699135096),(1465,99136086609449551411879961),(1466,1121518367436087494),(1467,140754200436967),(1468,2292174757820739162940200003551238),(1469,13577375657532494487600),(1470,107598567364772951415431204),(1471,849262534061933683024857694249),(1472,13134617764367899893796),(1473,70730720768154582065520804),(1474,2576128492272046993798200480104454),(1475,1153060609002799277),(1476,13134568224771864559652),(1477,139104127590618),(1478,1286292),(1479,193520556802127),(1480,4612068869479650795545),(1481,13208400238163696074790),(1482,508950193501503496),(1483,252563344724350988826827685894),(1484,14093884496544566927422),(1485,136904701567177),(1486,1052319159613538030652645515312),(1487,4103509998749566675668713971934376837274386438),(1488,1884348),(1489,11678310503),(1490,279807697917586540832881877017),(1491,14093884494345342271579),(1492,1080995317913796785),(1493,38387896273766103323918406),(1494,1080992568060772464),(1495,76775645036654204836135110),(1496,127008090284233),(1497,136904567349449),(1498,14093884491596093177915),(1499,1212477),(1500,1121526065091354788),(1501,14093884482798926413883),(1502,12544222866021097381913),(1503,1139539363418030293),(1504,13134568224772871004201),(1505,1535786853340037156),(1506,4686036011204020633660),(1507,38387896287284599861002288),(1508,30528992835909094002163720),(1509,140754602647663),(1510,2271892346101135253292025345753104),(1511,8377209640310172884628148725669970),(1512,841868748213791599531883995161),(1513,8117414157133615898764),(1514,139103993389266),(1515,136354878636151),(1516,1153060609606779037),(1517,314473646569853337156889067552),(1518,38387564223370523421663280),(1519,1531277205727518740),(1520,1603343596932341796),(1521,14093884496544566927454),(1522,14094172729670101811310),(1523,128657491853352),(1524,1343549),(1525,157),(1526,118780688316700323622436870),(1527,14093884494345543311407),(1528,138548465336348),(1529,138551082582044),(1530,7859258841836089974932),(1531,14093884494344469569567),(1532,1720444884832141391),(1533,17114833084),(1534,186922681524244),(1535,1531270608053706772),(1536,141304223744079),(1537,202317723459632),(1538,12986944728738533384224),(1539,1008897032951955500),(1540,66498742336049359281422377),(1541,1053962173800874068),(1542,837753101695270953),(1543,7140121263267862055136559135653904),(1544,1540133),(1545,66498742336049359281397801),(1546,12618117933655130808342),(1547,1139541013222342768),(1548,14094316844858177667134),(1549,954846692007116841),(1550,9298244510967307911292),(1551,12101424440460393652249),(1552,2089110),(1553,2089126),(1554,2088999),(1555,14462814868371346866222),(1556,1612414575914721359),(1557,1134990677303566377),(1558,140754602655904),(1559,14020088513050473832525),(1560,1144031963297800216),(1561,1603340297994346537),(1562,37783433377478385120804912),(1563,12101424440460527869977),(1564,123157919563804),(1565,12683935772),(1566,15368290332),(1567,905319193217540233),(1568,115457101795695841719967806),(1569,1531274456948449348),(1570,83571004858392),(1571,6004321182253373743882272401276936),(1572,206718387560472),(1573,83573017853976),(1574,1876141),(1575,386269332112014665571836854288),(1576,250093812170447533426222350340),(1577,1153061708514549982),(1578,886468435639804847612737404950),(1579,1603340848153272388),(1580,1711436585126092892),(1581,2072733),(1582,16980074644),(1583,1715922041267847188),(1584,124826276785104381853261853),(1585,12618253054838561235014),(1586,16779067611),(1587,12987070831177568526368),(1588,15533005246173794705476),(1589,1153061708313092311),(1590,38388006967746293205008420),(1591,56824125757404533544984661),(1592,114861087508179586625798212),(1593,17114800360),(1594,871547570758171727247049990169),(1595,309519165554800378403080085529),(1596,8412553061708635938874),(1597,37783433354953238614933524),(1598,103365636096028),(1599,1121490871658397740),(1600,136904835899580),(1601,37783433377461889225039913),(1602,107606942218116410311876676),(1603,107606942218116410311876681),(1604,262473817026211141840735059974),(1605,13134644785966536302633),(1606,140753663008928),(1607,4612068861783069401113),(1608,1715933587817988176),(1609,37783433377478385120968764),(1610,14093884496544365551703),(1611,1607853794636169276),(1612,37783433323428589301243945),(1613,136905372311712),(1614,9150670558377631498360),(1615,38388006967750141965467696),(1616,1711436585058664493),(1617,1724940787072729168),(1618,314473646569925404647941193808),(1619,103916331548700),(1620,1932088225506574404),(1621,1130522268021661844),(1622,8412688192243150422164),(1623,2892105),(1624,140204713124056),(1625,309519165776233375328737984532),(1626,37783433305411991768399901),(1627,136904768676053),(1628,1884313),(1629,2941271),(1630,139104932995304),(1631,137454121836757),(1632,137454121885915),(1633,140754468937957),(1634,12101446962307425443910),(1635,16980582629),(1636,15237506057473788264470),(1637,1607835650211070020),(1638,14429937817),(1639,2576170576490284032236265043787782),(1640,990910679707459780),(1641,12101528030949210136584),(1642,1589814653826416708),(1643,292187098531859823111512309828),(1644,12618104422856248696902),(1645,14020088505352483135548),(1646,1253437),(1647,16979959961),(1648,1582216129874555527191914881269764),(1649,136904634474695),(1650,7748766872050815147557787460485182),(1651,12987016787982039982112),(1652,633902378396452638231413375134),(1653,17114587295),(1654,17114800344),(1655,38388006967749042118295600),(1656,56824125757407282324054101),(1657,1607853793696514108),(1658,140204511731887),(1659,563016481123360860),(1660,15385255662544969498709),(1661,1153061708312854687),(1662,37783433354953239219109968),(1663,309519165960660277070439751721),(1664,1745069),(1665,886468435639804851462169215014),(1666,9445881521099398504607),(1667,11953940565911115702281),(1668,1157543864980152470),(1669,1085496718316462281),(1670,314474552895301184349811351588),(1671,12987016787982040137801),(1672,107606942218116409842016276),(1673,140203907317936),(1674,15385147566806989971476),(1675,777463219196379063835288641562),(1676,9371783744745506840637),(1677,12544348967910376710164),(1678,128106528039079),(1679,7969894247739199504528),(1680,1556639),(1681,14056991003448674394150),(1682,139103053750485),(1683,1144046261109710960),(1684,38388006967746293205270566),(1685,1157562007659872340),(1686,141303955193952),(1687,141303955308656),(1688,13134644792563942072356),(1689,140204713124072),(1690,140750106353840),(1691,1157562007659970644),(1692,1157562007794090070),(1693,1157562008867831910),(1694,141303955292272),(1695,125354325606428),(1696,37783433251362199170162713),(1697,12550643865),(1698,116558769324076),(1699,38388006967750141495705648),(1700,1058469072567173276),(1701,126941897095542867908812885),(1702,4686036006804967432240),(1703,1661896990164615260),(1704,990909030104334487),(1705,120960574849175),(1706,37783433377474536360345636),(1707,4538362960727622598678),(1708,4381527900319562712592896832061500),(1709,309521885785499995703800725549),(1710,309519165960682791220285775897),(1711,309521886043731894736724926489),(1712,9445881516151058972832),(1713,16711950549),(1714,14899929286),(1715,14056991003448674074683),(1716,12986944723789992427549),(1717,102762421346442267177754649),(1718,4685981958111478079561),(1719,1153060608667132061),(1720,2072763),(1721,628948804444721803117698023622),(1722,13245334264205453803579),(1723,10330856742414945779720),(1724,9445872513899741094076),(1725,1878069772278399068),(1726,1585388571379613776),(1727,1532070),(1728,124825944802264447441248278),(1729,9445872513899740758189),(1730,8449581680390569533588),(1731,1139548161390117052),(1732,14026997897),(1733,9224430486133851660442),(1734,972861642219094049),(1735,1144036915731415198),(1736,1117021365079736440),(1737,11678261401),(1738,1053962173263740972),(1739,139104395952301),(1740,720660063085305865),(1741,136905372639433),(1742,37783433282890147018801172),(1743,9445872513900143796412),(1744,986392784616775837),(1745,140203907227801),(1746,28253823094),(1747,309521885785355860172880551948),(1748,12544348973407935168532),(1749,37783433413511580186583125),(1750,7748752016770343722993938512707675),(1751,1711436585864364092),(1752,1153060609606656188),(1753,136903761911961),(1754,13134644792563807584292),(1755,14093884498192760496190),(1756,9298276037813899034733),(1757,38388006967746293205008432),(1758,107599010140682712871411717),(1759,279807698323486981245152862244),(1760,136904768659655),(1761,1135011018268049436),(1762,127008023060633),(1763,23958855798),(1764,64685353340895792359505960),(1765,140203907727582),(1766,1540199),(1767,544994935452770340),(1768,309521886043803961129003819081),(1769,623982230776722281728435617852),(1770,1715930838434611236),(1771,16980410540),(1772,1153060608666992827),(1773,4464643549974147907620),(1774,7379557904434091704468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446780,get4 s2446780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27944a18b411509 0xce45cb4ddf854a 0x378622d8cd8972f 0x7ea6f1c7bb0bfd) (w 0x7340b94de5844e 0x4400a83a6839b 0x37a6164882e9bcf 0x7341044deb907a)) (q (w 0xf644734ded843e 0xf6441a4def91fe 0x189c1214df19082 0x2dfe1528b7e8487) (w 0x12ac1528ccb098d 0x196c52184ea9997 0x25441d085dd0bc2 0x1ddc3e24a438eb6))) (q (q (w 0x290e3ed8a429be7 0x30126fac7cf0c75 0x143c4f14c0588ae 0x32c03588b09bef) (w 0x32e2035c0b1019a 0x12ac6454df989c2 0x37f605580ca9bf7 0x1aa6ffc2bb1401)) (q (w 0x43c1d14e018122 0x21a46b68878821f 0x2c41bc4e0390e2 0x20fc6b6882e86f3) (w 0x318c5214e05907a 0xddc6564a438eb6 0x1eea703c09f18c7 0x17fa521c5ff1486)))) (q (q (q (w 0x37cc2ff497d92fa 0x290e1648a429c13 0x382e2ff8b5b17c5 0x383604880ab0199) (w 0x2262707c6eb0f85 0xa944fc4e1195f2 0x21d415288689c27 0x385e15784c69c2b)) (q (w 0x204e3aa85db1025 0x132a70cc4d30c95 0x30bc4404e1b8642 0xd041664e1d8c1e) (w 0xd062198bbe859b 0xc425dfc1611c2d 0x277a70bc0df1b16 0x333c32c49df8a16))) (q (q (w 0x1f2c6624ccf9102 0x387e3e6863a998b 0x340a710c45b1a1d 0x1d0c3988d038592) (w 0x2a3a711c7e50fc6 0xcec32e4e258a5e 0x2140fd465d867a 0x1d4c5c483829c4f)) (q (w 0x33425c4c7d30f02 0x46c23d4cd18582 0x381670288369c53 0x15ec4a887db19c9) (w 0xc6e18d8e1a99cb 0x386e30c84570cb5 0x38ae222856b0c9d 0x38b620c834d0915))))) (q (q (q (q (w 0x13a2717c2ab0715 0x1d345aa4e318382 0x19425aac6ab170a 0x26fc54b4e338ac2) (w 0x7442d049bf80f2 0xa5c26488a29c6b 0x25441f44c9853a 0x274e1a789d29c6f)) (q (w 0xcc45a381d112ad 0x2ca43dd41d196a6 0xa945c486369653 0x286650c86369713) (w 0x38e61bd80b50765 0x2642368c0110da1 0x25442049918476 0x38f6357820a9c77))) (q (q (w 0x36a71fcb4311ed 0x15044f343f387e6 0x32ec27649e782be 0x33ba65dc2c9162a) (w 0x1f462e4e418a8a 0x55471349839306 0x39161b682029c87 0x391e14c829d09cd)) (q (w 0x2e645adcb5b1689 0x14f464b8db49c93 0xccc1d24c97854a 0x254456c8b928667) (w 0x2b661288846874b 0x385e70b862f0621 0x26565fc89951805 0x300e14b829d0985)))) (q (q (q (w 0xce419e833b1755 0xc425d5c8c906da 0x15841884e4b8c4a 0x1d6c57f83a49c9b) (w 0x14bc2e343a58592 0x2a1c1d2874e9c9f 0x158c1214e5186da 0x394e0518b148487)) (q (w 0x307272ac5e10711 0x189c1a14c1d8ab6 0x385e1208e168687 0x2e5a564c5fb1591) (w 0x17ec7224b97802a 0x38ae12b8e2a9c8b 0x37824d2c6831349 0x187428e4de18bf2))) (q (q (w 0x18762fd8d808a3b 0x31426c0c11f1bb9 0x17ec1854c51853a 0x388e2fd8e229bbb) (w 0x32ea672c5f719c9 0x19dc5584cbb8bf6 0x2ac62fd8d028cef 0x2d5232ec65d199d)) (q (w 0x1a3c0294b55971e 0x147629a851c80a7 0x279a33bc6210ced 0x58c63149e783c6) (w 0x340e04880ca999f 0x208a72bc25916b9 0x208272cc9010162 0x15242614e5b931a)))))) (q (q (q (q (q (w 0x5400984ea9cbb 0x397e6b68816802b 0x17ba667cccf0401 0x136a267c393099e) (w 0x152c68644b7896e 0x8f611e8ab889b7 0xb82686c2271325 0x2dd2244c489195e)) (q (w 0x1bc1b44e6188a6 0x398e2ae84d886d3 0x3996209836f16a1 0x399e2a7853b0e81) (w 0x399a734c4531c71 0x14941114e6b881e 0x117c2ec8d168447 0x2b0a292c61b01aa))) (q (q (w 0x17b436c4e6d8c1e 0xbd46c482ee9cdf 0xadc18842f58576 0xf5428882f4856f) (w 0x36261b6875685eb 0xe5a738c0991bfd 0x8fc3274e738132 0x310a73bc6271ceb)) (q (w 0x188c1884c438826 0x362e3178d8a9cf3 0x314426381590985 0x18bc11141599886) (w 0x18be3118e4a8447 0x28aa621c55b0c95 0x131a0fbc1f7030e 0x183c46f4e7b98a2)))) (q (q (q (w 0x14ac5454e7d97f2 0x1b7e3a586de8a57 0xfe01f8bd31611 0x1d2e44f87f7135d) (w 0x2322545c3ad0c0d 0xc425e9c33919b2 0x23243a54e7f8c56 0x3a0619d8bd28e97)) (q (w 0x12ca741c41d01e1 0xe12259c15702d2 0x94c4e84e8586de 0x157428785c69d0f) (w 0x3a2e13b82089d13 0x5ca746c51316cd 0x9e6105820d04f2 0xc42747c50716cd))) (q (q (w 0x154c4894e9198a6 0x38ba51ecc17147a 0xb9c16a4c178832 0x22468d42e78772) (w 0x192c0aa8e249c5f 0xf92712c253141e 0x3a4e30286070a26 0xaca539ca730c6d)) (q (w 0x37ac1d345e78bce 0x398e15e8e629bd7 0x23aa74ac53d1ab9 0x37ac41b4e978a7a) (w 0x38ac567864a9bd7 0x15742e8425784ae 0xcf40268586959f 0x2bae4d38aea809b))))) (q (q (q (q (w 0x2bac02a81d519d1 0x2d120b9c9a702e6 0x185463c4aeb9676 0x29a259dc63b0c7e) (w 0x1a2c43d4a698a96 0x33a62118df498f3 0x1f6c5b68aaf1731 0x1a2c3254aaf92a2)) (q (w 0x27d64fa8a869c57 0x15c6183830f0ae1 0x76e0c181db0339 0x1b8438381e11292) (w 0x152c30a863d0fb2 0x252609784230452 0x2a1e183830f0ad9 0x196255fcabf1b0d))) (q (q (w 0x3a6612d8215037e 0x904499819104c9 0x2e262a58b8884cb 0x376274dc24903f9) (w 0x2c042ff4dd98472 0x85c086865a9603 0xd04326410d84ba 0x3a7e22d83a69d3b)) (q (w 0x2da2750c3650b9d 0x1d225b4c94312aa 0x14dc31b47498e42 0x8bc31f46118c22) (w 0x151461a4ea38a8a 0x35661b98d589d4b 0x18da753c34f1905 0xc546974ac7958e)))) (q (q (q (w 0x1e0c6fd4d2f9a5a 0x3aa63b989788f07 0xbca045c08b1441 0xeac16942f380da) (w 0x28861648bc88757 0x1f5c04486b50715 0x13b25e4c4290c6e 0x8322bec57d02d6)) (q (w 0x132a57fc36b15fe 0xc7e2a681a3063e 0xac40c787010e45 0x166631485988e47) (w 0x149e31485270cd9 0xde616a83d906f1 0x224c5768af9107d 0x1d0c74f8d7f0146))) (q (q (w 0x1f7c3f2816712aa 0x116c6db82c91c46 0x246c2fb83791a72 0x22f4358892707b2) (w 0x32a1bccd2d0d2e 0x25840928e23813e 0x333a4b0caed107e 0x17846458879013e)) (q (w 0x1ddc4b080a30746 0x1f7c3f289e50e86 0x34e4693845b1b6e 0x34b4358892707b2) (w 0x222c27989251226 0x24941ec885d06f2 0x1a2c4a9437992a6 0xbb41cb437986f2))))))) (q (q (q (q (q (q (w 0x24246968ac08747 0x2b06360887892c3 0x244c297851113c5 0x27944aa8dfb0c7e) (w 0x20fc6db84230fbe 0x89c1248247124a 0x258448d86b1124e 0x27c0ff809f1582)) (q (w 0x258647e837910ba 0x25844da80b11a11 0xde4272837907b2 0x152c3ca437991de) (w 0x254a3cacc8b09cb 0x164452449618d2a 0x35824f1c6950a0e 0x1a54137820b018a))) (q (q (w 0x37ec4794a4999da 0xa5464d824910de 0x29245b34ac18d2a 0x4ec34a877e9493) (w 0x27260f981ed1392 0x924479860f1931 0x23d425589c9044e 0x7c443788531492)) (q (w 0xa5406381fe9393 0x2702063c6950492 0x1f7c4f28ac1018a 0x239c06388f31b6e) (w 0x181c53f83cd11d2 0x23d45bb88ed1392 0x31634a88531492 0x25840628a6711d5)))) (q (q (q (w 0x35459540c586f2 0x31e30d82171456 0x26321bcc4e51bf5 0x108c75144e584de) (w 0x27261378a8292c3 0x24fa4c4c37b1311 0x13120aec15702ba 0xf040354a2b99ee)) (q (w 0x24de49b863e9493 0x29d64f2895514e9 0x130a166c2cd0741 0x57c5344a7f8a7a) (w 0x18e2534c95513ca 0xb8a560c63b1cd6 0x9940814b2b802e 0x19fc33742418482))) (q (q (w 0x85c4b486389937 0x32e665c881c92d3 0xfd253fc78114fd 0x322422a8ccf81ae) (w 0x1f343e987810996 0x18f42f084af095a 0x23ec2a5815f0f2a 0x299c4da88bb1222)) (q (w 0x1ff448d8d3b1b36 0x1156211861511a6 0x2e144d785e1199d 0x15dc645839f17ee) (w 0x24841aa834d0afe 0x33b42d985ad1222 0x22ec3b283d50a22 0x35743ed87810e7e))))) (q (q (q (q (w 0x15143e687d30faa 0x1ff422a81e312c2 0x108c30a88d3114a 0x27c02b894a88ab) (w 0x21dc22a881d12a6 0x91c1228891107a 0x247c113885b0466 0x356c45d44558492)) (q (w 0x299c53289110a26 0xf245e8881c91a7 0x3a9c45d491187c2 0x25843e987531222) (w 0x107423f88d31236 0x97429248bb90b6 0x1f6c6308b790a4b 0x15fc3e685770e22))) (q (q (w 0x78c2a28c83186a 0x33b469d89210f6a 0x1ff442d88bb0c0e 0x247c43b8615114a) (w 0x9241228891107a 0x11544768233048e 0x151448d4455844e 0x185421488d315aa)) (q (w 0x914448891f10ee 0x2241b682330492 0xf7c1e2881d11f6 0x1ff622a8907044e) (w 0x181c3fe82471079 0x1ff622a89070d2e 0x241c3fe8d6311d9 0x2a8222acba108aa)))) (q (q (q (w 0x57c4a447fd8122 0x20f61318b5c903b 0x115448e820f1971 0x1d4c754445590b6) (w 0x98c1198e3c90b7 0x224620e8ac490ef 0xa32094c129090d 0x14bc54948a583da)) (q (w 0x18141f085149177 0x88c07748d38c0e 0x181a077cc5d00f6 0x27d45be42238792) (w 0x23ee1ea8cec91db 0x241e028805502a1 0x1f420cac22b0329 0x103c31b49118a8a))) (q (q (w 0x15c4a9491b8c26 0x24765b487bc80af 0x247e1b983c10729 0x9940c880f90369) (w 0x7cc13340f99266 0x22920c8c28f052a 0x6440a2893304ce 0x8e46c34237846e)) (q (w 0x19e44fb48a58c4e 0x25263098e649243 0xa5414781ef04cd 0x3de07b826493eb) (w 0x4a2550c3cb163d 0x1d8c6134129883a 0x2684517863f083e 0x106c4ff49a19236)))))) (q (q (q (q (q (w 0x2e861268d82963f 0x29ce3eb878514e5 0x87a5e8c6150329 0x309e316866d1616) (w 0x21b643687090529 0x16aa65cc4531609 0x19e45224ccf8a7a 0x34ee2098e849a13)) (q (w 0xe0a6b1c5510b8d 0x106c49c88139026 0x269c22a4d83854a 0x141e2838454934f) (w 0xb52280c50108a9 0x13842d042d589c2 0xb5e27082d68b43 0x115225ac4b508a9))) (q (q (w 0x138425d44b98972 0x13be27784548977 0x115227ac4f508a9 0x13e422a45918b22) (w 0x13f627e845489f3 0x167227fc4ff08a9 0x142422a459d89c2 0x141628284548a13)) (q (w 0x145a285c50b08a9 0x140c22a451789c2 0x145627085148a07 0x11522c5c58b08a9) (w 0x13c422a45978b2e 0x164e2c9845489e3 0x1152168c2d108a9 0x5c422a44f789ee)))) (q (q (q (w 0x2816502845482e3 0x2aaa535ca6b08a9 0x2cc422a4aab89c2 0x2e765ce84549663) (w 0x11525dccbb908a9 0x13844e0495d92ba 0x2ec65d884549383 0x115246ac8d508a9)) (q (w 0x2c3422a4bcf979e 0x166e2cd8454961b 0x1152445c88b08a9 0x26ac22a4d059a0a) (w 0x2a7e54f84549357 0x1152685cd0b08a9 0x284c22a4b9b9736 0x2ebe5d784549427))) (q (q (w 0x1152523ca4708a9 0x24d422a4a339466 0x338e2708ce2926b 0x1152393c4e10e4d) (w 0x6c422a473d8e7a 0x28e651c84548363 0x1152511ca2308a9 0x13ec22a43af875e)) (q (w 0x73627081cc89f7 0x1152394c72908a9 0x13cc22a46f78dee 0x2cf659e845489e7) (w 0x115257dcafb08a9 0x27b422a4b219642 0x285e2708a1693db 0x2f5a4f7c4e113dd))))) (q (q (q (q (w 0x371422a4bd789c2 0x2f565ea84549b0f 0x37b26b9cd7308a9 0x13847024db789c2) (w 0x2ad655a84549b8b 0x11523e0c7c108a9 0x13844df4a4f949e 0x37ae2708dea937f)) (q (w 0x9e26f6ce8f08a9 0x1384173427989c2 0x278e4f1845485cf 0x11524efc9df08a9) (w 0x1384469445596ee 0x2dde2708e3491a7 0x1682270c4e11751 0x17845634ba98aa2))) (q (q (w 0xa9429e8d830bba 0x179456a4ac78836 0x2b6c31e4d838bbe 0x165413886709c0b) (w 0x28c51f8ce49c6b 0x1876164857b0c3a 0xec251fc1e30b59 0x18045d74e65877a)) (q (w 0xf541cb4e6b8d2a 0x117c08584869d0b 0x4600886408217 0x1372320ce9711dd) (w 0x31a747c4b50a06 0x31440f40c78452 0x2643cb4e979246 0x2424696886c8f2f)))) (q (q (q (w 0x45c038805890db 0x3152753c28f038e 0x247a62ac75b12a2 0x32bc5b94ea9813e) (w 0x2d645cd4caf9536 0x15ac7254eab8792 0x3ab61268a7d0c9a 0xae615c851109b1)) (q (w 0x15ec16480b70c39 0x2bc10340b792a2 0x3abe46682928c3b 0x1dfc146826b1b25) (w 0x88613382209d63 0xa4a759c2d309f9 0x31a323c28b0c8e 0xef45024eb583ee))) (q (q (w 0x3ade2c8866a940b 0x243275cc4b50bdd 0x83c40c4ebb9532 0x14a75dc8571d76) (w 0x2ddc2c94ebd8a02 0xcc45a98b4712ae 0x192c6ec86250892 0x9242b181f114a2)) (q (w 0x3af40b24b539a92 0x221a5bbc24903fa 0x24326a4ceb10276 0x3ab46eb4eb198b6) (w 0x7f454e84d30c46 0x242c34586510c9a 0x3ab648682491d76 0x34967568d251219)))))))) (q (q (q (q (q (q (q (w 0xa3a75fc98b1219 0xfdc714847b0246 0x269c26982e714a2 0xb9e34586050492) (w 0x176c32189750771 0x2a3c71285a5058e 0xb8c16f8b81098e 0x1d543ed86eb128e)) (q (w 0x2d4c1c589090e9e 0xb9c4828165054a 0x102c0aa807900fa 0x20e447480891d5a) (w 0x215c75f801f1d62 0x242c486868b07ca 0x206469288b71d76 0xb9e486824903fa))) (q (q (w 0x3aec4858a9d1219 0x190e6e6850a8b4b 0x242c17382490b4a 0x1a2c303890d1d76) (w 0xb9e75d890b121a 0xb9a2d2c15f16f9 0xb9e486824913aa 0x3902486c2bb1ce5)) (q (w 0x215c484897583c6 0x8bc48782e70a1a 0x25c4626883910e6 0x33b444582e70c12) (w 0xb9c677890e96a7 0x5cc1044b819212 0x78c5c0826f0cfe 0x2424439822f0a8a)))) (q (q (q (w 0x25c45338c4d1072 0x2d4c1df885705ce 0xe461c8820082e7 0x25dc33185291cd5) (w 0x140c25a84f9134e 0xefc1ea82d302e6 0x9140b2417396a6 0x2645a9c20103fe)) (q (w 0x241a0b9c1731703 0x1674149828d048e 0xea4338852709c2 0x10a46ad43a9875a) (w 0x10a446c8e2e8a4f 0x1e0464388b691b3 0x23dc3e98b9b0ea6 0xb9c21488d90c6e))) (q (q (w 0x1152483c17311d2 0x30e2692c9091a5a 0x14f44838839048e 0xa3a483c2e71a4a) (w 0x9a43bc828d022a 0x296444a81b10466 0x18343078615121e 0x4562fe82e7120e)) (q (w 0xa3433681a51615 0x7f4134878f0363 0x183430a88950466 0x18b40d847798bfa) (w 0x6c60fe82690f1e 0x1e3e487826f1c79 0x20e4439842906f1 0x241e1138247048a))))) (q (q (q (q (w 0x243c52c87790f1e 0x215c0b988e905ce 0x241c173478f822a 0x2e44df8e92920f) (w 0x1e3c307890703fe 0x23a442b811505ce 0x27f469849bf82e6 0x5544df89090a7a)) (q (w 0x241c55988390852 0x215c08a878f0c1e 0x7f40b988e905ce 0xb9c3c7860f120e) (w 0x5cc4748857022a 0x18dc55787cc937f 0x14f455988390852 0x183c48389bf1a5a))) (q (q (w 0x23a417381150f1e 0x327a08ac85702e6 0x914439854503c6 0x34b42bd8dcd044e) (w 0x1e3e42b82e714b2 0x243c13783a904f1 0x38bc47b860719de 0x78c31e87d30ea6)) (q (w 0x215c05c85a30a8a 0x91443982270f1e 0x10a411980810c2a 0x23a417382471072) (w 0x26a448443a982e6 0x1e3c08a89050752 0x35fc31943a99b9a 0x15bc0bf830702ce)))) (q (q (q (w 0x284c45b8523003e 0x23dc14f86f31766 0x23645e48d150bde 0x15140f181ff00fa) (w 0x18d40aa8163180e 0x12d42818d2510ae 0x2964307867f14ce 0x45448283a9134e)) (q (w 0x30e404482e70852 0x18ce0fe817311d2 0x2e441b68b5d11ed 0x91c14080811072) (w 0xea44d386330466 0x5cc4748115120a 0xa04105411585ce 0x20644d381738156))) (q (q (w 0x45440c8df9022a 0x34b46fc84548753 0x18ce08a88191212 0x1e3e08a8df91031) (w 0x325c47483d918c5 0x59411d80810c2a 0x7e40aa822705ce 0x22dc31983a9120a)) (q (w 0x45440c878f13be 0xea608a8819137a 0x1ad43e98cdb0711 0xa9426587850f02) (w 0x20641d489d48713 0x2bc68f4115822a 0x36cc1f08d728753 0xb246ab46339116)))))) (q (q (q (q (q (w 0xf040dd8e3e8f1f 0x23a432c8b051942 0x10ac3ed86f912aa 0x1eec3e387bd0852) (w 0x55400b85ff1bea 0x80406580c910ae 0x23346c9805b0122 0x20e4105825904d6)) (q (w 0x21cc45087f913d2 0x308448785f10c1e 0x1fe617381151216 0x1fe41158a151119) (w 0x1ef2173c87305ce 0x20e62ff87f994d2 0xb9a439c14911a9 0x221c49a42e78156))) (q (q (w 0x231a446ccf51a0a 0x22864d2828d0292 0x65630a87cf0329 0xb9c40c820f10ad) (w 0x376a173c1151216 0x82245bc5d30bb6 0x1a0c61348e99746 0x8bc2148e0491ef)) (q (w 0x2e8a482c9551286 0x2d7454b890784d6 0x206436082e69213 0xb9e42b890b041e) (w 0x206633f826f0525 0x215e6b98db31115 0x228208ac11505cd 0x6943b442e78d06)))) (q (q (q (w 0x22865e585ac8ed3 0x122a485c24503fd 0x284a20fc349083e 0x243e27c8baf0a3e) (w 0x24d619c833d09cd 0xce45818b1d0741 0x178449a49bf8676 0x27f63ad89510742)) (q (w 0xcdc00f82e10e56 0x335a585c33b0672 0xce419b84ab054a 0x1a5c46d4b1d867a) (w 0x15a62558568975f 0x45420d836d0185 0xcdc1e683df1192 0x39f25e5c33b0672))) (q (q (w 0x19fc3b788e30fb6 0x18d4603c41b171e 0x2ebe2fe8baf022a 0x220a613c67f11c5) (w 0x13c4104488386da 0xf6e1ed81149873 0x1cac3ed8afd184d 0x2e3a631c33b067a)) (q (w 0x2c045534cd78836 0x17fc70782dc99b7 0x102c73a88849a0b 0x2fe4242860d0c36) (w 0x1f143ed87771cfa 0x336c2ff852f0f76 0x238a66dc33b066e 0xcf430686210cae))))) (q (q (q (q (w 0xf3c08a4d258676 0x1a463488114879f 0x45233ec67d0229 0xf4408a4147828e) (w 0xf161e2811487a3 0x452342c6850229 0x1a3408a46978d2e 0xf7e1ef81148d1b)) (q (w 0x45221cc4390229 0x1a4c08a43d387a6 0x125624a81148d27 0x45234cc6990229) (w 0x50c08a44418882 0x10ee21d81148287 0x452340c6810229 0x10fc08a443d887a))) (q (q (w 0x10de21b8114887f 0x4521afc35f0229 0x11b408a447188e2 0x11be237811488db) (w 0x45223ac4750229 0x123408a447388e6 0x123e2478114891b 0x4521b0c3610229)) (q (w 0x124c08a436386c6 0xd9e1b381148927 0x45224dc49b0229 0xf7408a44998932) (w 0xf0e1e1811487bb 0x4521e3c3c70229 0x124408a43bb8776 0x5360a681148923)))) (q (q (q (w 0x45224bc4970229 0x10bc08a442d885a 0x10c62188114885f 0x452235c46b0229) (w 0x4f408a413f827e 0x53e0a78114827b 0x4520a5c14b0229 0x127408a44a7894e)) (q (w 0x12862508114893b 0x452251c4a30229 0x129408a449f893e 0x112e23f844a822b) (w 0x11ea23cc47f08f1 0x11fc1f2447b88fe 0xfae23f83ea87cb 0x1122223c47f088d))) (q (q (w 0x11fc226444988fe 0x54623f8150889b 0xfb21f3c47f07cd 0x11fc1f143ed88fe) (w 0x11fe23f869a87c7 0x38d2252c0511b25 0xd74744469b8d06 0x2b7633f8adc9a5b)) (q (w 0x80a6abc5f91d3d 0x19fc0d842038bf6 0x9a613488f68363 0x37aa183c3071cc5) (w 0x186c08648f7942e 0x37ae30d8e98821b 0x25a2702c67f1cd5 0x14f453949698c2a))))))) (q (q (q (q (q (q (w 0x2de2fb80b694e7 0x3942521c5f71485 0x17ec1d24e0f8bf6 0x38961148eb4874b) (w 0x38a61ee814d094d 0x16444385930b9d 0x129c08d814f1c6b 0x1cfc5534e3f893a)) (q (w 0x34943274e418f86 0x1eec72087db0a5e 0x17c434788d70492 0x102c5c7464f9802) (w 0x17fc3e2864f0eee 0x193e60085f10d22 0x2c62728c4390c99 0x1eac4f289811822))) (q (q (w 0x235c4678aa70f52 0x192c29785530aae 0x304632782490c46 0x36c4731c42f0621) (w 0x16ac46b4e6b8c9a 0x1f8c29785610e7e 0x17c421e8d250ca2 0x39ac31289dd0622)) (q (w 0x92419e83371822 0xc2c6924c118c9e 0x238a73ac9dd0be2 0x17fc46b85f10b36) (w 0x2604325852f154e 0x12143ba873f0ee6 0x193419d83370816 0x9243278c111cea)))) (q (q (q (w 0xc4421e8e328b37 0x142c54e464f8c4a 0x269a2cdc59b11b6 0x31344354c118d16) (w 0x236c2f8899503c6 0x260c442861b1822 0x2a425a8ebd11ae 0x12c17d82ff0092)) (q (w 0x26564278301008e 0x1f6c2978d250c95 0x9242f887bb1c82 0x336c34885ff1c67) (w 0x2e3c3464cdb8be2 0x8fc73b864b0816 0x186c26288850a5e 0x1ddc6928bf90bb6))) (q (q (w 0x1ef43e287db13ca 0x5542ff85f10f76 0x265466d88d70be2 0x2fe6466828c847f) (w 0x1dfc09f814f110e 0xa942fc875e99b7 0xf1446288c906da 0xcec19c833707a2)) (q (w 0x1cb42058dde9c83 0x21ac16e852f14fa 0xcdc3a282a51b7e 0xa526dfc33d0672) (w 0x39de0ec8e75824a 0x204400f8b950912 0x39046df88c512a6 0x181c22a884f11ae))))) (q (q (q (q (w 0x8fc46d82490d16 0xcec19c833702aa 0x3a6c4ca859b115e 0xcdc1528d04847f) (w 0x269c054459b8672 0x18846008ad0932b 0x204211fc23f11c6 0x92411f4ad193aa)) (q (w 0x2e561e88606847f 0xcec19c83371105 0x36fe238874a9107 0x17ec19d833913f9) (w 0x19346ee8d2493fb 0x377621c823f0bf6 0x181a720c75b1bc5 0x2c2c4274e898d22))) (q (q (w 0x3a241ed88af1d27 0x924568823f0bf6 0x9246ee4ad19192 0x2d1411f4ddd8d22) (w 0x231466c875b0f76 0xce456888db1bba 0x8fc46485fb0676 0x17ec4fe8de295a3)) (q (w 0x33624fec8c9047e 0x236a6eec33b0672 0x204265ec9fd197a 0x22bc4278b0b12a6) (w 0x37744628cbd0a26 0x12ac49a87910e86 0x8fc46485fb119e 0x32f64fe88db0d0e)))) (q (q (q (w 0x236c65e850d00a5 0x2a7446d405393fa 0x1c9c1884cbd93fa 0x29445228db10aae) (w 0x238c4a286750492 0x8fc28888af1ada 0x27f446d8ad11192 0x2b4665e805311ae)) (q (w 0x236c744c3d50fb9 0x1d0c6ee88c513fa 0x233c25589350f22 0x232411f85fb15a2) (w 0x2b4465e80530a2a 0xe144624053847e 0x31744da840b010a 0x186c442868b148a))) (q (q (w 0x221602985dd0c1a 0x2a044578c371021 0x14c19c83370446 0x250c44288e30cea) (w 0x24d43c887330f16 0x19d611f85db0ba6 0x1eec33a85ff11b5 0x174c11f893512a2)) (q (w 0x277432546758bb6 0x2c1c2fb852f0492 0x231425582a5163a 0xcdc4d489b5119e) (w 0x1a1c30188af0672 0x1a1e46d823f00a6 0x16ac471852f14a1 0xcec19e833717c6)))))) (q (q (q (q (q (w 0x1f6c3d5878b847e 0x22bc5b9872b0e5e 0x1a2c54082231022 0xce446d868711ae) (w 0x1a1e427867500a6 0x35f2442cb5b047d 0x30043d88a450eee 0x22145f1878b1a4a)) (q (w 0x213c33a833b066e 0x19d611f86870be6 0x29142058e09171d 0x1a1c2f988851a4a) (w 0x19d446b868f047e 0x39ac28f866a8ceb 0x238c4ee8a5108e2 0x19d4348824900a6))) (q (q (w 0x9246cf8e6a8d0f 0x19423c5c6750d22 0x188c3274885887a 0x19d434882490f16) (w 0x1e2e1e286068c9f 0x236c71985f70bfd 0x235c34380530f16 0x8fc33a86910c9e)) (q (w 0x8fe21e8e6280a7 0x236a327c47118a5 0x1cc24e4675936a 0xb4473240738942) (w 0x34421b83688d0f 0x53404f84a1022a 0x2044107884e86d3 0x19d41dd836913fb)))) (q (q (q (w 0x14f42b4436985a2 0x237c19e8339066e 0x2434054456980a6 0xda416a85f30ad2) (w 0x12c024804712d6 0xdcc18082ff05f6 0xda646b86750776 0x19d628284b5144d)) (q (w 0x313a486c3cf1ce1 0x26045814a279d46 0xcf419b85ab0f56 0x235c29e83691192) (w 0x236a568c05311be 0x233c5688b1d972a 0xdac14f8e7295a3 0x1d6c39983a105ba))) (q (q (w 0x17fc5adc7bb0f8a 0xce419b890d115e 0x236c46485f50676 0x2b461b48ad1172a) (w 0x3006170801f109d 0x204445787c50e66 0x2b441e983cf0bfe 0x23245ca88db0bea)) (q (w 0xda619c833706d2 0x238c568c30b1cf9 0x17d40298b0d186f 0x236a62ec5f51d26) (w 0x32f61e883d313fa 0xcec19c833716b5 0x1f0446d8b5b8bfe 0x1272692ccbd06d2))))) (q (q (q (q (w 0x336a6bec35f086e 0x1f7c4aa8b37044e 0xc4462988e31cfa 0x14c46f840b085a) (w 0x33441b48cbd1afa 0x1240238d250e96 0xc0417f82fb0096 0x22bc65e83691afa)) (q (w 0x1644635831099a3 0x238c3a58c531a4b 0x236c66885f10bea 0x12c02480470f82) (w 0x35f418082ff05f6 0x39f23e0c369197a 0x14bc471860f1432 0x23242e386710bea))) (q (q (w 0x2c6c685858b1196 0x454205842d0622 0x14241b088db093a 0x32f46be87c11356) (w 0x1f0602988df06d2 0x12ac2f9897d1269 0x236a3e0c8cf0f82 0x1f0665e87c10c0e)) (q (w 0x22ba4d6c9ad11b5 0x10b436c4a19921a 0x17c4568437586ea 0x26b40298c5311c6) (w 0x1f0665e87c106d2 0x35f43e083750621 0x20421b4c369197a 0xf4c1d588c918ba)))) (q (q (q (w 0x238a1d5c2d90776 0x11c2f885f51b7e 0xbfc17d804b0092 0x5346fe47c18602) (w 0x213c1078811013e 0xe4a1d5c3690756 0x11421c9c3f707fe 0xe4c18884371396)) (q (w 0xf3c15d850f1496 0x236c1e889ac8727 0xda41c988af0756 0xb7426f85aa8727) (w 0x2544399873f1852 0x17fc3dd87c50f86 0x1f0419e8339066e 0x10ec4aa8a268757))) (q (q (w 0x24444b387a90816 0x20441d5816310d6 0x11c19b884f041e 0xbfc17d804b0092) (w 0x32f402988df0602 0xe4c46b8b1d1432 0x2c042d5439386d2 0x233c19e83370a7a)) (q (w 0x1f0402988df0726 0x221c58d43ab86d2 0x32c2538121085a 0x137e1b0809f029a) (w 0x39f40518c2111c5 0xce43ad87db074e 0x27f24b3c0530676 0x235c1b4850909be))))))))) (q (q (q (q (q (q (q (q (w 0x28c61044df8756 0x238c19d8339074e 0x1e343a187e11cfa 0x137c25584e70f22) (w 0xe4c467833d0672 0x137e1b487c100a6 0x32a3c6c4ab1269 0x2d6c4574791829a)) (q (w 0x23241b487c109be 0x137c1e989fc89bf 0x914501886a89bf 0x1f7c4aa8cdb044e) (w 0x137c23888e31cfa 0x14c46f83ab11ae 0xda43e08393119e 0x342c15b82ee86d3))) (q (q (w 0xd841e7846b05a2 0xda61b48b1c8727 0x333a1d5c69711b5 0x14c46f833d066e) (w 0x21ac62680a889bf 0x17c465285450a7a 0x1a6447188d70c1e 0xcdc1b483ab0d0a)) (q (w 0x124023833b067a 0xc0417f82fb0096 0x22ba1b4c05311be 0xcdc14f82bb1a0a) (w 0xe8446449358672 0x2841cc836b06e6 0x121420584231062 0x1eec3e2875b0eee)))) (q (q (q (w 0xcec19c83370bfe 0x26b602988df06d2 0x2c0426f4935926a 0xe541b589be9397) (w 0x28cc17280a11192 0x16442848afb1062 0x238c457840b0846 0x1e3457e82dd090a)) (q (w 0x25443ed87330eee 0xcdc2ff87bb0f8a 0xda419d833d0672 0x24d4467805311be) (w 0xada418c9ad053e 0xade1688d0b164e 0x233c41889cb11ad 0xadc7374831926a))) (q (q (w 0x25f43c642b7877a 0x233c4e588d7056e 0xef47398831126a 0x378a15bc8310bda) (w 0xade15b88c912ce 0x26b43e2829f1951 0xcdc15b88af0bfe 0x27244fe42b78672)) (q (w 0x17c42fa88e30e96 0x12c0248047056e 0xade18082ff05f6 0x23ec47185f71735) (w 0x18222f6c2b711b6 0x20c62fd878d8a16 0x11c41885ed0e95 0xbfc17d804b0092))))) (q (q (q (q (w 0xadc46d83d50602 0xadc5cd88da8bdb 0xaec04c8e849063 0x24d61b982b711b6) (w 0x259e2b48d9b11ad 0x236c4188935119e 0x236a418c5ed056e 0x1e342f682b712ce)) (q (w 0x17b615b88db07aa 0x2a444582d705e9 0x11c05c88310bda 0xbfc17d804b0092) (w 0xadc46d83d50602 0x15a42e98c928bdb 0x233c6cd88d70a7a 0x27544ef822700ae))) (q (q (w 0xcf419b85ed1022 0xadc46d805311be 0x141c3f988d68bdb 0x14c46f833d066e) (w 0x37b447148318ba6 0x24d615b88db0bf2 0x11c49a8cb70e95 0xbfc17d804b0092)) (q (w 0x24d615b88db0602 0x237c19e83370fe5 0x24d23f9c5d300a6 0x235c15b88db1062) (w 0x26d43a548318fe6 0x17dc471867b0bf6 0x11c3f988d71062 0xbfc17d804b0092)))) (q (q (q (w 0x1fce15b88db0602 0x1d2c47183bf19d9 0x12402385fb0bee 0xc0417f82fb0096) (w 0x236a418c2b711b6 0x17ba49ac2b7196e 0x238c30283770cc6 0x232416985f909f2)) (q (w 0x20c425a8503126a 0x12402387f30152 0xc0417f82fb0096 0x34342f682b711b6) (w 0xb8463189b48153 0x14c46f8339066e 0x17b445782b711b6 0x2a42f688af003e))) (q (q (w 0x2e3a3f9c811109e 0xe5c205829f19aa 0xcdc3f9809f123e 0x17b445783690672) (w 0xadc46d83bf06e6 0x27c1ec8cac8fe7 0x1d7c50d80c29063 0x27c02b883106d6)) (q (w 0xcec19c833707b2 0x232405482b711b6 0xda42f688af0fe6 0x233c3d58cce8187) (w 0x141c281872f11ae 0x213c00f8b0b05c2 0x237c19e8339066e 0x2a415b88db00a6)))))) (q (q (q (q (q (w 0x17b445787f31192 0x30021b4c0c31022 0x181446f8c63066e 0x14c061881106d2) (w 0x17b445782b711b6 0x181a054c3390152 0x237c58588111796 0x30e05488c500a6)) (q (w 0x2c1c22a853d11ad 0x220c15285d50bf6 0x2a44628339066e 0x15a215bc05311be) (w 0x142c46b88cf0bf6 0x232430285130a22 0x353c55343698446 0x233c2b4853d0ba6))) (q (q (w 0x144c288850b11ae 0x17f41b483ab0836 0x2a4462805311be 0xf245d58c268ad3) (w 0x2a446285d30c12 0xda45d7856906d2 0x2a4462805311be 0x18ec0428bb686d3)) (q (w 0x1dc44a1895515be 0x23142b4c41b171e 0x174c02988df0152 0xadc4ca45ed8bae) (w 0x181c1e288c90bf6 0x12402385ed0756 0xc0417f82fb0096 0x17b61b488af0bfa)))) (q (q (q (w 0x11c15b878b0e95 0xbfc17d804b0092 0xade1b488af0602 0x181c06183c50e95) (w 0xbec0258049008e 0xda4457830105fe 0x11c15b89950bda 0xbfc17d804b0092)) (q (w 0x2042061c84f0602 0x3a041708a81003e 0x1dbc3b9875b0e5e 0x213c061841b171e) (w 0x14c46f8339066e 0xda445780a9118a 0x301c1d540c38bda 0x237c2fe85ed0186))) (q (q (w 0x30e05488c500a6 0x236c2f8868511c5 0x174c2eb85690186 0x14c46f80a9118a) (w 0x237c7048cd6856f 0x236c1b4c0a9118a 0xeae02982b70186 0xadc1d58685186d)) (q (w 0xade06188db00a6 0x16461f836305ed 0x221a1d5c3cb08e6 0x37d21e5c11508ea) (w 0x17b630785698be2 0x30c46d805311be 0x1d7c27288e28ebf 0x27a46278429045e))))) (q (q (q (q (w 0x21ac427820f1022 0x12c0248047189a 0x237c18082ff05f6 0x231406188db00a6) (w 0x17542cd475f8152 0xb7439689e5098e 0x231419c8337054a 0x1fce06188db0152)) (q (w 0xbbe16883c305dd 0x2f4a418c4750ce1 0x231419d82ef1c82 0x142406188db0152) (w 0x236c029836890d7 0xd8443543698186 0xbcc194486b86d2 0x291c18888c706ba))) (q (q (w 0x16441688d0b18d6 0x17c42fa88e30e96 0xbec0258049008e 0x30c46d830105fe) (w 0x21ac023c509056e 0x233c0aa87f3115e 0x260458c40498ebe 0x14f43d487ab13ca)) (q (w 0x236c02988df09be 0x295c24e404b8186 0xc2c32b42f3894e 0x183c17fc5f105f7) (w 0x28dc1928b2111c6 0x12c46b8049058a 0xcf40aa87f3115e 0x2a402988df0676)))) (q (q (q (w 0x233c15b80c311b6 0xf0c17940498ebe 0x17c45d5859b115e 0x16442c988e30c1e) (w 0xcac19685c70ba2 0x2a4462805311be 0x233c15b80c311b6 0x1d7c05482c50ebe)) (q (w 0xe2c1138e268097 0x335c3b88943162e 0x237c05488c50836 0x142416142f380a6) (w 0x2a414f82f30096 0x2312025c0490ebe 0x30c46d80a90b36 0x128c59185cc8587))) (q (q (w 0x238c297840b0b22 0x17c43e08b070706 0x250c16185d50bae 0xa9416e82f30e5a) (w 0xce419b8509115e 0x30c46d80a9118a 0x1243af88cf056e 0xa947278b068603)) (q (w 0x11c47188af0b22 0xce419b85d50be2 0x30c46d80a9118a 0x12c3af88cf056e) (w 0xb0c46743018602 0x22ba161c3010ebe 0x12c18082c310d6 0x342c69288e28097))))))) (q (q (q (q (q (q (w 0x1f6c0238e8115fa 0xbcc3b7829f0eb6 0xcf41ae836119ae 0x231402988df0676) (w 0x12c02482b70152 0x11c46358e90808f 0x17d45e942b7856e 0x2a4462833b1192)) (q (w 0xada161c0c311b6 0x124179835f0b22 0x1cac3ad82c30096 0x2314152833905ba) (w 0x233c02388af0152 0x39f2025c3370ebe 0x1f6c02588e30be2 0x22bc15282dd0e56))) (q (q (w 0x14c19c8337008e 0x30c46d80a9118a 0x36ba023c75f119e 0x1ea44aa89cb17d2) (w 0x11c46b84df0a7a 0x237c3af88cf0092 0x11e06188db00a6 0x1261b1814f0229)) (q (w 0x2d3a025c3c31c71 0x213c1078811078e 0x236c023804b05aa 0x29bc408404b8186) (w 0xce4276820f02ce 0x30c46d85f3067a 0x1f8c398884f008e 0x12c23888e31cfa)))) (q (q (q (w 0x236c02385f300a6 0x4fc02c404b8186 0x238c61284ec856f 0x25bc39887e11cfa) (w 0x12c4648cd90ec2 0x14c19d833d0672 0x236c2f980a9118a 0x17cc1b480470186)) (q (w 0x11e06188db008e 0x3792025cdf3090d 0x17fa029c63f02aa 0x37d2054c41b123a) (w 0x101c2f740c3845a 0xffc1a242c3880a 0xbc61b182f085e7 0x2f8a180cd490efd))) (q (q (w 0x188c2b3432d88b6 0x110c52943378c4a 0x17ac31182bd0c5e 0x1543df43398c4a) (w 0x8c1428e3c8677 0xc444ea832b0ca2 0x189c2f4863509b2 0xcdc19c86250c46)) (q (w 0x3734280432b8492 0x9244ea8c1a867b 0xd7619c8853068b 0x23c21b4cdcd0a09) (w 0x203a1aec33906ba 0x9244ea820f06d2 0xffc1b4884c87ff 0xda445f43ff8492))))) (q (q (q (q (w 0xda6195824907fe 0x62c2bb85350d91 0x38942f1861f127e 0x1c444a1800d03ee) (w 0x5fc37886f30df2 0x59c491805b03c6 0x14041148259119a 0x2aac71d820b041a)) (q (w 0x18340ff808500f2 0x208400f88011152 0xc4c023885f13aa 0x189c44a844f10f6) (w 0x3a6c0b18155128a 0xda41ae832b0492 0x83c19e881e87ff 0x78c12489d50492))) (q (q (w 0x10161248dcc867b 0x275440f444f8a02 0x1be4552817e89bf 0x3a6c0aa85ff0f8e) (w 0x9244a283ff0be2 0xdb45ff8b428a6b 0x275440b456797fa 0x15dc22983b90ace)) (q (w 0x96410286590cb6 0x347457181ff010a 0x1f6c4a18bef1546 0x137c2ff87bb0f7a) (w 0x3c00f801d089e 0x18342f581ff0a6a 0x17c416c832b0492 0xd741b483ff128a)))) (q (q (q (w 0x8161ff832b067a 0x8144ea820f1011 0xffc1248e9b02c6 0x8144ea8c0c840b) (w 0x8161ff82490c4e 0x2aa219ec6911109 0x1ddc19e834f1122 0x113c42e85ff0f8a)) (q (w 0x8145f389d5100e 0xd741b483ff0be2 0x189431182490656 0x129a102c337128a) (w 0x23c011432b86be 0x50401d8105028a 0x11c570403b91aa 0xd7602386a6811f))) (q (q (w 0x1ab21b4c0470e75 0x11c36143ff808e 0x137e02386c6889f 0x1d0229ac0470d55) (w 0x11c3b14567808e 0x18be02386a48b37 0xc0a32bc0470d39 0x11c3dc4303808e)) (q (w 0x1a96023876c8d3b 0x2e7a353c047135d 0x11c35c46ab808e 0x1ae602386ca8d5b) (w 0x118a351c0470d45 0x11c6704463808e 0x1b1e0238c888d87 0x1b8a0f4c04703d1)))))) (q (q (q (q (q (w 0x11c52e46c9808e 0x1b8e0238c508d97 0x39ea368c0470da1 0x11c49f4731808e) (w 0x1d060238e668e77 0x5720acc04702b1 0x11c5e6415d808e 0x31e02380c68e97)) (q (w 0x26823afc0471039 0x11c5604763808e 0x11e0238e248edb 0x81419b85e90571) (w 0x1ee61ef86068573 0x189431182b90621 0xcec08d86468573 0xf941dc847b0246))) (q (q (w 0x92419e89d500f2 0x181c32882d50622 0x262c12489a714ce 0x189431185eb0d16) (w 0x81419b83390c42 0x46e74d82b902c6 0x32fa15cc6a106b9 0x188468443379cde)) (q (w 0xee639083688673 0xdcc34342b18562 0x1a1e2c58d628c8f 0xff61fc83fd0105) (w 0x1c8644c899110fd 0x24f23dfc20f1255 0xe4a2adc11b0ab6 0xdcc1688e650a12)))) (q (q (q (w 0x12de25b8b828727 0x38d23e0c3c31761 0x1fce34c814f027e 0xbbc2538b250589) (w 0x14241e182d10fe6 0x51c3bf42c586c2 0x100c23d42ef848e 0xb0c5f580e48807)) (q (w 0x20c2018d6509ea 0x3334537837b0122 0x2c42f98a8304da 0x83c41285f51206) (w 0x2046021879a89eb 0x32b227ac4f50bfd 0x18541bc481d813e 0x944668a82909f))) (q (q (w 0x21ae058814d019e 0x240c441c3c71c01 0x13c1d448858bea 0x1eb63d688868753) (w 0xb441db81710755 0x17fa1d5c0b114d6 0x83c41284f5110a 0xeae1ee83aa876f)) (q (w 0x13d647385731465 0x22161ed83c505a5 0x22be2a8855d1815 0x302a0e7c1cf00b1) (w 0x124c59685cd0aca 0x1642ca869b08da 0x23160f88699027e 0x15562b285551815))))) (q (q (q (q (w 0x231c46282450521 0x17322b2c1f10d32 0x314c336848d04fa 0x10f42178c0b0b1a) (w 0x1a0c3108e2b141a 0x239c6128ac8891b 0x37ec3be89510f16 0x22cc42985070d06)) (q (w 0x231628688eb0a26 0x154c335846d1815 0x188424685b50ac2 0x123634188c511e6) (w 0x221c02c814f1031 0x9bc64d456188ea 0x18122b0ccf50ac2 0x1a0c2aa886f091a))) (q (q (w 0xa4a2aac5610c56 0x15942e6814f0cce 0x2d9c246886f03e2 0x18a4605835f0aaa) (w 0x123634185610c56 0x155612281f11a25 0x181c23c83ad1841 0x15434d8cf50c56)) (q (w 0x2dba2b0c48d0d2a 0x108c41a89330b76 0x183431088f306f2 0x15945878cec8acb) (w 0x1434475855510de 0x1a54246850710a6 0xf9467645658ac2 0x1236289848d0aca)))) (q (q (q (w 0x364c06282591ac1 0x1a542d18561091a 0x24cc0f689d8891b 0x26944448229106a) (w 0x21bc246822704d2 0x1a5430286950aaa 0x12361198d3484d3 0x7f424681f102c9)) (q (w 0x299428686950466 0x1dfc4658af0891b 0xf922aac695110e 0x181c0a78ba3152e) (w 0x3142b0c26b119a 0x1554146829504b2 0x144c34a84550b46 0x326447940c594ca))) (q (q (w 0x89c122824910de 0x1234444861b018a 0x143442988eb0956 0x23d434a845514ca) (w 0x92c4a740c584d2 0xd9c24d8eae8497 0x123611989d484d3 0x126e12482051885)) (q (w 0x3f22aac9dd1d0d 0x53c02c4565812a 0x2bcc38445b5827e 0x98c11d89f5051a) (w 0xa2614488ea8477 0x2c9a333c3c30939 0x91418048c585a2 0x2326429820f102a)))))))) (q (q (q (q (q (q (q (w 0x233e46480c511e1 0x8ec444861514b5 0x20d246bc8f50be2 0x237e11688db8496) (w 0x23bc11d888911ae 0x214a471c8eb119e 0x7ac146491d841e 0x20544708d9304e2)) (q (w 0x238e12288e3123a 0x3a546aa850b1165 0x247e63988c7029e 0x178c36380d712d1) (w 0x13145f089851166 0x18143c0850b1b6a 0x23d46368e6d0fa6 0xa3414a8259123e))) (q (q (w 0x5540d7822d10a6 0x1fd45f581fd106a 0x23ac11d88890c2a 0x1b0440a88cf11de) (w 0x313447188f1048a 0x247e66f88f291c7 0x23c2499c8531836 0x24ce47189330c0a)) (q (w 0x8342f78ba309dd 0xa3408c815100a2 0x7fc0d78079052a 0xfe42178257141e) (w 0x302c12986250c9a 0x247c499856b0ab2 0x2cd20d7c8e311e6 0x2de43558be103b2)))) (q (q (q (w 0x2fdc5f7848b0822 0x1f6c4f287770e7e 0x1eec3de87c50f86 0x95e2f8812f0bfe) (w 0x742471c635123d 0x205412b88ef03e2 0x22243fa889d11c6 0x814475840b0476)) (q (w 0x111441a83310bfa 0x188c3128c0b087a 0x6bc32589dd0ca2 0x2324477425784a6) (w 0x73e08c81ce8663 0xa34135803d1199 0x9ec46b403d8612 0xf447288eb0e12))) (q (q (w 0x22241168245189a 0xcc412b88f30476 0x29ea198c8db035e 0x2d7c10a48c98136) (w 0x5540b1818111d6 0xa220c0c1b7036a 0x19c46381cf11ae 0x1f4c38887810302)) (q (w 0x222430a86390f9a 0x95c47982450476 0xa5446f8259035e 0x91411d8889051a) (w 0x235a0dbc25711e6 0x20d413d88eb045a 0x1c2412588e5189a 0x91411d8889036e))))) (q (q (q (q (w 0x1020dbc25711e6 0xa3412c818100ce 0x1f343e987110f02 0x185441a822d0c72) (w 0x95c479823b1112 0x6dc47781f1048a 0x1dfc12581af0662 0x1060db88ef048a)) (q (w 0xa320c0cbed089d 0x6de137827b0e12 0x17bc0da852d12ad 0x9ac5d184ef00ce) (w 0x82c10688b11196 0x1814472807d00f2 0x9140ff81af0476 0xec2020c04111e2))) (q (q (w 0x7bc45841af88e2 0x302c03c88e5007a 0x8ec32586230c4a 0x9140ff80410a5e) (w 0x23cc6268640836b 0x6d60628041036a 0x2ada0b1c16312b9 0x214a0e7c30f088e)) (q (w 0x190418082579836 0x23c40208245189a 0x2de42454289836a 0x1ddc5fb8bef1b5a) (w 0x17fc3dd87c50fb6 0x14c44718815025e 0x10f441a88cf11de 0x302c47585f1088a)))) (q (q (q (w 0x1894205820513ba 0x94c328864b0c46 0x6d4478828911e6 0x8ec44480410a5e) (w 0x1122020c7f5113a 0x36c40dac56d061e 0x8164ee833914a2 0x23ca129c1650b95)) (q (w 0x81647a8041040a 0x260458189c911cd 0x94c1028bd10fa6 0x23bc020886f11ea) (w 0x186c52d420584ae 0x375c47942898be2 0x10443782290512 0x94c41a428991d6))) (q (q (w 0x23bc02082050512 0x53440a420584ae 0xa26429820f051e 0x11a198c0d70e75) (w 0x1f3401885e30e22 0x23cc5e88da71932 0x94c41a82291bae 0x233447a805b0c36)) (q (w 0x78c107881504de 0x10443787f5113a 0x23bc102828904b2 0x27ca102c85311d6) (w 0x18545348c990f7a 0x214c113824911e6 0x23ac020886f040a 0x8141198888840b)))))) (q (q (q (q (q (w 0x7d40e3820884a7 0x98c69a828f00e2 0x814444804104a6 0x189c0778dd8840b) (w 0x181a077c04111e6 0x1a8c231425387b6 0x1e7a144c05d05b6 0xa242d785890d42)) (q (w 0x30cc4c281830552 0x68c18f839f0996 0x1c0c4f287ab033a 0x1bc437986f50eb6) (w 0x68e0af822b0a82 0x14540d18c2502fd 0x1fd444e815f003e 0x22cc32988ef11d6))) (q (q (w 0x31cc020886f10a6 0x239c67683df102a 0x68e10288f10f16 0x68c144c1e310a5) (w 0x68e020886f11de 0x68c1a78c8310a5 0x23c43bc88ef1166 0x104437822b040a)) (q (w 0x214c0af8d548347 0x21bc11581a30a16 0x1de447788eb0082 0x68e10288f118e6) (w 0x68c44482330361 0x297a0d1c20511e2 0xfd2102c04102ca 0x31c19884170caa)))) (q (q (q (w 0x1c08688810d86 0x178c2f0805d17de 0x261418f84cb193e 0x32646d3839f1866) (w 0x15040af81e31906 0x1f6c388822b0c1e 0x1c1c3c0885305b7 0x2f443e687d90fa6)) (q (w 0x68c47a82051112 0x21bc47787f5113a 0x2ed20d1c8eb0082 0x1022102c57b1946) (w 0xce647982490082 0x102606281a38346 0x1f3a222c45b1485 0xc9c08a44478be6))) (q (q (w 0x8ac49d43278942 0x221c12482e688c7 0x37ea173c1a311e6 0x23c417385f31b8e) (w 0x10443788eb0812 0x23ca173ca1110a6 0xc04113824909b6 0x68c020886f02be)) (q (w 0x23d442988eb0956 0xadc08a42e785ce 0xd8423880490d36 0x4fc2398114856f) (w 0x10bc21e8c0a88e7 0x23c417382568917 0x92419e42e78812 0x14b6124830089b7))))) (q (q (q (q (w 0x132c1f882ad0d4d 0x4344b480c71bd6 0x12bc3888781160a 0x1f4c3ef85e3095a) (w 0x280c5348c990f9a 0x23d412c86150be2 0x2dbc14988351112 0x52411382470466)) (q (w 0x2354180805b03e6 0x247440a885302be 0x23c40d187f5113a 0xce42a582e70812) (w 0x31e475804110de 0x8ac41a82371111 0x9f441841a3845e 0x115447842ad910e))) (q (q (w 0x2042173c853041e 0x140454f87c90aba 0xff42514339896a 0x17444578ce905e6) (w 0x7e405580c900de 0x185447a85f10672 0x20d4479888916de 0x12340f98149044e)) (q (w 0x235418089e90936 0x1404020845511e2 0xb9c40a80c7096a 0xce62368eb685cf) (w 0x2334059c0b3040d 0x7b40f988871746 0x2ce13680b287e3 0xd9c2e88ba90b9d)))) (q (q (q (w 0x2e8c059805919d2 0x8221fec3f111e2 0x53460d440983aa 0x9ac14988f110a6) (w 0x68c5f5883507fa 0x23cc307804110de 0x194c2fb80c50936 0x33a417380c707e2)) (q (w 0x21bc0d18beb106a 0x23cc30785f70082 0x31447882e70936 0x2bcc44343f1818e) (w 0xff6119877f1a6a 0x128a298cce90299 0x290c6fa84530816 0x2a0c2e288e7088a))) (q (q (w 0x20d429888b30526 0xfc42878c1b13d2 0x214c020886f0346 0x31c24d88f30c1e) (w 0xb9c2fb80c511e2 0x1f6c60c84a287e3 0x33a43dd840b06ce 0x233430785ff1bea)) (q (w 0x20d429883f104b2 0x214c0d18c1b13d2 0x126c47888f30c1e 0x10443785f7018a) (w 0x2e8a1f8c2e7018e 0x82417385c583da 0x172e1f888f504de 0x14c42e6815106bd))))))) (q (q (q (q (w 0x33d431588af1816 0x17cc02c85950b32 0x21bc0d182e711e2 0xff444486150082) (w 0x31c062849b11e6 0x20d4137829304f6 0x23d42e58d13048e 0x52412b41a387e2)) (q (w 0x9bc2e582930346 0x31447883f111ea 0x9ee1e182b68347 0xade26c83250b8d) (w 0x75440c84910ce1 0x2e8c173c26f038e 0x33bc47a826f0412 0x92447985451aba))) (q (q (w 0x181c40a8c81044e 0x23bc42981e30a06 0x22cc020886f0346 0x2fac41a86050a22) (w 0x18142818df9018e 0x20a192c8f1018e 0x2441bd8d650806 0x23544e480b1009e)) (q (w 0x943fe43f19836 0xf8c201c8d50292 0xc942fe83f107ce 0x185467443e390a6) (w 0x91c44488f3106a 0x275424682270492 0x17f447383e70bea 0xfc630a8a2887cf)))) (q (q (q (w 0x22241f88a9911e5 0x214c477886f091a 0xb4445983ed069e 0x17f402083e307ce) (w 0xf8e19281a311de 0x38321f3c43517b1 0xd3c45988d5004a 0x306c246888907e2)) (q (w 0x214c020886f07c6 0xf8e19281a311de 0x192432582550891 0xf8c479811b0aae) (w 0x9560638309061e 0x19346d88cc11815 0x31c25a811b0492 0x27a440a425584aa))) (q (q (w 0x25544b0820f106a 0x78c1a785b30f52 0x13d42d643e38a8a 0x1f544c0873f1606) (w 0x2fac41a89610fa6 0x15141f188b30a0a 0x214c0f1825511e6 0x68c477804110de)) (w 0x95606384b5064a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1823994135250518020),(6,126033652970105136648265733),(8,3173137236947160457220),(10,1612353544697692167),(16,9740205143287027277828),(17,8117522257818525302908),(29,4462655061344409563282265129058406),(30,77379960241880348277211309),(31,66498484090654371418996893),(32,140751716851796),(35,427415755685924351888863206407067406483460),(36,9445732883617312546912),(37,1697910392141611040),(38,311994743918519630106273644550),(41,14020192097490835308581),(43,136904567333017),(44,11678236816),(47,1657386792527208457),(53,118761685459092),(57,9445732885817342435424),(64,16711630906),(69,12544200348022356516869),(71,3800475185030400884740),(73,118211795435673),(75,2150175607069896720337866078683142),(83,152834129723415),(84,37783396506501087469469716),(89,1360031),(91,15237582624166085582921),(93,7140255034235639892578951104208921),(94,15532622436356573536329),(95,279804977834523939713377796104),(97,37783433413511579112529949),(98,136905372631124),(99,140752790913108),(113,120409141239980),(118,12986944728736519659541),(119,9445687832226936356948),(123,842268248879898773),(124,71333560175304735051751581),(132,111225861386506744732852297),(133,945892580172179116144766713887),(134,945881095376874730880709836831),(135,103367511432038389123637279),(136,14093884494341919203351),(138,9445732883617782431840),(141,16980599013),(147,703177749821822150881258446868),(148,12986944728738130288669),(149,12987070831177568067609),(152,12987016787981905403921),(153,37783433305411993916112928),(158,88521357598816),(159,10805829728),(161,88521223381088),(163,10805813344),(165,88520954880096),(166,10805780576),(167,10805715040),(168,5940563246247708852321),(169,76171514163677233965932569),(172,484618585220788520933316180782970992377860),(174,262470491963644308956066914310),(177,1062975419631116390),(182,1324083581899038754),(183,1324114368627269666),(184,11745419366),(185,17248526489),(192,2048686791958164108249118680416262),(200,1153054008375992480),(202,4612231018861069557805),(203,596743925312056704696082268300),(209,140753663328340),(214,779210707002622093),(215,9408812373322977820768),(216,140204444188859),(218,4868365157371948305787367806173281),(219,1153061704957272225),(221,10920972417035967692808),(230,11476983911),(231,5111749116019280633486031082061921),(232,42540184510210216843025164645447368877),(237,742796666782232786991896141860),(238,13577312605488040763437),(240,742796666782169733297973993489),(244,14811038588914364519153670),(251,94905362591999278646140963),(257,12618036868861838114889),(258,38387564223370524629647419),(272,1126003273486254224),(273,140754200223945),(283,140753663123613),(285,17181401261),(286,14295720093),(287,139103926198368),(288,8117409660680814149772),(289,1153060609002528941),(293,17181286557),(296,1417373),(297,140754200109152),(298,1153038059685290068),(299,116558434082900),(306,842268248879898778),(307,12819325072),(308,9445818452560525525088),(314,1126003273486426285),(316,17113989223),(317,9445881516149851103328),(321,1531332185201221714),(324,954825249047060525),(333,186923151433795),(342,77380661380312223817539680),(344,262470492258837264976979705860),(345,11953940561512800755716),(346,11953940565911115702276),(347,633898146676459638312652259533),(348,19948973277235043740205060),(350,1053968221517553861),(351,71335183677961896250147016),(353,15168397467),(354,633898146307430170249290104928),(357,38387305919409498479984711),(358,465525886129820184124039995796830967349252),(359,179227241136199),(360,118210990497894),(361,14362935495),(362,13423403111),(363,14362927207),(365,4605588495435695112572272367068230452659953670),(371,77380661416329475024805984),(372,119311374540937),(373,948297736983371661381382873161),(375,140753662877792),(376,65289410742128094764662880),(377,15168430299),(378,9187509990133503410328),(381,4686022500405138538590),(383,572024231006421086),(384,140753663131801),(385,1824016129241743426),(386,314474553079800153035560886345),(387,72846414752968926645887181),(389,25703686262),(390,4686017983609290866747),(392,15705260236),(394,4686035998007800537148),(395,1531270607986597908),(397,1603336998922854436),(399,881503981134250965965486792740),(401,128452353245149422426816524),(402,140751716417620),(403,9445732883617581105248),(404,9445818464106941358256),(405,77380144776890474221011040),(406,115457101795693092269727831),(408,2150123604822501335320604474130436),(409,14056950456756967358486),(410,1337619672703082516),(411,1126020867618955477),(412,77380661420846271743967328),(413,131953275011231),(414,1139540461855670368),(415,309521886523486867637536563285),(416,139103926198485),(417,139104932954299),(418,1139527262078140457),(427,12396644407632368042000),(428,12396716465226405969936),(429,12396716473473078755344),(430,1783450743219552262),(431,132505178579040),(432,132505178546272),(433,114912455172192),(435,132505178087520),(436,1783483732595408962),(442,120411020501088),(444,309521885859327508242703425577),(448,13134536690778379681813),(451,534836342184368728903346888740),(452,2535568626033715974157838368145428),(456,119311307415716),(457,8892299034559366611040),(463,13134617770966043172905),(465,70427898945374174793859209),(466,15237474531176885141577),(468,972887481413525657),(469,70126147114818682179338336),(471,8560307183028459061350),(475,1693493106324742185),(476,1463728159052103746),(477,119311441764448),(481,119311441666144),(482,136903762042976),(483,119311441272928),(485,633902378027418668766843895904),(487,119311307448416),(488,136903762026592),(489,119311307055200),(493,136903761928288),(494,119310501748832),(495,136903761535072),(498,8006850814871858249825),(499,1153060609606770845),(501,9150562459340244189281),(505,1270060728543592475),(506,124826092304153396034289690),(510,17181843643),(511,1751925545827958790),(513,13490135142),(514,2072679),(516,16040575151),(520,12987079838376621506589),(527,12987070831176427577376),(534,121510733455456),(535,139103053766752),(536,121510732996704),(539,121510330736736),(540,139103053717600),(541,121510330343520),(542,139103053652064),(543,121509793472608),(544,139103053258848),(546,4686017986908497043529),(547,25569468519),(548,8154442781860312612961),(549,1135028616360591457),(550,9298154428527721807969),(551,1765436344710070278),(552,1085493419445952713),(554,140754200436838),(561,1711436585125765165),(564,866660789736636187310775582740),(565,122610245099616),(566,140202699612256),(567,122610244640864),(568,140202699579488),(569,9445705861470262386784),(570,140202699120736),(572,1004422578033639521),(573,1144036915529629793),(574,1144036915530088606),(575,9482770506747171700833),(577,140754468315296),(580,29319919473868721944264712),(581,9335106465120100548692),(582,1532057),(583,122610378874976),(584,122610110439520),(585,122609573568608),(586,141302077005920),(587,121510598811744),(588,121510061940832),(590,9445732885817342951520),(591,8191345279406278180960),(592,9445732885817342558304),(593,9445732885816805687392),(594,10805780625),(595,9445723876418527690848),(601,15237474508084322050083),(602,15369789542),(603,72846340952480183121256612),(604,15772442726),(605,128658163130471),(612,1603406818917769252),(615,75566460940097947514347730),(621,139104060285024),(623,1805968741356404742),(624,1080995317913362535),(625,17248297110),(626,2089113),(631,128108339716198),(632,131407277252710),(633,1121514519010680934),(635,131404995551334),(636,1071984269831225446),(637,9187550529676975063142),(638,1044959371652808806),(639,1071980969417031782),(640,132506789388390),(641,136904835899494),(642,128108474212454),(643,136905372803174),(644,132506789159014),(645,136904835670118),(650,1080992018976014439),(651,1117020815994978407),(654,126941380505638513257439277),(658,945881095376780154737839562781),(659,309521885785468463908466827293),(661,131403183644839),(662,140754468872345),(666,1841997538375368710),(682,1153060608197107838),(685,140754468872421),(688,633900563568706023606967271527),(690,846764701413228684),(691,1837526928123854914),(692,4686036011753977643068),(696,1135037413527871660),(698,140754603065531),(700,18777597010780121137247816918254010372),(702,108203214796074094030086185),(706,277332120402588647808542720046),(707,13503584177088541573166),(708,13503584176538450182190),(709,132507192090726),(711,77380144848958513820860591),(712,140203907735654),(713,132507191599206),(715,140203773485158),(717,1769972933713297474),(718,1080995317913337959),(719,1144046262788374702),(720,1144045712696524903),(722,107598567364772951415431209),(723,37726371512884956802973384372658518878577282498566),(724,1144042962843959422),(730,11678261344),(733,140203907686577),(735,124825317342716425280978979),(736,38388007003783336561180717),(737,2072789),(738,132503030784103),(748,1720444882952634419),(755,567644824232700796430320122344783795740676),(758,572025880273715260),(769,1153058409979502793),(776,1711436585059000412),(782,104464746012825),(783,124834135071054884078067732),(791,1806001730732261442),(793,76775977105067478829178982),(800,8855464092652247294036),(801,136904835670204),(803,999917329072070758),(807,9445881516151193395296),(811,1751958535203815490),(814,4259615215970149929737662445656066197924478982),(815,1477220814650114065),(819,77379443800615123703898208),(825,16979828889),(826,1062975420436652134),(827,9408979020804385112108),(830,141304358969440),(832,141304358903904),(834,17249067104),(835,77380144844453266335596646),(836,140754200207561),(838,141304224686176),(840,17249050720),(841,141303956250720),(843,17249017952),(844,17248952416),(845,140203907596463),(846,973128469445673671771711619108),(847,1769950939722072068),(848,1787965338231554052),(849,215421515808933400127878594564),(850,4605269960899894192796785007406351595700535300),(851,262470491963644309505084358662),(852,1842008533760000004),(853,500916747894234213338466006974054342574086),(854,20771662138204163540961468759979401222),(855,1540247),(856,140204444393625),(857,1603340847884836932),(858,3514709),(859,3547417),(860,487303957775041808860310048788066070560774),(863,3350797),(864,1417369),(866,126035018123768025208995866),(867,32040260867454665727688710),(868,13903864545800483934175238),(869,2324550987356571828230),(870,15237582615369187237914),(871,139104395952168),(872,387334858734755856),(873,3350807),(875,14056563113100126093320),(876,120960776315090),(877,3186971),(878,3219739),(879,2760987),(880,3547421),(881,3726688208735562678276),(883,3350817),(884,124826092376219787239112746),(885,3481929),(887,3252519),(890,3449129),(891,1121524407165583400),(892,3547433),(893,3219755),(894,262463237744553761434945765380),(896,3350827),(898,309521886043610277204814233612),(899,3547437),(900,11879686302),(903,3350841),(904,3383611),(905,3350845),(907,3350847),(908,120409141239978),(909,3187055),(911,3219781),(912,1144040207889678380),(913,17613974854745491238333836469593194500),(915,9445881515600498090087),(916,1121524407165812776),(919,3449161),(920,881443836668892269340048539652),(921,3514697),(922,37783433354953238615048212),(923,224496974553724874300888997703458408766718074733953028),(924,120406859235476),(925,32039854976030798694629380),(926,626472924218527543784312897638),(927,3481969),(928,15053106174029839482925),(929,3514711),(930,34155881083312061513310249),(932,2761029),(933,277330608654923735874344075280),(936,13909408032113662918716),(937,3449173),(939,37782916742528135302717465),(941,3383639),(943,1393934065102628239501694128520255545387679750),(945,63140865380791960976680217270525853742),(946,136904768659657),(947,1130522268021588116),(948,842270448708526237),(950,1010273924621969205001953181741),(955,3514721),(956,1153061709050519675),(959,140753663131808),(960,3449189),(961,14056981990751726837801),(964,499749),(965,140754200223840),(966,136903694819430),(967,4538362960727823925270),(968,972861642219094112),(969,16712081624),(970,309521885785527021148983107625),(971,130306423800013),(972,14698373277),(973,72845197015620544632070284),(976,137454725931218),(977,14093884496544902397999),(982,132503903281305),(983,102815948341401),(986,1711436583582261277),(987,1130524467246309524),(988,140754199715936),(991,1144050653250002969),(992,118210989703264),(996,8560320698774942449828),(997,3763523139640452431888),(999,25569468534),(1000,13577312604387119833129),(1005,3383679),(1006,16980582616),(1015,37783433305408145155653652),(1017,8892375593001568485472),(1020,13909408037059787333673),(1022,10738671752),(1033,37178453904783913989587012),(1038,8412688192243150422169),(1049,1720497661725753406),(1052,37783396506503284814880809),(1054,1761467),(1063,309516143387856812470385877033),(1064,990910679572709445),(1067,628948804444712786571788755046),(1069,12581251468755078930464),(1077,972895730502148192),(1078,616566682050055747818560028768),(1081,10805780582),(1083,187),(1088,2576145827663652890332513010057222),(1089,14429659232),(1090,136903761911904),(1091,16174686366),(1093,136904567357542),(1094,9445881521099398258790),(1096,12986944723789992402969),(1098,12483231802),(1104,111230621286032340264255536),(1106,139104932823227),(1112,10805756048),(1115,554009281868636196),(1117,71632581468847567792275476),(1122,8154447287659701805158),(1123,17114325136),(1124,990895282651865228),(1125,12819243169),(1126,1564816),(1128,968378386107179168),(1129,9445854494003203088487),(1130,10268835942),(1132,37783433354947741056475161),(1134,140204444065952),(1136,140754602533024),(1138,140750106239136),(1140,12752109671),(1142,279804977465557526442846486548),(1147,846815671781949738348695486486),(1149,140204444393673),(1154,126035128867279010871353364),(1155,12819161191),(1156,1761383),(1157,1417364),(1158,125908377215072),(1159,628946084066470756173240369254),(1160,13577366650331427348521),(1165,1711436585126076507),(1166,116556353404953),(1167,954858239027019860),(1168,140204713132270),(1175,12986944727088997072925),(1176,12987016787980898795549),(1179,1697925786243924028),(1180,309521886228262389718572482633),(1181,1711436585125773371),(1182,140754468946156),(1184,35666780080896418228256788),(1185,3416405),(1187,3481957),(1188,562999986905120788),(1189,15302230164),(1190,1360021),(1192,3383655),(1193,140754200207513),(1194,3416445),(1195,584378427639960483573290868876),(1196,9187455939787927240776),(1197,1540117),(1199,14429831312),(1200,14020088508101597437981),(1201,1062944630822379665),(1202,120960776315028),(1205,999917878962200774),(1206,12987079838376689066064),(1207,3449175),(1208,1745053),(1209,38387564200851428122222677),(1210,38388006967746290453422121),(1211,16779067605),(1212,12987079838376689066016),(1213,1425552),(1215,13909376516813084180518),(1216,3449209),(1217,16980394171),(1218,1603340847750127651),(1219,1556635),(1220,118761685827737),(1221,2072724),(1222,1556633),(1223,1253439),(1224,15369461933),(1225,1745084),(1227,38387896287284599861264432),(1228,3121521),(1229,118211795796121),(1230,29319919527918515348176964),(1231,37782916796570231319535641),(1233,136904768659609),(1235,140754200338534),(1236,140754200436965),(1237,1153058408100339814),(1240,61146779985817524696903957444972232710),(1241,12987070831176964505632),(1242,140754200223957),(1243,3137889),(1244,314473646569911886701293961296),(1245,16779067541),(1246,1343641),(1248,1228903),(1249,977391630326628438),(1250,88520954478632),(1251,14295449750),(1252,17114521753),(1254,1417380),(1255,136904567234713),(1256,9445872513899338105005),(1257,34155881083312061513179161),(1258,1540249),(1259,12544222866020157857812),(1261,972894631594852505),(1262,140754468954238),(1263,136902687793254),(1264,1135009364772757533),(1265,1148554810351992934),(1266,3416421),(1267,4685981958111746170921),(1268,1286297),(1269,137451571470506),(1270,88520954921062),(1271,963864886244073516),(1272,1148555909393907752),(1275,140754603163886),(1276,1603338098971279396),(1277,140754468831452),(1279,1711436584052031547),(1280,118761551593620),(1281,14020097521898190503981),(1282,7933059333877948137574),(1283,27918278774),(1284,1531274456680013844),(1285,12987079838376621899805),(1288,17114063001),(1289,1062977070777794662),(1290,1532054),(1291,963856090151051292),(1294,1139548708125474840),(1295,14093884496543493054526),(1296,255046177085687297767272382472),(1297,8191322758109136601190),(1298,13577375657532561612880),(1301,107599010176715359255232548),(1302,12618104422856248696854),(1303,1711437685778645052),(1304,13577312604388260708369),(1305,8781695138458540515430),(1306,1603340847884836900),(1308,968389382095708262),(1309,131403519107230),(1310,1139541012483276900),(1311,13577312605488510509097),(1312,1153061709118554287),(1313,4686017986908295716937),(1314,140754468946140),(1316,118211795427476),(1318,4228177943),(1319,1085496718383431782),(1322,4685968447312595968073),(1324,141303955308640),(1327,1532068),(1328,137451571470490),(1329,13577312605488040771629),(1330,16712081640),(1331,16712081637),(1332,15385147562956551462953),(1334,1143997876692525097),(1335,14429765785),(1336,1711436584387829820),(1337,15790975939177983213604),(1338,126035128867287810118746148),(1339,71334187369106840803901597),(1340,13208620922791908884550),(1342,1139547610761887917),(1343,15532721522146049540164),(1344,140754200223897),(1345,14429962393),(1346,12544240884268099248148),(1347,1080994217999425708),(1348,13134568225872583958569),(1349,1153058408771543191),(1350,102762421346442267177754644),(1351,13134568224771998818340),(1352,1139547609688023213),(1353,32644723786275776908001300),(1354,25233924179),(1355,1761446),(1356,2072729),(1357,12987016787981905764384),(1358,16980582632),(1359,1085497267937640550),(1360,968384431541919880),(1365,1220711),(1366,140754200109205),(1367,15237582629114559127653),(1368,108211478892378172974243878),(1369,1540253),(1370,1153058408301666406),(1372,14295728285),(1373,14295728281),(1374,13208400242012121243718),(1375,9335174018563145113726),(1377,14020088513050473963580),(1378,12986944727638283100185),(1379,4612194980717128228937),(1380,13208332683068834390054),(1381,37783101313557162728325168),(1382,37783433377477283730128944),(1383,77380144830940816776732848),(1385,1715922041267961876),(1386,309521886043754412736338427924),(1387,13134568225872584286281),(1388,10536452136),(1389,1531291499445788692),(1390,140204444410044),(1391,12544348973407935283220),(1393,1556629),(1394,32644723813298474989461524),(1395,1715930838434856996),(1396,37782916814591226898964516),(1397,4612235524109293551676),(1398,972894628037730454),(1399,12101501001654193168401),(1402,13423091849),(1403,14020097521897922068509),(1404,1711436584387567645),(1407,12618523297206093144134),(1409,25233924183),(1410,14093884498194169839678),(1412,8117409660681015500948),(1414,1148550411500175462),(1416,13577312604388260913200),(1417,1080989263283986477),(1418,12618104419007823659030),(1421,77380144830936419401334960),(1423,14020088499304699232315),(1426,8560284664479895593158),(1427,995415928669397190),(1428,13909921461715120078910),(1429,1477255999693332548),(1431,9298154428528259072029),(1432,77380661380295731948421222),(1433,77380144830936419401277585),(1435,1711437685778513980),(1436,1153061709118038183),(1437,114856365416451480232886332),(1438,1148550410560675942),(1439,58492968690803916469930165103328043077),(1440,881516070392514679996881862677),(1441,2576128491667288936085706539925510),(1442,25233924199),(1443,9445818464106203160752),(1444,4612235524110300315740),(1445,1058450378654703789),(1446,972865490845376660),(1447,999917878962077849),(1448,37783433282889047305846804),(1449,1867924),(1450,32154452271064085514196671098464081357266514739206),(1451,9445872513898667016349),(1452,8377170021392622178190477824417893),(1454,1761470),(1456,1697916439925129252),(1457,4103509998749566658334531033603039021064503302),(1458,12101519022649973981192),(1459,140204444623080),(1460,15385147558010426982420),(1461,13208400242012121243686),(1462,13208440776058035019814),(1463,140203907219616),(1464,77380587624851230699135096),(1465,99136086609449551411879961),(1466,1121518367436087494),(1467,139104395559014),(1469,13577375657532494487600),(1470,107598567364772951415431204),(1471,849262534061933689622128803881),(1472,1867989),(1474,2576128492272046993798200480104454),(1475,1153060609002799277),(1476,309521885785499995703800602660),(1477,139104127590618),(1478,1286292),(1480,4612068869479650795545),(1481,13208400238163696074790),(1482,140754200207456),(1483,3763460089245669244944),(1484,14093884496544566927422),(1485,136903627710566),(1486,1052319159539228630753718378544),(1488,1153060609606901933),(1489,11678310503),(1490,279807697917586540832881877017),(1491,14093884494345342271579),(1494,1080992568060772464),(1496,118761685852262),(1497,136904567349449),(1498,14093884491596093177915),(1499,1212477),(1500,1121526064956604518),(1501,14093884482798926413883),(1502,12544222866021097381913),(1503,13134536697925339521029),(1504,13134568224772871004201),(1505,1535786853340037156),(1506,4686036011204020633660),(1507,38387896287284599861002288),(1508,37783433354946640403996697),(1511,8377209638795363132254274512937042),(1512,1711436585461309485),(1514,139103993217126),(1515,136353804116071),(1517,314473646569853337156889067552),(1518,38387564223370523421663280),(1519,1531277205727518740),(1520,1603343596932341796),(1521,14093884496544566927454),(1522,14094172729670101811310),(1523,128657491853352),(1525,157),(1527,14093884494345543311407),(1528,138548465336348),(1529,138551082582044),(1530,7859258841836089974932),(1531,14093884494344469569567),(1532,140750106263696),(1533,17114833084),(1534,186922681524244),(1537,195720318328899),(1538,12987079838376621940768),(1540,66498742336049359281422377),(1541,1053962173800874068),(1543,7140121263267862055136559135653904),(1544,139104932896870),(1545,66498742336049359281397801),(1546,12618117933655130808342),(1547,12544240887016878350356),(1550,1085497817693896828),(1551,12101424440460393652249),(1552,2089110),(1553,2089126),(1557,1134990677303566377),(1558,140754602655904),(1559,14020088513050473832525),(1560,1144031963297800216),(1561,1603340297994346537),(1562,37783433377478385120804912),(1564,131407277441126),(1565,12683935772),(1566,15368290332),(1567,905319193217540233),(1568,115457101795695841719967806),(1570,83571004858392),(1571,6004321182253373743882272401276936),(1572,206718387560472),(1573,83573017853976),(1574,1876141),(1577,1153061708514549982),(1578,124825944770730452815495190),(1579,1603340848153272388),(1580,1711436585126092892),(1581,2072733),(1583,1715922041267847188),(1584,124826276785104381853261853),(1586,16779067611),(1587,12987070831177568526368),(1588,15533005246173794705476),(1589,1153061708313092311),(1590,38388006967746293205008420),(1591,56824125757404533544984661),(1592,114861087508179586625798212),(1593,17114800360),(1594,871547570758171727247049990169),(1595,309519165554800378403080085529),(1596,1157564203998838828),(1597,37783433354953238614933524),(1598,103365636096028),(1599,1121490871658397740),(1600,136904835899580),(1601,37783433377461889225039913),(1602,107606942218116410311876676),(1603,107606942218116410311876681),(1605,13134644785966536302633),(1606,140753663008928),(1607,4612068861783069401113),(1608,1715933587817988176),(1610,14093884496544365551703),(1611,309521886228262385869476298788),(1612,37783433323428589301243945),(1613,1148555360644874430),(1614,9150670558377631498360),(1615,38388006967750141965467696),(1616,1711436585058664493),(1618,314473646569925404647941193808),(1619,103916331548700),(1621,1130522268021661844),(1623,279803768724151307705702940697),(1624,140204713124056),(1625,309519165776233375328737984532),(1626,37783433305411991768399901),(1627,136904768676053),(1628,14094316844858378993726),(1629,33249260460541388196724758),(1633,140754468937957),(1634,54500416845912502642017419343834628112),(1635,16980582629),(1636,15237506057473788264470),(1637,31133566511757491043901476),(1638,14429937817),(1641,12101528030949210136584),(1644,12618104422856248696902),(1645,140753663131744),(1646,1253437),(1649,136903761911911),(1650,15237582624166085443646),(1651,12987016787982039982112),(1652,37783433413511579448082461),(1653,17114587295),(1654,17114800344),(1656,56824125757407282324054101),(1657,1607853793696514108),(1659,563016481123360860),(1660,15385255662544969498709),(1661,1153061708312854687),(1662,37783433354953239219109968),(1663,309519165960660277070439751721),(1664,1745069),(1665,118757994471574),(1667,11953940565911115702281),(1671,12987016787982040137801),(1672,107606942218116409842016276),(1674,15385147566806989971476),(1675,777463219196379063835288641562),(1676,9371783744745506840637),(1677,12544348967910376710164),(1679,7969894247739199504528),(1680,1556639),(1681,14056991003448674394150),(1683,1144046261109710960),(1684,38388006967746293205270566),(1685,1157562007659872340),(1686,9445818464106740031689),(1687,77682670951800163743211580),(1688,13134644792563942072356),(1689,140204713124072),(1691,1157562007659970644),(1692,1157562007794090070),(1693,1531292598890307604),(1694,141303955292272),(1695,125354325606428),(1696,37783433251362199170162713),(1697,12550643865),(1698,116558769324076),(1699,38388006967750141495705648),(1701,126941897095542867908812885),(1702,4686036006804967432240),(1703,1661896990164615260),(1704,990909030104334487),(1705,120960574849175),(1706,37783433377474536360345636),(1707,12618144956902162350102),(1708,4381532852986414218824968309588028),(1709,309521885785499995703800725549),(1710,309519165960682791220285775897),(1711,309521886043731894736724926489),(1714,14899929286),(1715,14056991003448674074683),(1716,12986944723789992427549),(1717,102762421346442267177754649),(1718,4685981958111478079561),(1719,1153060608667132061),(1720,2072763),(1721,628948804444712786571789123686),(1722,13245334264205453803579),(1723,10330856742414945779720),(1724,9445872513899741094076),(1725,1878069772278399068),(1726,77380144785897674012991584),(1727,1532070),(1728,900824939506114708),(1729,37782916774054981961932820),(1730,8449581680390569533588),(1731,118210990121062),(1732,37782916751536983824900121),(1733,1058449279075852442),(1734,972861642219094049),(1735,1144036915731415198),(1736,1117021365079736440),(1737,11678261401),(1738,1053962173263740972),(1739,139104395952301),(1740,720660063085305865),(1742,37783433282890147018801172),(1744,986392784616775837),(1745,140203907227801),(1746,28253823094),(1747,309521885785355860172880551948),(1748,12544348973407935168532),(1749,37783433413511580186583125),(1750,7748752016770343722993938512707675),(1752,1153060609606656188),(1753,136903761911961),(1754,13134644792563807584292),(1755,1126004373065261159),(1756,9298276037813899034733),(1757,38388006967746293205008432),(1758,107599010140682712871411717),(1760,136904768659655),(1761,1135011018268049436),(1762,594275903767732175464018223132),(1763,23958855798),(1764,64685353340895792359505960),(1765,140203907727582),(1766,1540199),(1767,544994935452770340),(1768,309521886043803961129003819081),(1769,623982230776722281728435617852),(1770,1715930838434611236),(1771,16980410540),(1773,4464643549974147907620),(1775,15385039471619370197028),(1776,12618144956902162473030),(1777,27649843318),(1779,1540295950055694343),(1780,7379400247656378327068),(1781,945881095376874730880709836847),(1783,8006850782430895980628),(1784,8006589573652508475420),(1786,4612235524110300184636),(1787,72846488526425624830746772),(1788,1253479),(1789,13134644787066249257001),(1791,1031443076219478164),(1793,594275903767804233058056151084),(1794,77682671442755204014456934),(1795,1026939476592099481),(1797,38387896323318895109529694),(1799,3800484190580992712724),(1800,114857324647118024362172445),(1801,13134545706773861965860),(1802,8412616112100734443564),(1803,981896881503576221),(1804,77380587633865579531042981),(1805,14093884494344469831742),(1806,517250301749840558460161341250384785702918),(1807,1855551774141415484),(1808,106390158108042179981795401),(1809,972894628239057046),(1812,9445723872020011360352),(1813,1139548161390248124),(1814,12987016787981436035104),(1815,12544348967910376710169),(1816,108203214782563297027153967),(1819,131951395471388),(1821,136349442048028),(1823,633898146455026643036596387936),(1825,12616769557),(1826,12618036868861838139465),(1827,1612353545167495235),(1828,4686022500404802936894),(1829,139105067155660),(1830,1139543212782600410),(1832,9445872513898264363104),(1833,12618253054838091456582),(1834,12544231877068844466196),(1835,1761343),(1836,1134990127547465752),(1837,136352193511448),(1838,13134644785966536564804),(1839,529884280681270071676941967384),(1840,1121514519011049567),(1844,14497275999),(1846,14020097521898996146236),(1848,125908578640073),(1850,140750106263585),(1851,140750105223201),(1852,139105067024588),(1855,140204578783436),(1857,703179261901438377002587602964),(1860,139104932765897),(1861,17114292390),(1862,140204444623049),(1863,1121522214451314790),(1866,309519165702428374188352053273),(1867,8854977648914158043160),(1869,2072740),(1870,9445872513899673854140),(1872,77380144857964063338397841),(1873,14020088508101261893661),(1874,37783433377478381899481133),(1875,9445588753034463469719),(1876,120960709206169),(1877,8377251725435215346557742975164517),(1881,8560307181378184986726),(1883,9445881521099398430822),(1884,137454323122278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446780 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1642983450649 0xf8e2a2822f1789 0x21bc2f8834511e6 0x68c47788350082) (w 0x95444143ed864a 0x78c450888884ab 0x255439f885317a2 0x15142ff87bd0f86)) (q (w 0x239c2fa834511e6 0x23bc020886f04aa 0xfb447a83250346 0x9565f5832504ae) (w 0x23d21a2c44717a1 0x16b42b9857b0aea 0x22242ff87c30e7e 0x151412a85f3068a))) (q (q (w 0x68c47781e3064a 0x12721a2c04110de 0x214a1f6c453068e 0x13844fb4345868a) (w 0x192c2ab81a304aa 0x23cc063811b0492 0x2f7447a43f1868a 0x14bc12a81d907e2)) (q (w 0x23bc063811b0c96 0x3bc44482590346 0xfc61a288f30492 0x23d430d8289178d) (w 0x16744fb888904b2 0xa5408c815100a2 0x10443780ef07e2 0x68c477852f04aa)))) (q (q (q (w 0x36c460583e713aa 0x92432585570916 0xd14479811b148a 0xcec0a840ef818e) (w 0x3bc146828f00e2 0xf9c0d1848b0082 0x36c432585571816 0x9244ea811b148a)) (q (w 0x106063834511e6 0x33246728a4d09d9 0x3662038c57b12a2 0x2c546698a090146) (w 0x1f4c3ad872f0ea6 0x3212063c2c90f9a 0x1cea077c94313ca 0xdbc046838102b6))) (q (q (w 0x250c4f283830716 0x105421385668233 0x12bc00483830d52 0x34442658c570bc2) (w 0x28aa004c2a50986 0x1294458405380a6 0x32320d1caa10162 0x31dc46142558d32)) (q (w 0x9a634c82688513 0x2a7428584bb0bdd 0x27446d885a907f2 0x24b44ee864d1742) (w 0x1ad44ad8a08868b 0x240c48c8a890f0a 0x2a7411185110a16 0xd1443f868911ea))))) (q (q (q (q (w 0x192c326852f0816 0x92449689dd10c6 0x36842d44345925a 0x64e53b81b30326) (w 0x8d43b480f90515 0x69c2b240f984c6 0x258c1338193043a 0x37c132823501f2)) (q (w 0xcbc3cc85a881f3 0x37c13240f981f2 0x8820c9c0f91612 0x18c407082410072) (w 0x64c07b803f0b52 0x385a01fc23501f2 0xfe01f8309061e 0x1cea07bcd9301a1))) (q (q (w 0x176c2618bbf0556 0x3e630889850c6e 0x2341578e55177d 0x57c2a08dda8327) (w 0x16ba0d3c5f30956 0x1a5422a41b38b12 0x90675587cc8443 0xa4a132c62f0ed5)) (q (w 0x12121c0c699029a 0x363424343e780c6 0x1056280885c87e3 0x1b221f3c3e7090d) (w 0x2b7c1f3848701da 0x3b620d874f0ede 0x214a213c233194d 0x10d64248827047a)))) (q (q (q (w 0x2054405823d1009 0x111e1b085c6847b 0x129a245c7f30945 0x12961e7849b86c2) (w 0xa54080811d110d 0xfa208ec09b051e 0xfa625184a106c2 0x12ee0a583630229)) (q (w 0x4f60a5813d00b1 0x6be1dd8373035d 0x11e2261c42916d1 0x1a6449144d987ee) (w 0x17cc62a8de289c3 0x176c4bf44f58592 0x256445f45318bfe 0x371442245579386))) (q (q (w 0x166618a89168acb 0x32ca023c05b008d 0xf4c06845a98836 0x9b430e45af829a) (w 0x211418a88428b97 0xd9c253461d906e 0x18c61b380768c5f 0x84e10985df0431)) (q (w 0x8662f185db042d 0x177e06b80d50d4d 0x22c231cc5731975 0xb1c7294649809e) (w 0x30fc0a582f1019e 0xf1c03542f180b2 0x1c0e16984fe8d87 0x1b5e09786d715ed)))))) (q (q (q (q (q (w 0x2f423b4c54b1abd 0x125c149476b9ace 0x348c7364799892a 0x20462da82928f3f) (w 0x18ac23c48198d32 0x20c613789f70ce2 0x1e42408c6851021 0x1e0416d479187a6)) (q (w 0x1f343ec87d30e0e 0xe0216dc22b1cda 0x48c61f48a18f5a 0x2a0c53781a303a6) (w 0x266c1b982d50766 0x2ad21d9c0b10782 0x116c5e748af87b6 0x380c43f48cf86da))) (q (q (w 0x21ea46bc6950cfe 0x31e443e48db8d2a 0x2fdc0f386b891bf 0x12ac6dd8109192a) (w 0x254429e857b0bee 0x1f5439f87cd0fb6 0x21c2471c60f1586 0x21a440e8e2106e6)) (q (w 0x1f5c3bb88e313be 0x108c02b88751586 0x89c1198c3b10ca 0x1fb4307869713aa) (w 0x237c43d83d9108e 0x21fa471c8db10f2 0x202443d88e30d62 0x238e404887b12a6)))) (q (q (q (w 0x2d92499c60710f5 0xb245648ccb02f2 0x254437586050a0e 0x38541c1874f0eaa) (w 0x21a41b689a910ea 0xf341f0841b10e2 0x21ec43c893307be 0x21bc43e8809108e)) (q (w 0xf84499417991c6 0x238c4378ac710d2 0x21ec404817910fa 0x24ce302887a82f3) (w 0x167249acdf91011 0x19c431484098812 0x140a49fc26f1936 0x5e443a8933126a))) (q (q (w 0x202443d87b910f6 0x21ec3dc880882f3 0x26a45bf8874926b 0xb244f78e031bc2) (w 0x2fea4a2c86910e2 0x25144a7c87f0492 0x2516540860707c2 0x15b24a7c94f02f1)) (q (w 0x193439e86230076 0x10744528829049e 0x253c22d899d0816 0x269c43c8e15069e) (w 0x21a41b689450a0e 0x2a046d983e110e2 0x202442386070c0a 0x5e431a88e310de))))) (q (q (q (q (w 0x6d201dc93510f6 0x5e64528343065e 0x16b20dac12309b1 0x15ec5b68d3102ea) (w 0x25443c0873f0f1a 0x1f343e987d507c2 0x14f4563863710d2 0x106c46d8879108e)) (q (w 0x183c40488e310de 0x237c43d867f10fe 0x114c5a744d98076 0xb541a783cd1372) (w 0x15ec4e7886911ae 0x21fc307841b0bee 0x136443a86330cfe 0x21bc404887b0cfe))) (q (q (w 0x236c43c88df11c6 0x21ec01d86970076 0x136634b86048077 0x224707463390f6) (w 0xbbc1e8882910de 0x18cc28988690c0e 0x21ec34b803b0442 0x299c43a473d90f2)) (q (w 0x1cf643c887b0e7a 0x1cf639e8c7f10f5 0x18f2471cc3b18f9 0x1f4c2ed8a8f0f12) (w 0x1d543a98ae5128e 0x238c71784290112 0x21bc1e288710076 0x21ec1ed886907a2)))) (q (q (q (w 0x1cf639e88750a7a 0x8cc3e987b510c9 0x30f47178c810ea6 0x21c4437873d0c66) (w 0x21ec01d83c507a2 0x1cf634b86068c67 0x18ce319878990f6 0x1a5c30284d31d35)) (q (w 0x134e43d863310fa 0x2140448b8d1051 0x134c43a84ab15ca 0x21bc1ed88690076) (w 0x1e241e2887107a2 0x3652269c52f10f6 0x134c311862509b6 0x38aa26dc63310fa))) (q (q (w 0x21f426984db0492 0x21f2269c87b0c66 0x134c4d386331bae 0x3a6a269c87b0d2e) (w 0x136e08d82491c32 0x21ec31a88df1985 0x30ec55c46339bae 0xec54d812f1052)) (q (w 0x238a3c4c86f09a6 0x21f426987890846 0x30ec4ad47898c66 0x1dcc3c488911b52) (w 0xb8c396872f1286 0x134c1a7863310fa 0x7fa396c03b003e 0x21404488df9876))))))) (q (q (q (q (q (q (w 0x77c5db8762926b 0x21d429e8b110b56 0x1cbc39f8cd3134e 0x1dcc3ba887112aa) (w 0x21bc3c489b50ee2 0x21f44338085126a 0x7c269834f0c66 0x30249ac87b0076)) (q (w 0x1d8c35182271cea 0x16ac0ec81df03ce 0x14f44c282a91622 0x1cfc66989a710ea) (w 0x1adc4f289550e5e 0x1dc43b9877510e2 0x21bc3c489b50ef6 0xd3c319887d10ce))) (q (q (w 0x21ec01d801f09a6 0x21fa0efc9350e5a 0x5a4274857b15ba 0x21c404785d70e76) (w 0x28245ef83850a66 0x1dc44a889431a2a 0x21ec43387ed0ede 0x134c319887d0836)) (q (w 0x23c4488c7c811f 0x24d401d84d3069e 0x38544d382a1054e 0x21ec39682d903be) (w 0x8cc63b8864811f 0xec0ef808f1876 0x211c319887d09a6 0x21a4111887a811f)))) (q (q (q (w 0x6c443f4169811e 0x2e443078227112a 0x21ec1b688d90eae 0xec319887d0a7a) (w 0x77c344886e83bf 0x21ec0b4887111c6 0x24ca0b4c08f10d2 0x21ec0b488750a22)) (q (w 0x21ea047c08f10d2 0x16c4664169936a 0x9bc5ed887e83bf 0x387a274c4d304b2) (w 0x824051816718aa 0x8b430a84e90416 0x238c4328423025e 0x18cc43e82c907fa))) (q (q (w 0x27bc269803b10e2 0x23c43c887b08aa 0xf54305416982d2 0x21ec0b488690a26) (w 0x5a6437808f10f2 0x21fc35b8d7704f1 0x8b46b58af70eb2 0x1f4c471812f0112)) (q (w 0x7c1fe80bd10ca 0x180c533886910ea 0x134c319887d0836 0x21ec01d816908aa) (w 0x2f6423808f10f2 0x24cc28983e50c0d 0x21e4269887b017a 0x2e40b4837f011e))))) (q (q (q (q (w 0x30f443a408f8076 0x134c01d8ac718ea 0x236c43c863310fa 0x2abc43a40bd811e) (w 0x2f44348bb31736 0x21c43e687d70eee 0x134c20d83150c76 0x21fc30788db10f2)) (q (w 0x21f4047887b0cfe 0x5d469440bd8c66 0x15ec43a8d4718da 0x1d943c68511108e) (w 0x21e4319887d07aa 0x5a643d808f11b6 0x235c16a8e6117c5 0x183c46d887909a6))) (q (q (w 0x23c43d867f10fe 0x307a22ac63310fa 0x140c5098847053e 0x14bc3ed872f08aa) (w 0x357443a876f0ee6 0x21a41a78e951536 0x20a4211812f02d2 0x18cc43e84d30076)) (q (w 0x19fc43f88db10f2 0x21ec05e886f011e 0xee05e886f12e2 0x1e4047ca151129) (w 0x18cc43e8829045a 0x2fac01d822703fe 0x2f61ea878c8077 0x1b220b4c3d51bfd)))) (q (q (q (w 0x30143d183e70216 0x1b6222ac4570c32 0x1a0459844d386e6 0x180e3488e5089d3) (w 0xb8e18e831905c5 0x21e44388bef1685 0x128c03983670776 0x2be428d840b0642)) (q (w 0xa0443e8a2f0c76 0x1fb4113824904fe 0x1ef44aa805b10ce 0x1f6c32d84530cb2) (w 0xec2f8861b0f76 0x83c423407384b2 0x21bc01d8abb1012 0x17c42ff803a863b))) (q (q (w 0x98c43280730076 0x20a4466826f10fe 0x1ce18e886f12e2 0x1e44190c5f519d1) (w 0x146e54180ab10e2 0xea319cd21110d 0x146a344c847041e 0x20a43448809013e)) (q (w 0x89c039886f12e2 0x8cc43286150076 0x1ce18e824910fa 0x164444381210ce1) (w 0x146e6d18380863b 0x162351c13f110d 0x3a9c1464117822e 0x1cb62148df48db3)))))) (q (q (q (q (q (w 0x16c23084671c39 0x964466865b0cb2 0xa0c06847638c1e 0xf74028802505e2) (w 0x1a8c146428386da 0x21f2178c699051e 0x219461d82490f6a 0x2022039c07304c6)) (q (w 0x30fc55046a38d12 0x9bc28d47739b26 0x1a2427288088a37 0x1a244c6880889cb) (w 0x17c43e780728d13 0x1a2401d84e510fe 0x193201dc6a313aa 0x1a6408e40738236))) (q (q (w 0x39740ac411d8286 0x48c23c44e58bc2 0x1bbc1ae46898cda 0x18dc2a485668d47) (w 0x1a4432846ef8c22 0x1e4604f839a8f13 0xe52327c6810c9d 0x3da3f6c3730776)) (q (w 0x193207bc09f004a 0x92434884390c46 0x20a62118ac49013 0x12e43258db10ad9) (w 0x2f7c39d44b98bd2 0x211e3118d788bd3 0x17fa432c1e51461 0x2bd406648678be2)))) (q (q (q (w 0x1a2462940cd8196 0xa6c08c458d8b1a 0x153429c8943054a 0x1e7422c859a8233) (w 0x70c5c28587009a 0x12ac00a8b9309ce 0x70e0e0816c809b 0xe0a0e2c1c51c61)) (q (w 0x115c5d344e7881a 0xdc405286a68b0f 0x2961648203074e 0xad614b83b90569) (w 0xea344cb951069 0x15043258869849a 0x2ec422486f8a5e 0x106c0af8b8890e3))) (q (q (w 0x246c07c48758c1e 0x3e620d89e512aa 0x21e61f387a316a9 0xea43dc2350075) (w 0x48423c487d83e2 0x235e29e8b1090ff 0xc3c2ce8b390411 0x24fc3328ceb08f2)) (q (w 0x1ea2332c67f04de 0x357461d891114d2 0x236e1a7853d044e 0x18dc2f08a7f0fa5) (w 0xa94307853d1272 0x24ce20d863691c7 0x243a49ac51f09f1 0x14a43d0490f896a))))) (q (q (q (q (w 0x180425a8e0509f2 0x106c6bd438d871a 0x1e8c1f3844e8c03 0x34ec13284688f43) (w 0x103c6d6891a84cb 0x1ef44aa87bb0fb6 0x2332234c7c50eee 0x2c410581a3004a)) (q (w 0x246e09e81148347 0x1702087c45d021d 0x17cc29845c18be2 0x1476258851c8a63) (w 0xf2e34283610795 0x1d5a49cc5450b59 0x266449c4945845e 0x125c47249399d46))) (q (q (w 0x112c34b82450c0e 0x33fa225cd0117d6 0x58c01d44978a8a 0x128c237888682c7) (w 0x11be34c87f30ba2 0x10f6217843d1b21 0x253e307854b0c79 0x32d22c5c58b1b21)) (q (w 0x2566307812f08b6 0x27524adc3611c51 0x3144774235846a 0x258e21381fe92bb) (w 0x22324b3c4370621 0x2bbc29a488d8d06 0xb8c2cd496988be 0xb3c3e58725003a)))) (q (q (q (w 0xb8468382dc803b 0xf1c1b9881c85c3 0x20ec123811c85c7 0x23fa08ec40b0852) (w 0x15f240ec8bf1b0e 0x1ae42588b850596 0xd541a6845b08be 0x4da1aac57b069e)) (q (w 0x246a09bc4df0dca 0x17cc55e44b186c2 0xd9401282f88afb 0x1ae61178a6886cb) (w 0xea2afc55f0075 0x1424519491b970e 0xade2ae82b692fb 0x14243f9497f8a02))) (q (q (w 0x211c11f47f386c2 0x2e5440a407380e6 0x266e6e38b7c932b 0x4fc0a7870917f1) (w 0x1cc74d816511ca 0x4d2039c6910492 0x1a9c3728ce71416 0x4d61a784df170a)) (q (w 0x1b9622d861b1c15 0x156a3e8c5410fa1 0x55474d455b8d1e 0xf450e864a933b) (w 0xff45bb81f10ac6 0x2686124868f080a 0x16c03c88cd0415 0x20945f78bf70d4e)))))))) (q (q (q (q (q (q (q (w 0x2145fd8bdf182e 0x1f9c406880b1316 0x9244a187bb0fb6 0x1ef44f2881b17c2) (w 0x207c62280730bfe 0x35c42e188151342 0x26960f18a629343 0x82c10689071d71)) (q (w 0x46c4c5807900fa 0x2e8a483c99d1342 0x15d6745857503aa 0x24824a5caab1295) (w 0x2486310826f1872 0x120c40281251ad1 0x1e1401d87770496 0xd3c3458a8f0e8a))) (q (q (w 0x2e8474e448380e6 0xc7c09a49a1849a 0x27943bb852503c2 0x1ec438887db0e0e) (w 0x1f443d387b30f52 0x268401d81e30452 0x186c65285770afe 0x35c4618845b1016)) (q (w 0x2fac4da8805102e 0x20344378483102a 0x267440d88070fce 0x142c407834f1822) (w 0x207c3028921104a 0x208434584050442 0x4d2437c073120e 0x1c1c3bb852503c2)))) (q (q (q (w 0x15dc2bf87110fb6 0x32943d387b30f62 0xd3c2a082290fa2 0x4d4548803a826b) (w 0x205c618880508b6 0x20344da834117d6 0x209434580730fce 0x7bc4af41358626)) (q (w 0x14bc126803d03d6 0xf943a284830076 0x28744058135102a 0x21bc30686230c4e) (w 0x206c4ce880f1242 0x884608850b103e 0x1a2c20287dd0c0a 0x1cc4838821100e))) (q (q (w 0x7c40e88d96807b 0x4d62b5824d0d1e 0x2bbc0f3801d0b65 0x1c64224401d869e) (w 0xd0c452856b0356 0x11220bcc1fd02f2 0x1d320d5ca451b62 0x28ec52041d18a6a)) (q (w 0xa3c1468d930276 0x4ee31086790492 0x79e1b0850f0ba1 0x7c60a682550075) (w 0x9360a683d31c45 0x95614c829d09d5 0x382a14cc6171881 0x179c06c43418be2))))) (q (q (q (q (w 0x1b7400580e90d42 0xf9c243835d0e3e 0x1e845ef84e71a1e 0x1b344a187770216) (w 0x1eec3de87c50fb6 0x17c417d85ff0afe 0xdbc22b861905fa 0x3660b684ec8017)) (q (w 0x2d5a074cd7516d9 0xc64026416d8c4a 0x197c16e8ad70c22 0x1bac4a387d31c8a) (w 0x1d543a9875b12a2 0x106c15283830e9e 0x6aa026c2c906da 0x19e452282490e4e))) (q (q (w 0xbee0eb859c8357 0x36da17ecc5f0c79 0x5c42da431984c6 0x120e107885c880b) (w 0x121e2418a99103d 0x27941c285e11781 0x2d046d443859286 0x139e20d894313ca)) (q (w 0x139c1138e431b51 0x1ef44a1841b0ea2 0x279467c80528a6b 0x3084433892680a7) (w 0x2be43e989810156 0x91c119883f1126 0x179e492881f13aa 0x1b0c6108d270bfd)))) (q (q (q (w 0x224a30bc0910156 0x91c119883f0f6a 0x249440f895513aa 0x207c2f386170f7a) (w 0x121e4778483090e 0x35fc50a82330db1 0x9b443645e784c6 0x32040b8820b02ca)) (q (w 0x7f44a68aab00f2 0x248c34b860503fe 0x2e4441f4617890e 0x179c44a8617048e) (w 0xdb430383df103e 0x23bc34b878b11fa 0x22f230bc4871246 0x21741bc8d5b0a16))) (q (q (w 0x23f431c88308d87 0x24fc45e8ceb075a 0x1b0c48989a70a22 0x1b6411382450076) (w 0x308c61081670146 0x19fc3bc841b04de 0x121c4918c7319da 0xeb647789250c2e)) (q (w 0x22f431b87830a15 0x106c42e88751626 0x20fa31cc9130c1e 0x21d4116803b04a2) (w 0x217445387ff0d5a 0x38dc0ff42518c1e 0x23f46978227045a 0x181412888bd0792)))))) (q (q (q (q (q (w 0x9146e646c38c12 0x22f431c850b0076 0x21dc44a82510d86 0x2332128c9231226) (w 0x2d7441f8259008e 0xec45387ff012a 0xd443684047989a 0x18e600f88290dae)) (q (w 0x2d4415385e5008d 0x1c4430780851b52 0x2cdc3e987530f9a 0x23f45d988bd0836) (w 0x313401d822b062a 0xa044e089a6808f 0x11c0ff8b5d016a 0xec115831511fa))) (q (q (w 0x248c43b8c4d112a 0x185c1d6892704a2 0x11e24388ef124a 0xea122c2450075) (w 0x158c01d41ef83de 0xeb62b5803a84a3 0x7d22b1c9570075 0x6640b241f58332)) (q (w 0x15ae0cc856c82cb 0x15ba2acc5590075 0x664021456d8332 0x7ae0f5803a8087) (w 0xea0d4c1a90075 0xe401d41a5834a 0x9d613a803a8073 0xea2b7ca7d0075)))) (q (q (q (w 0x1ebc01d46c39696 0x1b465b8803a8d9b 0xea36bc7090075 0x234401d41ad835a) (w 0x1c26626803a8dbb 0xea38cc8dd0075 0x65c01d471f91ca 0x1c9e4e6803a832f)) (q (w 0xea071c19901c5 0x66429547519322 0x1ebe6c5803a8a57 0x15c23d8c1991675) (w 0x2e8401d45718332 0x21b60cc8b7690cf 0x375a437cd010075 0x242c01d48938332))) (q (q (w 0xcee0cc833a914b 0xea11dc23b0075 0x92c01d42438486 0x234648f803a8497) (w 0xea2aac5550075 0xfc01d41b7836e 0x12e60cc84b8807f 0xea46ec199150d)) (q (w 0x8d401d444b8896 0x6660cc894a846b 0xea09ac1350075 0x1b0401d48e191c2) (w 0x121c66389228077 0x22ec2b146c186fe 0x2e8c2858bd5117a 0x232c45881d300ce))))) (q (q (q (q (w 0x1f438f820d0416 0x554042889300f2 0x5e430281fd03fe 0x39c20e86c11226) (w 0xdfc24389230492 0x1b0462d883e8d83 0x248c4928d3d0d83 0x26f2458c37f090e)) (q (w 0x5d43cf48bb82ca 0x2aac202894c9197 0x23960ff84058e3e 0x101612286970809) (w 0x29141d685591c95 0x188c433456f8ade 0x101620281fe90cf 0x54c5f8490b848a))) (q (q (w 0x14f4023491f9046 0xe0c1d2874e9243 0x11a4a5c36d054a 0x1a2c46049578d2a) (w 0x267634589569323 0x1c243078cf11035 0x26744118825048a 0x19fc48588150d16)) (q (w 0x31ba4cec03b10de 0x29ca4d0c41b15b6 0x106c29e89a10d6a 0x2e6c4ac88f89343) (w 0x9ac44a8ba3045a 0x1e41058a15041a 0x17f44d089191a7e 0x23a4d0c155010a)))) (q (q (q (w 0x34fc45c807918ee 0x230c3078c6e811f 0x2684047853d158e 0x138c011408f8bfa) (w 0x1c240478079142a 0x19fc452890b0e4e 0x914225899d0076 0x1a2c4378695008e)) (q (w 0x239c5da8b9a8047 0x1f6c12c88951166 0x82c50a8a9b12f2 0x18dc03c87770f9a) (w 0x108c475864114e6 0x20d43848155025e 0x23d46a287270c1e 0x1a2c02380231a6e))) (q (q (w 0x19fc452890b0d2a 0x8e4ce886f0bfa 0x208a047c85b1411 0x17ec026444b807a) (w 0x138e011823a809b 0x88443e85610519 0x21bc49385618efe 0x2fc56e82450046)) (q (w 0x88c05c8245003e 0x21bc01180411216 0x247a42dc8a5010a 0x274c647885d0cee) (w 0x216c56c882710c6 0x2e412288a5054a 0x1814485886f0082 0x17f401184e3112a))))))) (q (q (q (q (q (q (w 0x138c56e88c289c7 0x138e0118223048a 0xf920d5c9dd0355 0x21bc452890b155a) (w 0x19de01186070172 0x102c20d8abf123d 0x91405c860509c6 0x229443780230082)) (q (w 0x1c62271c6771216 0x6de0118245036e 0x249c48f82891129 0x299c2aa87510a22) (w 0x6dc04a8919108a 0x242c2fe860509c6 0x21bc0118041114a 0x15dc41941b78172))) (q (q (w 0x82c2cd8d6504b2 0xb1c16780a30e4a 0x1ca400f8caf0182 0xe743028c610a2a) (w 0x228c05c860707ca 0x1dec35b876f0fb6 0x1dc44a1838b0542 0x244c09781b71536)) (q (w 0x229469f841d010a 0x10438488b91216 0x2252144c86f0046 0x8c2fe82890476) (w 0x8c05c82450ac2 0x246c48f428990de 0x1ad45428da90816 0x2141108e130f0a)))) (q (q (q (w 0x181448580b9114a 0x21bc0118041054a 0x15bc48f42cf8512 0x104452840b0836) (w 0x2e443780230c0a 0x6c5c244e39216 0x343c5f7853f001e 0x260c3608895017e)) (q (w 0x6c490891e8037 0x12a42ea829d095a 0x1f7c4a384c70996 0x2a146ef87550ee2) (w 0x17f40aa82cf09c6 0x2e445280851216 0x1041528605036e 0x1c9c144886f0046))) (q (q (w 0x8c12285608037 0x33c205fc0b910de 0x914452891f0c1e 0xa2443780410172) (w 0x2fc45e80230c0a 0x6e0db890b0036 0x2a5c32284ef0bdd 0x54402880670ac6)) (q (w 0x219c30383e50dae 0x2fac0bc80b90ade 0x1f4485886f048a 0x181400d8515114a) (w 0xa2425e80bf0046 0x1c7c45280790c92 0x229200dc023048a 0x6e011801b155a))))) (q (q (q (q (w 0x229438480911035 0x16a440f40678036 0xf4289850b1046 0x19c02080850c0a) (w 0x21bc011890b114a 0x2fe00d872702aa 0xf440f8ac71045 0x1d544a38e130442)) (q (w 0x55405f880f151a 0x21448588050e4e 0x25443780230082 0x24403388a50036) (w 0xc386401b914a 0xe044808d0422 0x8e480860f1205 0x19e13182330515))) (q (q (w 0x2fe307861b112e 0x24b430a80671131 0x91c4224067817e 0x2554113863b0846) (w 0x73a05fc3b70f7a 0xe429785630612 0x2c7c20d822b0c6e 0x2be4422897111ea)) (q (w 0x9ac46682631132 0x1ef44aa80bf0516 0x24ac431892d076e 0x1a54347869900ce) (w 0x33ac418406796de 0x20c205fc93f0cca 0x16320bcc26f19f6 0x165447441b78c52)))) (q (q (q (w 0x9bc169817913c6 0x2a2c6e541cf9d1a 0x6de18781b68513 0x19ec14485951745) (w 0x2062144cc230442 0x308c14481cf05ce 0x9bc33d8ced0416 0xb742408cca839f)) (q (w 0xe1c1b68e4507be 0x1df43ad82a50592 0x57c70987850e66 0x2d9c2dd81ce8513) (w 0x2963ad80a4839f 0x2462167ca811201 0xc0411382490b32 0xa260e7801b0512))) (q (q (w 0x21d41808249059d 0x6c144890311f2 0x9246e94289839e 0x230c2ab8301044e) (w 0xf841e680410512 0x73c2fe860712a6 0x8cc18042898d2a 0x37241248860859f)) (q (w 0x254c5408863044e 0xa2434a81cf0602 0x1a4c3dc42898442 0x8ac00d42898512) (w 0xa26533828885bb 0x662173c1650401 0x666110801b097a 0x6c532889302a5)))))) (q (q (q (q (q (w 0x138e449801a870f 0x2162277c16503f9 0x24f229fc6951352 0x28f418886230d2a) (w 0x6642d184430866 0x15863128a448aab 0x1a542aa89fb147a 0x245a2aac1990b46)) (q (w 0x66434a85551352 0x66453389168aab 0x192c6b78e788ac7 0x5b6127816d147a) (w 0x1a540b683871075 0x2574144881b0b46 0x15542b18a670b46 0xbbc413416d8332))) (q (q (w 0x93e11787688333 0x22e21c3c16d0036 0x25741c385559352 0x168c34a879307a2) (w 0x230c3078289101e 0x20bc45a81cf02da 0x3121c3c69505de 0x1e2c1c34563972a)) (q (w 0x37ac0e843878d2a 0x49c07a805d06b2 0x305c44885e50bae 0x26d44ae8bbd0112) (w 0x1f6c37087530eee 0x1f4c3eb88b50e22 0x2be44ac87cd0fb2 0x108c09787f105ba)))) (q (q (q (w 0xd6436f80da83a3 0x3a0c07a845f00ba 0x305c6338891180a 0x1d4c3bb895d0112) (w 0x1f4c3eb89b50dc2 0x256431d88b50fb2 0x744211812f0c1e 0x36c117801a81b7)) (q (w 0x36c5f5882e81b7 0x203c0e788c3070e 0x5b42d186950512 0x746117895881b7) (w 0x36e34a80db0aa9 0x36e06d851314c9 0x1bac00f82c916c9 0x182c3aa88630a0e))) (q (q (w 0xa941b683e50706 0xb6434a837f0836 0x20940b68a671232 0x73c48180db0512) (w 0x108c30a8794870f 0xff442288951a32 0x12ac431801b12e2 0x17f41c380c50442)) (q (w 0x299c48c816d0d2a 0x2e344224387839e 0x57c54980850112 0x36c431801b0a96) (w 0x299c48c8289104a 0x26d44ae841b039e 0x5b42d18695070e 0x57c5108902870f))))) (q (q (q (q (w 0x12ac00f801b0f16 0xa94532850710c6 0x24641c38b9512ba 0xa240e7882514ce) (w 0x73e06d85a30d2a 0x6421c3c22f0a4d 0x2040c8c267029e 0x1a5411382dd05e2)) (q (w 0xbbc41b426782da 0x66400f82df0592 0x2b5c3c28733070e 0x1a5400d878b0a96) (w 0x141c0b681cf0c1e 0x20ea0ccc0db054a 0x23e4177836d1a82 0x1a5428681990f16))) (q (q (w 0x5b413381cf0c1e 0x1a542b186950c0a 0xd44052876e8333 0xe4426e40a58692) (w 0x4ac052848884cf 0x2572052c2c9025e 0x225416e8971062a 0x1604052883b046e)) (q (w 0x17f422d8a550b06 0x17dc0b681990d2a 0x299c45187fb039e 0x36c29f801f0b46) (w 0x1dfc123883a814b 0xb740998125025e 0x183c2fe83fd112a 0x26d44ae841b039e)))) (q (q (q (w 0x1a5453380a511f2 0x8de0cc816d0b46 0x350431c85e51bd5 0x1f6c388860f0112) (w 0x2c7c3eb87770f9a 0x20ec69f8b8c85df 0x117c16e82ef06a3 0x25741fe8237112a)) (q (w 0x14fc05288f9136a 0x1a542fe85f714ce 0x6640e7816d0b46 0x3742052c22101b6) (w 0x36c20d801b0a96 0x2940e781990c1e 0x215211bc22102da 0x26d40e7819912f2))) (q (q (w 0xbbe34a8237018a 0xbbc0978971104d 0x1f5c3c087771bf6 0x66430786370fa6) (w 0x8dc0628221039e 0x5b4052801b0a96 0x32641138dcc818b 0x183c413801b0956)) (q (w 0x108c0528221039e 0x2fac0b68199018a 0x10945df8158814b 0xe944a5874f0efa) (w 0x20343f382a50956 0x26a440d40c586da 0x36c34a8221018a 0xa24403881702da))))))))) (q (q (q (q (q (q (q (q (w 0xa2434a8995014a 0x8bc11e40c5814a 0x6c3078c9905ba 0x884533881b0956) (w 0x2940e7816d100e 0x13440d41598512 0xf94305850d0a0e 0x205c062815906fe)) (q (w 0xb640b685a30d2a 0xa24052880d01b6 0x201c43a801a809b 0x25740b681cf01b6) (w 0x299c40d8695136a 0x29414485a3009a 0x13634a804d0f16 0x1efa052c35f159d))) (q (q (w 0x29d2062c863009a 0x36e0af854b045e 0x223419481b71cfd 0x16443418509167a) (w 0x189409a831082b3 0x944434864b0c46 0x5b6173801a826b 0x2b0a0ccc8730d99)) (q (w 0x2e2a0dbc53d15ce 0x38e1a1823901c6 0x269c70289351771 0x243a0e7c4b51116) (w 0x338c3044221871a 0x19fc02680be846f 0x1ee45638df0817f 0x181c026883f0bfa)))) (q (q (q (w 0x169446b86888473 0x1bcc37a89e50f56 0x13441f801b03c6 0xb6c4224251904e) (w 0x59c2f38c230102 0x201400f825102fe 0x1814285882f0472 0x20fc0f1882d0fd2)) (q (w 0x209c00d815f009a 0x1a5c46d84ee8473 0x13441f84bd0036 0x21c2128c239104e) (w 0x1d743b8867f0d6a 0x20dc20d80f914e6 0x1e345cd883507b6 0x1fa4128882f017a))) (q (q (w 0x13441f8545105a 0x8e4413801b02be 0xb6c21389d484a3 0x20b43f4867f108a) (w 0x6c413804d107e 0x8e612888050472 0x2f4441584270361 0x57c69887810fa6)) (q (w 0x6c11c89e7108a 0x8e6026883f104e 0xb541828b751069 0x116c41b8bb3105e) (w 0x78c307899708a6 0x20fc00d8545104e 0x94611c883b009a 0x1a5c128867f1089))))) (q (q (q (q (w 0x14446f480708513 0x1e2c3d3883709b2 0x21142fb857b0b5a 0x20ec00d854503c6) (w 0x13441f88270472 0xccc5e840718512 0x15d413c80810146 0x20dc50b836d0592)) (q (w 0x14441e28835105e 0x1c43028607172a 0x20ec00d804d107e 0x20d2038c2890472) (w 0x20dc3bc89b51266 0xd3c422801f19a6 0x1eac39787a912aa 0x1814288882f1622))) (q (q (w 0x8e441d828904a2 0x6c0f1854500e2 0x946026883f104e 0x118c13cc08512c5) (w 0x20146f8841b1a2a 0x2c443d4895504a2 0x18143038511105e 0x78c2fe828900e2)) (q (w 0x8e441d801b0a8a 0x1c6026883f104e 0xf6c1e888851ae5 0x882128c04d0cfa) (w 0x222c281804d1b82 0x2c444174221934e 0x233c39f88371766 0x20d449987cd0faa)))) (q (q (q (w 0x78c422860f0442 0x20fc00d8545104e 0x94428184b5009a 0x20ec038888b134e) (w 0x1c44d3867f0472 0x210a038c2391076 0x210a11cc0710d16 0x6c4d380711126)) (q (w 0xdfc0d542898472 0x210c14486530472 0x2fa0d5c04d00e2 0x8e40d58835136a) (w 0x136c28a40bf8512 0x32c405f81ab87b6 0x1c4421804d1a66 0x181a05fc2890472))) (q (q (w 0x8e402686050356 0x6ae03888430512 0x210c4da8e890ac9 0x6ac144823900e2) (w 0x330a177c04d017e 0x1c603888430472 0x14541118973106d 0x20d430280711076)) (q (w 0x2fc42281ab05de 0x13441f82390512 0x2fe107880480e3 0x209a0d5ce571c91) (w 0x1c44208239841e 0x8e611c88048513 0xbbe29e87091075 0x2102199c6151be9)))))) (q (q (q (q (q (w 0x209c6fc8071017e 0xd0e34c895a817f 0x8c611887130acd 0x1621afc04f0505) (w 0x250c3dd875b0506 0x275440242838f7a 0x46c4dd81fe871b 0x83c1c64391896a)) (q (w 0x9240388841104e 0xe960a686cc871b 0x2794645854b18b1 0x89c30e43c592aa) (w 0xe3454183810516 0x23540f9814916de 0x106c6fa43e5817e 0x17c41c688430c1e))) (q (q (w 0x12260388841108a 0x140427c8b290bfd 0x32c0b282e9096a 0x24405589bd0ffa) (w 0xe34421860f017e 0x96403888410be2 0x12244418245108a 0x5245b783e5044e)) (q (w 0x275405f88d503e6 0x1c4420820f100a 0x20aa174c827107e 0x25545e883e5891a) (w 0x12261c6884305d2 0x1366342814d11c1 0x1d8c61d81ef0515 0x17fc3de895517a2)))) (q (q (q (w 0x20b43f4814d11aa 0xba42f88843017e 0x2fe0388841071a 0x201405f8883106d) (w 0x1c44208827041e 0x1c442085f10616 0x20dc3de8b02817f 0x210426c89c90912)) (q (w 0x8e405f884500e2 0xbba05fc0711082 0x18546fa8dab0456 0x2fc1c688430836) (w 0x2fe038884105d2 0x17d442289c9106d 0x1c442080bf0be2 0xf9403888410472))) (q (q (w 0x281205fc289100a 0x17c45f7423986e6 0xba604c87ec8513 0xbbe05f80991069) (w 0x3da185c2490c05 0x30ec4c940f780a2 0x9321c6c0bf106a 0x83c402824d8156)) (q (w 0x2fc41a80711082 0x1f3c23143e5904e 0x13662f984898a96 0x37dc2c280a711ed) (w 0x14bc2a7883f0da6 0x2f44650876d14e2 0x2fdc64a87a308c6 0x1ef43ad87db12aa))))) (q (q (q (q (w 0x109c30a882d0f76 0x2ac610884508b6 0x89c2fa88391076 0xe344c5884303fe) (w 0x201404f8a49106e 0x209c05f8835041e 0x2c0c1f280711082 0x201404f8a49106e)) (q (w 0x1c44208827041e 0x2fd2038c0bf106a 0x2fe15d809f06ee 0xbc2196c60f0659) (w 0xb520c8c6990322 0x24ea13dc1af04f6 0x8b44ff438d845a 0x83c339882487cb))) (q (q (w 0x5fc02f8356884f 0x59c0ec85b300bf 0x35fc1458747124e 0x51c2cd819104c6) (w 0x1c411382a51132 0x118c20d84250826 0xf1435c8a690996 0x22b40af854b1866)) (q (w 0x25544f287c70df2 0xd5e3e1873f0f7a 0x304c464809b0359 0x51c30a86370816) (w 0x92c01f847f1132 0xedc3de89550bfa 0x14a01fc245125a 0x14f401f80710852)))) (q (q (q (w 0x1ef44aa837f0b46 0xfe49683b706ae 0xc0403382851319 0x249c43e80c5104a) (w 0xedc1ab8245007e 0x123444c403f925a 0x19e4f480710f6a 0x2acc042890505dd)) (q (w 0x2f4444c823303fe 0x209406289270a8a 0xfc48c870900ce 0x24b41db87bd12aa) (w 0x19e5f58070807f 0x24620d6c6970f15 0x230c5d98b9b1bf6 0x38bc48181ad1aba))) (q (q (w 0x134493854510c6 0x230a125c01b045e 0x78c6fd88d713be 0x6c431804d124e) (w 0x273c58888c285df 0x1e0439f82ef1232 0x15144b087d30faa 0x218c026892703c6)) (q (w 0x2a6449642ef8036 0x1a5c3dc42ef85de 0xd5c177806686af 0x102c54988c285df) (w 0x21431a8abf068a 0x37ec05e88f4868b 0x230c35a87810496 0x258474a8a730fa6))))))) (q (q (q (q (q (q (w 0x1a2c496822f0846 0x6c0af804d124e 0x37ec285442590c6 0x3a543e988c30f02) (w 0x134493822f12c2 0xd141c7832489bb 0x13744968249157e 0x150421286050c0e)) (q (w 0x249c00d886302be 0xc96033892b009a 0xd162a2822f1ab9 0x14444618cc3125a) (w 0x134493801b0c0a 0x92c3b288f4871f 0x230c3a987810a22 0x8bc4b08d5d0fa6))) (q (q (w 0xe3c345892d0a8a 0x249c00d83251232 0xc96033892b009a 0x1e040b4824b11e9) (w 0x35743e988c30ea6 0x6c2a2822f12c2 0x7ea0b4c04d124e 0x1a2c54e89dd1c32)) (q (w 0x5a60b4892d0492 0x181426e88931259 0xc940b48919084a 0x24ac00d886300ce) (w 0x2245c6807082d3 0x23d446188ed010a 0x181c5ca890307b6 0x249c0af8a59035a)))) (q (q (q (w 0x24ac00d8863009a 0x2e44038424b82d2 0x136c040892d17d6 0x240c47a836d0bce) (w 0x29640d68605172a 0x24ac0b4824b1232 0x5a4177882482d3 0x90c09a41699256)) (q (w 0xfc43788f4826b 0x1c2121c16910c6 0x83c0b4424b828e 0xec177c82510c6) (w 0xe3e62d8070864b 0x25c447a8427007d 0xfa213c16910c6 0xc940b488631126))) (q (q (w 0x137455d88f489bb 0x5a4431824914da 0xf3c3f9849a89bb 0xedc11787f88937) (w 0x109c03884dd125a 0x5a44318919064a 0xe0c0b084e4864b 0x27944a1841b09ce)) (q (w 0xbbe54c82ee82c3 0x91c1198e1100e1 0x218c1db87bd12aa 0x109e177892d02d2) (w 0x258439044dd93aa 0xc94559807115f2 0x218c1db87bd12aa 0x109c177892d02d2))))) (q (q (q (q (w 0x137441280c5124e 0xfc12688f4864b 0xc94177816910c6 0x109e1198992864b) (w 0xfc5e888f51132 0xedc3de89550486 0x2094062892710c6 0x5a4177892d064a)) (q (w 0x3160e68208807f 0x2c420b4c34f092d 0x1c20e6c1e30a8a 0x27403842438876) (w 0x102c211839b05df 0xede66e863e864b 0x254439f83550b61 0x15ec2fb87cd0faa))) (q (q (w 0x13762a2801a8877 0x1eac068872f1655 0x289404e8141116a 0x1204038829f0576) (w 0x16aa240c423064a 0x1f544a8873f06aa 0x137424083b70f9a 0x15ec2fb87f7113e)) (q (w 0xaec45a43559116 0x13741db8109064a 0x1f7c3f189550e7e 0x23e4445835517c6) (w 0x4263078d3910aa 0x388411080bd1171 0x1f5c3ed8777065a 0x8861db803f0f9a)))) (q (q (q (w 0xa4032807f01fd 0x2bb406889a305da 0x1c203fc09d0282 0x102c192807f0846) (w 0x1fc26e822080ff 0x1c5406b825e813b 0x1a9c26f83710d8a 0x2bbc242810b0692)) (q (w 0x25bc375876f0fc2 0x183c3ae87610eb6 0x160c16485f908b6 0x276a07fca550b02) (w 0x116c07f820306d6 0x1343ff88a710ba 0x80c4e788bc8407 0x332101c88b009a))) (q (q (w 0x3fc6ab80a3013e 0x80c15d88bd0592 0x244c4458beb00e2 0x217445387ff1d2e) (w 0x17f405c8109013a 0x1fe026807f007e 0x32dc02b851509e5 0xecc285409d809a)) (q (w 0x1fe03f8cb7013a 0x27625e809f02d9 0x2584038407f80fe 0x27544cb82470876) (w 0x78c16d88eb1116 0x183c00d854510a6 0x1fc695889d0fea 0x123444a407f807e)))))) (q (q (q (q (q (w 0x10403fc5fd00fe 0x10203fc07f12a6 0x45207fc69712a6 0x3fa084c4a71b1e) (w 0xb6c4b1407f80fe 0x22743fa801b0136 0x33f4211807111d6 0x215c22d834f0c82)) (q (w 0x23bc1e68def1ada 0x1342fe83e11166 0xf7c01f860f07b2 0x1fc1ec885300fe) (w 0x3fe69b804080ff 0x35b4480416d80fe 0x15c48b42039182 0x5b44ea8249013a))) (q (q (w 0x2624480405780fe 0x215c16a88c11ada 0x134492805706fe 0x1f7448b873d007e) (w 0x27626e830480ff 0x2143bb80a307e1 0x25bc56f87e5145a 0xdb422d832d0ea6)) (q (w 0x106c45e88b51a96 0x13404e816d8bee 0x1dbc08580ec813b 0x336417585830eb6) (w 0xdb422d82c914aa 0x2743ff88fd062a 0x13430780b902da 0x1fc4c485f70836)))) (q (q (q (w 0x27616a803f00ae 0x18da076cd4300e1 0x106c30784dd1922 0x74662416d869e) (w 0x115c397873f16c6 0x1f4c3ea845f08b6 0x106c307863719fa 0x15fc2bb84dd069e)) (q (w 0x1fec451885902da 0x27442b89131172 0x1fc026837f007e 0x244a00ec35700ae) (w 0x265a03fc04d139e 0x183c2a289330876 0x1f7448b409d83c6 0x1fec4518859013a))) (q (q (w 0x273c4ef801b00fe 0xd5c01f8057003a 0x24042a28304803b 0x35b4460407f8aae) (w 0x8e01f860f0046 0x33f20b6ca99008d 0x116c307841b0a8a 0x22e447c8917069e)) (q (w 0x151430087de8443 0x8c101807f192a 0x2a6411088570af6 0xf341ef801b02da) (w 0x17f401f801d07c2 0x7602b837f009a 0x8ac11780ed1129 0x8e00d85fd062a))))) (q (q (q (q (w 0x1fe460874510c1 0x1fc4ef89e710c1 0x8e00d802300ff 0x225203fc07f0035) (w 0x2abc37b82db199a 0x226c3f888b50c12 0x17f40118ac70aae 0x1fc30789330f9a)) (q (w 0x169a011c01b0a82 0x161c2d6819b08be 0x2e6400a8e47038a 0x15ec51a8a2517c6) (w 0x8c4ef85f70956 0x25443ed87810e7e 0x24cc3e687d30faa 0x6c2a0807f0c1e))) (q (q (w 0x50c038401586ae 0x15c00a803e8047 0x1bfa00aca99003a 0xdfc0b6401d8606) (w 0x56026801500ae 0xfa02bc86d0269 0xd84274407f8672 0x16442db810881db)) (q (w 0x2d443de8a948213 0x220a1c41d0986 0x17ec06340098232 0x31cc1e6872910aa) (w 0x267c403801519da 0x26cc092824700e2 0x1f5c3bb8ac7069e 0x21742a2841b0c7e)))) (q (q (q (w 0x13412488610036 0x33b2063c22710be 0x109208cc01507c2 0x2e6c676885916b2) (w 0x21541e48bb30446 0x201c6a08e2f06d6 0x1c444a86150232 0x1d4c3e682470466)) (q (w 0x151420d863f0fa6 0x924430801b10ba 0x2134113885f009a 0xd5c40340c7818e) (w 0x18f43e987531c5e 0x225442a84290c2a 0x91c11981ad00e2 0x9244308545018e))) (q (q (w 0x217c026801b10ba 0x272442a40c7844e 0x3a8c3e989811606 0x2184038842910ba) (w 0xa4c2de82ac82db 0x66e3428367118e 0x914063851b02d9 0xe020b6c249048e)) (q (w 0x17c439641c5910e 0x15a401f4221807e 0x10a4063822702da 0x212430a824700e2) (w 0x201c12488610466 0x97e30a832082db 0xab642a89c9100d 0x137c0018d831bd5)))))))) (q (q (q (q (q (w 0x9643a0805b03ee 0x2a0c385870f11aa 0x17c463085250422 0x97c42a82ad007e) (w 0x201c21487eb1096 0x2c7c3e687db0e22 0x89c403816d1bf2 0x91c0388245018e)) (q (w 0x92443082331092 0x5b630a82208007 0x7640f98ea510b9 0x7542b9895f1022) (w 0x1a141378c230ce2 0x215430a821188e2 0x22430a814302da 0x8865d18c2282db))) (q (q (w 0xc0448d9d02d9 0x1c442484290c2a 0x914123823310c2 0xe06382270492) (w 0x3612063c24700e1 0x37d20b6c373077a 0xf0421188550bea 0x215212fc61507a6)) (q (w 0xf943e989811606 0x31c11988490846 0x372a156c24910c2 0x13642f8803f0b22) (w 0x173a15dc6151bea 0x35940f9828109ee 0xebc0b8895f16ba 0x216457584b5082a)))) (q (q (q (w 0x213454d885d0576 0x20a41a382ad077a 0x4cc3eb84530eee 0x1854211812f07ca) (w 0x8cc424825f100e 0x31c122824910c2 0x97e113800310a6 0xeec42a85f50665)) (q (w 0x2184119884904be 0x89c00188530492 0x135c1b3846e855b 0xc1c1cc897b0622) (w 0x293c1bb80990b26 0x12d420a84f904ce 0x168c1dd83cf05a6 0x99c244885884cf))) (q (q (w 0x21542fa82ad0816 0x8cc424825f0776 0x214c122824910c2 0x12445b742678006) (w 0x88611081ed0d36 0x1734000857301b1 0x11432f8287056a 0xb841a3835b0946)) (q (w 0x14bc37687470e3a 0x32841c6859b0cae 0x1f144a889550e66 0x102c21587bb0f7a) (w 0x2bac2ff845307de 0x88401f85c11486 0x168c34c82670592 0x8cc42486151096))))) (q (q (q (q (w 0x31c122824910c2 0x17d41e7884d044e 0x214c12f83bb10aa 0x17d40ca885d0006) (w 0x214c12f83bb10aa 0x8cc42482450006 0x3152000c24910c2 0x35f44f840d98592)) (q (w 0x11c4327827b1d6e 0x1fcc1e580ec8443 0x3b6486885909b2 0x5e434d8ba30b21) (w 0x1a0c09584531846 0x231c18e425f873a 0x1a0c06580d1004a 0x216426c8159050e))) (q (q (w 0x97c403809f017e 0x3b457c87d70eee 0xc42982450002 0x92443082331092) (w 0x152c3594159818e 0x2fc1cb8859053e 0x39a4095425f813e 0xdcc59e825f100e)) (q (w 0x1e043bb815910aa 0x3b457c87d30fae 0x914063800310a6 0x8cc424824910c2) (w 0x28c27a40ed8002 0x21546118c2102ce 0x17cc16a8ce9035e 0x31c0018853044e)))) (q (q (q (w 0x212412488610c2a 0xe520acc84d0466 0x88425b844d03f2 0xb4c635897f06e6) (w 0x214c58684b5082a 0x92406380e70006 0x3b434185a30002 0x4ac40841af8b22)) (q (w 0x5c46e5831d08a6 0x1ddc1378c231842 0x21642a584630fae 0x31c0ac8591035e) (w 0x21241248861048a 0x3b607686830466 0x2c0c67b8d5910a9 0x1f4c4c0851b0846))) (q (q (w 0x6bc42c854b08c6 0x212412280c7044e 0x412488610466 0x214c0768807013e) (w 0x102c57541598006 0x89c4e2819b094e 0x5642f98ce90d06 0x31c11380ed100e)) (w 0x212412488610c2a 0x76c0010466 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,119309696180264),(1,12684271656),(4,567650145566207142751186781996028256296966),(5,2576165635309002692712599541792774),(6,126033652970105136648265733),(8,3173137236947160457220),(10,17047691417),(13,2039852),(14,1346634568740470850),(16,9740205143287027277828),(17,88520954478620),(28,86321394720812),(29,1253420),(30,16979787800),(31,2080894),(32,17181605972),(33,112160656171053),(35,138554572963952),(36,9445732883617312546912),(37,1697910392141611040),(38,2040049),(41,1032556845329101552400173072469),(43,140754468872294),(44,11678236816),(47,33618284586717220233942077995959891230852087332900),(51,28),(53,118761685459092),(56,1277980),(57,2072672),(63,77380476912861037133086816),(64,16711630906),(69,12544200348022356516869),(71,38386973855493776128344084),(73,118211795435673),(75,2150175607069896720337866078683142),(78,21104030014091578238553141871695437830),(82,77380144830940816575168608),(83,152834129723415),(84,37783396506501087469469716),(89,1360031),(91,15237582624166085582921),(93,7140255034235639892578951104208921),(94,136903493492838),(95,125908377215129),(97,37783433413511579112529949),(98,12752085095),(99,1548316),(102,972887480943689876),(108,124825944770730453016821782),(109,126035128835757661770555421),(113,1139547610291855405),(116,38387564200851425773183014),(118,1148550408815190056),(119,15385071001765033975876),(123,972894630990520465),(124,8458074322377291720648503142457350),(127,136903425753172),(132,40047841445861211617848209404144173152),(133,945892580172179116144766713887),(134,945881095376874730880709836831),(135,103367511445549188005748767),(136,14093884494341919203351),(138,9445732883617782431840),(139,95668317380752),(140,16711753881),(141,16980599013),(142,596756013352538017854904836181),(147,703177749821822150881258446868),(148,12986944728738130288669),(149,12987070831177568067609),(152,12987016787981905403921),(153,37783433305411993916112928),(154,140754468872236),(155,29015916919841163460083718),(157,140204712640665),(158,95668317397088),(159,10805829728),(161,309521886523392276649446973460),(163,10805813344),(165,88520954880096),(166,10805780576),(167,10805715040),(168,5940563246247708852321),(169,76171514163677233965932569),(174,262470491963644308956066914310),(176,8458074320261523908317771033026566),(177,1062975419630534700),(178,15302172717),(180,309519165554831903600538918953),(182,1031442526463664276),(183,1324114368627269666),(184,11745419366),(185,17248526489),(188,1153061708313051233),(192,2048686791958164108249118680416262),(200,132503769145440),(201,881516070392514679995069865989),(202,4612231018861069557805),(203,596743925312056704695478091820),(204,102814605688876),(209,14430052505),(210,97318256025644),(211,4464621029227231551529),(212,130304007561260),(213,7932671975926113640551),(214,16711868512),(216,140204444188859),(217,61151911480016112704244389577857826862),(218,1004424227301351521),(219,37783433377473436647391268),(221,10920972417035967692808),(225,1324092927747874850),(226,1085471974405382240),(230,111225787599524400567001129),(231,9187523509728276938854),(232,38388006895679899315707929),(237,742796666782232786991896141860),(238,13577312605488040763437),(239,1564689),(240,742796666782169733297973993489),(243,77380144848955214816215136),(244,14811038588914364519153670),(245,11879702572),(247,11879456812),(248,132501419589676),(250,1080961229026099245),(251,94905362591999278646140963),(257,623986464710450696023807156321),(258,38387564223370524629647419),(264,631414404410583736879205949480),(265,11584834534455803985946),(268,11585001168741595570202),(273,140754200223945),(280,262470491963644317753300844572),(282,12550610988),(283,136904768544871),(284,968391031363125350),(285,17181401132),(286,684593326741225496),(287,139103926198368),(288,7728214618118361892991430934012005),(289,121510329843740),(290,1548332),(293,10805313564),(294,14295441504),(295,309521885785477477703784570905),(296,9482747976102569623648),(297,140754200109152),(298,1612353544697438246),(299,116558434082900),(306,462804790350083580810484884719586056060948),(308,1085486821235097696),(314,1126003273486426156),(316,3892543509),(321,62643946496545991030304284857938403413),(324,14093884495994810753071),(332,14093884494345543704638),(333,186923151433795),(344,262470492258837264976979705860),(345,11953940561512800755716),(346,32040223973972566092587012),(347,77380144857964065217855693),(348,19948973277235043740205060),(350,1053968221517553861),(351,71335183677961896250147016),(353,15168397467),(354,633898146307430170249290104928),(357,38387305919409498479984711),(358,465525886129820184124039995796830967349252),(359,140753663123609),(360,118210990497894),(361,14362935495),(362,13423403111),(363,14362927207),(365,2576175538829464432596203228962822),(366,136897586765883),(368,812186592452325406393152118854),(369,8412683688642851577952),(371,15302033453),(372,120960709206112),(375,117108257234972),(376,132503903371360),(377,15168430299),(378,9187509990133503410328),(381,1080995317913477223),(382,309521886043754412735398903828),(383,572024231006421086),(384,140753663131801),(385,1824016129241743426),(387,72846414752968926645887181),(389,139104999874656),(390,4686017983609290866747),(392,15705260236),(394,4686035998007800537148),(395,1531270607986597908),(396,137451571470439),(397,1603336998922854436),(399,881503981134250965965486792740),(401,128452353245149422426816524),(403,9445732883617581105248),(404,9445818464106941358256),(405,77380144776890474221011040),(408,2150123604822501335320604474130436),(410,1337619672703082516),(411,1126020867618955477),(413,131953274904621),(414,1139540461855670368),(415,309521886523486867637536563285),(416,4686022500404802936926),(417,1085488469965480032),(418,37783101264007119117721625),(424,15301640220),(427,16711360608),(428,12396716465226405969936),(430,1783450743219552262),(431,56831393336770653605446122947578880085),(432,132505178546272),(433,114912455172192),(434,72846340893919642593206417),(435,132505178087520),(436,1783483732595408962),(442,120411020501088),(444,309521885859327508242703425577),(448,1085471975613341792),(450,1032474637487793425040898596884),(451,37783433323421443348078621),(452,2535568626033715974157838368145428),(454,1711436585125765149),(455,2072604),(456,139103590383718),(457,8892299034559366611040),(463,13134617770966043172905),(465,70427898945374174793859209),(466,102814605639724),(468,972887481413525657),(469,70126147114818682179338336),(470,139104127393836),(476,1463728159052103746),(481,119311441666144),(482,15385147562958698946601),(483,119311441272928),(487,119311307448416),(488,136903762026592),(489,119311307055200),(493,136903761928288),(494,119310501748832),(495,136903761535072),(497,38388007003783337366364189),(498,1711436584052023325),(499,1585320401457348625),(500,42540326499453215983260148579295232096),(501,9150562459340244189281),(502,9445723876411010965585),(505,1270060728543592475),(506,124826092304153396034289690),(510,17181843643),(511,1751925545827958790),(513,13490135142),(514,136901814911020),(516,1080995317913469031),(520,12987079838376621506589),(527,12987070831176427577376),(531,1745083),(534,121510733455456),(535,139103053766752),(536,121510732996704),(538,46183381008412),(539,121510330736736),(540,139103053717600),(542,9335169522662313492576),(543,121509793472608),(544,139103053258848),(546,4686017986908497043529),(547,77380144857966264442232928),(548,8154442781860312612961),(549,10201563160),(551,1765436344710070278),(552,1085493419445952713),(554,520009945263166711303323397691188527169542),(561,1711436585125765165),(564,113945944534688354133614683),(565,122610245099616),(566,140202699612256),(567,596758434119190718152421720160),(568,140202699579488),(569,9445705861470262386784),(570,140202699120736),(572,1004422578033639521),(573,1144036915529629793),(574,1144036915530088606),(575,9482770506747171700833),(577,131949516423193),(579,131955623403632),(581,633898146455035652434874384480),(583,122610378874976),(584,122610110439520),(585,122609573568608),(586,141302077005920),(587,37783101241492970278330409),(588,121510061940832),(589,77380144776888824684658784),(590,9445732885817342951520),(591,8191345279406278180960),(592,9445732885817342558304),(593,9445732885816805687392),(594,77380144776888824685133920),(595,9445723876418527690848),(600,633898146086073738915277381728),(601,15237474508084322050083),(602,15369789542),(604,633901773527669426946464071725),(605,77379443782593024921575520),(609,15385147554160458309652),(612,1603406818917769252),(615,75566460940097947514347730),(617,120960776331477),(620,4612231010613927043117),(621,140754468806885),(624,1157561451730042976),(625,16980582628),(631,15302361133),(632,131407277252710),(636,1071984269831225446),(637,9187550529676975063142),(638,1044959371652808806),(639,1071980969417031782),(640,132506789388390),(641,136904835899494),(642,128108474212454),(644,132506789159014),(645,136904835670118),(650,1080992018976014439),(651,1117020815994978407),(654,15495773987504701005869),(658,945881095376780154737839562781),(661,131403116503085),(662,140754468872345),(664,554009282002870310),(666,13909408037062270689348),(684,139104127639596),(685,16980517093),(687,132507057823788),(688,140754468700379),(691,1837526928123854914),(693,8855504637150434525229),(694,9298240007368015970349),(696,1135037413527871533),(700,18777597010780121137247816918254010372),(702,13208413752811003355206),(708,13503584176538450182190),(709,74962293223230708235829350),(711,77380144848958513820860591),(712,140203907735654),(713,132507191599206),(715,140203773485158),(717,1769972933713297474),(718,1080995317913337959),(719,1144046262788374702),(720,1144045712696524903),(722,107598567364772951415431209),(727,959350843202666592),(730,11678261344),(735,124825317342716425280978979),(736,4686036011202879389741),(737,2072789),(738,132503030784103),(741,11141374105),(748,1720444882952634419),(751,2150123604822501389363800002658310),(755,2097339),(756,56494339996462971774709678143241764868),(758,572025880273715260),(776,1711436585059000412),(779,1080980467190988896),(783,124834135071054884078067732),(791,77380144776890471200989280),(792,72844274606351017906864224),(793,16174792881),(800,8855464092652247294036),(801,136904835670204),(803,999917329072070758),(811,1751958535203815490),(814,4259615215970149929737662445656066197924478982),(815,1477220814650114065),(819,77379443800615123703898208),(826,1062975420436652134),(832,141304358903904),(834,17249067104),(835,77380144844453266335596646),(838,141304224686176),(840,17249050720),(843,17249017952),(844,17248952416),(846,973128469445673671771711619108),(847,1769950939722072068),(848,1787965338231554052),(849,1328587180855132166),(850,4605269960899894192796785007406351595700535300),(851,262470491963644309505084358662),(852,1842008533760000004),(853,500916747894234213338466006974054342574086),(854,20771662138204163540961468759979401222),(855,1540247),(856,140204444393625),(859,3547417),(860,15385147562955544797213),(863,3350797),(865,1058450378654703660),(867,32040260867454665727688710),(868,13903864545800483934175238),(869,2324550987356571828230),(870,102815075868716),(871,139104395952168),(872,77380587624851230698700844),(873,3350807),(875,11879563308),(876,1153025970829320343),(877,3186971),(878,968378386107072556),(880,3547421),(881,3726688208735562678276),(882,314473344338470497141618565179),(883,3350817),(884,124826092376219787239112746),(885,3481929),(887,1010273924621969207202721513538),(892,3547433),(893,3219755),(894,262463237744553761434945765380),(896,3350827),(897,8781668110262699606118),(898,309521886043610277204814233612),(899,3547437),(900,1876012),(904,3383611),(907,3350847),(909,3187055),(911,140750106132524),(913,17613974854745491238333836469593194500),(915,1343532),(918,37783433413511578642776093),(919,3449161),(920,881443836668892269340048539652),(921,3514697),(922,37783433354953238615048212),(923,224496974553724874300888997703458408766718074733953028),(924,120406859235476),(925,32039854976030798694629380),(927,3481969),(928,15053106174029839482925),(929,3514711),(930,34155881083312061513310249),(932,2761029),(933,277330608654923735874344075280),(937,3449173),(939,37782916742528135302717465),(941,3383639),(943,1393934065102628239501694128520255545387679750),(947,1130522268021588116),(949,38388006967746290587754541),(953,968384432481484953),(955,3514721),(960,3449189),(961,14056981990751726837801),(964,1139540462862303328),(967,4538362960727823925270),(968,990910679573102745),(970,309521885785527021148983107625),(971,130306423800013),(972,995414827412619360),(973,72845197015620544632070284),(975,38388006967746293205008422),(976,533626229108552894575460383807830130671622),(982,132503903281305),(983,1058449279075696684),(984,114856365416425639494778925),(986,1711436583582261277),(987,1130524467246309524),(992,118210989703264),(996,8560320698774942449828),(997,3763523139640452431888),(999,25569468534),(1000,13577312600538829135913),(1005,3383679),(1015,37783433305408145155653652),(1017,1085478021920243808),(1022,10738671752),(1028,139103993241696),(1033,37178453904783913989587012),(1036,1085471975613513824),(1038,9150274177280468762696),(1044,12987070831176628543513),(1052,37783396506503284814880809),(1054,1761467),(1059,1153060608600219836),(1063,309516143387856812470385877033),(1064,990910679572709445),(1074,13577312604388260683793),(1075,140754468823084),(1076,16980090924),(1077,972895730502148192),(1079,1744940),(1082,314474552637028745773414981673),(1083,187),(1084,2341916595716194252622125408433896275243696752938277126150),(1085,12685107244),(1086,16174686252),(1087,1004422578033582177),(1088,2576145827663652890332513010057222),(1089,14429659232),(1090,136903761911904),(1091,16174686366),(1096,12986944723789992402969),(1097,16980410413),(1098,12483231802),(1104,132503903084640),(1106,1212460),(1111,1153058407294222432),(1112,1080932087806828629),(1115,554009281868636196),(1117,15302074413),(1122,8154447287659701805158),(1125,2576175538829538377199035049386021),(1126,1564816),(1128,954847241964257324),(1129,9445854494003203088487),(1130,10268835942),(1132,37783433354947741056475161),(1134,1080994217999425581),(1135,9932472348),(1137,38388006967745193089605705),(1138,140750105608236),(1149,140204444393673),(1155,139098422452248),(1156,1761383),(1158,125908377215072),(1160,13577366650331427348521),(1166,116556353404953),(1175,12986944727088997072925),(1176,12987016787980898795549),(1177,14020088513050138386517),(1179,1697925786243924028),(1180,37783101322564359835459613),(1182,140754468946156),(1184,35666780080896418228256788),(1185,3416405),(1186,37782916742528134296084505),(1187,3481957),(1188,562999986905120788),(1190,1360021),(1191,114852638899389978756218925),(1192,3383655),(1194,3416445),(1195,1157563659411161200),(1196,38388006895679900322340889),(1198,136903425654868),(1199,14429831312),(1200,14020088508101597437981),(1201,9932587036),(1202,120960776315028),(1203,1053963823471042656),(1204,67963434229319911684928610500725776390),(1205,999917878962200774),(1206,12987079838376689066064),(1208,1745053),(1210,38388006967746290453422121),(1211,16779067605),(1212,12987079838376689066016),(1213,1425552),(1214,8892402624498562048102),(1216,3449209),(1218,1603340847750127651),(1219,1556635),(1221,2072724),(1222,1556633),(1223,1253439),(1224,1157562006854664264),(1225,1745084),(1228,3121521),(1229,299617156988159729041108475940),(1234,13577312605488040747049),(1237,1153058408100339814),(1240,61146779985817524696903957444972232710),(1242,140754200223957),(1243,3137889),(1248,1228903),(1251,14295449750),(1252,17114521753),(1257,34155881083312061513179161),(1258,1540249),(1259,12544222866020157857812),(1263,136902687793254),(1264,1135009364772757533),(1266,3416421),(1267,4685981958111746170921),(1269,137451571470506),(1270,88520954921062),(1276,1603338098971279396),(1280,118761551593620),(1281,14020097521898190503981),(1283,27918278774),(1288,17114063001),(1295,14093884496543493054526),(1297,8191322758109136601190),(1301,107599010176715359255232548),(1303,1711437685778645052),(1306,1603340847884836900),(1308,968389382095708262),(1309,131403519107230),(1310,1139541012483276900),(1311,13577312605488510509097),(1313,4686017986908295716937),(1314,140754468946140),(1316,118211795427476),(1318,4228177943),(1319,1085496718383431782),(1327,1532068),(1328,137451571470490),(1335,14429765785),(1340,13208620922791908884550),(1344,140754200223897),(1345,14429962393),(1355,1761446),(1356,2072729),(1357,12987016787981905764384),(1358,16980582632),(1359,1085497267937640550),(1368,108211478892378172974243878),(1373,14295728281),(1377,14020088513050473963580),(1379,4612194980717128228937),(1381,37783101313557162728325168),(1382,37783433377477283730128944),(1385,1715922041267961876),(1386,309521886043754412736338427924),(1389,1531291499445788692),(1393,1556629),(1396,37782916814591226898964516),(1397,4612235524109293551676),(1403,14020097521897922068509),(1407,12618523297206093144134),(1409,25233924183),(1410,14093884498194169839678),(1416,13577312604388260913200),(1417,1080989263283986477),(1421,77380144830936419401334960),(1423,14020088499304699232315),(1426,8560284664479895593158),(1427,995415928669397190),(1431,9298154428528259072029),(1433,77380144830936419401277585),(1435,1711437685778513980),(1439,58492968690803916469930165103328043077),(1441,2576128491667288936085706539925510),(1442,25233924199),(1443,9445818464106203160752),(1444,4612235524110300315740),(1446,972865490845376660),(1449,1867924),(1454,1761470),(1456,1697916439925129252),(1461,13208400242012121243686),(1462,13208440776058035019814),(1465,99136086609449551411879961),(1466,1121518367436087494),(1469,13577375657532494487600),(1472,1867989),(1474,2576128492272046993798200480104454),(1477,139104127590618),(1482,140754200207456),(1483,3763460089245669244944),(1485,136903627710566),(1486,1052319159539228630753718378544),(1489,11678310503),(1490,279807697917586540832881877017),(1494,1080992568060772464),(1496,118761685852262),(1497,136904567349449),(1501,14093884482798926413883),(1502,12544222866021097381913),(1503,13134536697925339521029),(1504,13134568224772871004201),(1505,1535786853340037156),(1508,37783433354946640403996697),(1512,1711436585461309485),(1515,136353804116071),(1520,1603343596932341796),(1522,14094172729670101811310),(1523,128657491853352),(1525,157),(1527,14093884494345543311407),(1529,138551082582044),(1531,14093884494344469569567),(1532,140750106263696),(1533,17114833084),(1534,186922681524244),(1537,195720318328899),(1540,66498742336049359281422377),(1543,7140121263267862055136559135653904),(1544,139104932896870),(1545,66498742336049359281397801),(1546,12618117933655130808342),(1550,1085497817693896828),(1552,2089110),(1553,2089126),(1557,1134990677303566377),(1558,140754602655904),(1559,14020088513050473832525),(1561,1603340297994346537),(1562,37783433377478385120804912),(1565,12683935772),(1567,905319193217540233),(1570,83571004858392),(1571,6004321182253373743882272401276936),(1572,206718387560472),(1573,83573017853976),(1584,124826276785104381853261853),(1586,16779067611),(1588,15533005246173794705476),(1591,56824125757404533544984661),(1592,114861087508179586625798212),(1594,871547570758171727247049990169),(1597,37783433354953238614933524),(1601,37783433377461889225039913),(1603,107606942218116410311876681),(1605,13134644785966536302633),(1610,14093884496544365551703),(1611,309521886228262385869476298788),(1612,37783433323428589301243945),(1614,9150670558377631498360),(1615,38388006967750141965467696),(1616,1711436585058664493),(1621,1130522268021661844),(1627,136904768676053),(1628,14094316844858378993726),(1637,31133566511757491043901476),(1641,12101528030949210136584),(1644,12618104422856248696902),(1645,140753663131744),(1652,37783433413511579448082461),(1654,17114800344),(1657,1607853793696514108),(1659,563016481123360860),(1665,118757994471574),(1674,15385147566806989971476),(1675,777463219196379063835288641562),(1677,12544348967910376710164),(1679,7969894247739199504528),(1684,38388006967746293205270566),(1686,9445818464106740031689),(1688,13134644792563942072356),(1692,1157562007794090070),(1693,1531292598890307604),(1694,141303955292272),(1696,37783433251362199170162713),(1702,4686036006804967432240),(1703,1661896990164615260),(1704,990909030104334487),(1705,120960574849175),(1706,37783433377474536360345636),(1709,309521885785499995703800725549),(1710,309519165960682791220285775897),(1711,309521886043731894736724926489),(1714,14899929286),(1718,4685981958111478079561),(1727,1532070),(1728,900824939506114708),(1729,37782916774054981961932820),(1732,37782916751536983824900121),(1736,1117021365079736440),(1737,11678261401),(1746,28253823094),(1747,309521885785355860172880551948),(1749,37783433413511580186583125),(1752,1153060609606656188),(1753,136903761911961),(1754,13134644792563807584292),(1756,9298276037813899034733),(1757,38388006967746293205008432),(1758,107599010140682712871411717),(1760,136904768659655),(1761,1135011018268049436),(1763,23958855798),(1764,64685353340895792359505960),(1766,1540199),(1767,544994935452770340),(1770,1715930838434611236),(1777,27649843318),(1779,1540295950055694343),(1786,4612235524110300184636),(1788,1253479),(1789,13134644787066249257001),(1794,77682671442755204014456934),(1795,1026939476592099481),(1801,13134545706773861965860),(1804,77380587633865579531042981),(1805,14093884494344469831742),(1809,972894628239057046),(1813,1139548161390248124),(1814,12987016787981436035104),(1815,12544348967910376710169),(1821,136349442048028),(1823,633898146455026643036596387936),(1828,4686022500404802936894),(1830,1139543212782600410),(1836,1134990127547465752),(1837,136352193511448),(1839,529884280681270071676941967384),(1846,14020097521898996146236),(1848,125908578640073),(1851,140750105223201),(1857,703179261901438377002587602964),(1863,1121522214451314790),(1872,77380144857964063338397841),(1873,14020088508101261893661),(1876,120960709206169),(1881,8560307181378184986726),(1884,137454323122278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446780 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1854063822719d1 0x8cc424824910c2 0x566076803f0be2 0x216454f81f912c9) (w 0x25541c68a030a5e 0x17fc6fa87bd0816 0x31c0018853044e 0x9244308615048a)) (q (w 0x17c400082331092 0xb820cdc0ed007e 0x21541648a4307da 0x328432b871d09a6) (w 0x1ef43e289550e66 0x17fc20584170856 0x1a640cd85c115d6 0x89c425884d02b2))) (q (q (w 0x914063800310a6 0x212412488610c2a 0xfc2f880010466 0x26417340ed81da) (w 0x914001885302b3 0x400188531ce2 0x2352076c0ed0003 0x3574403419b81ee)) (q (w 0x151410889c9035f 0x17c42fa803f10aa 0x2604000884d0bfe 0x3b442e8bd10fa6) (w 0x8cc43088490c2a 0x89c0638249048a 0x19fc0d78b948003 0x13442e803f0d62)))) (q (q (q (w 0x6be34b8b9481db 0x194c00a88071aba 0xc429822701da 0x21842a2824700e2) (w 0x6c026885d0492 0x1a8a076c00110be 0x70c0e081e504ba 0x1e7c6dd815b0ed6)) (q (w 0xb5c17a88591aaa 0x2f430a87eb073a 0x21620adc04d10ba 0x2ecc1b989610482) (w 0xfc0ad8855035a 0x3b4426811911f6 0x218403888950c2a 0x89c12482470466))) (q (q (w 0x217400d800310a6 0x6000885f009a 0x218442c811b1c55 0x217429785450a82) (w 0x44c94003809a 0x2ecc63a884c81db 0x21543bb815b835a 0x183c31f88d90fae)) (q (w 0x1c44308429045e 0x7f40b28beb01c6 0x6c001804d10ba 0x201c07688530002) (w 0x2152071c653002a 0x2fac03888d902b6 0x201c000800302ca 0x1ddc30d8653002a))))) (q (q (q (q (w 0x13442e8bd10fae 0x6c2fe80e3112a 0x40fe80ed10a6 0x56e00081fc81c7) (w 0x6a0e1c11b1c31 0x18120f2c15b02ca 0x1a2c0ad81e50386 0x38e00080e310c2)) (q (w 0x357c03881471859 0x6b41ef8855100e 0x18541158ced0cfe 0x6c444a80ed10a6) (w 0xc2fe80e3007e 0x7fa0a3c0010036 0x39dc588415b8002 0x2154111884d1536))) (q (q (w 0x106c0ad80850fde 0x1f5c39f8777028e 0x13442e84630faa 0x3b4429867f0006) (w 0x225430a801b0456 0x4071803f0362 0x2fec43040038bfa 0x4071803f0006)) (q (w 0x38e1158b1e8007 0x2172050c0a100e1 0xc420a3c85f009a 0x56e7268249067a) (w 0x85468b81830bbd 0x12b429c84c48363 0x16d424c858e8387 0x154c311893c83cb)))) (q (q (q (w 0x56e346815b03fb 0x264a189e50011 0x8241058171022d 0x61c0c5873a822f) (w 0x1a342178a44830f 0x199a0adc15b0c4a 0x164c2e4418b88d6 0x63406b801c8423)) (q (w 0xa3a00ec215042e 0x10b44b342158466 0x64611981908443 0x14b20cdc3d70335) (w 0x1a3c02b42418d1e 0x9c4628b3280af 0xf0c1d582f7094e 0xd843f9869905a2))) (q (q (w 0x20c0558c4a804f 0x1c212ec37d0586 0x2b4066425f92e2 0x28f460e8924815b) (w 0x99e1158894819b 0x82a13dc8bb10dd 0x126a143c26d0242 0x1a6466d42ad8d32)) (q (w 0xb8634b88ae8577 0x1742175c2c30e71 0xbb6466827d06ce 0x342162c6990589) (w 0x1c2012c0250296 0xf740124105820a 0x35344658a34804b 0x52e73687d30f02)))))) (q (q (q (q (q (w 0x18541158d5b117d 0x8ac6fa42f78836 0xb3c0f8811d111e 0x183c34c88eb0be2) (w 0x21620f8c15b122e 0x2240a14305841e 0xc1440d41438c1e 0x2e206800a863b)) (q (w 0x17d401f89c911f1 0x1f4c6d283218be2 0x23ac33f80e3122a 0x30846118abb0db2) (w 0x38e137813b122e 0x19fc48a83211be9 0x24e44894325922e 0x364c14981d9110e))) (q (q (w 0xc940bc857303aa 0x38c12380710846 0x4ec48b86150456 0x9bc61189c91422) (w 0x11c401f40e3807e 0x5e6340803e8277 0x23c2123c277007d 0xc2418342778036)) (q (w 0x22409780f4860f 0xcb63488560864b 0xcce10486d90415 0xce6454804d114d) (w 0xcf6410804d103d 0x1ffa1aac46d007d 0x22f21adc801009a 0x1e421b8c8bf009a)))) (q (q (q (w 0x2434381437d87a6 0x1ac400a4397896a 0xeae4348dc2802b 0x3321d7c04d1939) (w 0x10bc19640cd897a 0xece00d8e3a865b 0x12ea1dbc5010d0d 0xf7443543bb87ba)) (q (w 0xf2e30786588793 0x73a1e6c3dd0961 0xa5c15841cf8a06 0xac61248390852f) (w 0xc92162c3930589 0x17ec06c4325883a 0xe4634c848a81b3 0x234a176c28105d9))) (q (q (w 0x1341f44393809a 0xf7e2fb86e487b3 0x42208ec41b0239 0x379c16641098b72) (w 0xf8608587a0859b 0x14a132cbfd04c9 0x4f4141405392aa 0x6c611481b0827b)) (q (w 0xfa141c621007d 0x18a401f43e98c5a 0xfbe315803e87db 0xfa1f8c67f007d) (w 0x198c01f440d8cf2 0x1096341803e882b 0xfa217c669007d 0x165401f443b8b22))))) (q (q (q (q (w 0x9be137803e889b 0xfa231c477007d 0x9cc01f427184e2 0x11ae2cb803e84e7) (w 0xfa236c685007d 0x19c401f447188ea 0x11de336803e88eb 0xfa240c66f007d)) (q (w 0x194c23e403f8cd6 0x1216329859e88fb 0x11ea244c6530b41 0x194c23f447b8ca6) (w 0x37e06f807088ff 0x1c206ec0dd00e1 0x26c03840e181c2 0x25604a80708137))) (q (q (w 0x1c20a0c14100e1 0x3ec0384145828a 0xe601c807081f7 0x1c209cc13900e1) (w 0x10fc03844318862 0x11062208070887f 0x1c2080c10100e1 0x3f403841038206)) (q (w 0x39607380e480e3 0x1122021c0e70085 0x39c0a840fd81ce 0x54604d80ca81cf) (w 0xbee01f82fb0901 0x11d2224c0df0f5d 0x48423d448b8ae6 0xe6a1dac3b5091b)))) (q (q (q (w 0x11da1cdc2ef0486 0xb2416f4499848e 0x111e28484468937 0x12c604a80390209) (w 0x78c5f7800b0d55 0x12de2f88bf70a82 0x2b225dc5091d41 0xc8a056c8ff0782)) (q (w 0x153421080330546 0x8e424686468647 0x108634783008473 0x11da108c1ed0421) (w 0x99c494448d84de 0xfbc1f6831084cf 0xcf43078d5e89bb 0x8b426fc92911fe))) (q (q (w 0x1342d18929112a 0xf3404d8d8089cb 0x415d43cd8246 0x148c4bb44e7841e) (w 0x31c15d44e98a42 0xc442748b2f09e7 0x1202197c32f02b6 0x1e410044e984de)) (q (w 0x13462f7820b09a2 0x9f41b384890b9d 0x12d426688cd04d6 0x15c427485ef09a2) (w 0x56c34c82bb048a 0xfe41fd83f7061e 0xf34443432f865e 0x31c178829503da))))))) (q (q (q (q (q (q (w 0xf1450342f1829a 0xfe63e78b36879b 0x11f2029c053140d 0xd9c07281150126) (w 0x9bc466826d04c6 0x2cbc1e9814d0d32 0xfdc23e806b01f6 0x23341368367022a)) (q (w 0xc040a6815b04de 0x388c597406b8d32 0x53408a83f70242 0x123c22684748127) (w 0x1a6413782931032 0x133649b85fe81f7 0xc42268c60f1691 0x1fe0bc84dd00fe))) (q (q (w 0x9c6139827100b1 0x13d612580c70529 0x217a27bc2450575 0xe8c2d74507809a) (w 0x2cbc58d8373013e 0x24c1fb847d110e 0x5341ee82f1022a 0x24e1b0869902b6)) (q (w 0x208a1d1c13b007d 0x56c026892909ce 0x13c453781088a1b 0x1ac1768b470a2e) (w 0x1341d48887038a 0x4260a68699065e 0x186c2f1854d0361 0x131c61984cb04b2)))) (q (q (q (w 0x1c444a381c501f6 0x1d5402d804f03e6 0x332c1c188d50e9e 0x23cc48082a506da) (w 0x230408483d3078e 0x12f445588030816 0x225c17882bb02be 0x143434c8861059e)) (q (w 0x11f407d436d82b6 0x5fa07dc3f7110e 0x23cc0428017066a 0x32c067816703b2) (w 0x4842e583811c46 0x45448080fb0246 0xdb41b083dd0792 0x21840af850d029a))) (q (q (w 0x32e34c815b0816 0x17341fb847d085d 0x1402067c32f022a 0xbb42e683090912) (w 0x221c1b3806b04de 0x347c0848a8303a6 0xc040588a6f0752 0x1ae0a68699065e)) (q (w 0x8e207dc0df0201 0x4261de8337118a 0x17d41378a831201 0x9bc4c641218be2) (w 0x1a7c233844e8247 0x16c12c865b03ee 0x200c05b88d50416 0x1f6c14487111156))))) (q (q (q (q (w 0x39404140b78c36 0x2441bd808384ba 0x9641368e49096a 0x186c05b89011506) (w 0x8cc0638897001a 0x48c05580b9044e 0x1ef44f285a5122e 0x218409085ff0f76)) (q (w 0x19446a400d93aa 0x27b404d80c9020a 0xeac38f8151092a 0x11b414940b793da) (w 0x109423b412184de 0x263c18641518876 0xa2616180e484bb 0x27c524825d1201))) (q (q (w 0xa4a12ec0151252 0xb4a161c1f3084a 0x11da19ac4f90746 0x4ec24043378876) (w 0xc8e1a4832286db 0x5421a4c09b03f5 0x21e21c1c27109ba 0x1f6c3e287770216)) (q (w 0x1a6408a43a38f76 0x14ac10443a9829a 0x10be0b281fa8757 0x181a07ec8dd01f9) (w 0x2f42d6857b07e2 0x2741f844c787aa 0x38bc47c82231736 0x46440d84c711d6)))) (q (q (q (w 0x1d4c39f81cd1172 0x1fec4b087d30faa 0x21640f18b131146 0x245c02689130036) (w 0x2ec47c422389c6 0x22e408c8b9b1036 0x1d4c39f8777039a 0x1f4c3ea87d70eb6)) (q (w 0x183c04e89330f9a 0x2c4c48988a30ff6 0x245c42c804d0036 0xb7413c409d89c6) (w 0xd3c3d484971a2a 0x2ee20d801b039a 0x181405d86431171 0x2c4c475809d07e2))) (q (q (w 0x134489801b10b2 0x88c06384e3122e 0x27611180c71326 0x31c44786151abd) (w 0x6b447c82270466 0xd5c40d8b9511d6 0x245c026801b1626 0x13bc04e869709c6)) (q (w 0xc1448a409d8036 0x1b5c5fc40bb813a 0x4e638f8139028a 0x223a0a2c26f0665) (w 0x114c245422384c6 0xc1605081fe84f3 0xc7604e831d1229 0x25ea245c26f15c5)))))) (q (q (q (q (q (w 0x31c14581ef03d6 0x103c22b83a283d7 0x11c40e2440f8c1e 0x228222bc42508ea) (w 0x9cc443449784de 0x31c0a0828f052a 0x38c1224295884a 0x1094167888f051a)) (q (w 0x9bc05d881b092e 0x131c071887c898f 0x1094167888f092e 0x2452071c0bb1036) (w 0x23e224bc09d1606 0x1f4c4c084971506 0x131e05d881b15ee 0x143605d87ad1035))) (q (q (w 0x23e422d804b092d 0x4940a084231506 0x14341c080e30516 0x3da025c0bb1036) (w 0x131c06340f787ae 0x14341c0804b044e 0x12e07180bb1036 0x102c08e8ea911d5)) (q (w 0xc841868df511f2 0x38c30780bb1036 0x12c12c809d122a 0x49606389d4823b) (w 0x88c1a8822d0239 0x33c253411d8096 0x7c61e981f0819f 0x33c25381a300d5)))) (q (q (q (w 0x9b413e836703e2 0x27448a8301119a 0x53434c804b01c6 0x12e05d881b023a) (w 0x2d32035c06d0051 0x1940388105092a 0x17fa032c14d119a 0x260405d881b0642)) (q (w 0x8cc4478bd10fa6 0x12c489809d122a 0x206c04881ff048a 0x2a6448b404b8176) (w 0x9240a2404b8096 0x276206814480e3 0x12c18e40bb8492 0x38e34781348097))) (q (q (w 0x120208ec35509d1 0x15cc246413584e2 0x88e138847683e3 0x1424223832f1c7d) (w 0xca41c1431d86c2 0xc8621285090976 0xaac30986150461 0x279463886370c22)) (q (w 0xfa424c423192aa 0x2554118863e8653 0xd4603988228463 0x1b1a223c00310bd) (w 0x120661984cb130a 0x8402280610365 0x8634f86bb0f3a 0x1162fa853d00a5))))) (q (q (q (q (w 0x152c15288131ab5 0x91c1d5822480c3 0xea0d9c3e90652 0x15645f342259176) (w 0x125e0008aba8757 0x174c2eb8ad30c6d 0x14f4214808900a6 0xe1c2ee80608933)) (q (w 0x1332030c429045e 0x8bc4a284290bae 0x12ee61d8348870f 0x131e00d803b1041) (w 0x11b4274c0c70289 0x144e2368b948a1b 0x93c71785db1785 0x186030880f116a))) (q (q (w 0xf6c030815306a1 0x57c30386050a82 0xc1ab81ad008e 0x12c026801b0082) (w 0x8521edc50d08da 0x2440124215848e 0x132c15288bf11aa 0x18f41bc87d30f02)) (q (w 0x53410a88950c2a 0x20840af854b045e 0x10a4236804b098e 0x145e1228144842b) (w 0x1244af451b88da 0x23fc0b8813b0786 0x225430a824f06f2 0x22fc13785e70412)))) (q (q (q (w 0x57c2a5822f0712 0x10a410a80890a36 0xf6c42f892911e2 0x856286846d0096) (w 0xf4c1f682210f6d 0xfa410f4221813e 0xfa44bb421f8466 0xe2621b8d90849f)) (q (w 0x85610a81590a35 0x11da195c4370655 0x172a1edc3ed08d6 0x31c14743e99746) (w 0x11ae137814d08da 0xc464b800f0041 0x5fc14e84ad095e 0x6dc3828d550082))) (q (q (w 0x824306822102ce 0x1ea42d68573091a 0x11b40f186b90de6 0x86117815f0a96) (w 0x1b4243809f0b5d 0x71c0578059038a 0x8414982090416 0x11b4025826f08d6)) (q (w 0x860a6851b042a 0x115c23885bd0945 0x414740af838a 0x11b40a6802104de) (w 0x51411388388043 0x844038c4508da 0x8628d82150096 0x23cc60a83850eb9)))))))) (q (q (q (q (q (q (q (w 0x3442058085013e 0x3446041c5894e 0x8861e983dd11e6 0x88408a84530389) (w 0x28c02c807500da 0x2a0c10581c71202 0x168c2a0833b0412 0x9bc0a6829310c2)) (q (w 0x32c057406d88da 0x9bc149806d124a 0x146c0108351029a 0x8610a846d0096) (w 0x86010820f0429 0x84036c0010289 0x83c430402188da 0xa3409f8a3a815f))) (q (q (w 0xa9417e41c5851e 0x33a10ac0890852 0x147c2b540cf86ce 0x11da110c64b1b62) (w 0x9bc141846d038a 0x8601082490042 0x15cc21d89a5008d 0x16461f8076838b)) (q (w 0xa7624b8806851b 0x25f217ec73f0fa1 0x2a040da43858876 0x19320dac477007e) (w 0x3f66d8864b01fa 0x3ba1d5c3ad0755 0x108c26640ef8556 0x86a1d6c54b045e)))) (q (q (q (w 0x162075c1a101d6 0x9bc6c982c307d2 0x121a161c44d0343 0xa5406389231576) (w 0x108c42743e98232 0x109418042298452 0x11e2180c85d0002 0x115e23a805507de)) (q (w 0x68c0d082c308ee 0x37ea235c42504de 0x152c117842319e6 0x2ec235892508e3) (w 0x8402583e90602 0x3f407b82228603 0x88e04d842e81ef 0x1f4c4b083e9818e))) (q (q (w 0x2ec4948d310f02 0x464010885f02be 0x373a235c04b0602 0x41a4c34902aa) (w 0x1034141822101ee 0x11ac02585410b46 0x3de00080210602 0x21841d680010445)) (q (w 0x11ac2f9804b01ee 0xc0423581a70042 0x152c6e740f78096 0x13411081b48447) (w 0x10341418a450042 0xeb41a441b58492 0x17cc43080010a96 0x2ec010804b088e))))) (q (q (q (q (w 0xd261f883928603 0xa5416782291129 0x1eac0e68923084a 0x22fc4948dfb0f02) (w 0x11dc54184568727 0x109413781a10586 0xe4c0d38223124a 0x2ec180815f0692)) (q (w 0x3de025802101ee 0x14520d0c0890bd1 0x248c302860707aa 0xc0621284e88587) (w 0xc0411483fd1129 0x1342128929088e 0x8a605d80210096 0x2582161c2c3008d))) (q (q (w 0xf5402043498f06 0x1814303851502a6 0x13a41a488231252 0x2ec11484470586) (w 0xb0e025802101ee 0x225412380c5043d 0x37ec3c087d317a2 0xb0c1f889291246)) (q (w 0x2ec0258229088e 0x87e1d68860818b 0x8a62f9842509d2 0x10d4029c41b00a5) (w 0x15042f9886109b2 0x12c05d822910ba 0x8410f8021018a 0x3142f9804b0176)))) (q (q (q (w 0x88c0d38924843f 0x30aa0d3c15f0602 0x31410f81a708e2 0x8402580f70176) (w 0xe0c6558336818b 0xf5c44381f304e6 0x3de21d84250642 0x13ba0d3c26f16b9)) (q (w 0x6d4491421f8002 0x24920dac0c500ae 0x3362111c929009a 0x23fc0c182c7012e) (w 0x14241c2821b09f2 0x64c17b82ab0662 0x1d74574843b009a 0x1d4c3e6871101b6))) (q (q (w 0x30cc3ec870703c2 0x12a40af84cb130a 0x1f4c3c08bc10baa 0x8bc21186150c7a) (w 0x43c15c40978a96 0x60c3b383c111fe 0xcc412c821b02a2 0x22fc19182a90362)) (q (w 0x25c478809f01ee 0x132c2ea85e1053e 0x78461989851782 0x1f5438887070f02) (w 0x18f43e687d90fa6 0x36c57486150eba 0xb3c1178423112a 0x840268425052a)))))) (q (q (q (q (q (w 0x152c10f815f018a 0x5402340978096 0x6d411180971246 0x11e204bc35b0672) (w 0x9cc303895d077e 0xfc46e89231162 0x92402b822108ee 0x88c2068283127a)) (q (w 0x1b8a07bc0c50042 0x3cc089803307ea 0x60c1ae80d5042e 0x178404380eb0d42) (w 0x7844c28bc10ebe 0x1c4437087070f02 0x2ba43e687d90fa6 0xc04211812f0c7a))) (q (q (w 0xca444a82670c2a 0x8402684250876 0xce410f815f018a 0x18d404b833d06b6) (w 0x3ae02580f70a96 0x1f4c49787810901 0x4bc06d863f0ee2 0x23f4274822f0846)) (q (w 0xfc44d589b506e2 0x152c0758923008e 0x25c19e80f70c6a 0x57c062802106b6) (w 0x30aa04bc04b043e 0x31402b80db8246 0x2ec49240eb843e 0x28aa075c09701d6)))) (q (q (q (w 0x108c3d887d30f02 0x10ec19484e9045e 0x87c0af80c5084a 0x25c075804b0a96) (w 0x33dc3ca40f38042 0x57c45b822f0846 0x121c12f80f78a96 0x8404b80eb01e6)) (q (w 0x24a204bc04b043e 0x13a4075c3f1081a 0xa0c12480fc81e7 0x3f604b85a30042) (w 0x208c0dac1530c09 0x22ec02080fd1252 0x21fa079c0f301d6 0x13c423b847507de))) (q (q (w 0x26d4137820b0412 0x3cc03889290c0a 0x3ce062802101d6 0xd42c4871b0d79) (w 0x1e040ce8dbd0306 0x1f643e984ad0e0e 0x18545e881b71b4e 0xd3419488950456)) (q (w 0x244443289a5038a 0x10420d83c50f52 0x78c2a0815f018a 0x3cc0258635043e) (w 0x10ba01ac0970042 0xd41f880fd9c76 0xd60638305018e 0x85c1fa845904c1))))) (q (q (q (q (w 0x166c38b818f01ae 0x16243ce87a50df6 0x26140df85db0bc2 0x67460184c517c2) (w 0x1c443838781134a 0x1f643e987a9069a 0x1ae45748acb0f9a 0xd4117842312c2)) (q (w 0x57c062802101e6 0x25c0f1804b0a82 0x2ec06d4035843e 0x14a05dc035043e) (w 0x15041f48815188a 0x8404b80bb041e 0xc1410f80350096 0xd405d80f7018e))) (q (q (w 0x86010804b043e 0xbea01acc3b0271 0xa940b0405387ee 0x8424588a4812f) (w 0x2ee4ae88f08043 0x31620c854d01dd 0x12c6308bbf0e75 0xc5440e40d78042)) (q (w 0x36e010804b10ea 0xdc4056845b167d 0x36c478809f0336 0xde426585d50bc2) (w 0x1ddc42f815f1932 0x1f4c3eb875b0f02 0x8bc211863b0f9a 0x904111854b0c1e)))) (q (q (q (w 0x84025804d024a 0x257431a88b0815b 0x2b44918015008e 0x36e4498222815b) (w 0x3be063804d01f9 0x152c4a285e11915 0x8bc50187d30f02 0x113a079c04b0042)) (q (w 0x1d7c043869f03b6 0x1f6c38889850a4a 0x7843e987810f9a 0x1f64383854b02be) (w 0x12c010822f1406 0x4e6213889481ef 0x141c07988f101ee 0xce402680db01de))) (q (q (w 0x3be056833d06b6 0x34f402080a11315 0x3ce49182231162 0x3cc31a8305008d) (w 0x88a079c0ef018e 0x3de077892309c6 0x261426584110d8d 0x1e043bb83710386)) (q (w 0xde43e987d7017a 0x8bc211804715ee 0x3dc31a854b0c1e 0x21740af80f3025e) (w 0x2b419e80ef1246 0x2b6010804b06b6 0x3be04d80a11029 0x10742ff80090f79))))))) (q (q (q (q (q (q (w 0xdac51c89008013 0xe8c35284b308b6 0x30cc39886e301ae 0x250c4f280c50326) (w 0x1eec3de88c118c2 0x57c2ff861b0012 0x444b88031156 0x17c402582330492)) (q (w 0x35e20e80ad0042 0xe8c1f386190e95 0x68c480845b12da 0x279406287771866) (w 0x17fc46087bd0f8a 0x200c45588610012 0x17c402580d70842 0x19c20e80ad0042))) (q (q (w 0x10741fc40098896 0x2411780210be2 0x2ba004c0ad00ce 0x13bc05680090492) (w 0x35c117814281af 0x19c01080ad0012 0x35e14e88528013 0x2794205885113f1)) (q (w 0x1ef42a683d70746 0x17fc6e788c10b02 0x240422d844505fe 0x225c04f861b1492) (w 0x92440188ab11e6 0x2401085f10466 0x3ce025815f015a 0x3cc2108abb11e5)))) (q (q (q (w 0x8cc44b40f38012 0x23cc04f825d03fe 0x112c06b80f300ae 0x23ca02bc0090042) (w 0x7f206bc0410d1e 0x110c5f340f38d1e 0x1b3c21980f30d9e 0x15c06b820f10c2)) (q (w 0x1702004c009015a 0x19c0048057845e 0x2601080ad0096 0x2424385c31249) (w 0xeb40334009815a 0x12c05685f10012 0x18bc68f40098042 0x56c4808e59078e))) (q (q (w 0x371c70940ad86a2 0x230402580210be2 0x1d0c60a40f382b6 0x198410687e50146) (w 0x11bc2e6857309e2 0x964229847d0ae2 0x7cc1ce88190946 0x2b4028804f06ce)) (q (w 0xd0c0af80f311aa 0x17c402580cb10c2 0x225c30d814d01b6 0x56c34c8351059e) (w 0xdf2056c0210012 0xcac06583430582 0x53405680d707a6 0x2434c804b06a2))))) (q (q (q (q (w 0x2b606d800909ce 0x2eb432885eb0f2d 0x924348832d148a 0x121c49284391012) (w 0x2b600480db015a 0x17fa065c22f1071 0x235206bc2a516c2 0x22fc1ee850906ca)) (q (w 0x1e04265829f054a 0x10a44a783790fa6 0x99c010860f0a96 0x12c0af8635059e) (w 0xbc402680ad088e 0xd0a06dc0090d32 0x47c06740938126 0xb8c03583810052))) (q (q (w 0x388c068832b0126 0x36c47883d3013e 0x1340108821029a 0x82014c0090d32) (w 0x15e02580ad00ae 0xbc2035c3d31c0d 0xa4004869900ae 0x24e00484f280af)) (q (w 0x17c402b88070196 0x84056804b0052 0xb141bc81468053 0x24c117842909be) (w 0x183c025854b0c6a 0x2e40268021015a 0x129202bc0090052 0x27e34c824b0486)))) (q (q (q (w 0x11f2067c3cf09a5 0x127409f80cf06ea 0x12c1bc840b094a 0xd8434c80210c1e) (w 0x27c1178447079e 0x24026805711e2 0x10b42c5409f815a 0x1fcc156831d0656)) (q (w 0x15c47883cf013e 0x139c0048699009a 0x85202bc0090052 0x12c2a58093045e) (w 0xa401080ad0c1e 0x18f202bc05706e2 0x24e21582a31baa 0x13402b815911e1))) (q (q (w 0xa6004802909ce 0x2430b81af1245 0x185a02bc029015a 0xa4056800904be) (w 0x217402b85f10196 0x8402580ad0052 0xa644989288013 0x279c2858a9d17e5)) (q (w 0xa4223804b018e 0x94a02bc0210012 0x1504637409f8d2e 0x31c004804b0c1e) (w 0x2544b140ad8042 0x2b444e87f505b6 0x8402b804b088e 0x3f202bc25f0012)))))) (q (q (q (q (q (w 0x279c1704095818e 0x12c02b8095088e 0x121202bc0210012 0x8411081d70c46) (w 0x1bf204ac0090b46 0x26940ce81c30afe 0x78c16d8dbd130a 0x1504478885f02be)) (q (w 0x1f6438388011152 0x1f5439f87d30f02 0x12c02b822f1586 0xa4010860f0012) (w 0x15fc0188722815b 0x67461984cb063e 0xb6c4c289a51b4e 0xdfc42f815f03c6))) (q (q (w 0x1c1c3c0873f015a 0x2b0c3ec87d30faa 0x2004014860f045e 0x242a080211152) (w 0x2b602b82d90096 0x224065c08f1201 0x112c5cd80cf825e 0x142c02b841d153a)) (q (w 0x111c02589e713be 0x3fc05680210012 0x346056809f015a 0x1f4c3c08dfb088d) (w 0x12c02b822f1586 0x36e010860f0012 0x1bec2118b8507c1 0xb6c17c818f110a)))) (q (q (q (w 0x59c0bf800f002e 0x15fc14f84fb09f2 0x132c1a384a90ae6 0x26940ce84c9063e) (w 0xe7c64589851866 0x57c0f18c8303c2 0x1ddc06d850b088e 0x1c1c37c87810e7e)) (q (w 0x1f4c3ea87d70fb6 0x8bc56187cd0fb2 0x150401080d10c1e 0x2b402b804b0012) (w 0x244f3804a801f 0x2f405640578042 0x3e2238057001e 0x38ec02c80690209))) (q (q (w 0x35fc13181710516 0x104c1a98881020e 0x18dc48889a50816 0x1f4c3d5824b185e) (w 0x1e0444a8227045e 0x57c2d282db192e 0x183c563885f13ce 0x12c2a088f10052)) (q (w 0x2440088a90042 0x4e202bc00f117e 0x15c014885f05b6 0x2402588a91002) (w 0x62415c40298042 0x224c4604057830a 0x3c07f874500b3 0xa400484470096))))) (q (q (q (q (w 0x3c2e188c0815b 0x25419940bd815a 0x7c0bf816709fe 0xb4c6e684b9007a) (w 0x168c3458249136a 0x540f1815f001e 0x1f443d986f90052 0x12c2238009069e)) (q (w 0x2fdc5f787ca812b 0x22545dd805b040a 0x8246bf8259119a 0x7c5b9817f02ce) (w 0x1cbc1cf80951046 0x1eac3ed86f913ca 0x1f443d387b30f52 0x2b400a80bd069e))) (q (q (w 0x57c01480210a82 0x24025844703c6 0x1660078058802b 0x5fc0b3894d05cd) (w 0x7c2d287870df2 0xd441e880ff00b2 0x5434b83570c0e 0x111c0f1815f0052)) (q (w 0x297a00ac0090096 0x226c16d889502ca 0x12c00a800f0fe2 0x16601084470012) (w 0xd3c641822709dd 0x183c004844700b2 0x11f204ac0150042 0x225408184a301c2)))) (q (q (q (w 0x325c471822b0816 0x7d4034807500b2 0x13d4147833b0392 0x104030824b018e) (w 0x1a5c0d68357172a 0x57c00a860f012a 0x840078029088e 0x12c00485410b46)) (q (w 0xe840878b96801f 0x1cda00ac8650bc2 0x22045c2818f0252 0x1f4415786ff0afe) (w 0x132c1818a3f10ca 0x1cfc25b89851866 0x1c1c4f280c50eee 0x1ef43e287c30fb6))) (q (q (w 0x2c2ff87bb0f8e 0x8400785f10a82 0x240f1804b02be 0x287c00a84c48053) (w 0x1f6c4f2873f0afe 0x1ef43e182ff0eb6 0x116c58188b70f76 0x279c0af85f10a82)) (q (w 0x12c00780090042 0x1662bf81dc802b 0x422030c89310c1 0xef44b582390802) (w 0x240401482d10082 0x200c45588c108fe 0x1844f380151126 0x3c02585fd0b46))))))))) (q (q (q (q (q (q (q (q (w 0x17fa00ac0090042 0x66c4794029827a 0x2404028804f0052 0x224c46081a311aa) (w 0x1844f380150be2 0x12c00780090042 0xa410783508053 0x56007801500c2)) (q (w 0x2401080590095 0xd3c17e87c28053 0x1ac47940598bfe 0x266c02c83511126) (w 0xb64030815f041e 0x3c2f8804b002a 0x10200ac0090042 0x17c42fe8dab08fe))) (q (q (w 0x202a030c60f0c6a 0x37c4444069884e 0x63c37f83030826 0x404082802d033e) (w 0x102c0f1809b0046 0x20e4115822f044e 0x261460187c70e0e 0x1ef44f2831b1866)) (q (w 0x1cfc01483cd02be 0x17c410f85ff0f86 0x1504007801500c2 0x8400485a30096) (w 0x1d1c0b7805e8047 0x2054209869d0dda 0x1f1c37c89e703c6 0x279418d89851806)))) (q (q (q (w 0x24441e6815f0f7a 0x17fc3e1873f0052 0x5403085f1043e 0x168c0258541001e) (w 0x17e01180210012 0x186007820f043d 0x18440a80d700bd 0x3c2f885410046)) (q (w 0x87c0af80090042 0x1bb462340238096 0x11a414b859b000a 0x1be44f381e300b2) (w 0x15044c28c030f8e 0x279418d8db51866 0x541e6815f0f7a 0x17fc3e1873f0052))) (q (q (w 0x17c4025821f0012 0x8c1bf8021001e 0x8f41e9839a800b 0x8c1bf800500c2) (w 0x8ac4f28db5053e 0x17fc41c87bd045e 0x17c400a821f02be 0x840258009001e)) (q (w 0x140718860800b 0xed41d8400990ba 0x17fa00acb27001f 0x822011c2a50a6a) (w 0x160c0b386a703be 0x117c165857d09d6 0x1eec20783a312a2 0x36ac2ff85370a92))))) (q (q (q (q (w 0x183c2f8804b0956 0x1fac425841b0042 0x359412c8cb88053 0x2154168805996ba) (w 0x1eec1d187db08b6 0x36ac2ff85370a92 0x1fac011884d0052 0x17c4025841b1096)) (q (w 0x84004860f088e 0xa634b84e08047 0x17c412d85830795 0x18644188b480bf) (w 0x91419683ab0f11 0x1ac433823e80d7 0x1d600288610d22 0x126404ac4f710b9))) (q (q (w 0x201c03a80050096 0x8941a8820f044a 0x98c1428c0880eb 0x2f627b8486815b) (w 0x31636e814f022d 0x12c2f8853d09a1 0x2f403a84290042 0x214c03acb81000a)) (q (w 0x63410940bd9702 0x19742b380d50e02 0x7bc14582590532 0x845f7800500b6) (w 0x34c40bb8b6a81a3 0x356010804b0af6 0x8b4215841701a1 0x11940c08ae881b7)))) (q (q (q (w 0x183c02580d1003a 0x2c1402d8bef045a 0x7bc14582590532 0x7606d8021000a) (w 0x24c1a5817d1599 0xb409b80f48127 0x239c042828d08ce 0x22cc3b9802506c6)) (q (w 0x2c1406d801d0126 0x13c0f7828b04b2 0x35446a805b00a2 0x1b843c08bef130a) (w 0x1f4c38889510fb6 0x8b41c687cd0fb2 0x20540a683a51112 0x23bc320860f041e))) (q (q (w 0x914348869911e6 0x842f880050082 0x2e0403a889d0fea 0x1aa00ec04b017a) (w 0x1400e88610882 0x1425888cc805b 0x1344205801d0496 0x12c29e80210be2)) (q (w 0x140168c3b03d6 0x1404a801d0496 0x1ae3138274805b 0x26c082803911a9) (w 0x270405b40759876 0x1342049c3510156 0x92c2f88c130816 0x83c049853d0042)))))) (q (q (q (q (q (w 0x239434c84870096 0xb4002801d1876 0x5ec6a640959702 0x2de010804b16da) (w 0x102c012804500c1 0x254405b807511aa 0x55406b809b0496 0x14f401085f10976)) (q (w 0x1a64243820f0126 0x1400e8c3b11ca 0x378c0258b81005a 0x1c9a012c0210be2) (w 0x1b5c06e821d034a 0x9404a82630516 0x740028c3b0496 0x263403287fc804b))) (q (q (w 0x83c40a804101de 0x9461d824b005a 0x765c08005003a 0x10f43684025888e) (w 0x914494869110ce 0xb600e80050036 0xb431a82bb1b71 0x1400e801b048a)) (q (w 0x185c0a58bb0808b 0x23fc45f83c309ee 0x131c0228d5f042a 0x12c5c080050036) (w 0x8b401280210c36 0x9600e8895005a 0x1b0c0d4843d0f11 0x98c4f585b50522)))) (q (q (q (w 0x24a4348862700d6 0x9443d840510f6 0x312022c01d000a 0x23640b388ff1a52) (w 0x13dc0148db91afe 0x1443d804b0476 0x2084214860f0c6a 0x94010801d04c6)) (q (w 0x96002801b008a 0x10fc21884491b21 0x92c61d83b301f6 0xe44668986808b) (w 0x30ec71d81050202 0x1420580618496 0x9640744065803a 0x16b40ec81750516))) (q (q (w 0x12c010857b1a62 0x196012806480d7 0x175447f84610599 0x7ec0aa84c51762) (w 0x159c69d836f010a 0x8463486a90556 0x26146de88011152 0x1d4c3c08c87117e)) (q (w 0x12546c885190096 0x1ac030843f0862 0x1f4c3ae87a90f02 0x36e447286370462) (w 0x30ec02584f71246 0x183c31a824b000a 0x7444a88a90042 0x217c016802500ca))))) (q (q (q (q (w 0x940028045003a 0xec002801b003a 0x745c08277000a 0x17c419f401d800a) (w 0x7402584470046 0x237a011c0210c1e 0xaac63d4025800a 0x84307804b0a92)) (q (w 0x38ec012402d803a 0xccc4408be4804b 0x1f7c122810b0262 0x3e42eb836f0ee2) (w 0x248c23f8db90e6a 0x8c3078635000a 0x12c01688011152 0x8401280890836))) (q (q (w 0x1161128821003a 0x23fc116883d1129 0x22420d812f011e 0x208400e8021004a) (w 0xabc01b4061844a 0x1741ac874d0d7e 0x1d4c44883250716 0x1f643e987710dc2)) (q (w 0x184356863b0986 0x22401680450b46 0x22a44008821004a 0x84307804b000a) (w 0x894011801d0836 0xb61ac8c0e804b 0x257c1048a7902e1 0x205c016805b119a)))) (q (q (q (w 0x1b9c3a3845b0596 0x1bbc2cd83a3097e 0x1f9c22a809702c2 0x13442a48537067e) (w 0x250c14d895512a2 0x1f143bb810b0f7a 0x1eec3ed860f0836 0x17c402580230bfe)) (q (w 0x8c107801d0042 0x116c41e8816805b 0x1f9c40580970746 0x13442a48537067e) (w 0x17fc3de89430536 0x12c6fa802d045a 0x183c20d85f10046 0x94107801d0042))) (q (q (w 0x1400d82250046 0x9600284c68047 0x8c4948e3b1315 0xfdc05686d0805b) (w 0x2e8c1368a2308f6 0x1e454b8b5d03a6 0x274c45f898b00fa 0x8c4948869088e)) (q (w 0x23fc05c800506fe 0x1074010804b011e 0x74016812f0112 0x38c491402d804a) (w 0x8c4948005005a 0x2182016c0050036 0x241c41140378046 0x1160168023044a))))))) (q (q (q (q (q (q (w 0x186022820f0059 0x2dec3534037806e 0x1f0c39f800503d2 0x2fdc5f7800b00c2) (w 0x742ff87bb0fb6 0x8401685f10096 0xde1c7803680cb 0x16b40d084c10b7d)) (q (w 0x7040dc81bd16f6 0x19444086590d96 0x24c42f282af0216 0x2ef44eb813115b6) (w 0xdc20e812f0112 0x250c3dd87db0016 0x1cfc3e287770f7a 0x12c00e85ff0f86))) (q (q (w 0x114010802d0be2 0x18442580610fd6 0x2410780448017 0x26016800b0046) (w 0x1bbc0dd82c712d1 0x324205801700b2 0x386c1e580ef00ea 0x1be44aa8733160a)) (q (w 0x1ef43e281550fb6 0x17fc0cb87bb0f8e 0x239c3cd80b11166 0x9ac466830d0072) (w 0x11fc43e828b04b2 0x222401285fd0be2 0xd40a081990c1e 0x1fd440a88f310a6)))) (q (q (q (w 0x2400e80210096 0x2292005c0051876 0x2845a9401785de 0xf2005c00b0047) (w 0x2e005802d824a 0x1b242c0841f1709 0x17c5fb83cb160a 0x1eec3e287db0eee)) (q (w 0xe43cd88b30bfe 0xa2c12c88cd00b6 0x942fe847f10fa 0x743fa88f31112) (w 0x2c2fb8c3b0012 0x50436680350042 0x2e0028017000a 0x24005886f1029))) (q (q (w 0x2472005c02d000a 0x2e0058b810012 0x21bc004800504ed 0x2e0058017800a) (w 0x2400580231139 0x6600c82de8017 0x8e0048b8104ad 0x17c4061402584f6)) (q (w 0x7421180210c1e 0x8d4444400b8016 0x2400288d10016 0x1600b8023004a) (w 0x8bc5174009897a 0x15146ae400b8a8a 0xc1c26e8976802f 0x7600284b50a02))))) (q (q (q (q (w 0x472010c0bf0009 0x2bda011c46d07de 0x962f8822f0f9e 0x84417686331031) (w 0x1ef44aa8a2f0a5e 0x17fc00286990a02 0x8bc2f880250576 0x96002870904be)) (q (w 0x2d44e3826d0511 0x2640ff823316ba 0xd647f802d84be 0xe4201bc005096a) (w 0x10b4179897b06ce 0x293c27c8d910b26 0xe740e8890d05a6 0x1c240128821006e))) (q (q (w 0x140425a830704be 0x14440024025800a 0xe62af8004806f 0x12022c4d50009) (w 0x1574002404b89ae 0x18600482b280bf 0x12032c50f0009 0x2e74002406b8aa2)) (q (w 0x1e6228800480eb 0x1203ecbb30009 0xaf4002408f983a 0x2563e480048127) (w 0x1204bc4cf0009 0xafc002409b85ea 0x2b669680048143 0x12058ce8f0009)))) (q (q (q (w 0x140400240b78a06 0x2f628280048173 0x1205fc4b50009 0x243400240c39822) (w 0x3260b18004818b 0x12068c3b70009 0xadc00240d58ab6 0x36e08d800481af)) (q (w 0xad206ec8470009 0x19d400240098012 0x38626d800481bf 0x12071cb8b0009) (w 0x79c00240e98e12 0x3ce1d7800481df 0x1207bc16d0009 0x29400240f9839e))) (q (q (w 0x3ee1588004814b 0x1207ec2510009 0x3340024101872e 0x9e0138004819b) (w 0x3b2002ceb90009 0xf8c40f4103841e 0x3a412f85f10206 0x2fc4ac8034820b)) (q (w 0xd6074825f045e 0x5fa016c0bf0059 0x40445f8167003e 0x1f642b980c50df2) (w 0x8bc0058c9f006a 0x3a40f1854504be 0x1212016c02d01da 0x13f427c81710a52)))))) (q (q (q (q (q (w 0x5540164035817e 0x208449180990402 0x271a012c025020a 0x406203802d8156) (w 0x1408080e50059 0x2354119804f06ee 0x9612f80251576 0x143cb83ed0ad9)) (q (w 0xb600e80df06ee 0x83c4078169103d 0x13e074822f0846 0x24c5d684371aa5) (w 0x31140ca880a81bf 0x93c1ed80df041e 0x2fc027846d0046 0x74076825f01d2))) (q (q (w 0xe6206fc26f0416 0xddc1ed80930712 0x15146ae846d0046 0x208449188bf0132) (w 0x3a412f822f01be 0xb4055826f003a 0x3a4012826f0416 0x2fc54b8eb2803b)) (q (w 0x225c12e824c804b 0x3b46158abb0466 0x2ac61580ec805b 0x24a4016826f0416) (w 0xd420a401d803a 0xddc6e085ef09f2 0x7402680b70c0a 0x36c185401d817e)))) (q (q (q (w 0x36c1bb8004805b 0x15142664005803a 0x2b40f98382803b 0xd621d84250642) (w 0x24e0e685451a9d 0x28401f846301e5 0x13e406b82d309ba 0x2fc21d80b9084a)) (q (w 0x5e419a403f800a 0x137206fc0bf0876 0x2fc21d817901ae 0xe42e840d781be) (w 0xe634c836110fa 0x1fa00cc2a70031 0x35c1b080ad01a2 0x1fe21d80b902f2))) (q (q (w 0x2b629785450191 0xfbc1aa83bb0269 0x1d2403040c988da 0x10a42f640d786b2) (w 0x8bc002825701bf 0x2bc41140e581d2 0x1aba072c0e50203 0x83c62441058002)) (q (w 0x25843e98981020a 0x82c0748035090e 0x37d2083c00504de 0x311402781510c1a) (w 0x8bc2118107041e 0x9bc105810501d2 0xe1c62284cc820b 0x185c02085450852))))) (q (q (q (q (w 0x8bc082807f08da 0x19c072800501d2 0x5cc4ea40e58202 0x1cb2082c0050082) (w 0x17c430780e9045e 0xbac0664107820a 0x82c03782810ba2 0x2540fc80ab0ffa)) (q (w 0x3402380b903e6 0x2fc4ea84031182 0x23540a480e9000a 0x41c091400d820a) (w 0x3ec03380e5001a 0x1be1798390801b 0x20845de85d700b1 0x1f6c3a981a305a2))) (q (q (w 0xc543e687d311fe 0x8bc00288f115ee 0x166074800d00ce 0x2d742a28d8911fd) (w 0xd44c689231042 0x19c117805904de 0x1400688f101d2 0x30201ac00d1252)) (q (w 0x4bc00f808b0022 0x24404140118112 0x14940fb80111042 0x964131826d112a) (w 0x1d4c5ae837b016a 0x23fc38887db0d6e 0xc543e687d90fa6 0x217c45480bf15ee)))) (q (q (q (w 0x8bc00288f10836 0x46074800d00ce 0x248c4b089990399 0x19c0748011007e) (w 0xd400688bf10be 0x11ba008c00d1252 0x139463283fb0a5e 0x1e406880271b22)) (q (w 0x2fc491802906c2 0x2f4008800511e2 0x9e43b800d00ce 0x15146af87c111fd) (w 0x144788821004e 0x3a4033822f0022 0x100c00689290c1e 0x15146af88fe804f))) (q (q (w 0x2634491882116ba 0x9c30a826f00fe 0x3a41178877112a 0x24a400288f100ce) (w 0x10a013c011001a 0xd9c0f98077014a 0x940b885b512f6 0x4405c86990056)) (q (w 0x960748067004e 0xd4c44087110219 0x1f342eb82a10fbe 0x360c6418c351292) (w 0x28bc3ab8bc91a2a 0x94491854503c6 0x22a440088210112 0x10a401388bf10be)))))))) (q (q (q (q (q (w 0x19c117800511e2 0x183c43b889501d2 0x3ca012c00d1252 0xd9c176832f00de) (w 0x275446a80bf0172 0x23fa01ac00d131a 0x114c5a18115078e 0x1c443ed81b10bb2)) (q (w 0xd1c1a5857f0aee 0x28bc6418c350f9a 0xd4491854503c6 0x263402d82590502) (w 0x9446a814d13aa 0x217c45488010c1e 0x8bc01388bf0022 0x225449480e900ce))) (q (q (w 0x1ba2012c00d10ee 0x17840ab815d0af2 0x2b5430f817f030e 0x22400f81270116) (w 0x1be437087cd03c6 0x18f43e987530fb2 0x185411784290a8a 0x7d402d8e5b006b)) (q (w 0x36442da83130242 0xf6c491816702e2 0x1fc011846d0412 0x21dc44a802504de) (w 0x22a4400806701d2 0x24a442f800511e2 0x3401388bf0022 0xb94304400d81f6)))) (q (q (q (w 0x3405b80b101f2 0xc2428f80a08023 0x966d984f91c0a 0x23cc40a81d111cd) (w 0x3f400d8067000a 0x2dc30283f10c12 0x9e006807d13be 0x117c03080570771)) (q (w 0x2ef40958bc906de 0x227c40b87f7033a 0xcc38387530eee 0x1f5c18a802f0062) (w 0x8bc38287d90fa6 0x6c056860f12c2 0xfe00689df05b2 0x107401f80cf1045))) (q (q (w 0x55422381e3004e 0x17f44ef807d0022 0x14023801b00ce 0x18141f880fd009a) (w 0x4600680b70c12 0x23cc45983451029 0xffc5f783f2804f 0x1fc422f871d0db6)) (q (w 0x3a0c2eb800700c2 0x3574192812b1c5a 0x2240978d411792 0x1e20e81310c1e) (w 0x1c4078093088d 0x1f5c3ed86e10eee 0x8bc2a287cd0fb2 0x6c2fe860f12c2))))) (q (q (q (q (w 0x78c03a4007883a 0xd3c54d8775088e 0x1c41188c1025e 0x19c2fe8027083a) (w 0x13400280470036 0x182430283f101fa 0x94008800d016e 0x2fc30286090022)) (q (w 0x30c00680b7000a 0x19401c4005801a 0x461f88604801b 0x3da012cdcd0009) (w 0x46e640398132 0x35a000c005041e 0xe2c18b803100ba 0x1b843a98829064a))) (q (q (w 0x130c3ec87d30ee2 0x8bc211897515ee 0x69c01fc0050112 0x3a4000885f11e2) (w 0x7fc119880a8003 0x33a4042861500af 0x208440a8c450152 0x3a411780390002)) (q (w 0x24a2000c06705b2 0x600080398202 0x1ef44aa83e500d1 0x108c08188171606) (w 0x39c149405980ce 0x2e8c0288055038e 0x26c2028c005084a 0x1ddc497812b08ba)))) (q (q (q (w 0x78c3ea87d70e7e 0x14449189610a8a 0x20044ac826f0412 0x21bc117812f1152) (w 0x23fc002882110be 0x146000806700b2 0x3a4117820f1b91 0x166107806c80ab)) (q (w 0x8bc00e8047084a 0x19c211805501d2 0x1ed4042805680ab 0x1ef44a189551a36) (w 0x15440a88171606 0x14ec6af405580ce 0x225430a84b30662 0xcc06984250366))) (q (q (w 0xc9407880470062 0x3a411781d112c2 0x1d643a986e10fa6 0x4bc0448e2f0e9e) (w 0x2084478885f11fe 0x14402a88011152 0x45eb80670846 0x146fc8039000a)) (w 0x3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,138555109744737),(1,2039848),(2,102),(3,5050815213268847269035538423390237),(4,3911115113777477492740),(5,14020097521898995687453),(6,132504640815148),(7,65894427130826514441953377),(8,16712007806),(10,66801121495537486322983009),(11,309519165554746328059786534937),(12,12101446958458664722437),(13,2039852),(14,37783396506509884032253997),(16,14295834777),(17,14697873504),(18,188),(19,5111692167148777247961220836073501),(20,141295298150496),(22,16980287584),(26,93546427592376565174535338287858978919944358889390086),(27,16712016073),(28,138555109343356),(29,1253420),(30,16979787800),(31,2576175533993170885341228738781209),(32,17181605972),(33,112159648751645),(34,15637979301),(35,138554572963952),(36,9445732883617312546912),(37,15906414757),(38,2040049),(39,594271670756336478298403315741),(41,633900866833331734275892953191),(44,140745945063449),(47,16175177933),(50,16175145161),(51,28),(53,16175177963),(54,17180901416),(56,17181941886),(57,2072672),(62,16711868617),(64,16711630906),(71,132507057733756),(75,9224421496528729448658),(77,1121513418694115480),(78,16980082814),(79,16711753824),(83,152834129723415),(87,138546787590169),(89,1360031),(93,116556286525524),(98,14295834720),(99,1548316),(100,986398829581418592),(101,5111697096845005091786867509297172),(106,2072817),(108,15237474523479363862550),(109,2072827),(110,140754468823228),(111,4686036011201805647901),(112,17181941993),(113,16980484314),(116,44),(117,141295700902008),(118,1744936),(119,9445818463005349118048),(121,132507057733752),(127,136903425753172),(128,138548666663033),(136,14093884494341919203351),(140,16711753881),(144,96767761694816),(153,37783433305411993916112928),(157,122609975935072),(162,17181409406),(166,10805780576),(169,76171514163677233965932569),(180,309519165554831903600538918953),(197,77379370009135229238321248),(200,16174768224),(211,1761406),(213,7932671975926113640551),(215,16711852128),(218,77380550735813899435876377),(232,38388006895679899315707929),(242,633898146602668152367315427424),(248,140754266603631),(250,1080961229026099245),(257,623986464710450696023807156321),(268,11585001168741595570202),(273,138546787582064),(283,136904768544871),(298,1612353544697438246),(299,116558434082900),(303,1744924),(306,56494725384531687110654893154246049812),(308,1085486821235097696),(311,1564798),(312,12818972798),(316,1153025966668111967),(323,1826975),(333,186923151433795),(349,16174776416),(362,13423403111),(363,14362927207),(366,136897586765883),(372,120960709206112),(383,572024231006421086),(392,15705260236),(396,137451571470439),(403,9445732883617581105248),(406,16980336736),(407,132507057758304),(409,17181425852),(414,83570937692184),(416,4686022500404802936926),(417,1085488469965480032),(418,37783101264007119117721625),(424,83571205996568),(431,56831393336770653605446122947578880085),(432,132505178546272),(436,1783483732595408962),(438,9445858983856384753760),(440,109959216758856),(468,8892330561406495826016),(481,119311441666144),(484,118210990121056),(492,5192893612737263701714228334493792),(494,119310501748832),(495,38387859393793703260381243),(501,9150562459340244189281),(502,16846250110),(504,17249017982),(510,17181843643),(516,1080995317913469031),(518,17249050750),(527,12987070831176427577376),(530,17248952446),(534,121510733455456),(539,121510330736736),(547,983080),(550,132507191599230),(566,17248010336),(569,9445705861470262386784),(570,1153052361390276734),(577,131949516423193),(579,131955623403632),(580,1076488965479981159),(582,140754267521150),(583,122610378874976),(584,122610110439520),(585,122609573568608),(589,12101528030948740333576),(591,8191345279406278180960),(592,9445732885817342558304),(601,15237474508084322050083),(616,4686036011204020633692),(623,343045836264987330904364344443076344250397),(627,132499272106009),(628,17180901404),(649,136903492878432),(651,17180901420),(654,15495773987504701005869),(664,554009282002870310),(718,1080995317913337959),(730,11678261344),(737,2072789),(738,132503030784103),(755,2097339),(758,572025880273715260),(779,1080980467190988896),(792,72844274606351017906864224),(815,1477220814650114065),(840,17249050720),(843,17249017952),(844,17248952416),(848,1787965338231554052),(859,3547417),(873,3350807),(880,3547421),(885,3481929),(904,3383611),(921,3514697),(927,3481969),(928,15053106174029839482925),(937,3449173),(941,3383639),(967,4538362960727823925270),(972,995414827412619360),(1005,3383679),(1091,16174686366),(1098,12483231802),(1126,1564816),(1156,1761383),(1175,12986944727088997072925),(1182,140754468946156),(1184,35666780080896418228256788),(1185,3416405),(1192,3383655),(1194,3416445),(1195,1157563659411161200),(1200,14020088508101597437981),(1210,38388006967746290453422121),(1212,12987079838376689066016),(1216,3449209),(1221,2072724),(1224,1157562006854664264),(1242,140754200223957),(1243,3137889),(1251,14295449750),(1258,1540249),(1264,1135009364772757533),(1280,118761551593620),(1295,14093884496543493054526),(1303,1711437685778645052),(1313,4686017986908295716937),(1314,140754468946140),(1318,4228177943),(1328,137451571470490),(1356,2072729),(1358,16980582632),(1368,108211478892378172974243878),(1407,12618523297206093144134),(1426,8560284664479895593158),(1431,9298154428528259072029),(1441,2576128491667288936085706539925510),(1442,25233924199),(1466,1121518367436087494),(1489,11678310503),(1490,279807697917586540832881877017),(1515,136353804116071),(1546,12618117933655130808342),(1562,37783433377478385120804912),(1610,14093884496544365551703),(1616,1711436585058664493),(1627,136904768676053),(1641,12101528030949210136584),(1652,37783433413511579448082461),(1665,118757994471574),(1692,1157562007794090070),(1694,141303955292272),(1704,990909030104334487),(1711,309521886043731894736724926489),(1718,4685981958111478079561),(1736,1117021365079736440),(1752,1153060609606656188),(1760,136904768659655),(1788,1253479),(1815,12544348967910376710169),(1828,4686022500404802936894),(1839,529884280681270071676941967384),(1873,14020088508101261893661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2446780 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x239c40b803f0005 0x25843e687db192a 0x26c30780470af6 0x6c03e82370022) (w 0xdc026806705b2 0x26a00dc0050002 0xc600080371b82 0xdc03e80cb0021)) (q (w 0x22420e812f0002 0x6c411803111e6 0x26dc4bc401b80ce 0x46400d4031992a) (w 0x6e06280018002 0x1a6411780df0081 0xce0008067001a 0x250c0448e2f04c9))) (q (q (w 0x44c3de85330a86 0x39241a08b4509a2 0x14214860f0bee 0x8bc4ba8806807f) (w 0x185c12b803f01d2 0x1400080670066 0xcbc0c580f28067 0xf0c23988870ba2)) (q (w 0xf6201fc06506c2 0xc241878b2f050e 0x7b444385b50912 0x137c29780ef0b8e) (w 0xd84032822f007e 0x19c0238029001a 0x6c01988f10002 0x25d442f400d800a)))) (q (q (q (w 0x3a4014c005045e 0x6c0338033001a 0x142e280ee801b 0x17c03583108067) (w 0x9bc01182090066 0xfe000846d008e 0x11b44aa8ea30a2d 0x14603384290002)) (q (w 0xfc02887bd1689 0x14000846d0082 0x8240798032807f 0x11c236826f0046) (w 0x6c000800d007e 0x11d41f684088067 0x4ec024827106da 0x34000846d0786))) (q (q (w 0x12600280330b46 0x14623682330289 0x23fc6af85450a2d 0x225411686150092) (w 0xfc410803300a2 0x6c006846d0082 0x2cba006c00100ce 0x19459283a907ee)) (q (w 0xf74033834306c2 0x324597401b8002 0x19c09d84a1064e 0x4236814d07ba) (w 0x146fc800c8067 0xcbc0c5808e801b 0xf0c23988870ba2 0xfe032869906c2))))) (q (q (q (q (w 0xe2024c0af1251 0xfc16b4039801a 0xe400680010036 0x234350401b800a) (w 0x18c017840b01ea 0xd1c5a18369093e 0x14742d685b10a8e 0x118425986e10e7e)) (q (w 0x1f0c4c0825b08a6 0x392417f87bb0f8e 0x78c1e48901168a 0x225c2bd861b10c2) (w 0x6c1138233008e 0x8401d89d511e6 0x22ac494880300ce 0xe40a683dd001a))) (q (q (w 0x340a017c0050002 0x11d42298c150146 0x9c414981f50396 0x1ef43ad894306be) (w 0x6c48085ff0f76 0x8401d88f30066 0xf740a6802f08da 0x3449485f30072)) (q (w 0x404f80050002 0x2152006c5c30003 0x21241ef861b0356 0x83c01e401b800a) (w 0x262c03d8a610036 0x92406d800d090e 0x92404e800101aa 0x242400240218002)))) (q (q (q (w 0xbc01888fe805f 0x1ec53088950c36 0x262c033812f083a 0x248c12480db0af6) (w 0x34478800101aa 0x84410809d000a 0x24f2006c0010492 0x34348832d01c6)) (q (w 0x14a006c00101b6 0x2010c005061e 0x2a72006c00d1532 0x6000800d006e) (w 0x2a006cd6d11fd 0x17c2e6400b92aa 0x5420080968063 0xdcc1df8cb7001e))) (q (q (w 0x293450f400f96ea 0x25443ed8ab1074e 0x14164845b0eb6 0x141018222802b) (w 0xde4ba83708067 0x3746d880210621 0x230406d8249148a 0x8bc67440218002)) (q (w 0x2ba01cc60f00ce 0xee06a882301aa 0x264243820f0035 0x92406d803d0632) (w 0x3a200dc0051316 0xe600285f70072 0x6c080403b8076 0x1dba00dc0390076)))))) (q (q (q (q (q (w 0x23fc00ac979002a 0x17dc3078423005e 0x20840978001117e 0xe6002801b00ce) (w 0x354491802f0019 0x6c45f80391252 0x9a006c0050002 0x3a40008957000e)) (q (w 0x1e00680670c6a 0x3a440781d11169 0x34003800f00ce 0x6e002800105aa) (w 0x4bc00b80151a71 0x3a4117860f0bee 0x5e00280670846 0x6c00b8e5f0679))) (q (q (w 0x416a8007001e 0x1e002800d0bfa 0x18d40748975008d 0x401b4017800a) (w 0x6e00285fd01d2 0xcf447e812f0029 0xb54007860f0bee 0x5c12f84230002)) (q (w 0x225416e801b009a 0x17f400384470bce 0x6c0b48005001a 0xb7400b825f0846) (w 0x1c2f38447112a 0x3402685fd01d2 0x2e940f18446800f 0x15ec00780ff00ce)))) (q (q (q (w 0x264469e88230066 0x3a400082d50d16 0x14003800d0bfa 0x26d40a98040801f) (w 0x384411803300ce 0x17f4003800f0c0a 0x146fc8001001a 0x13c4b0885c800f)) (q (w 0x17fc3de895500ce 0x142f980e90002 0x18340f88530801b 0xff427489e119d2) (w 0x3a42f9800d084a 0x1c137820902ce 0x69a006c0050c6a 0x280405d400f800e))) (q (q (w 0x126c7178085053e 0x1b54395874f0182 0x3c1f588ff01b2 0x22fc1a2812f003e) (w 0x34033885f1042 0x8240b380e90002 0x1c137820b0146 0x1034080400d800a)) (q (w 0x164411400f800e 0x3400781450492 0x3ac038400f800e 0x1c006800f1252) (w 0x4cc13c8c34801b 0xdc4097854503c6 0x9bc0748001101e 0x225430a822700da))))) (q (q (q (q (w 0x31c21185fd0bce 0x1c00683f1028a 0x21c29d8008801f 0x126c20f892f0c7e) (w 0x1cac3b787cd0182 0x26d447e80d90daa 0x11c097801f06fe 0x8240b380e9103e)) (q (w 0x134137820b0146 0x89c036801101c2 0xfc40a280c70846 0x140078007001a) (w 0x3a4211800f02d2 0x514063822700da 0x26003800d07e2 0x240466980d90e55))) (q (q (w 0x54c00f8041136a 0x24940108823069e 0x38403680c70012 0x1341f88011028a) (w 0x28c1048167001a 0x14003826f0416 0x19a003c0051bf2 0x3a45a287bd0016)) (q (w 0x139c45e4009800a 0x440788bf0012 0x120c40f400b800e 0x240038699001b) (w 0x3c0148922801f 0x1c074869900ce 0x4600382e8801f 0x3643698111014d)))) (q (q (q (w 0x95440588170e82 0x3b40038191041e 0x1eec3ed8951082e 0x1ef44aa8a2f0022) (w 0x17b420585f70bfe 0x3a411780df0082 0x14033800f0016 0x5e1078816802b)) (q (w 0x233414f8d51040d 0x20345a1805b0cbe 0xb245218aff041e 0x4c0b3816b002e) (w 0x1ccc6508011002a 0x1ef43e2875b12aa 0x17fc205842b0f76 0x10407685f70bda))) (q (q (w 0x19c074822f01be 0x34002800f0016 0x9fc31840098012 0x1c15d88cd04fa) (w 0x86406989c6801b 0x28c2f083a10caa 0x254406c84eb09da 0x22542fb87110eb6)) (q (w 0x1416480070322 0x1e64021800c8023 0xddc0ec8399086e 0x804500815502fe) (w 0xa7c04c800701d2 0x44378872b0936 0xac47f8821003e 0x46002885f0002))))))) (q (q (q (q (q (w 0x9a4022804b0ba1 0x80400383950732 0x340f282928027 0x10dc21680431b22) (w 0x2cc4438013065e 0x2641bb800701d2 0x4015801102ce 0x1bac00c86a0801b)) (q (w 0x1d5423083690966 0x25042a7853b0e9e 0x137c04484291c5e 0x23fc164800d11e2) (w 0x168c0c88895005e 0x3c2fb8635000e 0x20840748067045e 0x2442f88a91002))) (q (q (w 0x248a005c0050016 0x1442f80e912ea 0x19c11780090016 0x89c4ba400981d2) (w 0x6bc01286170006 0x1c0748009009a 0xc41884003800a 0x123423a83ed0926)) (q (w 0x11b40f6844d0242 0x2e8c13780070046 0x26002826f0412 0x11d424784910729) (w 0xddc0e381d50242 0x824003846d1746 0xc04c800504de 0xfb40ea859c8017)))) (q (q (q (w 0x1409d836d08ea 0x89c00e80e8801b 0x2c02084290c2e 0x345eb8333018e) (w 0x9bc23682090012 0x3e00280070006 0x22fc47f878f1abd 0x1042a2800f1042)) (q (w 0x3a4000800b0c2e 0x28c19980c7044e 0x2400681670416 0xc137846d0412) (w 0x22d2005c005000e 0xd2007c80f1abe 0x3041c5812d0542 0x205c3fb801f0112))) (q (q (w 0x1d4c14d800f01b2 0x1f343ec87d30d6e 0x18542a284290c7a 0x20403686170082) (w 0x24006800b0a26 0x89c06380a302ce 0xccc10582090bce 0x4001826f08da)) (q (w 0x6002800701d2 0x60008df90009 0xd440d7802d0091 0x2ba001c001000e) (w 0x1c1a880730002 0x1a5c49440098002 0x2e00080070d22 0x403381b51251))))) (w 0x924012400d8016 0x240058041001a 0x400383510006 0x51bf2)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h44 h52 h58 h64 h73 h84 h90 h91 h96 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2446780 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3933,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2316 101),Z3095⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4051,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R u96 Z1636 96),Z2437,Z3298⟩,⟨⟨Z701,Z4145,Z701,Z701⟩,(R u37 Z1880 37),Z2674,Z3525⟩,⟨Z1023,Z2126,Z2817,Z3778⟩⟩,⟨⟨⟨Z163,Z3957,Z163,Z163⟩,(R Z1496 u89 89),Z2344,(R u121 Z3132 121)⟩,⟨⟨(R u90 Z485 90),Z4089,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1723,Z2484,Z3321⟩,⟨⟨(R u71 Z749 71),Z4161,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1913 37),(R u101 Z2732 101),Z3635⟩,⟨Z1101,(R Z2191 u44 44),Z2858,Z3823⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3977,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1534,Z2371,Z3186⟩,⟨⟨(R Z568 u44 44),Z4112,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1761 u66 66) u97 97),Z2560,Z3382⟩,⟨(R u96 Z796 96),(R u101 (R u71 Z1997 71) 101),Z2766,Z3670⟩,⟨(R u7 Z1146 7),Z2253,Z2898,Z3861⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z3997 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1578 u27 27) u32 32),Z2394,Z3237⟩,⟨⟨Z635,Z4129,Z635,Z635⟩,(R (R Z1843 u44 44) u52 52),Z2594,Z3458⟩,⟨Z880,Z2054,Z2793,Z3721⟩,⟨Z1194,Z2269,(R u57 Z2926 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2325,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z453,Z4056,Z453,Z453⟩,(R u96 Z1647 96),(R (R Z2460 u44 44) u64 64),Z3302⟩,⟨⟨(R u7 Z713 7),Z4149,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 Z1892 101),Z2679,Z3545⟩,⟨Z1030,(R Z2142 u58 58),Z2832,Z3784⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3961,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,Z1508,Z2348,(R u121 Z3142 121)⟩,⟨⟨(R (R Z519 u9 9) u27 27),Z4097,(R (R Z519 u9 9) u27 27),(R (R Z519 u9 9) u27 27)⟩,Z1728,Z2488,Z3327⟩,⟨⟨Z762,Z4165,Z762,Z762⟩,(R u101 Z1934 101),(R u101 Z2740 101),Z3651⟩,⟨Z1106,Z2200,Z2875,Z3827⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3983 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u96 (R u90 Z1539 90) 96),Z2377,(R Z3205 u122 122)⟩,⟨⟨(R Z593 u92 92),Z4116,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1773,(R Z2566 u58 58),Z3388⟩,⟨(R u96 Z801 96),Z2022,Z2770,Z3691⟩,⟨(R u71 Z1163 71),Z2257,Z2907,Z3866⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4005,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u96 Z1583 96),Z2404,Z3257⟩,⟨⟨Z653,Z4133,Z653,Z653⟩,Z1853,(R Z2616 u52 52),Z3477⟩,⟨Z921,Z2060,Z2797,Z3735⟩,⟨(R Z1203 u32 32),Z2273,(R u121 Z2939 121),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u28 (R (R Z1415 u26 26) u27 27) 28) u32 32),Z2333,(R u57 Z3110 57)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4060,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,(R u96 Z1656 96),Z2468,(R u96 Z3306 96)⟩,⟨⟨(R u7 Z723 7),Z4153,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2687,Z3589⟩,⟨Z1051,Z2158,Z2837,Z3791⟩⟩,⟨⟨⟨Z264,Z3969,Z264,Z264⟩,(R (R Z1521 u26 26) u32 32),Z2359,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z529 91),Z4104,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1734,(R u57 Z2499 57),Z3333⟩,⟨Z773,(R u101 Z1940 101),Z2754,Z3656⟩,⟨Z1123,(R Z2217 u123 123),(R (R Z2884 u52 52) u64 64),Z3831⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3989 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 Z1543 90),Z2381,(R Z3210 u122 122)⟩,⟨⟨(R Z598 u92 92),Z4121,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1799,Z2574,Z3427⟩,⟨Z806,Z2029,Z2780,Z3708⟩,⟨(R u71 Z1171 71),Z2261,Z2911,Z3875⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4009,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1588 96),Z2414,(R Z3262 u123 123)⟩,⟨⟨Z675,Z4137,Z675,Z675⟩,Z1866,Z2627,Z3508⟩,⟨(R u91 Z961 91),(R u57 Z2076 57),Z2804,Z3759⟩,⟨(R u96 Z1223 96),(R u37 Z2291 37),(R u57 Z3000 57),Z3915⟩⟩⟩,⟨⟨⟨⟨Z157,Z3953,Z157,Z157⟩,Z1471,Z2340,(R u57 Z3117 57)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4064,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R u37 (R u1 Z1672 1) 37),Z2476,(R u96 Z3310 96)⟩,⟨⟨(R u71 Z739 71),Z4157,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 Z1908 37),Z2700,Z3613⟩,⟨Z1076,(R Z2168 u122 122),Z2847,Z3809⟩⟩,⟨⟨⟨Z287,Z3973,Z287,Z287⟩,(R u96 Z1530 96),Z2367,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z546,Z4108,Z546,Z546⟩,Z1750,(R u121 Z2525 121),Z3351⟩,⟨(R u96 Z787 96),(R u37 (R u7 Z1971 7) 37),Z2760,Z3663⟩,⟨(R u7 Z1137 7),(R Z2222 u123 123),Z2891,Z3854⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z3993 u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1553,Z2386,(R Z3233 u64 64)⟩,⟨⟨(R (R Z620 u5 5) u9 9),Z4125,(R (R Z620 u5 5) u9 9),(R (R Z620 u5 5) u9 9)⟩,Z1818,(R Z2588 u122 122),Z3439⟩,⟨Z868,Z2034,Z2788,Z3715⟩,⟨Z1182,Z2265,(R u57 Z2922 57),Z3879⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4013,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u91 Z1597 91),Z2430,(R u96 Z3294 96)⟩,⟨⟨Z680,Z4141,Z680,Z680⟩,Z1870,(R Z2641 u123 123),Z3515⟩,⟨Z973,(R u121 Z2102 121),Z2810,Z3763⟩,⟨(R u90 Z1331 90),(R u101 Z2307 101),(R u57 Z3011 57),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3935,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2317 101),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4053,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,(R u96 Z1641 96),Z2450,(R u96 Z3299 96)⟩,⟨⟨Z702,Z4146,Z702,Z702⟩,(R u37 (R Z1888 u5 5) 37),Z2675,Z3528⟩,⟨Z1025,(R (R Z2138 u44 44) u58 58),Z2824,Z3780⟩⟩,⟨⟨⟨Z164,Z3958,Z164,Z164⟩,(R Z1498 u89 89),Z2345,(R u121 Z3136 121)⟩,⟨⟨Z493,Z4091,Z493,Z493⟩,Z1724,Z2485,Z3322⟩,⟨⟨(R u71 Z751 71),Z4162,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1931,(R u101 Z2734 101),Z3641⟩,⟨Z1102,(R Z2193 u44 44),Z2859,Z3824⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3978,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1535,Z2372,Z3188⟩,⟨⟨Z576,Z4113,Z576,Z576⟩,(R (R Z1762 u66 66) u97 97),(R (R Z2562 u52 52) u58 58),Z3384⟩,⟨Z797,(R u101 (R u71 Z1999 71) 101),Z2767,Z3675⟩,⟨(R u7 Z1148 7),Z2254,Z2903,Z3862⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z3998 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 (R u91 Z1580 91) 96),Z2395,Z3239⟩,⟨⟨(R u73 Z644 73),Z4130,(R u73 Z644 73),(R u73 Z644 73)⟩,(R (R Z1844 u44 44) u52 52),Z2613,Z3469⟩,⟨(R u90 Z908 90),Z2055,Z2794,Z3722⟩,⟨Z1195,Z2270,(R u57 Z2927 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2329,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z455,Z4057,Z455,Z455⟩,(R u96 (R Z1653 u92 92) 96),(R (R Z2461 u44 44) u64 64),(R u96 Z3303 96)⟩,⟨⟨(R u7 Z714 7),Z4150,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 Z1895 101),Z2681,Z3585⟩,⟨Z1032,(R (R Z2143 u44 44) u58 58),Z2833,Z3786⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),Z3964,(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,Z1509,Z2349,(R u121 Z3143 121)⟩,⟨⟨(R u91 (R u73 Z522 73) 91),Z4099,(R u91 (R u73 Z522 73) 91),(R u91 (R u73 Z522 73) 91)⟩,Z1729,(R u57 Z2490 57),Z3328⟩,⟨⟨Z765,Z4166,Z765,Z765⟩,(R u101 Z1936 101),(R u101 Z2742 101),Z3652⟩,⟨Z1109,Z2201,(R (R Z2880 u52 52) u64 64),Z3828⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3985 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u96 Z1540 96),Z2378,(R Z3206 u122 122)⟩,⟨⟨(R Z595 u92 92),Z4117,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1787,(R (R Z2567 u52 52) u58 58),Z3390⟩,⟨Z802,Z2023,Z2771,Z3692⟩,⟨(R u71 Z1165 71),Z2258,Z2908,Z3868⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4006,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 (R u91 Z1584 91) 96),Z2409,(R Z3258 u123 123)⟩,⟨⟨Z657,Z4134,Z657,Z657⟩,Z1854,(R Z2618 u52 52),Z3486⟩,⟨Z924,Z2064,Z2799,Z3754⟩,⟨(R u96 Z1210 96),Z2274,(R u121 Z2940 121),(R Z3899 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1468,Z2335,(R u57 Z3111 57)⟩,⟨⟨(R u73 Z470 73),Z4061,(R u73 Z470 73),(R u73 Z470 73)⟩,(R u96 (R Z1657 u92 92) 96),Z2470,Z3307⟩,⟨⟨(R u7 Z725 7),Z4154,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1905,Z2690,Z3604⟩,⟨Z1058,(R Z2164 u122 122),Z2839,Z3792⟩⟩,⟨⟨⟨Z267,Z3970,Z267,Z267⟩,(R u96 (R u90 Z1527 90) 96),Z2361,Z3155⟩,⟨⟨(R u91 (R u73 Z531 73) 91),Z4105,(R u91 (R u73 Z531 73) 91),(R u91 (R u73 Z531 73) 91)⟩,Z1735,(R u57 Z2503 57),Z3335⟩,⟨Z776,(R u101 Z1941 101),Z2755,Z3658⟩,⟨Z1124,(R Z2219 u123 123),(R (R Z2885 u52 52) u64 64),Z3832⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z3990 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u90 Z1544 90),Z2382,Z3211⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,(R (R Z1813 u67 67) u97 97),Z2580,Z3430⟩,⟨Z833,Z2030,Z2781,Z3710⟩,⟨(R u71 Z1172 71),Z2262,(R u57 Z2919 57),Z3876⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4010,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 Z1589 96),Z2415,(R Z3263 u123 123)⟩,⟨⟨Z676,Z4138,Z676,Z676⟩,Z1867,Z2630,Z3509⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u121 Z2093 121),Z2806,Z3760⟩,⟨(R u96 Z1228 96),(R u37 Z2294 37),(R u57 Z3001 57),Z3918⟩⟩⟩,⟨⟨⟨⟨Z159,Z3954,Z159,Z159⟩,Z1472,Z2341,(R u57 Z3118 57)⟩,⟨⟨(R u90 Z478 90),Z4079,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u37 (R u1 Z1677 1) 37),Z2479,Z3311⟩,⟨⟨(R u71 Z740 71),Z4158,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 Z1910 37),(R u37 Z2703 37),Z3620⟩,⟨Z1077,(R Z2169 u122 122),Z2850,Z3818⟩⟩,⟨⟨⟨Z288,Z3974,Z288,Z288⟩,(R u90 Z1531 90),Z2368,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z547,Z4109,Z547,Z547⟩,Z1752,(R (R Z2537 u81 81) u97 97),Z3352⟩,⟨(R u96 Z790 96),(R u37 (R u7 Z1973 7) 37),Z2762,Z3665⟩,⟨(R u7 Z1139 7),Z2250,Z2892,Z3858⟩⟩,⟨⟨⟨Z334,(R Z3994 u84 84),Z334,Z334⟩,Z1568,Z2388,(R Z3234 u64 64)⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4126,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1819,(R Z2589 u122 122),Z3441⟩,⟨Z871,Z2035,Z2790,Z3716⟩,⟨Z1183,Z2266,(R u57 Z2923 57),Z3880⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4014,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R u91 Z1598 91),Z2432,Z3295⟩,⟨⟨Z697,Z4142,Z697,Z697⟩,(R u37 Z1873 37),(R Z2642 u123 123),Z3519⟩,⟨(R u28 Z975 28),(R u121 (R u73 Z2106 73) 121),Z2811,Z3764⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u101 Z2310 101),(R u57 Z3013 57),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3939,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1384 91),(R u101 Z2320 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z440,Z4054,Z440,Z440⟩,(R u96 Z1642 96),(R (R Z2456 u44 44) u64 64),(R u96 Z3300 96)⟩,⟨⟨Z704,Z4147,Z704,Z704⟩,(R u101 Z1889 101),Z2676,Z3531⟩,⟨Z1027,(R (R Z2140 u44 44) u58 58),Z2829,Z3782⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,(R Z1499 u89 89),Z2346,(R u121 Z3137 121)⟩,⟨⟨Z500,Z4093,Z500,Z500⟩,Z1726,Z2486,Z3324⟩,⟨⟨Z758,Z4163,Z758,Z758⟩,(R u101 Z1932 101),(R u101 Z2736 101),Z3644⟩,⟨Z1103,(R Z2194 u44 44),Z2862,Z3825⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3979,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u96 (R u90 Z1537 90) 96),Z2375,Z3192⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,(R (R Z1763 u66 66) u97 97),(R (R Z2563 u52 52) u58 58),Z3385⟩,⟨(R u96 Z798 96),(R u101 (R u71 Z2000 71) 101),Z2768,Z3689⟩,⟨(R u7 Z1149 7),Z2255,Z2904,Z3863⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4001,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u96 Z1581 96),Z2398,Z3251⟩,⟨⟨(R Z649 u69 69),Z4131,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1846,Z2614,Z3472⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z2056,Z2795,Z3724⟩,⟨Z1198,Z2271,(R u57 Z2928 57),Z3885⟩⟩⟩,⟨⟨⟨⟨Z61,Z3946,Z61,Z61⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2330,Z3105⟩,⟨⟨Z458,Z4058,Z458,Z458⟩,(R u96 (R Z1654 u92 92) 96),Z2463,Z3304⟩,⟨⟨(R u7 Z720 7),Z4151,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 Z1896 101),Z2684,Z3586⟩,⟨(R Z1046 u5 5),Z2145,Z2834,Z3787⟩⟩,⟨⟨⟨Z247,Z3966,Z247,Z247⟩,Z1510,Z2356,(R u121 Z3144 121)⟩,⟨⟨(R u73 Z523 73),Z4101,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1731,(R u57 Z2493 57),Z3330⟩,⟨⟨Z769,Z4167,Z769,Z769⟩,(R u101 Z1937 101),(R u101 Z2746 101),Z3653⟩,⟨Z1114,Z2203,(R (R Z2881 u52 52) u64 64),Z3829⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3987 u84 84),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u96 Z1541 96),Z2379,(R Z3207 u122 122)⟩,⟨⟨(R Z596 u92 92),Z4119,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1788,Z2568,Z3424⟩,⟨(R u96 Z803 96),Z2025,Z2772,Z3696⟩,⟨(R u71 Z1167 71),Z2259,Z2909,Z3873⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4007,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 (R u91 Z1585 91) 96),Z2411,(R Z3259 u123 123)⟩,⟨⟨Z664,Z4135,Z664,Z664⟩,Z1860,(R Z2619 u52 52),Z3500⟩,⟨(R Z938 u27 27),(R u57 Z2067 57),Z2802,Z3756⟩,⟨(R u96 Z1217 96),Z2275,(R u121 Z2942 121),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3951,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1469,Z2336,(R u57 Z3112 57)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4062,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R u96 (R Z1658 u92 92) 96),Z2473,(R u96 Z3308 96)⟩,⟨⟨(R u71 Z733 71),Z4155,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 Z1906 37),(R Z2696 u84 84),Z3610⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2166 u122 122),Z2841,Z3801⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3971,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u96 Z1528 96),Z2365,Z3158⟩,⟨⟨(R u91 (R u73 Z535 73) 91),Z4106,(R u91 (R u73 Z535 73) 91),(R u91 (R u73 Z535 73) 91)⟩,Z1737,(R u121 Z2516 121),Z3337⟩,⟨(R Z779 u32 32),Z1958,Z2757,Z3660⟩,⟨Z1126,(R Z2220 u123 123),Z2886,Z3833⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3991 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1545 90),Z2383,Z3231⟩,⟨⟨Z602,Z4123,Z602,Z602⟩,(R (R Z1814 u67 67) u97 97),Z2583,Z3432⟩,⟨Z864,Z2031,Z2783,Z3712⟩,⟨(R u71 Z1174 71),Z2263,(R u57 Z2920 57),Z3877⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4011,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u91 Z1590 91),Z2418,Z3291⟩,⟨⟨Z678,Z4139,Z678,Z678⟩,Z1868,Z2636,Z3510⟩,⟨Z971,(R u121 Z2096 121),Z2807,Z3761⟩,⟨(R Z1231 u84 84),Z2299,(R u57 Z3002 57),Z3921⟩⟩⟩,⟨⟨⟨⟨Z160,Z3955,Z160,Z160⟩,(R Z1494 u89 89),Z2342,(R u57 Z3123 57)⟩,⟨⟨Z479,Z4085,Z479,Z479⟩,(R u37 (R u1 Z1678 1) 37),Z2482,Z3318⟩,⟨⟨(R u71 Z745 71),Z4159,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 Z1911 37),Z2722,Z3632⟩,⟨Z1098,Z2170,Z2855,Z3820⟩⟩,⟨⟨⟨Z289,Z3975,Z289,Z289⟩,(R u90 Z1532 90),Z2369,(R Z3183 u58 58)⟩,⟨⟨(R u28 Z558 28),Z4110,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1755,Z2541,Z3372⟩,⟨Z791,(R u37 (R u7 Z1974 7) 37),Z2764,Z3666⟩,⟨(R u7 Z1143 7),Z2251,Z2895,Z3859⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z3995 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1569,Z2389,(R Z3235 u64 64)⟩,⟨⟨Z628,Z4127,Z628,Z628⟩,(R (R Z1839 u44 44) u52 52),(R Z2591 u122 122),Z3443⟩,⟨Z876,Z2049,Z2791,Z3718⟩,⟨Z1186,Z2267,(R u57 Z2924 57),Z3881⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z4015,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R u96 Z1634 96),Z2434,Z3296⟩,⟨⟨Z699,Z4143,Z699,Z699⟩,(R u37 Z1875 37),(R Z2644 u123 123),Z3521⟩,⟨(R u28 Z981 28),(R u121 (R u73 Z2109 73) 121),Z2813,Z3775⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u101 Z2311 101),Z3052,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),(R Z3940 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u101 Z2322 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z451,Z4055,Z451,Z451⟩,(R u96 Z1646 96),(R (R Z2458 u44 44) u64 64),Z3301⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,(R u101 Z1891 101),Z2678,Z3534⟩,⟨Z1028,(R (R Z2141 u44 44) u58 58),Z2830,Z3783⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R Z3960 u84 84),(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,Z1500,Z2347,(R u121 Z3138 121)⟩,⟨⟨(R (R Z514 u9 9) u27 27),Z4095,(R (R Z514 u9 9) u27 27),(R (R Z514 u9 9) u27 27)⟩,Z1727,Z2487,Z3325⟩,⟨⟨Z759,Z4164,Z759,Z759⟩,(R u101 Z1933 101),(R u101 Z2738 101),Z3645⟩,⟨Z1105,(R Z2195 u44 44),Z2869,Z3826⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3980 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 (R u90 Z1538 90) 96),Z2376,Z3200⟩,⟨⟨Z585,Z4115,Z585,Z585⟩,Z1765,(R (R Z2565 u52 52) u58 58),Z3386⟩,⟨(R u96 Z800 96),Z2011,Z2769,Z3690⟩,⟨(R u71 Z1161 71),Z2256,Z2906,Z3864⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4003,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u96 Z1582 96),Z2401,Z3252⟩,⟨⟨Z652,Z4132,Z652,Z652⟩,Z1852,(R Z2615 u52 52),Z3475⟩,⟨Z917,Z2057,Z2796,Z3733⟩,⟨Z1201,Z2272,(R (R u57 Z2929 57) u58 58),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3948,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1414 28),Z2332,(R u57 Z3106 57)⟩,⟨⟨(R u73 Z467 73),Z4059,(R u73 Z467 73),(R u73 Z467 73)⟩,(R u96 (R Z1655 u92 92) 96),Z2465,(R u96 Z3305 96)⟩,⟨⟨(R u7 Z722 7),Z4152,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 Z1901 101),Z2685,Z3587⟩,⟨(R Z1049 u5 5),Z2156,Z2836,Z3789⟩⟩,⟨⟨⟨Z261,Z3968,Z261,Z261⟩,Z1520,Z2358,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z525 91),Z4103,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1732,(R u57 Z2497 57),Z3331⟩,⟨Z771,(R u101 Z1939 101),Z2753,Z3654⟩,⟨Z1115,Z2205,(R Z2882 u52 52),Z3830⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3988 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1542 96),Z2380,(R Z3209 u122 122)⟩,⟨⟨(R Z597 u92 92),Z4120,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1791,Z2570,Z3425⟩,⟨(R u96 Z804 96),Z2028,Z2773,Z3707⟩,⟨(R u71 Z1169 71),Z2260,Z2910,Z3874⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4008,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 (R u91 Z1586 91) 96),Z2412,(R Z3260 u123 123)⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,Z1865,Z2624,Z3501⟩,⟨(R Z943 u27 27),(R u57 Z2070 57),Z2803,Z3758⟩,⟨(R u96 Z1222 96),(R u37 Z2278 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3907⟩⟩⟩,⟨⟨⟨⟨Z141,Z3952,Z141,Z141⟩,Z1470,Z2339,(R u57 Z3116 57)⟩,⟨⟨(R u73 Z473 73),Z4063,(R u73 Z473 73),(R u73 Z473 73)⟩,(R u37 (R u1 Z1666 1) 37),Z2474,(R u96 Z3309 96)⟩,⟨⟨(R u71 Z736 71),Z4156,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 Z1907 37),(R Z2697 u84 84),Z3612⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2167 u122 122),Z2843,Z3805⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3972,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1529 96),Z2366,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u91 Z538 91),Z4107,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1749,(R u121 Z2519 121),Z3339⟩,⟨(R Z783 u32 32),(R u37 (R u7 Z1962 7) 37),Z2758,Z3661⟩,⟨Z1128,(R Z2221 u123 123),Z2890,Z3835⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z3992 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1546,Z2385,(R Z3232 u64 64)⟩,⟨⟨Z609,Z4124,Z609,Z609⟩,(R (R Z1817 u67 67) u97 97),Z2586,Z3437⟩,⟨Z865,Z2033,Z2784,Z3713⟩,⟨(R u71 Z1175 71),Z2264,(R u57 Z2921 57),Z3878⟩⟩,⟨⟨⟨Z386,Z4012,Z386,Z386⟩,(R u91 Z1592 91),Z2420,Z3292⟩,⟨⟨Z679,Z4140,Z679,Z679⟩,Z1869,Z2639,Z3514⟩,⟨(R u28 Z972 28),(R u121 (R u73 Z2100 73) 121),Z2808,Z3762⟩,⟨(R u57 Z1253 57),(R u101 Z2304 101),(R u57 Z3010 57),Z3923⟩⟩⟩,⟨⟨⟨⟨Z161,Z3956,Z161,Z161⟩,(R Z1495 u89 89),Z2343,(R u57 Z3124 57)⟩,⟨⟨(R u90 Z482 90),Z4087,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1712,Z2483,Z3319⟩,⟨⟨(R u71 Z748 71),Z4160,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 Z1912 37),(R u101 Z2729 101),Z3633⟩,⟨Z1099,Z2188,Z2856,Z3821⟩⟩,⟨⟨⟨Z293,Z3976,Z293,Z293⟩,(R u90 Z1533 90),Z2370,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u28 Z560 28),Z4111,(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R Z1760 u66 66) u97 97),Z2547,Z3380⟩,⟨(R u96 Z794 96),(R u101 (R u71 Z1988 71) 101),Z2765,Z3668⟩,⟨(R u7 Z1145 7),Z2252,Z2896,Z3860⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z3996 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1574 u27 27) u32 32),Z2392,(R Z3236 u64 64)⟩,⟨⟨(R u73 Z631 73),Z4128,(R u73 Z631 73),(R u73 Z631 73)⟩,(R (R Z1842 u44 44) u52 52),(R Z2592 u122 122),Z3446⟩,⟨Z877,Z2051,Z2792,Z3719⟩,⟨Z1189,Z2268,(R u57 Z2925 57),Z3882⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4016,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R u96 Z1635 96),Z2435,(R u96 Z3297 96)⟩,⟨⟨Z700,Z4144,Z700,Z700⟩,(R u37 Z1879 37),(R Z2646 u123 123),Z3524⟩,⟨(R Z993 u52 52),Z2117,Z2815,Z3776⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u101 Z2313 101),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
