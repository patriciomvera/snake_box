import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 16644595832) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 66527500754985)) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (lf 130304812916909) (lf 1053962173398220994) (lf 110016824868412175078228012)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 999917878962077846) (lf 712759)) (node (node (lf 35736342700049) (lf 125355869110316) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311917) (lf 12913153249393488019486) (lf 3547567))) (node (node (node (lf 1597603) (lf 3490121) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 15033172047) (lf 57727649128457) (lf 57727649128457)) (lf 125908377182341) (lf 136905372803303)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 10268893321) (lf 136349643374616) (lf 10268893321) (lf 10268893321)) (lf 101717107859607) (lf 123709622395033) (lf 16846119099)) (node (node (lf 1335331) (lf 126456051843126) (lf 1335331) (lf 1335331)) (lf 139100905906333) (lf 12986944728738600452128) (lf 3424531))) (node (node (node (lf 188423) (lf 3539285) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (lf 12101532530700077023240) (lf 9150666052579048063144)) (node (node (lf 7674638256168252833928) (lf 11543830572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 123709085556881) (lf 132507192058031)) (node (node (lf 981871590655615122) (lf 15436316774) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 14967070875) (lf 1827007)) (node (node (lf 24741763391493) (lf 136351925076026) (lf 24741763391493) (lf 24741763391493)) (lf 12953575607) (lf 59930162274341) (lf 3359011))) (node (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (node (lf 1053944579064430763) (lf 138553766936676) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 647245) (lf 1941613)) (node (node (lf 14295441541) (lf 14228185172) (lf 14295441541) (lf 14295441541)) (lf 97318390276241) (lf 186923151433796) (lf 16175177961)) (node (node (lf 4228112407) (lf 125355600674856) (lf 4228112407) (lf 4228112407)) (lf 1414164371881812010) (lf 121510733455517) (lf 16712081601)) (node (node (lf 125905424130181) (lf 13423370312) (lf 125905424130181) (lf 125905424130181)) (lf 11806208975238779502624) (lf 131407143526567) (lf 3522861)))) (node (node (node (node (lf 155655) (lf 3473729) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 13893173320) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 66527500738633)) (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (lf 8707655931444491223180) (lf 7315529805) (lf 139104127639781)) (node (node (lf 118209782145171) (lf 105563317338136) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 136903762043093) (lf 16712016057)) (node (node (lf 10625756950164884619280) (lf 138550008840236) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 106115557187757) (lf 15101321431) (lf 3178765))) (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331913224) (lf 15435874383) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1630279) (lf 136904835915945)) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 909391) (lf 9298240007368015970476)) (node (node (lf 14563877001) (lf 12215091254) (lf 14563877001) (lf 14563877001)) (lf 855785096552530086) (lf 9150562459341049888920) (lf 208915598770236)) (node (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (lf 35738356244527) (lf 15101305049) (lf 3375385))) (node (node (node (lf 1237127) (lf 3277149) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 126458199326806) (lf 58827831877675) (lf 58827831877675)) (lf 119311039013063) (lf 1925227)) (node (node (lf 1237139) (lf 12483354682) (lf 1237139) (lf 1237139)) (lf 62126769446957) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 10537361549) (lf 94569274638376) (lf 10537361549) (lf 10537361549)) (lf 16711688377) (lf 1810525) (lf 2072817)) (node (node (lf 10773348923200854310916) (lf 109964048269376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 105015911309471) (lf 13134568226422339960868) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 3506533) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416805) (lf 136355548954736) (lf 59926672416805) (lf 59926672416805)) (lf 876623) (lf 68726792478821)) (node (node (lf 1745029) (lf 15033491552) (lf 1745029) (lf 1745029)) (lf 132503030833297) (lf 14832836821) (lf 2056419)) (node (node (lf 12819112095) (lf 138549740404776) (lf 12819112095) (lf 12819112095)) (lf 138001528627387) (lf 139103322218653) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 14228676692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187619047604256) (lf 1044962122311188646) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447494) (lf 126457259802696) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 97926681115943859833552900) (lf 66528037642281)) (node (node (lf 647215) (lf 3375481) (lf 647215) (lf 647215)) (lf 1433647) (lf 7315628109) (lf 132507057823949)) (node (node (lf 1253401) (lf 10201194520) (lf 1253401) (lf 1253401)) (lf 1515685) (lf 123709622509721) (lf 2072827)) (node (node (lf 106113677910169) (lf 13087719478) (lf 106113677910169) (lf 106113677910169)) (lf 103916399599773) (lf 122610245099679) (lf 3162383))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (node (lf 128105521160359) (lf 16643981391) (lf 128105521160359) (lf 128105521160359)) (lf 8486430125394151096454) (lf 136904835899593)) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 1958095) (lf 62129856929895)) (node (node (lf 1270064574955216914) (lf 1597596) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 855784546461073558) (lf 6241869851) (lf 16980599005)) (node (node (lf 11476983971) (lf 12482895930) (lf 11476983971) (lf 11476983971)) (lf 11732417495893667069982) (lf 15772459235) (lf 3490073))) (node (node (node (lf 22541666164741) (lf 3277151) (lf 22541666164741) (lf 22541666164741)) (node (lf 96218878664867) (lf 125359358771296) (lf 96218878664867) (lf 96218878664867)) (lf 128107668906181) (lf 16040960235)) (node (node (lf 14161207443) (lf 1597447) (lf 14161207443) (lf 14161207443)) (lf 62125695639569) (lf 14698602707) (lf 13577312605488510992432)) (node (node (lf 14832345229) (lf 11274838056) (lf 14832345229) (lf 14832345229)) (lf 106115288604825) (lf 53332555767885) (lf 2040033)) (node (node (lf 11611185315) (lf 117660629778496) (lf 11611185315) (lf 11611185315)) (lf 12819292335) (lf 1062977070778040516) (lf 3375401))) (node (node (node (lf 7379454317793297612932) (lf 3359083) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 90673421184014633310388236) (lf 1679555) (lf 62129722662989)) (node (node (lf 30238247673875) (lf 15436144742) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827497320616) (lf 1761367) (lf 1859763)) (node (node (lf 14966579355) (lf 11543273516) (lf 14966579355) (lf 14966579355)) (lf 9224227824150620029082) (lf 139103053652125) (lf 3252619)) (node (node (lf 30239724216359) (lf 15033983072) (lf 30239724216359) (lf 30239724216359)) (lf 7121298999747529801888) (lf 62129454243941) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 14227767375) (lf 26940786663433) (lf 26940786663433)) (lf 117111478853765) (lf 132506789404901)) (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 15906480325) (lf 132507057627309)) (node (node (lf 153933305790472) (lf 123155503644696) (lf 153933305790472) (lf 153933305790472)) (lf 34638307581975) (lf 123709622493385) (lf 2056427)) (node (node (lf 123705863905425) (lf 116560447045686) (lf 123705863905425) (lf 123705863905425)) (lf 16980123837) (lf 1843297) (lf 3293455))) (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 117661971955796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120437257) (lf 136905372803241)) (node (node (lf 14026940553) (lf 1278087) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 62128917192721) (lf 13503516619794991923246)) (node (node (lf 120407060603027) (lf 14228357204) (lf 120407060603027) (lf 120407060603027)) (lf 16711622839) (lf 16846135515) (lf 2056415)) (node (node (lf 8338730055520019054755) (lf 123157785346106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405471) (lf 15772442787) (lf 3178785))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 138553498501216) (lf 129205167038635) (lf 129205167038635)) (lf 8560226109437932765320) (lf 16040943843)) (node (node (lf 14295474323) (lf 13422878792) (lf 14295474323) (lf 14295474323)) (lf 106114751783085) (lf 1744981) (lf 16175194349)) (node (node (lf 2214846487) (lf 13892911144) (lf 2214846487) (lf 2214846487)) (lf 34638710399019) (lf 12839492374438441861196) (lf 1843393)) (node (node (lf 95119098552453) (lf 131954281152576) (lf 95119098552453) (lf 95119098552453)) (lf 35738356260913) (lf 1062977070777794724) (lf 3522857))) (node (node (node (lf 95118293082253) (lf 3162479) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 1925327) (lf 62129722466349)) (node (node (lf 47832447000599) (lf 16644104312) (lf 47832447000599) (lf 47832447000599)) (lf 1499315) (lf 118211661586583) (lf 991319)) (node (node (lf 1318945) (lf 13892943916) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 9298167940976408625308) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 15436636262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1614019) (lf 66528037642343) (lf 3244351))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 16912449603) (lf 127005875314855) (lf 127005875314855)) (lf 46734412161093) (lf 66528037642341)) (node (node (lf 918828892453707908) (lf 3375473) (lf 918828892453707908) (lf 918828892453707908)) (lf 130304007577741) (lf 1679437) (lf 132507057873125)) (node (node (lf 118207768879251) (lf 94568200896536) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 999917328870719638) (lf 2039929)) (node (node (lf 53328528744465) (lf 126455380754476) (lf 53328528744465) (lf 53328528744465)) (lf 1423205656064114732) (lf 12913148743045081579550) (lf 3178761))) (node (node (node (lf 873787397950718084) (lf 3162443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920688686960707141640) (lf 15034081376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7822338331541218279556) (lf 132506789404873)) (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 663631) (lf 9298240007368016167116)) (node (node (lf 12416393367) (lf 138548666662936) (lf 12416393367) (lf 12416393367)) (lf 105015642841255) (lf 136904298930329) (lf 2072701)) (node (node (lf 2617548835) (lf 131953610063926) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401632412) (lf 1585320401457250336) (lf 3490067))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 25841543503907) (lf 136353669906516) (lf 25841543503907) (lf 25841543503907)) (lf 12101532530700077006856) (lf 8855486620552901755048)) (node (node (lf 1204243) (lf 12214255623) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 123709085524113) (lf 16040943847)) (node (node (lf 981886983952629915) (lf 16107405424) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297241) (lf 14698569883) (lf 16846282975)) (node (node (lf 55528357437477) (lf 138550948364346) (lf 55528357437477) (lf 55528357437477)) (lf 12953575599) (lf 1603340847951945796) (lf 3506467))) (node (node (node (lf 110512261111941) (lf 3391845) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053944579064422562) (lf 131956831289446) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 745549) (lf 62129722712165)) (node (node (lf 1745049) (lf 14362001415) (lf 1745049) (lf 1745049)) (lf 132503030833321) (lf 186923151433796) (lf 16175177905)) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (lf 1414164371881811994) (lf 139103053766813) (lf 16711950529)) (node (node (lf 11611185285) (lf 1597519) (lf 11611185285) (lf 11611185285)) (lf 1441187619047702576) (lf 131407143297191) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3506497) (lf 286727) (lf 286727)) (node (lf 127005875364007) (lf 116561655005256) (lf 127005875364007) (lf 127005875364007)) (lf 55531042021381) (lf 66527500738601)) (node (node (lf 253959) (lf 3482023) (lf 253959) (lf 253959)) (lf 8707709976289488486540) (lf 5436448781) (lf 130307900350637)) (node (node (lf 118209782210711) (lf 10201096216) (lf 118209782210711) (lf 118209782210711)) (lf 1515699) (lf 119311441764505) (lf 16711884985)) (node (node (lf 10625756967207516225552) (lf 102266795671606) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12685107373) (lf 123710025162911) (lf 3195149))) (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 15436734566) (lf 97318121824421) (lf 97318121824421)) (lf 98531217821735768159698950) (lf 128108608430249)) (node (node (lf 1140957193) (lf 3473789) (lf 1140957193) (lf 1140957193)) (lf 11745452199) (lf 1712335) (lf 9298226494919463764140)) (node (node (lf 7969822190145161576584) (lf 12483526714) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530070) (lf 9150593986187708924056) (lf 208915598639164)) (node (node (lf 11476967587) (lf 12482797626) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 15101272225) (lf 3408153))) (node (node (node (lf 1368199) (lf 3162463) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 131955757547606) (lf 58827831894059) (lf 58827831894059)) (lf 128107668906183) (lf 7449976939)) (node (node (lf 1269907) (lf 12885426183) (lf 1269907) (lf 1269907)) (lf 62125695672337) (lf 14430150867) (lf 62129722695729)) (node (node (lf 14832345243) (lf 100066832859176) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 53332555817045) (lf 2072801)) (node (node (lf 95119098552483) (lf 12885549120) (lf 95119098552483) (lf 95119098552483)) (lf 12819325111) (lf 130307766132963) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 3539301) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723173) (lf 138554572243056) (lf 59927477723173) (lf 59927477723173)) (lf 876635) (lf 59930565189677)) (node (node (lf 954848893111255172) (lf 15301640199) (lf 954848893111255172) (lf 954848893111255172)) (lf 106114751733905) (lf 14564368581) (lf 2056403)) (node (node (lf 14966595743) (lf 100067101294636) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 139103053717709) (lf 3187075)) (node (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (lf 1441187618913386528) (lf 1071984270166769830) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 131954818023496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111747322053) (lf 62129453998121)) (node (node (lf 9961593105864873607174) (lf 3408249) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 14027432133) (lf 132507057823917)) (node (node (lf 18143619768329) (lf 13892780056) (lf 18143619768329) (lf 18143619768329)) (lf 1548453) (lf 136903762043081) (lf 16980599019)) (node (node (lf 106113677893777) (lf 109963377180726) (lf 106113677893777) (lf 106113677893777)) (lf 139100906021021) (lf 14967070879) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 128105521225897) (lf 16644694136) (lf 128105521225897) (lf 128105521225897)) (lf 8486466157489704943750) (lf 136904835899561)) (node (node (lf 5436219409) (lf 10200743943) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 1712209) (lf 62129856929839)) (node (node (lf 102815008792731) (lf 13423050824) (lf 102815008792731) (lf 102815008792731)) (lf 12953526455) (lf 6376087579) (lf 16980484317)) (node (node (lf 12013854883) (lf 13893058618) (lf 12013854883) (lf 12013854883)) (lf 11732412989545260630046) (lf 15369789603) (lf 3522841))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (lf 119310502109321) (lf 15906726115)) (node (node (lf 14161240211) (lf 1105987) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 14430134419) (lf 13577312605488510795824)) (node (node (lf 8117414157133615939724) (lf 13087604776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614182553) (lf 68725987057749) (lf 2040001)) (node (node (lf 125905692565667) (lf 123158187999296) (lf 125905692565667) (lf 125905692565667)) (lf 12819292319) (lf 1062977070778040484) (lf 3408169))) (node (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (lf 90673421238059478307651596) (lf 1794253) (lf 62129722662957)) (node (node (lf 47830433718291) (lf 16107044871) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497320592) (lf 119311441748167) (lf 1728691)) (node (node (lf 12819095703) (lf 13087637548) (lf 12819095703) (lf 12819095703)) (lf 9224227824150619963546) (lf 9298167940976811344076) (lf 3285391)) (node (node (lf 56628003282983) (lf 15301640259) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 66527500755045) (lf 3195197)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 14228774996) (lf 57727112241161) (lf 57727112241161)) (lf 125907571875973) (lf 136904835916005)) (node (node (lf 1695889) (lf 3506553) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 13758931085) (lf 139104127590605)) (node (node (lf 1261025489527685128) (lf 125354526933016) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228309015) (lf 136903762026697) (lf 2056411)) (node (node (lf 8265006124671624773784) (lf 117659958689846) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12684992669) (lf 53332555735073) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 123159530176596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 57729259970569) (lf 132506789159081)) (node (node (lf 11879587985) (lf 11274616839) (lf 11879587985) (lf 11879587985)) (lf 62125695688749) (lf 101553310987325458780586000) (lf 132507192090855)) (node (node (lf 120409073885339) (lf 14362574934) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 14832853147) (lf 2056383)) (node (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (lf 12953575611) (lf 8634112179769926238370) (lf 3211553))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082649251) (lf 126459138850916) (lf 102816082649251) (lf 102816082649251)) (lf 8560262138234951729288) (lf 16040943787)) (node (node (lf 1745043) (lf 1105999) (lf 1745043) (lf 1745043)) (lf 132503030849709) (lf 186923151433796) (lf 132507192107185)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 34638710399003) (lf 12839492372788973043788) (lf 16980582593)) (node (node (lf 125905692598437) (lf 136352327729216) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260897) (lf 1892455) (lf 3195179))) (node (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (lf 97318390292621) (lf 1794243) (lf 68726792429645)) (node (node (lf 84023517438318590189256710) (lf 16912449543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1532083) (lf 999917878962176198) (lf 991287)) (node (node (lf 35736342749209) (lf 116559775957036) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 1826911) (lf 3449251)) (node (node (lf 100616656707747) (lf 16107044931) (lf 100616656707747) (lf 100616656707747)) (lf 1630403) (lf 62129454243913) (lf 3277119))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 16913031292) (lf 100617059360931) (lf 100617059360931)) (lf 55531042054213) (lf 62129454227529)) (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (lf 6936768500368374268044) (lf 5436448837) (lf 139104396091627)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 123709622509781) (lf 25233924200)) (node (node (lf 53330676293657) (lf 131952938975276) (lf 53330676293657) (lf 53330676293657)) (lf 1423205656265465900) (lf 123710025195735) (lf 3211529))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 10920940892388331929636) (lf 15301640271) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8412670170696942895236) (lf 132506789404841)) (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 647239) (lf 9298240007368016167084)) (node (node (lf 14563877015) (lf 11275567144) (lf 14563877015) (lf 14563877015)) (lf 105015642742935) (lf 136903761928345) (lf 68726792364093)) (node (node (lf 2885984291) (lf 136351656640566) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 1585320401323032608) (lf 3211543))) (node (node (node (lf 581639) (lf 3178845) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 138552693194836) (lf 32438747504683) (lf 32438747504683)) (lf 119310502125765) (lf 9150666052579047833768)) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 8855446076609906966728) (lf 16040911023)) (node (node (lf 981886983952621714) (lf 16644276344) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526441) (lf 16846119067) (lf 137454927200446)) (node (node (lf 55528088969221) (lf 12885450816) (lf 55528088969221) (lf 55528088969221)) (lf 12953575583) (lf 1603340847951945764) (lf 3227941))) (node (node (node (lf 92919001391241) (lf 3424613) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (lf 876621) (lf 68727060930667)) (node (node (lf 1286277) (lf 14362402902) (lf 1286277) (lf 1286277)) (lf 106114751766673) (lf 119311307530437) (lf 16175145137)) (node (node (lf 6375858207) (lf 131952670539816) (lf 6375858207) (lf 6375858207)) (lf 1414163272302936090) (lf 123709890928845) (lf 16175079617)) (node (node (lf 15369347237) (lf 1695939) (lf 15369347237) (lf 15369347237)) (lf 1441187619047702560) (lf 1071984270166999238) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 123158724870216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926090784102505085681668) (lf 57731139051561)) (node (node (lf 385055) (lf 3539313) (lf 385055) (lf 385055)) (lf 8707709974640019669132) (lf 6241755205) (lf 139104127639725)) (node (node (lf 6715326495144419672198) (lf 13087473688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466533) (lf 123709622509769) (lf 136904835801273)) (node (node (lf 106113677910173) (lf 105565330604086) (lf 106113677910173) (lf 106113677910173)) (lf 12685107357) (lf 15101321375) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222823) (lf 16107044943) (lf 101716705222823) (lf 101716705222823)) (lf 127008023060679) (lf 132506789388489)) (node (node (lf 2214731785) (lf 3506557) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 1695943) (lf 9298240007367613317292)) (node (node (lf 1269787) (lf 12886179904) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 12013838499) (lf 13087752250) (lf 12013838499) (lf 12013838499)) (lf 35738356211759) (lf 8302034753247350751392) (lf 3424537))) (node (node (node (lf 1630343) (lf 3211615) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 136353804124246) (lf 58827831861283) (lf 58827831861283)) (lf 119310502125705) (lf 7449960491)) (node (node (lf 1728659) (lf 12886007872) (lf 1728659) (lf 1728659)) (lf 35737416572945) (lf 14698586323) (lf 62129722499121)) (node (node (lf 10805813389) (lf 102265856147496) (lf 10805813389) (lf 10805813389)) (lf 16711622825) (lf 68725987057755) (lf 2072769)) (node (node (lf 11342749859) (lf 13893107776) (lf 11342749859) (lf 11342749859)) (lf 12819325103) (lf 130307497681093) (lf 3309863))) (node (node (node (lf 6198790635083801870468) (lf 3228009) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90671650296583557193433100) (lf 138555109113976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12175328519692063703106) (lf 68726792478765)) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 14832804037) (lf 2056371)) (node (node (lf 10671579287) (lf 102266124582956) (lf 10671579287) (lf 10671579287)) (lf 7010609527555859234970) (lf 121510330736797) (lf 3195139)) (node (node (lf 25841275035683) (lf 14362894422) (lf 25841275035683) (lf 25841275035683)) (lf 12953575613) (lf 1071983720075411622) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 136352864600136) (lf 1384489) (lf 1384489)) (lf 125907840344261) (lf 66527500509225)) (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (lf 4228259887) (lf 15906513101) (lf 139104396091597)) (node (node (lf 1261025489527685128) (lf 116558433779736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103366442500260) (lf 119311441666201) (lf 16980599003)) (node (node (lf 123705863938193) (lf 12214460470) (lf 123705863938193) (lf 123705863938193)) (lf 12953559213) (lf 14967038111) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 16912449615) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1646665) (lf 128108474212521)) (node (node (lf 9731940489) (lf 10201653272) (lf 9731940489) (lf 9731940489)) (lf 8781505959783715651750) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 1278031) (lf 120407194837147) (lf 120407194837147)) (lf 12416639145) (lf 1558297154291458074) (lf 1139548160517701820)) (node (node (lf 15235080355) (lf 116560715481146) (lf 15235080355) (lf 15235080355)) (lf 106115691405495) (lf 15772475619) (lf 3195163))) (node (node (node (lf 40133852274697) (lf 3342687) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (lf 8560262142083443769540) (lf 16846266603)) (node (node (lf 1253523) (lf 1597575) (lf 1253523) (lf 1253523)) (lf 91882494582086001678942224) (lf 14698569875) (lf 13577312605488242360368)) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (lf 9150449853405433495704) (lf 68725987057741) (lf 1974497)) (node (node (lf 15369281699) (lf 125357211287616) (lf 15369281699) (lf 15369281699)) (lf 7084410014100092207262) (lf 1044961022799544484) (lf 3424553))) (node (node (node (lf 1207006482650996740) (lf 3539307) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 90673421238057828838834188) (lf 1925325) (lf 68727060930637)) (node (node (lf 30238650343447) (lf 16107233392) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497287824) (lf 119311441649815) (lf 137454121795762)) (node (node (lf 14966579351) (lf 109962706092076) (lf 14966579351) (lf 14966579351)) (lf 9224218816401005428890) (lf 9298167940976811344028) (lf 3326211)) (node (node (lf 56628540153895) (lf 15302418532) (lf 56628540153895) (lf 56628540153895)) (lf 565315) (lf 57731273498697) (lf 3326269)))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 14362001487) (lf 26940786647049) (lf 26940786647049)) (lf 125908377247941) (lf 128108608659657)) (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 15906611405) (lf 139104127590573)) (node (node (lf 153933775577096) (lf 126454038577176) (lf 153933775577096) (lf 153933775577096)) (lf 1396149973036613654) (lf 136903762026649) (lf 2056379)) (node (node (lf 8265006124671624741008) (lf 123157516910646) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16980091053) (lf 1585320401457348688) (lf 3358995))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 125358553464916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101532530700077023300) (lf 136904835670185)) (node (node (lf 14027071633) (lf 11275395112) (lf 14027071633) (lf 14027071633)) (lf 35737416622121) (lf 101553901283135817486237712) (lf 16175194347)) (node (node (lf 120409073901723) (lf 15033663584) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 14967070931) (lf 1958111)) (node (node (lf 24741763391523) (lf 126456320278586) (lf 24741763391523) (lf 24741763391523)) (lf 106115691372719) (lf 1876069) (lf 3244321))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167022243) (lf 131956697071716) (lf 129205167022243) (lf 129205167022243)) (lf 8560262142083443769480) (lf 15772442795)) (node (node (lf 1286297) (lf 1695879) (lf 1286297) (lf 1286297)) (lf 106114751783081) (lf 22817767509) (lf 16175194345)) (node (node (lf 2080595991) (lf 117659019165736) (lf 2080595991) (lf 2080595991)) (lf 33539064422427) (lf 123709890977949) (lf 16980385985)) (node (node (lf 11342749829) (lf 138551351017536) (lf 11342749829) (lf 11342749829)) (lf 35738356162593) (lf 61029808136231) (lf 3391789))) (node (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (lf 130303739125901) (lf 1925315) (lf 68726792429613)) (node (node (lf 84023517546408279848181766) (lf 16912539772) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1466531) (lf 999917878962176150) (lf 843863)) (node (node (lf 53328528793625) (lf 117659287601196) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311931) (lf 53332690034775) (lf 3482023)) (node (node (lf 127004935774371) (lf 16107724912) (lf 127004935774371) (lf 127004935774371)) (lf 1728707) (lf 62129454243881) (lf 3309887))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 13422420040) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692805) (lf 62129454227497)) (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 6241787981) (lf 132507057873069)) (node (node (lf 118209782161559) (lf 102264782405656) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 119311441764553) (lf 16712016089)) (node (node (lf 53330676293649) (lf 136350985551916) (lf 53330676293649) (lf 53330676293649)) (lf 12953559227) (lf 15101321435) (lf 3227913))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929608) (lf 15302516836) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8412670172895966150788) (lf 136904835915977)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 778319) (lf 8855504637150434525356)) (node (node (lf 101715631349911) (lf 11544002604) (lf 101715631349911) (lf 101715631349911)) (lf 7010591510958326464662) (lf 9150593986187843240088) (lf 208915598770268)) (node (node (lf 1306066984232058915) (lf 138550679928886) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356244535) (lf 15101321377) (lf 3277079))) (node (node (node (lf 1122439) (lf 3195229) (lf 1122439) (lf 1122439)) (node (lf 32438613270563) (lf 123159664394326) (lf 32438613270563) (lf 32438613270563)) (lf 128106595147973) (lf 9150666052578913616040)) (node (node (lf 150634838016019) (lf 12482723847) (lf 150634838016019) (lf 150634838016019)) (lf 35737416605713) (lf 8855378520966094717072) (lf 8855513644349823500462)) (node (node (lf 10805813403) (lf 16912711804) (lf 10805813403) (lf 10805813403)) (lf 12953526425) (lf 9224371956933029675162) (lf 2072825)) (node (node (lf 55528357404677) (lf 13087801408) (lf 55528357404677) (lf 55528357404677)) (lf 105015911309487) (lf 1603338648727093284) (lf 3326245))) (node (node (node (lf 110511187435657) (lf 3457381) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964965) (lf 138553901154406) (lf 59926403964965) (lf 59926403964965)) (lf 745551) (lf 62129722712109)) (node (node (lf 1745053) (lf 15033171975) (lf 1745053) (lf 1745053)) (lf 132504104607917) (lf 14295916741) (lf 8892402629997261095088)) (node (node (lf 10805829783) (lf 136350717116456) (lf 10805829783) (lf 10805829783)) (lf 1414164371814563866) (lf 123709890863261) (lf 1135043461647171776)) (node (node (lf 15369281669) (lf 14227767363) (lf 15369281669) (lf 15369281669)) (lf 11806208975238779502624) (lf 1071984270166999206) (lf 3408183)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 125357748158536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681079912863791333380) (lf 66528037642313)) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (lf 8707709976289488437388) (lf 5167947789) (lf 139104396091621)) (node (node (lf 7895918115861830975622) (lf 109961363914776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548473) (lf 136904298930391) (lf 136904768684216)) (node (node (lf 123705863954589) (lf 12214362166) (lf 123705863954589) (lf 123705863954589)) (lf 16980091067) (lf 14967070935) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 16107823216) (lf 101716168335497) (lf 101716168335497)) (lf 7896134315035445444742) (lf 132506789388457)) (node (node (lf 3288473609) (lf 3539325) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 1827023) (lf 1957999)) (node (node (lf 50031738707987) (lf 1278019) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 6376104027) (lf 16980599021)) (node (node (lf 15235063971) (lf 109963645616186) (lf 15235063971) (lf 15235063971)) (lf 35738356211743) (lf 15504023779) (lf 3473689))) (node (node (node (lf 1122313) (lf 3244383) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616866) (lf 138552827412566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128106595147913) (lf 1630363545496281130)) (node (node (lf 10403111059) (lf 548871) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 14295916691) (lf 13577312605488510992464)) (node (node (lf 14832378013) (lf 105564391079976) (lf 14832378013) (lf 14832378013)) (lf 16711622809) (lf 68725718605909) (lf 2040049)) (node (node (lf 125905424130211) (lf 116561118134336) (lf 125905424130211) (lf 125905424130211)) (lf 12819325087) (lf 130307766132933) (lf 3326247))) (node (node (node (lf 7379382255801213173892) (lf 3309929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307651620) (lf 1695949) (lf 68727060930661)) (node (node (lf 17044108140563) (lf 15435874311) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 990910679573217476) (lf 1859795)) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (lf 9224227824150620029098) (lf 139103053717661) (lf 3227907)) (node (node (lf 30239321546787) (lf 15033172035) (lf 30239321546787) (lf 30239321546787)) (lf 12953575601) (lf 1908841) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 138551887888456) (lf 22542605918217) (lf 22542605918217)) (lf 125908377215173) (lf 108807456308923179341512744)) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 14832738501) (lf 139104396091565)) (node (node (lf 153933775577110) (lf 117657945423896) (lf 153933775577110) (lf 153933775577110)) (lf 1499191) (lf 136903762043033) (lf 16980598971)) (node (node (lf 106113677861009) (lf 13893025846) (lf 106113677861009) (lf 106113677861009)) (lf 12953559197) (lf 8265145767599913156766) (lf 3260687))) (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 16913129596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 57729796874309) (lf 136905372803273)) (node (node (lf 11879456905) (lf 1277959) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 62128917192777) (lf 13503521126143398363182)) (node (node (lf 102814874558611) (lf 1695900) (lf 102814874558611) (lf 102814874558611)) (lf 12416639129) (lf 14832853203) (lf 2056431)) (node (node (lf 15235113123) (lf 117660227125306) (lf 15235113123) (lf 15235113123)) (lf 106115691405487) (lf 15504007331) (lf 3244315))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 129204227498147) (lf 136354475212896) (lf 129204227498147) (lf 129204227498147)) (lf 7969930299079227113608) (lf 15906726059)) (node (node (lf 1286291) (lf 13422362631) (lf 1286291) (lf 1286291)) (lf 97318524526761) (lf 8043744303020015894674) (lf 13577312604388730732592)) (node (node (lf 2214846491) (lf 11274936360) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 68725718556749) (lf 1974465)) (node (node (lf 11611218085) (lf 126456722931776) (lf 11611218085) (lf 11611218085)) (lf 1581121) (lf 1062975421309026468) (lf 3457321))) (node (node (node (lf 95117487743109) (lf 3178861) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307602444) (lf 1794255) (lf 68727060930605)) (node (node (lf 47830836387863) (lf 16643981319) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827363070096) (lf 122609976631447) (lf 991335)) (node (node (lf 14966841503) (lf 11543371820) (lf 14966841503) (lf 14966841503)) (lf 9224227823600260169882) (lf 9298167940976811278492) (lf 3350935)) (node (node (lf 88859811120685952419553286) (lf 15435874371) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 581699) (lf 57731273498665) (lf 3211583)))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 14362992726) (lf 57727112224777) (lf 57727112224777)) (lf 125907840311429) (lf 128108608659625)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 15906480269) (lf 130307497500845)) (node (node (lf 10805780631) (lf 131951596797976) (lf 10805780631) (lf 10805780631)) (lf 105015777091751) (lf 136904298930377) (lf 16846250171)) (node (node (lf 8265006124671490523280) (lf 125356540198966) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 16980091037) (lf 1585320401457348640) (lf 3391763))) (node (node (node (lf 73735) (lf 3490133) (lf 73735) (lf 73735)) (node (lf 8560118009301034107016) (lf 126458065109076) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532526851584983048) (lf 9150666052579048063176)) (node (node (lf 14027202705) (lf 11543085063) (lf 14027202705) (lf 14027202705)) (lf 62125695688745) (lf 101553901350691461298487312) (lf 16175194343)) (node (node (lf 120409073868947) (lf 15302099044) (lf 120409073868947) (lf 120409073868947)) (lf 101717107875993) (lf 16846151899) (lf 1958079)) (node (node (lf 55528088969251) (lf 131953878499386) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372703) (lf 59930430971973) (lf 3326241))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053937981860438178) (lf 136354743648356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443753096) (lf 9224444023324234498218)) (node (node (lf 1253509) (lf 14227767303) (lf 1253509) (lf 1253509)) (lf 132503030849705) (lf 22817710148) (lf 16175194289)) (node (node (lf 4228112411) (lf 123156577386536) (lf 4228112411) (lf 4228112411)) (lf 11584834534455803985946) (lf 139103053766869) (lf 16712081633)) (node (node (lf 15369314469) (lf 13422362691) (lf 15369314469) (lf 15369314469)) (lf 35738221944865) (lf 131407143526599) (lf 3440941))) (node (node (node (lf 112711552835717) (lf 3309935) (lf 112711552835717) (lf 112711552835717)) (lf 130304007577765) (lf 1925339) (lf 68726792233005)) (node (node (lf 84023517546408279781031942) (lf 10470227992) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466515) (lf 972895731106496662) (lf 843831)) (node (node (lf 53330676293663) (lf 123156845821996) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 53332690001951) (lf 3514795)) (node (node (lf 100617059377319) (lf 16643981379) (lf 100617059377319) (lf 100617059377319)) (lf 1859779) (lf 66527500755017) (lf 3326271))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc5e2cbc50b893026330873496130cb419582b11611301e301866f16e61c12602c4fd089a140a601cbfb16aa1caa600c37d0e512ffe1618b1a8ef712dc382877b11292c3e20284df161e170a5fec38d06292fee2a984dc97f303d40788a90970b0df45c24bf7880a170a5fac39b06292fce25b844297e32d5426e4bef8e522fb656586d697d707ec56b4be98c6617525f3c2e505b2029a433c8670b852c5e3938867962e219a5f2c39506292f8e33787288f5b225c3d647b3913a04743c0c7810f652f861648b1a8f271e4c0494bdf8196051258fc1710289218e040828c8faf2c7c3eb47798ef2218a3bec77d0fad2f7625e8bdb812620bc44f879097b320341f34bd784060ca258dcb1b0e091f5644b87d497ab126c2eb4bd39552175a5e8c6190ba52f3e58d8b5695270fa454987d4979b12dc0c2844307d22a4c40e4bcb896e16925e4c1090659209e413846c978f224c3824ab38fae222c3d74839956620e25e2cafd0fa52f0e08384fe978318f45dfc5250e1d2ef620286050b912eee0f582249773061408b4b9f819e2e7a5dbc6730b892ed620284de9767041c1954bb18802138a5d7c05902392eb6096817902a52eae19f832a9753187c2e94ba783f60ca25d2c41d0bad2e8e0e0822890530dec1f1477388da1dcc4144ba181020a3a5cfc16d02892e6e02c8705173604625cec705022e2e6e44d87b190ba1ec25ccc41b0ba92e5e196832901da0e9408b83e1172b2a4c3d64b9396ce078411d85d30baa126401a84229723184c5c7c4b708812e36083832c971716bc216861d0bd1067e313819e97130b2433b8b84970f187c11b4b85874e2e0e3948b8195360f8a431c8630b892dfe2fb81f504492df60c28ad50e51208e25a84b908da01d4411889f0f112dee18083b506e12de6065853b02812dde17d83148ed702c41128229053a024c3c8876b0f7220bc0c4805909752dd604983b30f2e21f43fd4b738fc61ca25b8c63316df078411d4b6d81c623fa5b5c5af082e2da630e85d496cf078421085d496cb161426884fa96c7038c49c4ab195621fb216fc2df014d17fe5b185ff12852d8e38285ef0c0618442fc860f127e24944a089330b5e1be437d893b125210b410185e88bff1c142ff89330bde1bdc37c86fb128224ec49486bf085a17942f585af040624fc30589248bff1c142f786150c1217fc492893f128216bc37d89290d7e080c2f34b6181760aa40534b5f8ed6208c2364b5d85a62d6e25c86d696b30dc42a08744833f10b458e86ef0bd1066e0cd8097033d2d5e30a870496ab22a441dc89710750f2609983c906e12d261298b4896a710b42814b51922a2d3e07388fe969b16cc2e94825904a11b25a5c38b06e12d261e3836e968f0dec4e14b4594b20e044bf4b4387d620145a0c7791072137a59fc3cd079e029a59ec1cb04690ee612a8374876f0edc1dc4b3b85ae029a59cc3cb06551f7e49280dd120116863ef883a8a6714cc29885a0878b24f43a5894687870f0c1e280a6966f154c2d24b3583fe029a599c255050d2cc60e7823a965f16bc2e84b2d83ca2cae34e85d296531bdc37c8963085a2572593c1d116412c961e9832a9647080c11d4b21873a0c5258fc77d11310dde38e8376963b10b427f4b1b952a0faa58cc67d0e512c5e44588aa962b07ec181832c9627008c588c3f907f6116a1dcc3b9014d2c3e433888b10792c3644286d6961707fc1de832e854f0a9c584c169014d2c1e25584ad08b92c1636b8b039072229c44242dd85ba029a580c6d70b922bfe4428afd914e218a57dc1cd06292be617e831495ef117422d8493084d1dee2d2877b10b12bd654a83e88f6b22843da47dd914e1f723efc8970fbd2b36566883895e718c438747db91421f6a578c4150bad2bbe0eb898093d327a40114aed91c2286c0534a7b93c2236453d4865912e2192575c9ad1192008a574c74b13a52b9e1a3834b129d2b9651d875114852b8e1a7834b12cd2b8637885d495bf05c40a04add8d6a2b6e3588ad9812611b43c988a110492b5e194832d02e6043a272c6ef09ca175256aca9b07d52b4e405885b90ba216a568c51d0e1d2b3e2cf88a5914a2b36453885695972a6444247eb8f021faa564c6330ba52b1e17c832a958b1c5c37a4ac3912e2252560c5af0c3e179a55fc16d019e043255ec3390e1d2aee26686f4957306141f44ab78ace15742404ab5899613ea559c8a70f552ac645888a2955f013c08d4aad812601743c8889f0f052aae0998370903703e408b479b90361dde04987770f352aa620084de954f1a4c0f285d2954b2a3426e4aa38d26174a41fc18507c91dfe3bf883e85170a3c14581ab04c52a7e0c28a9e95432a6c1f24a9f87ca2a763958a9b900a2a6645388a48fcb22c43f24013802600740f44a9787ca2a5644a8a93912e201a548c00f01261db445087928ee3003c3b7c7710edd2a3e4458866901b1e044064a8d900a2a2e45388389513025c04c83d4950f152426e4a85801e11b43b7888f104d2a0e3bc883909b91dd600787770ee92a061bc87288fc72294453889285ab024c16a8791113e1f8a53fc1d7062929f60ca818f014d29ee0e681dd004529e63128203047929de20284da88fb11f40114a75934217e44d14a7394e6296c2fc8a5c94e7180c2f98a6294e3267c30189a294df0dec1d382c907c5) (ReplayFast.packedGroup 6 0x31e263ecc7d14892f3602c82cf0c262f32640cbaf142d31f64a380e5073631f438580d7114231fe17e81d1062931f61d389230e021bfc5278a670ea21d3c52c8a6b030a0b3c1f48805100e2a2c3d68baf18ba285a634cc6907d131ee06b88a098f31bbc2f24c7781ae217263ac0d7116131ce06b802298e312d456c4c6f82a6035c0a24c6d830a2eba635c01f004221b2634c8070f5a2eba633c42d0bca1bbc27d4c5d8c4e3172632c6610dad1fbe3f7880490530b0c4144c63885a115a630c021003e2baa62fc021003e21d262ec42d023a013c554845a98b701645c848d1804223425fcc1f117f13166380893a98af16942d1854b0b053156010801f112d2fe60f78b92976f070c2e24b9b925a1d6c4a34a05858a1b5a3cdc7d5110d1296252879b085528060d0800e93fb070c5db49f985921b5a4fac92713e30dec49549ed8e8e251a4f4c61b0b5e27962ea85d30932108a4f1cb95023927860e18228938f09141b049918d8617924b9ca510c16257a4a9c2c11263199456c490d8eee2152478c3f310962a42476c7410b59239612a8c3f0041236e390854691b316c437a437786020f2c1bb43b786120c1c23d438986020f2c172c71d06dd0b661c482d905ca0eda469c9610cde25921dbc3b7014e04cc1b6453b8a761c8446988d5860e0dd2469c72108f604fc1848374827f04fc23d48d1803e22c2460c6930d0e008443948b984a6095442980a68ed7056c3b548b58c2a2e6a011c8f50045229e47488a6914323f4450489f916a227a44bc8f9112d223e462888e9117233444548b191c227a2444c8e5111121e6478887890eb22e443a487391da21ca438c8bd10e121b6460886c90bb236442e448191ba1202425c8db1095200601e880087f701341fd43f391a60fca219c4ad086510be256842e886312b4218485391ba214a215c4a507ee10aa240c8d5090100860108480802f005c240401f803e1202011c9fd0045229e4f8802291432814011489f921a008a44bca010045223e4c880229117271c011488993da008a43cc9f9004521d6498802290e727d4011487192a6008a436c973004521764f0802290a72794011484b93c6008a400c8d1004511ee23d802287f70fec01143f387e6008a1fec3fd004511c6238802287f30fe401143ff87fe008a3ffc8010ffd1fd640087f48f9f20043e747c790021f1a3dfc8010f7d1e3e400878e88db214c236409390a6024a423c88f10d91f2e44787ca8f8b223c3e24819911e2062412c8a11049003e450800e9087228442348139142204a3f9c8a10fe51e2e450878a8f23227c3c8482b913e21e2407c89f10951f6640787d88fc3203c3f047a1912e1e8240ec89710391e6645387988fdf229c3f7453590ba14d23cfc85d0f3d208642e88208f47222c3d1481f911622223e1c88b103d193e458864e8f3b22c43ce40c79162031a327c8710c9d1f0643a864e8f4721cc3274535908614d2236c82b08d9069e3e181a68f3b1f040d340c78f3a031a3d0c7a1018d1e7e3d180c68f331e7c06340938f32024a3c8c79101251e563ca80928ed7128c3b543bd867e0ef25c9c04117f1208e25188229713005c5c9477b8c1e1dea5acc72116b12c461c08b8895ef2c4457b4aad807e2ab2629c301065526b64d989ac833f144c0cf4c518be617125a4c30116911ade25486b683f3010c0fc41f7808607da25ec4a30979103e1fa840e8d7312a435c4583894e160a208c3f5082110361fa840c80bb00fc02e405b807e016a215c045085512ee25184ba897f128c25f4581894e160207fc04101fd03f602080fc81f7010407d476d87961db25b0c4b116c12c9e17e8b2688470fe4211406d808e01b2037c04700dd131e25584c6899312ac26444c589561312087c049021d0436024810c8423012c108420f8096083a363c4b10d8d0836025820c8427012c10944d787fa135a212c3f9084916ee1ff85ba8b2f12bc2cb443387f610ca217c3fb085d10c61fd843080e3011c0384c19855e30625bcc14b16f12afe0248abe989f10b42f24c4d8f4e0dce1b980928edb1c743a2400f8eda003a625c05f04693126305861114b9311e12b8286988b15ec3a247ed91621fb2153c0bb054d310e2d981b885d3042419542db85d20b6c0534c4184aa0dba61fc71f06dd1ede12b81b88edf04c4007876f0f6d30f626185ac9877042c1954c398092012c1984c378b121d1261acbf10e5530760838500864f307405383010092012c1934c1d93663072619c3010e3e09641b747e38fc61c9a618c6930bb130be0498791113e1ee243ec61112b91e5e216850086e721f43cb436d86e61bb41b64b358a7214ec1b84ab78df21bec4cd442787f2109a4d6c9ad156e24aa081c10309f90efe25884ad0bd50ef61958329020a2cd2175c3bf077a029a16ec2eb05b930b61e883d3014d30ae083812a985301940604c27923a30844874895912a225c454872a984b19f433b8a5c984712dc36b4b6f8b5e17922bcc62d0ba115d62bc84730ae9018e0318b6e9843080c5c54c1f8b5e304260ec8c9014d306e076857b09f9306632d825e982f072c12a8284982b09540dc4769913e1da40074815911e2052609c895112e221a3c3c88f0f0d304635f85e4981f16dc37a4b0b86762c2a416c82d08d930361a6870e958f0ce45634c0b82362e541f54b7f8bee)) (q (ReplayFast.packedGroup 6 0x207c3ec88910fda322c67e8825105a2d7c3c987f5102234242078d170b36045c67f8d1906ce0d8c12283849a330afc14e82a1044a17043684d17857e1b5436b829f0b82089268ac4bd106620c43b888251a2709341b34d118fea1dd412383849a1f0af4686c3a907d1342e25184a70b45342615f8899103e22743ec8059096e089c683c29f0da9341635986d10cc2199c39a8399073a25ba681c051005e08a2680c74d1395123626e848d09bd33fe64587a5818a03fc3d287b5026133f61fa84de99f705ec1d583e499f3333c3c8837310221e9c207800300a203fc08c4cf7857a0ea41f14cf58e9a1d244ec4cf38d3a1cd2678c2cd03020fa2677c17b02c6045a676c52f09b933ae3c8881109ba137c246840e99d330bc0c54ce789be102c0074ce599ae1724204882480e701cc4b4874712cd09f64ac827c995b039443849c7873e249213ec0170042007c4384073938e09f453680730e9e29aa5cbc4bd0b4501ce4d389c300e62912224c2cf030a32b41f5407392461d4c3a889dd14b20b3c670818507d620144038cad0fba2a2c3d687d5142e339419c8a610c621c3c3a88a590ea627740c28ce1059e0be447e8a37172e2ee408e81eb01da013c56383d10e7e30b403981bb09be251c20080d701ca17542d988a080e7277416786c9044a17f453385af0bca112422285d50ba20794330898905e201ca672c9dd059e33840c283eb100e1f5419c860705f22e5c0f582250376070c65489890736251a649c51f192533861bc837b195226244a38c7b83c6074463d4cdd874a2b1a66cc0c915ad09f64e3874704f9335e33185c4992303b408b4c8b8a9613722bcc4150af13216077811680e709dc03980c084fb09f464847c9882a18742e8427d84fa1cbe3a48a68893706c4198427d924226944e082cf0936297c303827d130e32ec66b464183f21f243c5807484fb09f44a245298a1a13ea13ec49b0d9209f432083d70d921cbc24d89c104fa14a2397cc85073a28cc38987150e5e315404081530622035c0a28c8b15b702842e5c09705e914a652f8a65073a181c52182cf12420be447c8a33146223dc4ff87350cc21a343508c5518fa039429681a1084e14a40e285cb142a1d2c52b818519b21bd40da8adb07d22014403880915fa1eb440f85c31772323c36884090d6a1ac46704adb874a0eac1d4833101da2ee43d587af15fa207c2e186d116ba102456d4cd989a2150c219852702a62bdc03c806c8b97181c02c84050b8621ac4348afd0fb220844428227087e177436845298c0e0b3c47c85c510d62bf440687d9110a323411486d70da2285402784b30d5e1164219874b0b1e295c3a28185074a0fa213ec39d05f228cc13e87130e2a3154040815318fa035c5cf8145041205bc198427d990a0e7417c8a330e6a1a343508c55062231f42db820903721bd413e854302a5126e16786c912420f5c4e0849b130e335c66c8cdd05f2337c29487110e6914a62f78809103e201c3d682cf124223e451986610e5e1a6c2e585cf0dae1bd462a84b309a214f4294861d08661d2c52b8527030a115c671c04f023914a64908a150a5232b42d68a5699bf1c4c344873499b333744908cd9038206f40dd82cf06f6335c404881f100e1eb440287dd146628c447b89ff19be29942fe87110e961cd452b86610d361a245ae8bb90dae1b4462a84b50d6a1ac42968ce1905a1ddc077877499bf0be447c8a330b5e17542e984990072198439786890dea3154066854307f203ac0a9820900e606e4120827299b30be43888945073e336439a4cdd873e251266cc2cf19ae20143ee837b14661984397869b0d1209dc62a8cd90dea16cc66dcc7d12893366039854302a6251266bc37b07d606143a58a56893728cc1ce81e50d3a1cd437487130e2a175c62a803909360a3414782a304c60bd400e8097028a054c07548d1802e234266ac39f1271334e0f580ed066131764e68c5c99a317b45154c5f802e317a667c041007e0462666c7ab19972a2c53b4cb3873232ca664c6510d8d331e194832d02e63316064810e9987061449e4cc1932e008400b801f111d32fe1678cbd830a32b41f44cbb900a070c3398778997312dc36a888d196f1e045d74cb581ae222a659c39f125932c62d7861b0ba532be31885130e1d32b640387ad18d932ae0768bb899530ce4653c2f90629329620085c6993f207c64f4b01858a19cc25b8b009947152c2a8882c9943198464fc6af0da13276202877f09bd326e2d787c3103e1b5c36a86610d5e17442f28401193310a421e4c97873e23fa64ac5131927189c38749c7938e324c536875313b9318600b8c609927271c3a38c9098ab005c62a4c918e9a276a647c05303060472646c0590c2608a2645ca331742008463e4c89823a045c0298b92818f03c4063469592f2261434a8c6b802e31aa62ec021003e005c44549c798ba27044908a6d1912261c1d38829100e1eb44018a3113fe1d2c52b81850fda0dec1d389c71772047402880531726091c1b04c8998ba29b418b83d706aa321e4a28c85964e31f607280d7112d31763a389c318fa262449183a710521c0452788070f5a3174289850f142e31b452c4c5d98ba248a641c6731779317662e8c818ea2296262ec3a71052201c3d688051516061464087010dfe299c5278c5d148931e628084ff0e7a) (ReplayFast.packedGroup 6 0x1c0c36483d70ece166442487051132207c4498afd151622743c087d9101a28dc51a8a0311f60c7c2ac852d025e06ec07280d7114211ac0108719173d11ae0408ba110c6054c15185cb028904be2358463059e3234112822900a2014c68386d5097620cc4178791075207b41f48771022604bc3cc4d07853e024c43f86f70d71335636886d7053e2f6e5ed84ba973f039406b84df114217042dc82570da21abc32f4559859e156466b8c8d044a08a402988450ce2209441887930976341a422c6d119ca0a7c3c94559859e322434086710cc617045af84e3108a1562340c6d10dae1adc34084dc8ab728dc0108017003e228218fc0730e061b243b386610da21abc18f86ed0e321cec38d86a3093e054c07280d7173e051445080a1012e074417a8315050a126c1aa431f863e1a8c239849f02a6035c0a2858d02de1d1218fc8fd08fe195c329831f03a2078c06b847c863f039406b88a105fa06e418a8355063e1d1437a858909ad03f603980fd122a156c30887491481156e66a855b136923463d98a1b0102054c06b80e5028a22c4050809705ea04c2421cd05100d1ece50d88d08ab7286450d88df0e221d343a58749139e28ec52082cf1a5a06143d9870506f6346c44d889912f60e941d4885b103e1cd433086a10d1a2d7436b86d10f2612d435788430e8a15ec2cf855b0a5a2342699c7130e2a3172698c6970d4234be5178021002e007c011421f8d2e087a696c611059e34ae0c28b1a834f0b14167896e81fb01cc07e81a70e9a26a2694c1bf0b89349e1888ba09a4b0be419983149a47035c690c0e515d534460be816117393226029818102391ed60d181f8834f1d2c3a489b9137e241c30887051132207c167818516360de468d8711136226ac46387350cc22d7436882a10e0a22743c087d9173a04740b0805116ea1e4c6448bf90fe608940de838281fb01cc0d380fc826307445d0802081fb1c443a6874b0e92246448f8909059e184447f87b30e0a226440f8893151622743ec88910fda2444459890b191603f41cf87350cc234445ae86d70da212d45748d1f053e1e4c3ca87b5104a1f2c09886b10c9a07e41d383669a3f089401482269a23068464bc0d701ca227a574c00f0ee21e4c359882681fb244445980fd0cc2325c39a47b3875605fc68d40fd8c221c1444c881f059e1b5c5ae8893151613742cd8d1b16360e9c1d483ab06b60dcc3cc86f90f4e03f21aec97f03ca2942133c041007e046a0d3c073034e014c1338d0f0e9a1844574870503021eca133c7110306323c3d8880b11361c14305861119ea0b342ff83eb073e0d720d3c1a71a1e184438288930e9a2a2c1338ae89a1f1d2c3a48a5484cf184416787051132207c424826710ef128c25486d490930eac0bd8d1a8feb1b5c35bc487090a138a298c39d073e249a133c6110e0a22743c08ccf1132207c3ec880d11221fb41678cfd0e221bdc26e84df091a1adc13383e306f21cd433086d10d0211ac29883670536024c43f86b88d03156442483730d661dca133c2cf07520f6c3c88093108a21dc43f855908d614c435c83650da21b543b585c104ce1a0235bc6110e0a22743c08ccf1132207c1678baf1a362c6c1d483790f221cd4417866109761b5a0d3c711034e21043bf880d0f02226c382860b0c2233d40c2811d04420fac1bc835d86f60d720d3cd0f0e2233f464586f709be12343fa808b02fa069c67a86110e0a2e74448889d112622640b080ef02ba1fb43c08afd103e0d8c1b38baf023a0de402887351a22198440b882d081e193466b821d0da1069e0be8d0f0e220eac68d81a700a2102c08e87b1101620a41f2837906bb1cd43a48985043f1a7452e41a782fa0eac68d808d01161c4468f870516ae17fc305839f081e1cd440888130cc220ac5af88310d6e12f40d387a90f561ec43d6864f1016216412683e50b461da41ae81630f31069e0be808b1772047467780ef043e086c2d1876910b609340d34d1f82fa2274449889b101a1e0457e885b07d20f945d7811d19de08741bc82210b461cd425e86611066171468ec815081d346e30882cf15ea1c12687cd010e9206145168d0b0c222164682cac30e091fd624684df0df61be46458cfd0fea06146828d1b101e0144203811d0f621eb440588591a1d346e3a488f2901f061440787b10f5a202c44d885916ae343a407c185175e047468d87050c16088467c840f0752204440983e9101e20c44058583097a216c2d14d1b913a226c406885b1a1f343c3c88373105e214425e8d198b06168a682c6fb0df21c4430882cf0e0a2e7458d889d1126226402080ed06f20dec40687d90f022bf440f873507d2340c5d78661074a0ea467c85c50da21e4c0df86af104a003c3a286490186341423986a1093e27d44be81530b2a0512682c6f70df61be46828ab70b1e3302682c4af05f20cc461c8d0519fe039400b858f1275341625782090042163c5244cff87fa0ffc37a47f5891a137c26e86f70df61be467a86110e0a22743ec87810fea340c2058407057e33e23fac6110e0a226440f889b1042224c57e889d0f0222443f68cfd0e221fd45c782bf1a092e3e667879101261e4c25287f110221ff41d88cff081e01645c74cff999e335c33181bf0386003c1c2836106c6193406286d1043a04623fac6110e0a22743c08ccf1132))) (q (q (ReplayFast.packedGroup 6 0x2ec42eb4b698e0a22743c0811d00a601445ce8baf0b32232c4e289cb1132207c4498a9915161c9c2a78557102f234415f8ceb10f61dd440b8a25881e137a500c70511262a644ea866f0e4e153c2ab89d5125a232c4e289cb0e0a224c57e889d0f02035c072888b034227cc470ca01057e0b44674815911c20462500c7051132207c44e87d9112607c436b86d10162062c0ac8157116a12ec3ddc8330f321dc20c5c18b19d21eec359882493e71c1444c881f11262bf444e8781175e2e7408e805100a62344470c21d0b89234636b86d1097620cc418882f0ee2209407786b30f2104be36487030e460f5c3b38599025d21262d787c58c3a174a097c9f3143223844f388df06fa0b3c1eb86c90e0a301c4248b1b113a224c44c8a3d1272060440687d91532207c1f18cf70e520e9c3ca87930cc219dc33a866513321f14412897b05f214b409781e50736234406b80e50b6211f40d08257039206e40f58d1e93e70df4167870510922c6c44e889311320604406878115162a6440f8cf70e521cac33a86650a9e21dc4e3cccf19fa2b62422c977117e25c456c4439944a27cc4758ad880e701cc042894d087225a43a4896912ca180c4b085f912c616bc38889c719be1cd434d827d0df6252c37c82f912ba203e26886f4887310e44ad47f583520ca221cc9690e9225a421c874d129d10e6480896512d21d2c4af8705113a20343fa8781030a04744498a8b19161c4444c881f1136216c4a888bb12ae22f437c86fb09be252c015892505f20e7c39a866116ba10e4677887b0b4612dc02e80d701ca1e145008cfe887300ac55683730872214468c47f585821fd20f7c1ef0ee216360288ba283df06f40f782248b0f06043ca43c38d02046a1c2c5b307fd0d962d985d6863f16342c380a700f231ba0f8c051038a08a207ec0e51141021603980fd010a182c530860114ce16bc3088a6b0c2a285c2f78c11085a068e37c8a4e810b01cc07e8923148a270c382889d101a02141bc81a303e233ec4ee41a3863e068c535870506f20e145358893151622743c08c8907860d944074385963606141e141a383460c7e4ee81f1872e251a0d1c705113a0de44068a35140623ec16783e3128e0e9c1cd89a7063e2622046c2290346089a042c07301fa29144e1808d124607c40428a6b0e0a226c42d8893151622743c088910fda28d450188fb0eaa1d5c52c89dd02fa322c6888bb919de21ec5d7811d02ba167c2d18051090e34520f8c92303e229ac1e18385101f298437b8a670eae18642d789dd154e0b0c4c441f194d6248c1e18705113a1e0464788931516322c53587d9146a23ec37c86fb091a137c68181f08feb061468647f183f2089a1e1c75514b10e163828893151622743c08c8f06cb322c5358a3511f61be437d848d09be102c0f8c80f0eae2772046c07301fa248c52289c3011a26241e189dd06ca1c144498a8b058a23ec51a889d0fb22bf44fe8a6113ba1d6452c81f11a120e1450b46678d661b421c2c6f90dee0e145278a6703762eec5c543c392461c1444e880d146a280c47d8829074e269c18fc2f90e0a22743f0837b058a2c6c0c0880d19ee21243c887890786224c57e8899103e024c43f831f10221ddc41483a51a5a2a2c3ec8667105a04bc26f81c1081e016445a868199a6089a333c6790fe90f0e16284650cce09241378273038201d218fc2c50ce6070c3688c5119ae1ae2046c07301fa248c522831f13ba0d940468a6103ca27743ac8a5914c21c144498a8b146a23ec0f88d09142e0e1637b84df14ce10042d78b6883e322743c08c8f113620844498a8b0df21bec37b848d09be33e42528c5a811b27741b28a3511f6023432481f1057e0b443c9870511262a2c51a8a030eb22964645889315162094204855109b50d963ac838514b107c64ee870511262a2c3ac8a59191607c2046c9dd138602341e182d1057e27743828899103e226c410889315fa2a2c44e878111221fb451a8a0311f60e143bb879306ca120c645882d0ce2198c0e285c30df21bec37b8b8e86cb16f43648a35140623ec2ad86a30a5a0d921c2c17d173a03b407a85c1134d0d9616882bf04ca1c144498afd0f221e4c3f88671070a0d92338ccd719ca19c44124365857e0b443ca82b7113a1e0444887ed037607140df821d050e1dc41208119018a0d92046c9dd0d020f0c239870511262a2c645808d03e2127c0aa8c6f128d1a062de89dd0d92156c351852d011a0f0e3ac8a58811b07c4046817d10f61a041e189468d031c1444c881f11262bf444e87d9146a280c47d8cd7044a08a40f58051108a19c4416877503de1a0243dc0ef1739211666b86d118a2339443d86b8878728dc47e815517ce06ec147807907860fc419985598df6269a0f8c7051132207c4498afd113a1f6451a8a0311f6156466b8225045207ac02988450ce220943c981f10d03269c2e5c2f906660f0419445598e0a224c54585590e0a226440f889315161b5c26e859b0df62e744d380ed0b830be4199846b87820caa18fc6c900e603f44918a450e0a226440f8893151622743c089c3146a280c47d870307ae0b3c42487670b32251c18f8a6103ca039406b8c89114216cc2e0846b0ab61a2c5e9446b8d3e11aa2e0c52d09be10042eb86610d0115662e084de863f16f407e80731246270c52282cf128e) (ReplayFast.packedGroup 6 0xafc3334ba381ae039442540b1916e24bc56c402f805e26d403980b119f23424675870511262a64395867712da0e5433789bb0aa62e8a68ac319044d34266848cea99f31d5c4df4ceb8e0a224c54c87270aa61d644dc418b873624aa058c0b1005e241c4da870511262a6454580731a2a33e44dd818b19d61caa68cc2c31a2f06141f54ceb99d626d20c5c661137e19dc4b681e51256062c6914cf9936226ac33786690cf626fc675875519f226e268ac0b1005e26d4382889300e61c945414b9f83ca2e7c69140b1805e01cc4da8705112602c44df8a990e4e33ae2a98c518eaa26e2468c6230d6716dc10485e681631c144498a990e520de4058440f80b2103a058c9a9070225b449587230e061b243b3870511262a643938be70a9e02c418fc6fb1315072618a82ff05fa3482058c9070e0a226440f89a9059e1b4435786d70966166444e8781136226ac46389b3119202c44dd80d701ca322457581c9137a1ac435a882515b220c40bd8baf097507262d981e505f208242f681b90bce094430e831f085e16b427a84f306621cec60740b18e0a224c57e8d29113a1f6416781f11132207c36886d715161e046448bb511a212ec5ce8831106a05ec41286b30eed00be03980b1122a00bc0e4870497cb246c48187c783ca2f922e3cafd0937102c0e285c6839307243ab891e8393224c54c849b03921caa24dc89315160dfc48188ff09361984392866f123607945c785b3192d126e4498a990e4e07262a98759123100be382890906fa224c54c872b0aa624640178755123d00be484837d11262a64395854f0e52124444e880d19ee2a2c3ec89111166242c33282cf0cee19bc416882507d60f8c3e383ab0f2602b4114808d039200bc26f41578216029a058c0730162055c52087570e0a224c54c889d101a28644f388df139e0df467b8cfb19ca1ca439587770922126c416854d0eaa28ea24dc9cf06fa1c144498a990e52198444e880d0cda19a44bd8a3d03ca1d5451d818512720fac1f2839b056e0e941d382871332035c07282f9173a22c4076849a82af1c144498a9902ae33ac628872a9a1b1d6452a4ceb9a1233aa5cfc5b3173d33ae382889315321c9c628c5530eb21d5c52a41578e0a224c54c815713b233ac628872a99d733ac684c7251a0f1c14681ca83112533e6382889b10b6224c545889d0f02322c37c8c8f14ee2094418884d097a16942ce817d0b0533ae4ec870511262a643938c518aa61d544e9415791262a64545889d0f0220341be8cf70e521cac2a984910a9e055c67d8c5119ca271a674c8f313f62b62672c2cd19af06041f54c5194421d5451641578cc219b433481570ffb17043aa87bb92860e6c4c245c1927a0e6c4bf4157825e055c3aa8943130a079406b80e50316008a0abc93d12fe0d7452a8bd301ca16cc2eb85d30dca18b45d08422825f29743aa8a50816301cc09780b1139e055c382889315321ca433b897b0cde28f41ca85c08c9b05f407a811a82af0dfc1bc89cf02ae28f42e0cb6907631bec4cc421d8af6196c3a24157939e055c3ac8a3a82af19bc4e78a1913ce237c382889d112622643c08a99103e323c39385550a9a08740ab817d0b362b6415f86d6843b1c144498afd1a5222743c08c8f1132207c3ec88910fda273c50c89e711be335c0e285c302ae05f42cd86cf0dae345c3268ae9043a024c08c87fd01e203141d8836682af2e7437d80ed0b822662058c70511262a640588c070e521cac33086770aa61c144498a8b02ae1eec6288cd3872e0e544934c519746055a5e9c93d102f035c07288a68f7725bc49681e501ae0394445818b8b662f4a0abc7bb13a902c61bf83790162055c0c5881717472da45d14be78aae2eee33a872697471bec3ac899c96d30ccc17c8a25862a27ce0f381e503aa238643680d7124d205e2de870511262a642a9817d03061c9c33a86651136216c46688931516086444e8781199e138c6458816919b128c253859c902f22743ec8ad916be0afc684881113e5062e3828893151627140c547a385fe223a10cc3f509b5062e382889315322a2c39385530a9e155c67e87051132207c0c585bd0e0a22743c0811d00a22ebc4498a8b04322d7c46642198e0a22743c0811d00a62e745d782671132207c44887ed102e09343d186b311c21e4441784bb0dae087410c879c91c305840ae8366902f1c1444e8781023a014c0288b9d175e099c44c881f11262a2c40b48cd902228920abc70511262a64545815711c227144664a0189c627ce681840e91c31c1444c881f11262a6433787270aa6153c2ab818b0e0a224c57e8d29151622743c08ccf19fa23820abc70511262a2c0ab89c58e4a13720abc1570e0a224c54c88cd8e4e154c3ddc75914a10ad641784ba82af1c1444c881f11262a6433787270aa6153c2ab81570317128c25486ce82af1c144498afd1a5222743c08267151633f44f940b186fe0de43828899103e224c54c8a8b0d921c0c39189cb138a232c4e688cd12de1d9c4968599140216f40f280d701ca222c0d082fd0b660c541aa8b9f0e4e2da42a7855701620adc15f82d119d205540ac88b513921be44e885890a1a16b425984c30d9e30b405386af040a094415a40b18e0a226440f889d0f02224c36b86d10162062c0ac8157116a046425d80510f752e7e3308725171f)) (q (ReplayFast.packedGroup 6 0x241c6db8751137226dc28b870f0e8e270c6d68ddb1bba26ec2f784b70cde374c5f64ddd8e8e270c6bd8dd09bb736dc4db85170e1e03844c5861b1bb31bfc4de4dd78c361c3a6dbc0e11b6d360e166818707d515fe2bf857d15b134ee42084de993b34ec4d44869993a21a2464c80d0fb223225f6cbed0e5923261138ce507d60f8c14e817b16e90386070818b8ea226e2070c8c9031603844a682031b05375631e8d7e9b971994394495392a61ca2070c18b01c2241c3a389c30e9e1d4c4df89a9059e372c0c283eb100a201c54587ad023a01644d786fd137a189c55e851b17f626d26bfc51b0e1d232619c88c8959f2b3c3954cdd87ca33665ca811a97b300c401b823a91930be419680e1031613c417c88c919b1062e1a189b70316374241ec83d0885177633784051a8d1476337860517dd1406289863d0e1d062e0c5851d0a0226e228ec18b0e8e270c6e580e1120e2af40c287471386144c28489af136a12dc2a98b371a96215a280c50f1579062e3a389c31b96038448385ef0e0e1d444dc81851bae14044a682cf07d620142ee8afd137619bc0c545018bde1d1c4e188c90c7a18cc4d78431137619bc28089b5156a132c2bd8dc110ae2bf454c85c30e5a10042a484ee8a0319bc25b8bf7166e216c434444f95321ca2070c7511ba21d1c4e189b901c214744da8dcb1805038607083438e9e26fa070c34313721c3c6bf8dd50ea626a46eb81071192038428084310c62113c31e874713861b2466e8bd88a03041c5e185010de61d041954dd78bde1d1c4e186210c4e186c31489bf135e26ec4a684b70cde0b3c5f74dd58e8e375c4e14d7f86861c3c2f78747138635fc4de86210c4e186c31489bf135e26ec4a6866f1baa375e6e58dd0914b1c9c452859c9bab26e425b874713862fbc6e9c2cf1ba31d4c4d44dad8aa636b2070c107099613f4070874106560c141818aea9b9f19bc4dd4dcd830a36be16783ea977f0d3c5df45dd9012207c403881d0faa18cc4a682cf0bde177206cc5b31192154c49589b51b5e03641ff418b9ade17144b681bb031632a26e5c3391af537261c083e29b8f0c0c10483309b8b101407389b49b8716cc2ea85d30d36108a6ddc4ff09f605d4064810c95a72b4c2d14b2183ae2c822e8cdbb0ba11e263c8878900e9370625b85a2959b2b3426d47f3899613ba1c1c7930fe60e0a6dfc04f056e08d26dec5b50de931c625c8c709b7700ec2114db9896e184c36a4b918ce61b4241cc83917711776318861b135e26f425b80590daa089c2ee8b909b6f1c044c54db590d61f646464db389ba20e408b4db19a4624aa6d7c421006e17626d6c0e3136936ae17e833517d536a64da8da781ce24aa6d2c2cf1919368e2d785e89b4301642214d7d82fe0f926bdc37d1af52f664da894d137226fc4dd82cf0aa635f433789070e5a04ac457817917b1367e1f386d7103e20226ceca9b0e5132d64968cb512dd366e2848ab49b330d346ca42ed85560bb26cbc309114231061838c4086130c2409b837085db06c412f42df85da0b7a6cac1d705f60e2c18a4d93806e03aa6c8c819104d306e3d8885b022e306c2cf4d8f85661b1a335c66b176d363617c83370659362e12e81b89b130c0c18283f8952303dc0798a909b0f070c162867316fd361656a872c9b071bf44de4d818e522b2c3684d7f8dfa26da582c4b7160935f60c28553059e11241f589af100a18c454c89bb0cde1cb26bdc379070225b449581c903a2348a6bcc6ff131535de1cd8ca903a231d26bacd6f0cfa2a3e54788ab0e5135ce3948acb0d9d353e3378d4e8807138c645840315b135c62a9872b115220ec53b4d6f8cfa2eda6b6c5e90bca35ae159820c9ad3137c41c8118986307946184d67880a18342e14d658b662a9a6b1c5c112fe32a40e88bd29ac319dc1628bee95c3079457087c696d3334c5b448799282039443c4d5f925203944474b1d8212134c58e48d78946235c5ed483d8f8620f265ac39b1969357617f82fd112d356e25c8183166d2b7636b86d1097212d456e4d598aa635426abc66f0c0e01642028553096e1c9c221881d115132d6654803703a232d2639cca903c607446394d55880a219e43387289aa721942e14a9f8aa62a7a6a8c37d030a0b3c56a872a9a9f0df40abc2cf16f900be01785ef0c161854300861102ae26ec4de89bf135e16bc608842d1a59353626a82ff0de9352e54c872a9a1b1be45254157805e184430086150c1617bc0ab8a3d148228fc2d78a0b18221be42168a3882af01cc01781570bde182c30a86010c221d5c6864d498df6268a686cd49130a0dfc6018d0c9a93297453185af03ca35042ea8661080234346a3c5531a8b1c9c454883b09b534fe506842d148d055e039802f0c16185430086111a7e17bc0ab8c038aa6300a675c8a910762fea0abc157025e1be43aa84c3948e2834529842d183d055e381872311ea28bc3b38a5d1426298c37c86fb19d6292c4d1820b0b12143421685ad0a02130c0ab48799282035c43c4d438b5e2a9a6a0ca5d142634f45314d3f86fa0dfc4ea89c913ae27644b786931a7b07944244d3b872e24aa69cc9bb171626ba69bc355062934d638288931507154c5414d2d8df226da690c6fb1209058e0ac81630b3d3426188828e98eb039463a4cf9853e0a5c1124ceb9426292c5c58a628ccf) (ReplayFast.packedGroup 6 0x2a460208a9082630e6c09848f1900223c26d5c0151b85365e00e8daa99d30e446cb4b89945a33a2058c9350161021610a808491831a6446048e5860e2392584ce3d1611018e0318b889b17187c6f64beb80362faa60fc61d183d31ce1cd8c72988f1a2c6234c4b85c2312a36dc6db1cad17d62fa8bf697a316bc5e84ce1860e362a3e4c5af0f9115e63488578894b0df46704045808a129234acd310d2936a63478da898eb039c63a4c9781ba325a698c68d1a6126462da899098d725e46354c619366318262aca3318a937ae0268dea9bcf1c7c6f3431985f60c62219c04d086510c60268430938303644e04c4783a6311a735c1b1041d39a62fe82cf04492d565aa872c880f101c3ba4b7180c22dc411f82a50425399e05c806c9ccb2e5408b4db381f236ca731c305112d39861018da29cbf0ed41808328989707646254e5d8a06112c27e40638c6a018a6d1c61f1b452b5e71e8ad6885f01342174e5b85d630ec0534e599bde01bc11d43c7860207fc1e38328907b20f426d4e57850219443544e55802a00c45ec8039047e175415285af0425394e2db81fd0bcd2fae00e8bea95d737bc5754e5189a604242814e4f969e154c48a4aeb95d608ea0b9c32d02e60ca2726c0390845392e49f80e51c4d392607488749c8f2bec722c0d701ca214a721c4d70de9367e0c284b71b3d39062ae85469c7f036c074889e9c7b0124025832c9c7708dc6f782f29c7307fc1e8832897d70c0c5f54ba786062e9a71bc203065938d633b872882db033c0b64e3395961c9a264c49509912dde1bc8b771af538c6073887495f70bf457d4e2f81ca222a716cc190e8935de6bb89389c571abc3694e29927235dc4bd4aa995521752713c87301ae24fa712c71705f60e3c1b84e2392520e7c06b8e1f1c430bf46af4e1f9252035c18a8e1d839a357a70dcc9711fd38664a388fd01ae03946d588a09c2f38046544e158e8e29aa709c499084d38463a389dc9c1f273c164897a962f19bc58b8e04951f19bc5478e049c1b222c3b080229c1713bc06d83f89c13222c06b892c9c0f19bc48d4e058cde380e2f885c49c030de46014dff939e37f6073892c9bf7154c6fccceb0e4d37de034823e82db05b40874df5860608241964df3806204aa6f8c30307f537be11b80b704752f261828bc89bdb16bc0f081cf07f617a26f5c44d085d2d2e17d8b4a98bf24dc62f4acd959a16726f4ca330d121a6c62a4de78e2e1c842ad42ad855a0ac40dc4de58e36203a5eac49f17a9376e0ea8af89ba31a1c62346698cd21ca26e7c105065d2c8e19f8b229b8b036438289c09b5b1f2c3ca4da98c322cba6a1c6191a85369e35d85b50bcd26be06c89c10bde1bdc37c86fb137a26dc4c58d39137e1afc6d385af1376182430589af129a10b410185ea9b4f17bc06c89c1189e179c4d782030c2a253269cc0d91382184469c82031299149e21685269a7303644e0860f0c0634e260fc5af171635ac627441180561042606c619183d04d609a854681c3142438740d981b225343a389c301c212cc6e840e19ba20364070894d069a1d3c6ed89be831719b439440e18e8e270c0c588050ea226e40708a83136903863a889b91b5a06140c588070f5a03844c58c0d0a12206c4db4c0d8ea226e46d380d9181a25326d3c0d9129a1d1c4e185ef0c72373c31e89bf17de12dc4d7418b9b5a345c0c54d79830a0fac4028d5b95322cde2a9872a95d700c403744b3869a35ea1a1ca830f5505d640f87ae821b05d408640d99ba203646d4431985fa0bfc57540d99b5a038418c80d9135e262c1a18751137206141d783ad0e8e270c46389b10aa6356c3bb87010dfe0c6c4db89bd0a2610b46bc811b009e117422d84b308022b3459b4d7990aa1eac3d68a8b10b2359c64585829ab736b4070831901b226bc4c583430ea226e40c2874713860b34029874f137e356c42f87811a2a046c2fe80ed01f226f44db85131ad310b463c434386861d444dc82cf1b4e26d46d6874713862a962a98aa51571359e0c289e29997132c6dd49e38aa6167a06ccda701b20b0c4b682cf137e0c646d6875f137206144958ccb13c635946914ccb80b21eac08e49e38e8e270c4da8553199626ea06cc0d90c260d0a06cc34301c2262c4f18dad00b20c643a389c30ea226e40c284b71ad23454330866f0cee217c4dd896d0b4a079406c85d293c736b402c8751137206144f18ab897f32bf42e143199b5a03844c58747138617bc6bc89bd0c4e186c31089af137626fc02c866f059e2fe449580e7136a359c3c087d9044e0c6408c4d6790d6359a6b4c2cf00b2061425b86d7111a34563c087d91a2a046a5fccd79137a188430d89bb0c4e26bc5fc880515fa36a43a389c3137e19bc6b34bf99b5a35e44de8627135e01642f78621137e03844c582cf1bca089c30d89bb03e226ac4d88cf117f224ac6e280e71ad226d26f2cd79137a18844df82cf0e8e270c3ea880707c61c246bd4d7981c235e26f1c81f0da136b6070898b120e36b44d786ff137a37863138bbe9bbf18c45df4ddd8c7a2efa6edc2c912da24ac0eb81c9873607226e7c747138618e43198dcf137d3766319870e9b5b241c6d6894d06a603844c587010dfe26dc4de85171ba718a43874db78a9a1caa6d6c907069e241c6db89b70a2e03844c5870f1b5a26fc3108dd89b5b)))) (q (q (q (ReplayFast.packedGroup 6 0x84343866107223a5c12a88d502662cec472871f0b72074c073842704fe0c1c0ac876911da252c0e882851d3e0adc05b80bf0f43256c00e86fb12ce1bd426b875118c6257c4aa85531d3212dc7388b0c8f3f313c26b8c0e8ed3074412a83070ed105660ac801b002a0edc01083911d2e095446a81331676239412a83910b720c1c0e8876983720ab41c4821082b3006c00a83b7072223941d284e104fe230433782cf0c0e1b247518c150b6e039c1c8801b002a0edc12a8e9703a60c1c0e8828d03723a7c70981eb0e3a1f8c1ba86fb025a290c0ac80dd124239c440287e70fa60fa418e8113044d138600d830704aa0e4438e836f167e3a5c4608015076e074c13f85b70fc61bec0e88285017e02dc0dc8375025a039c70982cf003a303c26b80dd18c61d443cf84e1147632f448a44e183d619bc167860702b210143b48b0509c11e7e1678a0b121e2a9450645c9951a2fea0acc1eb015219bc16786070342155c2a785530b9210140ac876981ba1d445c1891882b31014167860713fe23dc06e892100b22acc4f08d53044e056407888870fa61b442e38ae88b93154c05481a103d606a414280b7017e17244ff89ef1bce277a2e4c5530aae19bc16786070b92218443588650fca1f6444382271a3e1b5c75384ba8b93154c2a785570cde0b3c30385c90ed22a4c11387d10faa1f94443831d0dae1b44020815909762ba441a80c70f7e06222e4c607038a102c2e44769807e1da444686d7097620cc75387870ee21fa402d80f10f3d1da601f880d0fd60fa475384bb0dae220c44387a10ed21e0c02d811306391e8606387a100b605643c387bd03113a9e01f88330f0e1dc402d80f106391f8e00d830704aa0e4438e836f167e02a400a83b71d2e074c0738e1304fe2304337860711da16dc4cc81d1050a06e405b80bf03d63aac4d2898f1186265406e89051d4e1c142ab87e29d5707444cc83070e3a00746078e2109ae0d3c6318751120a264c6ab899c9d4f0b3c3828d1b113a224c44c818502f61f64738881f044e153c36b8059097620c441788250cce1e4274fc28503720a9417a4d3b80b210141138bf90fa52ace02c8227156604625c1c0591a761f6411348c191da3a8c60a85b704fe039c1c8801b002a0edc12a8e9703a60c1c00e899f03a20a1414681b911820a9417a80b7017e00541c8801b076e0c1c12a871d06de0e9452e81d1002a0a347098661182a00745c186fb14be2ddc607834f09ae1d446318eae9bcf147c313845e97070a1415b8b8291db0c1c12a85b7041207440dc4127841200746e38329024e043a091c2091b8e048c194477d92b628f43058a4286db147c476427f9d2e095400d8015076e0e44755839104aa3a5c74f80150722006c1db82551d2e074c0738ea91d4e3a54536830705b209fc3be8969167604cc1b68375054e379c758c49d02a51df64ee8391002a085465489a701ba248c3be8eb1016e01b2758c7010dfe293c5338513085a189c57b4eaf9236283c5288cbf12c1318e2898c629d5b1da43c14eab9d4a3a5466a4ea98722095474b8ea49d4f006c12a83911d2e0e2400a83b71d4e156215acb5f05693a9e74a8ea583a20a32751c3910036095474b8ea185b23a7e0e882849d2f006c00a83b70722020474b88e4982b07f460a4b3b8036305c1708b3a9d3b297c534866f14d9115e22f84570c4e10ca0e9c1d31d260a325d2c1d30d3e2e9274dc95f059e295274cc6c91d2218144b04e938d163a4a74bc01b00f22cfa74ac6a10d1a0082749c69f004117c62f88e9314b617f452e4e938bee181c53145f192c225942f889629d233a443038613141d3a4652e860d1425172633785c89d1f145c292842e9d1b1d444c34e8b8ea2239a744c75113a53a1e3a8899c9d0b295c741c75514d13a061d0869d07731c5439a43b7872204ec39083b7077139fe3f187049c3f1c5c66f8e1f0e6939f607b80f315d1387e34d8cc09a2b184438287d719190c3630888650b890b9606b8e21061a357c0d58d1507760b9268ac0d7061a357c6ed899f1c3e252c3ab89a31c42039468a8e7d12d50c3606b830d1c4139f64c58e7d06fe1d344d34e7d8c0e1d346ba89a692a710144a94e219c420c5273dc0e50f460c52684c1491a1108be2d981cf045e06e273cc25d11a939de06b8d5e9ceb154c2714e7380fa0a3a3d1c2fd0f4539c654c872691ab1c7c46a4e6f8d06174a68ac0d703a2223a61fc72102760dc232bc657187d040e26981028f4f039c4cc40ff86e61e9c07f4cb78cf615543964c2f985e0622634c1a911411df650b877d190127861678c688efb29ac30982cf00b2061465f8cb9074a1abc4f087050efa269c1d38d151382217c38e8c451b811df6309818513c21c14536844906f2251c19c877c93c332dc44e477d81ae39b44b480fd00b20bf46ed831514c2074463689890f5e0b0c3be89e09cdb035c57d80fc9caf07440f188a09bdb0e344a34dc3949e365e38089a6982b0c1c2db81cb1829278630689e095272a4c1134ce18dfe269a66ac6990d0e156a46dc13b11b52c060218cd492a7070c58046ad8036365a352c5b919c10bde38e87190e363182178c6a508ea1ab204cc2f101320bda201c2d312a5086610c840299ab21dc66a4add90ee2b7265cc61319712ba62548ae89603184c5804c71894631c22bfc4a70afd) (ReplayFast.packedGroup 6 0x12ac31c8a2f0a161b9c5198ab505de28cc5118913146e0adc257846f09620b9c17189cd12b2277c44e880d1572345c1d2837d11190bbe177875713990bbe052809b07ae27841774ab58eaa28ba460c4af08de12c44604a1182020cb24f0c6f713c20efc51549df8e0a277c3058a268a1728bc2858a1094b7061458248d7895a12bc2828ab48a1728bc2858a5a8dcb039445c450b94662c3c31c8a2f095e12c43728c1111ae2cec3a283a50bde1bdc37c89df1456287c513862314121c146b8889d1436203428583e5030a244a59dc599146612b425786eb0dee1be45158a1f0c462cec728850309f60824083885301d214aa608c47708f211bc1bc838106fa25e46308c5f18221f460e881e30fa1304646e80a301362f16147828700fa035c45c4b838aa622520ecc1d91ce52cee25684b10dd217b2285c4ad095e142c55a4b0f939a1d5c5174b0d83a2078c4294b078e9228ba582c9130eeb11dc23c846f0ee918e651786e10c71235e3d08a328c73235c5198639042a28bc25680a5095e12c437b8a2b18220efc37486ef0b6e1d1410683251603140c37c8a1e8fa3035c42946ab8dfe28aa20cc4ad014a12c42f283bf0b6e0832036c4ad013612ac28d8455160e10640364639945e256435587d10c722b2623b847908de23b61cd8c5e8c7328cc31c82e303ae0d3418a88e5046d1f46517895915921f444764ac992b2278637b86fb13c12ace1c582fb0e3a0dd2549c3351b291aae51788d70d5628463a48a368d5711e4237872314221aaa546c2c715b1296e3aa8a229423277c51949e19456080c4cb49df895a3034476c6f71455239625680a509621bc417c82fd0bca084a46bc74f145d235625684b116dd23061d283a7111b0bdc3a24883866a329a3f5c39f18bd1fa619680c910a51f8e3b689968fa318941df47bf871a317a3cfc5530f3d1ef61a483148f431bec4cb479f9436039c62f477581ba317a35ac6ff132d0ede2b8856300410e462d981cf15910db60708d7f085d09fe1c085531b0907ce3138c4e82b30d3457d40b7860e006c00a8391076e095474b81d301ce09fc0ac81f30b6e305475188ed06da252c0e88285051a0adc3308e130d3212544b28e9f016e16dc183871d0f410db60ac81f30d6a1dd475484950d3200541c8801b076e095474b81d301ce384c3308307182a3a8c47685b703a20a140dc8e9f062a0adc0f580b7069e0db44e7898d13b224243038d3b1392318c270c70113a10db60e886b5060e0e4412a8e97050a07cc2db8c151d4605643ba8ea90d323a7c05b8495002a006c1db81d301ce384c476827f06da3aac4d1436d83a21ad41838391062a0d3c12a8e97050a07cc2db8c151d4605643ba8ea90d323a7c05b81b903d60adc24a801500360edc0e980e71c26198413f836d1482247c2708e911a76284a270c91f1482318c6f38a4b14aa03e42a98bb91ce21eaa1b6c1f30d6a3aa41c884e1074a0db23bac1f31d460e4400d8015076e095474b81d31182275235ac1f311da3a8c60a8391060e074435a476992ca312453446b581ba34da24ec0dd123d109e0b0811683e70e4412a83890722006c12a8e971d4205641c8801b04aa3a5c213849d054e07cc0e58b3b051a04cc75841f383e6258c2fac6ff129517c62a98726893b095460b8285035e1da2213c39106db1c7462041f383e605641c882551d2e3a9434c8a630dfe268a0f9c21502b2120c13f80e70722006c00a83b704aa3a5c0e9830703420744142828d056e198424e8495042206e4374831506de0dd40a380dd167e0d5405481f313ae0ab637f898c83e70e9410a86c90be20ab40f985c510d6219440687d9110e0fa4112842715720db2213c91d16fe24121b6cda502f62c02156c99f0dfe296a0f9c1f3123a28fc1568afd0b861014508836d14a60b662a98e70855b0e944028ab90ea2294a0f9c1c5074a1bfc4828995118626644c782d9042e07cc2138835055a20144428ab90dae2c3c25d44278eea1ddc077817b19b20fa216cc2ad074a20143e9888507d22ae411386d10dae05ec4ce80590d6a0db446b42ad95fa2a642fa87271326154c1b6899c84230a9410841598722095474b8ea507223a5c12a801b002a0edc01088d502662cec0ac82ad1d46253a156ce9704aa0e4400d81d1050a0b641838255003600541db80210b7207440dc839111ca3a5c14282ad11aa04cc59d868702b21e7c38f81d301ce109c13f89d51d3e02dc05f838904220c543de89cf060e00741a78c0f1212135c3a88c6313a6355c4e447bd81ba0d523cfc159003600541db80210d0e0e4474b82551d4227620acc01b002a0edc01086870cc20e4474b825511aa04cc59d85b903a60c1c0ac8a5d12ca1e7c3de8a691892074414281b9056e07ac5e282248f7b006c00a83b700421a1c0ac83911d2e095400d8015076e008446a8133167625940e983d711ca0e9438f85b901ce109c183801d03a231cc14281b91d3e0ab44d18211056e02dc05f81eb01ba303c48f84d70f7a318c748479f872209541c483070722095474b801b002a0edc01085b911aa04cc59d83d70d0e06ec74f81b903d6239414280bf016e0adc15681d302b2259432883a50e3e039c213801d1346084406e891f0f7a17bc3cf8e908f7b1bec53486f509ae1d446318a551426061402c8a9282b30f5c00d8015076e)) (q (ReplayFast.packedGroup 6 0x2b4c1f245a9885a2642086c10d09f514be2d2852f0b050ede0ed85af154501b603683b6816f01b405b42dd80da0b722b7c06d1d2915b60368e9283a701b40e9456b80da396a16fc06d05bd04c60368130804301b401042eb80da0baa153c06d054d15860368c2c8abf01b459f43bd80da0ef2193c06d064d0b6e03682da8a1701b458440a780da029a270c06d14f912ce2d785d2896324a437f8940895f13844c644ad8e3a0c1c607401f98b224a200bc06d166a007c00b848119fd121e6c58b86817f187c05f4479807213ba05fc5af1b16018c72c40b9817202fc11e447782160cc2237c53f0de9114e2a48734883315741f6c4d111b50f9e33983bf8c0e2eda190cb8b06421e5a1c8ca65149a28545c58a5e85df299c0cf8a1685cf167c24385a2814729144a3856d0ac2156a037c56f0abe15ac62f406d80da0b9c519406d80de28dc03687bf0df627844d989970bde1d34051870485cf01bc285421386f60292051c2e7139a01b419a806f146e0be4590897905922274406837b01461d2c3cf40a5874e0f8a051c06f146e1aac1f3409b830e0b4c1f5406f80de273449b839700da0d14723406f85ce028c4bc82c901360efc4cb806f144e19bc39488af101a1062051c09b00da084c51983bf07ae12b405280a3095e12c46cc83d505de28ac31485e50dd21d12177c09b077e1ad2109c3ed013701bc17386c908f211bc39186a306f20df41c089b312f224dc03681d711ba028c04d80d701ca22e4559812982920a32037c3d70e4601b405280a3013612bc25882ef0c6611dc1df81df069a395438784b31b2a0f54109823b025201bc22987450dd21752109c06d0c660d3438781df1caa1dd4052846f11ca084c0da83150722175414084eb047e114c21144b38eea01b431982e70d92029423c846f0d5238ec1c8821288ef01b425983811b3225e2177c06d146611dc4d982ef132e0efc1c08a9312f111de1be83ec883323041f1406d80da25621f6c7a1077f12c4257847908ee11bc1df876d18c10efe1ab83bf144e01b44ac847708f211bc1f681fb1c8a317a1f6c2f900da256419a81df062a029423c832d0192277c1cd80e504c2310c42943bf85ce0efc5158a8f03761bdc51983ed14361d4470b8a2287db01b44ac84ad095e366c07180db01d21ab442943bf85ce0efc6038a32877f01b44ac82030c520efa0a1c6750e5904de0728c5e80db01b451987a10286273409b86ed141211dc23c846f0782317c19983971a4a0ca407281a910a5050e09b86eb05ce01b451984190e46085436484ad095e0f5c1f683570df2050c50f8767020e13ec46b85a90b5600ba1f6c06d146611dc23c846f0f7e318209bca09026e106423b847908de0fb44e6863906f20df41c08c5f18c225e417d86e48c730b9c1f689cd059e12bc2588745074a0f8c4038ac30c710fb652d84af096222341f68744911b106450482151a4a00dc5868a2f1119296e504813708320de45bd89b306fe25e45868d248dcb1b941ba4a2f83ce07544294a0988ee11e423787ea9227079414347e3859e0f8a3dfc4af09621bec3f14143895a12bc580413785ce01b451984190c2211dc051870511262a6409b83790f7e050c3948677073625e23dfc13708ee11e423787be826f11dc0518bdf06ae11bc09b82f71225277e237847708f2317a489c47708f211bc62f891305f60dbc0368a3305ce106430888dd0146026c18480e714361c1444980e5117225e433b8e710aa61d64511491385f60dbc23b847908de317c18489cd0c72224c54c82e7083211dc05181410dca25e4421c67707021ca2372c8dd0146026c372413780da28cc1738611042a1b24052809b074a0dac1dd89cd05ea210c17382cf083211dc23c846f1b9225e462f8137161a052414248ed8a92302220cca3708321d344e64419946e1aac20c47e990860f8a20cc419132e12bc258876d0fd123566d681f88fd328dc3f4806d14660b9c23b847908de346c0bc8c5f0ad2037407380848fd301b451982e7059e1844382889d101a1aac1f4879f94b6288a355c3a5095e12c438887448c7301b451982e70c221c1220cc06d05df1bec519406d88ee11e4237841905de106423b847908de1efc4d9806d0ea2288a036c6ab144e0b9c31c8a2b0bfa10641bc8753139a08543cf89791ac212dc5048631177e01b44898d5914351e7e56484188d570b9c31c8a2b0bfa10641bc847708f211bc6ba86aa8c73106423b847908de18e4355c8ed12f118e620c847708f211bc1778775144e0b9c303841906f235d220cc2e70ea627341678215083225e43a38a37070218e44cb86ab14561dd43cf8a268d571d4c4e6821508321d1c51b897907021ad431cc0a506720be43f444198832142e3a38a368833142c4cb84190eea1aaa20cc753139a142c4cb872305ce0b3c04d82150d92029417a870311ba11dc051847908de289c351866f170a27043cf863918be1c2420c8a2b16fe06ec5e2479f85ce19bc23b847908de23043a883e31446201454c879f0e59142e23b847908de142c65447e9995200dc44687751bb6083c3f4488d83760b9c25684b1144e07a454781a9035e33423f5c0d718bd1f46202866f1a8908360d8820c8eeb186c46a463988ee11e42378b770a171f4462f44ab870235d2173ca2f0e9e0b9a177c7eb146d0b9e3ba8b070962) (ReplayFast.packedGroup 6 0x22ac3ec883b103e089c35b86d69dcf24fc77389809e5b0fd42e14e27930224fc1cd8ca903c607447134ef19de225aa35bc03f0d6e2f6a795c059044d3ca60c08ce500a6201c3d687d507853c9e25d86d297b7014c02c8bda9e273c4c48f4eed92820e6c6ed88789bef0bec776463b8c760b7c6fb81ff046d37de31d82df1bee029a792c1fb19b52c065d38b009e472d3466d4f2198e6250a670cce112413c7e06a8f0890cf1014337860510cd3c761648b909e371c5c5628e910a860dd2649cc9310b93c660f181d1112d3c5e0e688a09e2b155c4124f1381ba250a788c54f0e553c3e5628bc3019a00dc1fe487192d221c438b81ab06dd3c3664089669647077c5914f0b87160e344934f099e12075c0e681dd10d93c264a481e303a221c2783c54f18693c162028a509e072e9c5e94f0183021e4a77fc14b1cf13bf65e98b4d83aa2d32453c33919522b1c1948037019206a4453406d82a2158c036856f04ae0a32736ce6d128d3bee3d68bb89df3269c19a896897870bec5e14ef7995a0cd477ac96b1de724a4778c0d7016e357a76bc38106fa3b5a777c38d1cd931ee1cd8c7b062931a601b8c689ddb0e2c775c1e5062903fe02080fe9b2b0de41c08d7b062a32b401b8d9515f62382774c93f130202dc7134ee7816e392a772c1e51dc705341474aa7816e2a9c07280d707fd3b4647f83811da235ea770c4d3021213f276dcedb130d3b7e5d38cda9dbb251c05b80fd81ae03f276dced512893b6602c861504513b5e4a2898713823b5605b8c7c9da723fc48383811da3240c05b8c96902f056440b4eb18ae23ac2732ce6507d13b3e19a8afb17a53b3649e8ecb816e2f4a56bc0d715ad0fce49780d701ca0fca764c9851d8f02dc762c0d71d8703940114cad924a252405b80d719593b0606b8ebf81ca2002013c0270f113af617d836e9d7702bc08e4eb985f20cd45904eb78b6229f21f6c56307d91cc639880849d6b07340ee889e9d671a8462e4eb18d361cd2546c18b15193abe028811c9d5b154425a85a49d57080c71d4ea98ae2158c5bf4ea78ae21a8439a4ea5955a01740778eac9b7f04746df83e88bb30d4c6ec441b8c6217642e9841b070907d60fa8e6896e30054319835316e1296e2d88a5a952f2a5c2ff4ea381ba249a4fcc6050ce612dc4fc4ea181be037443a4c4d8b5e313a07dcc4d01f53a661a58afb1c8d3a5e57d8cd89d2b035443a4d538696354a748c36f1d220dd2749c98906fa25b2748c16f02813a260e8887496670744599403b95ee00ec22d4e7383aa079c44b4d4585f63512596c61d0b5e2cb26b8c3791ae214c26c4c0d501be2c9c43a4d6b85863722598c5e90bca06a46b54ac585f62b12229c4530b3d2c8e0f381d510e11f0e3e18898962717bc11f445d8406187c6c58b22817b01ac19f86351662117422d841b16263624080812b017a142a735c5b10cbd398e37e89d09cb7150c26b4d578bee35ba5e1c38f062901be037893894130c046ab46f38de628245e141cb839608d416b82e1014d39660e681dd1161395606e89409c8f035406f88b09c8b035406f88889aa72bec6a94e1781ba24b2709c0dd127937c606e89389bcf03744a34db981ba24ea6d6c329185f0aac73540ad815a30ba6abcd751aad019e02380669aeb0cc40d8836e9ae30b0c1f14d5786620dbc155820e9aa7035406f88749a8b1c5c06a80df19fd0b9e2cf82e70a96209268fcda90d1e108c01d8bd099c303744a24cd981aa037c44b4cd181ce290a65ec80d07c532060e681dd112d2f7e57d8bdf06292ce62db8b38806700cc01d845892b300744ac4c6381b603a467f4a238de2080c0318a22912b22543824c61807217525bfc13700422dfa625c7190e360082616c6c507a21d1260bc611044930562a48bb091ab010c46a4b07867e080c5838da314120cb2592c1051649304630e842d082a116a5efc037112d2f6638d858f0e89065e38e83088323065c0c880a6978b163c1f64b2b83b62caa345c69f0d1631525dbcde910912dfe3f5889e96f70eb416083e296cf1d3c3a88a54967f04dc3f5802110e51cf6377873d09f52cf616f8a789677312c1708b3d112d2ce610485e8966b029c2b08c3a877b38f42b083bc966307ec598457f8c9215fa587ce3d0ac20ca4195820b020a029a033c067014d2c362cb874496130b3c6dc4b07867e080c5ec40638c3e018a582c0611be60a9c01b82348c5318a431e84309603236c174889695a7189435f85ea95931b0c2da85ec956b05945ba4ab38bde2e72551c5630ae233023d2c15d0f4929f62b1857118a9296e34485d6946f28dc524c6f70df2292251bca4d0dfa2992519c71911b128be30f85af16ce288c37a4a27944e29743048a1294570f2c1808330944f183c3018a0e9447080c5048da28147136403780a2943f277c2ea4a1b89a61bd2504c3051be127863f5802293bf108420e89cd89021fac01083f88a531be44ae8b290a5126ce1808b38932f1d2c4bcc75514d525661048ad6926f18442618a5491cb10b460648b9859e22e246ec71d06021bd246dc3031cc5235e1d08cf2918318543088a129173184458d404d8092013427f488d886213ea429c04900960cba3dfc7531d111e862d781db0ba91e7e1d28c448f2f1d1c64047758e8e2912372c2c91a2d1ad635f85e68d5733845334639830a))) (q (q (ReplayFast.packedGroup 6 0x1e0408b408b8e3a062c7888357074a155c3b9808b02be05842ab855303163c4417d87f70ff60dbc236882d04821f344378117173a1ea43d58a8b0dee1ca43cc84df03ee19f4134879d080e185a467c8cf12be1d544b248cf8cfa211c3aa893d133a2ff45284847984a250c5fe89a28ff727bc3aa89fa8fef0e344a1875512791dce1d98b75119e1fda3afce8d12fd16fe0058cac80033c2c17d83a500020a4414a83ad07d620144038afd0f5a16fc0058cad1db62a0c5d7875f06722b1c6548329114e032401b81a91926083a3afc96b125226743fd80b70ebe3b122dfc3eb100e2b0c4028a99163617fc37b87290bde19840728b43080216fc7748041965e2d3443c40018002002c6568041075e05840b285350ee63b6a3fdcf0b0cf606ec0f28ee70c0e19bc2e24773822e1eb440383eb059e1dca3fcc74f13451dce7858f8b1e6219ec0e8875f17a519ee6548ef28a6b2a0c42b89e288c73c443348ad90aae19ec396431b8a9e14d2020c001001632b41ab800900822dd445f88b7016e3b02020c0010082099c3d58a831d15010602088af0f020c6a057cf07091a2b62020c001001632b4020800906e621443c8882f015e118c1f588070f5a0c6e18d811688c73c4476d82b70636045c3d58a8b19fa3e2c23186690e5219845998e4b03ca32c437f887888c72b642ab872a815f00242a98a830f56215c08b8baf1ace169407c858308c612f2020c009059e0fac402880715162a643d68f111b96050c4e3400b9e163b6c6cc815911c2039449340018002058408b8b9d0f561eb43d885ef15162a64541880711360fac2ff872909be1b2c20085bf1f1602dc7628c311c9500061ab80011172002400586fb16e9002e020803d117e22dc4798b9d0bde182c55388ea801332245ca8ce480030d5c1d286fb07661fe43fd87ff108e02bc1b980010012002c45f88b701ae039405b88f0815f32b405783eb16862c6c37b8805100e0fd47838c3515321eb42ab8729023a20b42df80551b96185a057cf0b05f60adc057811d0f561ec45458a991a96226c67e8f110aae17fc3b986f70e5230fc06b86491f1219840988a931abd3a2e74588f69f1725fc3aa89848287155c0a14f8992d63c6c4c1413d9dba262203fc01100ee01fc053813d18bd3a4e06580ea9b632d1c6b280fd06fa36c25a3ce9307022d1a2e8c5d10ba52d965b28cc0919f233c41248819102248a7c3c10111613e1600c8011113d3e0e78d8a3e9be337c448a4f81937a3c6c4a64bb385f20cdc5d94f7f859e0b244b38eb9130d3df638b838f0e693dee07480db1ef307ec44b4ad792ce1ab466d49cd85f22b5a209c47909de104c4e64f77804607444c24f758dde16dc7ab4cc586720be466380a1056233145634f73859225927b8c66f02ad3dbe492839b12913db6062811697bf0be419a8bde8c7312dc31c4f6b9eaa256a7b4c503157e151a7b3c0e901b6225a5fec30103be0cd45fe466d8cfe19b441648d98e3e2362340c7810fb21a0408c4bdf81b62f7a7b2ca4301ce25127b1cf5b14893d8637f8a529b4b1c844ef4ca1859e16bc30d80590c26369411381bb03d632827afc0e7124d3d761c0896a9eb7039c4a34f5987020bec6ca834d19593d5e23c8e0a9d13039c06d80e91d11392606d8e489eab039c4924f5381ce25027a8c0e712793d3e0eb839b1e953d3676989b49e970c5417e8c749e2f26d449c8ed3816e31d2737c5b11cdd12ae2fb84aa83bb077478b488186fa3b4a3e7c7cf11013cd60ae80c501fd3c6e19a8bd69c6f0cd471b4853866a3bbc18a8afb10a6042401b8cfe8cbb19740db85ba9d4f1c5c1c782fb06de389419a8ea7062a2bec4298037019611f2777c33506553a9e75c833505da0cba74bc96715f631f272dc335128a0e7c06b8bde976f39cc5db40d381a6396a6c4c137004233fa630cc6113c91e961b187a51cc934ee3378f34997b32f449f43a192ce0e844904cbd8c3e3d2a5edcd8913e92dc61678cbc951b0ae4546430d89462f6a055c38f015500fe337830c804f00fc01341e183c22dc2546c38115190b9e68582e68c1b183469d4bdb807e2f6a055c2fb1e35009e05580269aeb0c0c6ba4b0580222c12583c61f160d34261878d08805f085401743a186963a5a036c3a100d93a061a68eee914f0be445341cb8036072a1dec33f07792566181895880c716bc03141278606049a66ac3a11d4d0f2618083c896670e2c59943b78c320eda3d0c61f0f41048e1818122974b158c74042e5872e0b9234bc5b317490aae34b8cd4841b0aac10647a385f21e8a6c4c0dd066e36227a5c5af16553d26490861112013d1e75c890298a703746294d399a7226f2021c03f008622ec1678f458c22089a7a1c6d10daa122425d4c5386021c5c1c78e25066e0dbc06a88531786037c0d5847b028204146294f418092042c0534f3f809e0462610ca611842285a676ccef19da271a78fc18105a60fa25c0c2c91702210a653cf1f194d3cde79b89429e7b017408d40ad807e02b279dc07d112d3cde1c0837d1e6e261279ccde712453cde76389be9da30be41c083791da2037406a831501be3a26744892695d718cc1a681df15d53cd620286050b853c060bd8f009e670394444458782f6161a3f8c08d0fe103f607e89469977181c65d4ca1996232842f34f319d8e250a797c8af1152) (ReplayFast.packedGroup 6 0xc24245402985f60e94000837906e204cc184812d000a0e041ed83ad075e00a424588bf0036068405380a90f261bec4b888bf0b7e2fec41b8841018e1e04757800e80530bec1bc830906de0e0412d848a800b1c7417d83a500020de41b7837107020f6c1ec84d9022200140148927125224f412c8253007a05940b680d3136628ac19a8c2f09c6032c25f41658bfe226440f889d0fb21e0417d85890eda1d5435786c712863c6c492861107861b4402c86610cde24cc69e893e80530de41c0802912fe31045e9402986f20c2417d83810e460444207802882bf1abc3b6402985f60de41b8802909e205b4247402992d60bec1bc8c3f06de0dc41eb802912fa07042c482af0ed9045637d894480532d144be85890e8a0abc60c801b09c100161d2800107021bec0144001874a00040af871d000a0f740c0817b06ae04540b28b7505220a8437c843a89c7178446e44bf8eda2d6456f448f861225ac6ba848b81ca21b221dc179030a1c740b282fb1e160dbc0c0835707ae044421d8cc3125e249c494893b0bfe09642c4889d112622643b687551532207c4a186c71e22372c0a18f1b104a24944188611119201647a1443b85f61c74785836f06e230fc0e0871d05f63c2c213c309081f3104163cd5f1872101a0e0c13305f625fc7c5897d12d61b242c48c390e8a029c176865b18320ca46358015066a159c260807b013201c62d680c10a1a01c20b2cf0b117e22dc62083091d7d057e38e80050df2001400083dd030a06040bd8357022a057c1c687f7125e22dc2ff867716ea227444982990fc22a64788818b011605920afc2fb074a0dbc1208115000a00041ee8185030205e40af8cc3125e17fc44e88930eaa1f8454c89431e22062c045867702cb20b43c7826882bf0bec1d2837102220c240af899b02da35d4799415f85f60e9461f836f048204644f7899d02aa227444987e115323c440c5808b105a1e3c13486770cfa29545288bfd12be2f4c12e81b7004235d42bc80ed116a28320aac7050dee17bc5298f1b12be25cc5ab893682330bec1b88133187e0dbc120826509b216243a28755055e196c60c8015003606ac0db8021014e120c2b3807b098216b428681190e0a2274449889b0fc22a2c54c882119fa3c440c58825105a20c43c782690cc219dc42384a1097e284c4b284011b4104662f789e5144d045637d800481e727ac4718ad88117155c21d400580020614002871d074a00a201ecf0b062e185c3a88eda80533c2c3af8edb18821d445e9400580020f740c2818102f600a4002803d071a0454661403d822200f427883a50e3a085417d837102da022c33086770cfa03cc5638e8681e725144d28a6914be0c245048e7317a1022e1d2811109e20bec38e837102da0b1c1ab8e8b16ea0a6439488af11521e043f0883b04e609bc0e181c1037a0c6c03a878d102a1dc407984df081e046201ec71d06ae3a2c5ba82990542099417d83a502aa1dcc1b7815f0cee00f4788818b0286209441688310f1e09a43ee88850da2184c045415f82ca3a1419c832905da1fea01ec8ab103e22bc3f0827304de06ec01e86d10da6184c24584bb04d21e3c41a403d82ca32a4742402d836e1bd2014c00107ba06140c0817b06ae0e94002815f0cee00f45ba872905320a8433b88af115222ac3f0883b103e09cc13786d3005a122c03a878b106200a426f403d8e3a0bec01e88f7116e230c45d838d06120ce45d3840781ca33fa134c27304de00b403a400580020f741d283ad0e021c740c2818102f63a2c2c38f011d161ddc1b988510b0209a433b82fb02aa1dcc1b8836f025a09043ff80051e22062c0a18824800b001433b88af11521f8441d82730f120c6e2ab848f09c509a674582fb084e1c74134837106de101c096824103421ffc3368f11063622b23ffc7ff1e22062c78a872c8fff228c45780c70fc21dc4139802d04dd09a613489fa85db196c17647fb96ce19fa045c08705423c9a014c08705421b4c368843709750006000802907d6201454c8e3501151dce4ff875113dd19fe52b8c37149905561c68154876709cc013811c858f27fc563898e82cb2d9c4d2408b80520fac402808b1ab6057e5b38e8482ab24f408ac751128900a6014800105860a5416382c9056e022c1ab815f022a05541d981650a69055645788ad0f02216c1338ab513c5045621382fb06ae0e9426c81110e3a3a2c30b837106de2dd40aa8161019619fc00a801b04b6097407580a7027605240a380210982030402781151a961eaa33fcb6719b5057e14a83570aa63a2c5ba816102be233c394461794ae229c4ce415f82be22ba014c001052a022c1d7802917e20ece78883b3087719fc3964427871a250c3a7894480530ebc0008295058e0b24045854f0aae0ecc45787810fc2154c38e8e8b0eee155c2a7855305f60e943fb87fb06de19b40144275902e257a014c241022e0474013827500522e4c0d0840797a61d4466d43b3858e0b240c58b8904d22a343a788f684d31d3c4ff408b8002022c14a83eb163620144038a8b15321eb43948b370cee19fc33e818b1e221fec08e84df104e00ac21d8d1c8117000404583eb0df620144038a990f5a1ca459b86771e220d5c3fd866d0ffe109c1d9408b80020d5c16482c705861bec04588af0f02099c0fbc42716e9022e045872a82bf)) (q (ReplayFast.packedGroup 6 0x1e045458a991e221cac3948dcb0286152433b80b1108a00bc1cd885307e914a617c8c390e0a17fc37b85ef0c22183c33d896312aa10b429480e501ae2ce41fe467b8dee1c1417c8f1b0cf627dc51488ef072119b626c894309771bdc3a28a6309761b0c2ae85671a5d001e3aa837d05f230e426c8111000e0fac58d8805100e17bc37b800b15322b0c2c4872b0e5217fc2a48661097622e433b867b11a62d3406b840689770be45318f1b185a2594270802e800f1d541be800700150fde0f2839b062a0cd41fac957138d003678882b709b228b44fd8943151a26143dd866d12ca0b3401784631dca2972005c2f90e061be451b8a4b1e3622e44ae40078eaa0df417c85890e8a1abc25d889d11261e0454c8f110e561ca42a4855704ce001c251808908d228b449a800b108a22e41cd885312ad001e330889b1042224c54c889d0f0213c418b81110cfe0b4c30b88b90d961b343c883f7000e00341fa878301fe10f479e467f9e220adc2cc82f9187213644fd8943151a26143dd866d12ca0b34017846309c204bc15789128cdb0cd45d38ec489770df417c87050dee19b445c860f0c060b2433d896312aa25844a48f6f097519ee17c83171e360cd47c48eed14e519b617c870314c63c6c3b48965058623044c287bb097714341908eea891f01fc38180010e460e941eb848f137226bc6e2889b10b6359c2bd87450ece1afc33d448f8c6e0e9403f80010e4619fc336808705420a7414a84bb135e2d1c4958dc511262264545881f0eaa123c4df44bb8b321d544df8d2d135626c417c875f1b8a227444988990fb22a6440f892b1e22372c0a186d50da2209433b883112da12ec1cd88531e5625323afc5f91a7119fe03f800102b605844d78b9c8cf71bdc4de466d800226c44638637074a0c5c03f8b7503021d544df82d30cda26bc6e2889311322a2c40f8d2d0b121d1435789c50da119b617c88b90dee3e0231bc07f0e061c8c1d283d70c6e19b41be83a7133a06142a986f7159e26842bd87450d7e1d9a336c4c900fd18de03f8637156d062e0c58a8d19ae2b6231bc07f074a16243aa874509920df41d483ab074e26544c788c31346301c4cf839112d6185c38286110bc2252a30bc89d1126203454c8f111b96050c56c840319ad17864d18a750c1e1b0c3d08993082a14342168b6487230df41c844c980020c7a247c6d10cde2e7c4dd407f800227041d383ab07520e9403f8751091e13243a785e106370df429a8d59059e28844f788e7063625fa2f0c2650b02250c6ac85c1114d16061cd8c731ab2185a29ac37d14aa26142a98a9d1a31132603f89c10ea20df4264837d180624f2264c4c909c7300c4af44c981ae12a619c82f9174e0b1a247c3a70ea20df44ce81850aa61cac457880d0e9e0fac4d182c91ab225ac4a58929069a075c1cd8e7a863719dc18d407f928a27041be807f081f300c52b407f934a0be451889c106fa04442cc840f00fe3a0c56b84570e5222a441d848b0bde17f43038a6514be16bc0f28aa889170b3c39488af115220ec5f786b70d01115e51888f713fe19d4332843b80123c1c56c44278bde181c52f868b1e4501fe2cc82f9146223dc4ff8723008e3a143aa82cf00fe198474e86750cca336c2d98b4d0bde3ca456c854f1e2222b43bf81e5171d01fe3948acb00fd103e51888f713fe0df44c38e83072319dc164831b8e522b540b8c37d0e5222a441d88af0fc20604780878b015e09cc18d8268815f0924057407f89e219fc35786d1008e17f4303861314ca0e441048cda808f259c19a80e5160100a62b3807b18dd0006000802914621d445108185094e14d2014c0010e3a11a423384610122023c04483a5005228840c28d0b10ae2a6437d8b3706f20e0449a8047108900a638e846908ce1184048808f011212a42518755145a002c4228935071a31045d1400b87020b2433b86d3089e2212002c54115bd000638e82fb074a00041bc836f06e200142cc838107b61c8c26c83d7022200a44938c4104b2094c0058929006225142ff889b10b6278c2bd876d0ece1b6436f803d019621d201ec1e300fe0a3a018c67b03c63a4a005c2fb074a00041bc8029000a0dc406582fb074a0de41b78381124e094c12c8c4106e216641ed872307ae21d40f1807f00161c0c2ff889b10b6278c2bd87450ece1b6436f828e80170e0449382fb074a0de41b7825304b20dc4620887500fe078c18b83db07b2002c2df8945041a00e40188b77007a05042a18b590dea1abc3a787090e16250c3638cb90bbe116c499403d928a044418b8abf0b320e941eb809702e21d143a7870b0d5e250c17a86c719720a3c49984c9033e115a014c00106f20e94014803d008d0fce17d82c6808f0bec213403d8df60bec1d2800106f20dc418b83af075a0dbc014825304b231041848c3f000a0e041ed800b041a16fc0058111062e2afc2a982fb07e6039476a880119fe011c04a8481090600f42078db31111103e07283fb09b2103c774843b10ba3334636443b8a26067c57b86370d8d103e1eb8df70d3e34240e0c74f05e900f62a987450af61d3c6b38ec510be215c3c08a8b1ce23224645893080530bec1d2800106f20dc41b7838107b60444014896b007a06ac0d881b71aea32a4194816d130e059619a894901da2e7446e85ef0c0213e459c8982807b) (ReplayFast.packedGroup 6 0x180c4b1895512c210b4758899104f90e4600080b3128a3dfc68b88070f5a0e941c782fb032e30e408b80ed1aea101a193ca571172257a0e4c001074a37b417d836f03922b1c6548109006e06ac45041c98d920f5c3b3419f8002067c5278ab70e8e29320cfc009027a067c3a381c9030a267418dc6fb14ad0726004819f074a000405982fb071e1d1c1b78e2507ae04440e483551786032c0d5803710e222e444b41c98012067c00080b30e8e04f40e48215074a0bec1c78e250d921bec7118929187e04cc77b8b7917c2387c53842958df626720e4c3a514ae26941d683af1462085417d838f06de090471289450b7e30fc09986e50592336c5bc8805100e09740108c090fba1eb424183b2833f04f400080b31bda000452c89a705f60e94088836f06e22afc0c581c9041a25a42248a17033e1aaa0e4ce81128d04f600080b3074a0a543a8858903921d2c3a28a6d1bda1abc51a88fb05f60c5c364836f0cb60abc3638f1b12d20b3c3088705113a226476e813d1192207c60c8f1d00b21b440d585b714c2285c33087c4852b1d2c52741c980021d2c4d38751031505c60dd8d1480130e940008997016607240048a6b149626fc1c782fb10a61d1c17d8c3914aa06144a182fb071e0dbc0cb805f02e230fc6c4417184ba3b0a02fca6912ca335475889850ed22ffa004c0010636017c3a7800880bf1d244e14009800205c43a48185074a0c0461c8317000229b400489691df20f1c7778ba718760c9c076810911420b7c5ce81dd00be2c4a004ca3511f60614004839116ea0a54190cb1b179e0c821c8c1611a2222d4190c6010c16285c53388e514c1072600081c91c2a268c37d8a6883931d3c0e4431b8e92293a148c98b03ef1bec4e041c9800207243a489a683931d24000818b8df629b20b8c74914b102ce388871d1385010e58186d0801b14341904007943a03ca000c723001a1b241eb81710e061d9c00686c902e2001c38c871b0dda1ba400083a50166062c1be83a907560724021866d0b1214a2021c4d90222224c54c872b0a92010c01781791171010e44e87d90086255c4a8861683930df46038c390d92085478d8335174e0cac71c867b11262a646e581431e221ca43308677149204240e48f09026e2cfc1fc85d683932cd408480a908e20394058418b800e1bb41d280b318720c5c00681710e32000426c8111118e26c418d8dc5113a1e043ec892b135a062c1ec83db1af60cd44a683c3005e014c270829103ed062e0008171000e0e94376800d063624ac26c8111180e26ec0c582a1052a360458d867702f225b401781e5129a0cd40e4431b8bf218447c0418b800e0bdc00089ab1362231c00681711b8a22744498617101a2a640ad83eb0e5222e45f082b7125619844a6896d073602040eb828e816700340b880070e321c6c37480b306fa0ea41d583a7180e33044ca898f1186267c1c8861712d61c140f2869f0bde174a059c4c902e100360b88001074a00340c589bf14aa0df41d483ab074e2e0c05989a2831700340b88001074a0c6c1fa83a90756062a1fac00d000226e42a989af1a06371218dc171000e1ba4000831f06fa0e9c4ce81850aa62e0c37b8b370e0a268445488ad0bde1afc41d885b09b6169421b8ab7189e264a006c171000e1bac37686e900020e9418d8755137e0ea41d5811b001a3432110c179005d046e38c871b026e312c4f0400d92863cdc1108965090616244798c3909b204442b3802f02f213841fa85ab09fa03b408d87290cc2003458d85ef0c0223046278a6287eb1b1437b8a62844330e419a8ba71dde042423880e51285046e45788a9101a1e0456183eb02360884382431b80021d544df83a7134505c600089c1074e0eac1d483a5087612140b883f50d92103c22b8d59127a160418d445786fa138a207ca571ab2259a1fac171090a10ec00089c107ea103c3a78f210a69103e3a7896487eb05c400089c106fa103a0b8c751074a000400389c107520eac21d8485091e16641be87190e361bb44ff88f7146231544b38483059e115c394848b07ea22bc303861314ca203452f8a1507d61f240b8868b130d123e3a88e8287eb0ea41be82cf0e5222bc40683eb0b0e1f2c1d383ab0bfa0fd2242c0070dda0e9421d8335174e0cac076848517a62a0c3d58bb8890b0e9421d8751066a3b7a21dc00113820e9c4d28751133a10ec4a58d590ff110ee003837d074e1d444ce85530e5622bc40686ed0e9e0d344d186e512d6075c5fa892887eb10ec45787d90cca36045f78f2f0d621ed43b5407f866a29fa003c07f0e06000439183a507ae18dc24783a90756001c3b3818b86fa1b240c580b311262a6439585530df2291a059c6f90165062e364837d09b2044427880b3113a224c4068a991e221cac39485490aa6155c3308a2113de239c0c583f707d605e401783f512bd0fde2e0897f127a239c4f78a2109b20adc1fa895f059a00bc231835d1dc50fd619a8f0281670be43828155166e06142a98d79115e22a44568acf0f0220ec42d84a704ce136c2d28485086e02cc5ee400786fa0be426c81110eaa001c0bc818107ea3434603866d113a224c3c08a8b15323c4439587291b96050c21c85490cee02c4422802f07ed19b6382867b0df221f21fac007030205e43aa837d05f230e426c81110b1219b4294889d1126))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270c17d836f032e3a041b88969041a2afc005898900be01dc530405f85f630fc072805f1142195c0d58021036e376c24c87090ba901de6c3895305dd017e07288a1169a1c246ed40098012017c37c8076889b249c75c89248227044c3404391873e0bec712836f187e034c32d82af158a06dc12f827399aa0b4a084c929074e24aa03bc10904e61d1c7bf874b14ae061468b88070f5a01dc08b424d91ee27fc2a48a7d0afe167a03bc4d9074a042438882730e8e1d2c52b81851efe345c40387ad05f20004076816106560cd44b38eaf072227041d4894513820be4076832b066a0cc4404881f101a0444278874714ae06147bf88f713fe28c41cf80770a5a158c39a8661089a1d1435786d3097231c4548824d0f81113629e86f5036a336a03bc9671016216c52b82ab0e8a0acc22686590d8601da226cc5519aa3ac44c38cbb14bd0e460c2835707210aae2bd85970b3e05ac1e48549010901de03b820e84e7042438883a505561d1c3a589a514ae0e9c1d683af13820bec1c7836f0482251461f827304ba336a139c945030a28c453e8c551efa120c66a8661130e1b94164880518161f74013827288770e3c17d836f158a06dc63e42d38902115a155c0f9039109f600e81b50dea14f426b405f80121be402f4155836a01de00e8e4280bf002402f8001128e00045368339074a0be456380ed0e9e29ac3cb8c7b131209f4372405f8002365a005c0e519d1002600483a7074a01dc02f899b0e921d1c526874b148e0614005405f80ee00241d287110e960e9c1d583a906ae000426c81110556017c22682f905a605e40c28cc302aa0e7c449885315160c9e543807285a70e9422682f918721c0c3a58001117210ec19389251172255c38885350a9215c42b1877b08ae25543248581129216a43828b1b113a224c44d82d30f022a2c42d8ead19da167a2d4c5f90c06258c59689608b0322e45f085ef0bf22ca44c889628a6b0e7c45c871109b2044403987350a522f844a48cd50d1a115c242c58f09a21212294c5f90c06258c4b08eb10d1216bc6f28456889b1c4426c892907eb1d2c4ce81851172252c711830b073e1d2c4ce81851172252c46286c907ea1524551877b1326112c5f08b1b12d60adc072868d03ae0a1c06b825708f9112e2f785a914e90fd61cf874b133a061445c894b0d921c0c08887350a520fd4660858f17b213446f2854702722afc70e84fd0a0614ac2ef844b089a357c36381b5055208e21fac6c919be1a341fa45298d923ac435083f594e22f844b5405f80be0614687405f874a0ea41d583a705560fd421d82f918721c441ab800109b2044402f84a889c72164264cac30bfd12a63a4894280bf1d2402f85630b1e13440398485828e151a02fc703073e017c4b282f908ae123c2428b1a891f259438185ef0c021da44608a630b62122e3618c4e890b0e7c16189851a62039439a80d7130a11f47bb806c88af1fac6c4443b85f21c44777885301da0e7c08b87b1113617fa1fac74913450aae08481c90e8e251438887470e96295c7bf8d17100e1eb41558967089228540c2880b10b61f544028a8b19221d2c3a38a5705f21b2419881eb07ea11fc2c78bd909a22d4c6c743f592ce3ab451883f514be181c1d98227130e014c66a8c550c92322c4e343f5873e3ac46f48c550e6a16c42a486f509a639cc1e3cbb114b50ece30381c304490aae17c8e5a83931d1c4d241098e8e1cba03bc009074e0d5c00083a509b2044452789a700ee1c6c38c855b021229b40e483c712d20aac45c43218af229820e4c00106ae0e9c4d3810914da1c6c38c855b074a136408883f503920aae0bc818500e6251c0fbc56714b10726000896914d60424536871b0e3213641eb811106420adc1618989055625e422b813101f9042637482f900020e9426c83d702221d4419c8ac714b20ca408481eb03921d3c53581f712d2115c22482cf07361cdc50b8d17131207cc657880714ce29843ea81c31cd107de19c83b280ef00241d3835707ae07dc38180770b3210ec364876688770d5c1d38077030a166400089a7149e0e9426c83d7022229ac1fa896906420b0c4c48457073610ea22bc19b0aea01ca21dc00112d229ac1d389a7149e0e9415b82c3131210de06b840f9cae25a417c80e51142103c0768b9d0bde182c6b28a60881f0cc46e38c2f036a0a1c6f282aa87eb0be478d83ed8dee299a03bc001149e269c1d284d9022229642c489970eaa1d141f689a705f223f445c89691df23bbc78d8ba71c722cd40848a670d8e22840ee85f90cb619445f08b1b13120adc03b828887db05e41e3896900e618441eec5491a0d0f1e19a83b3974e03f20fbc00100120e9c4d38a4f074a29b40cf8ac70e9e03b453581f712d20b3c68b827d9df6201a0fbc9a714da2b1c08484a9128d07266348ca8833f29643a88a6c827b163c1f640098012000409e89c3136e27043a589b9030a22e44a681f713161d7c75c8be112d904f60048001074a044409e819f0392293c5238e25030a05b47538ac712ba22e452641c9862e04f417d800101660e940e48e25071e214c3a3827d02f606040c283dd198628844738a5712be0f245ba86110542055444c881f0da219845bc8f7c84fb000405981c9074a0e3c17d874710a60c9c1c888b9071e0bec4928c3f195a2f842f785f90c1e) (ReplayFast.packedGroup 6 0x8920f7c74b127903ce2fe860714ca2cb452f40b3800602cc1d389288167000c49580031276000c494800900160e94000874b00060f640238e2501e60de41ed87110e921c1444e87811136216c4a180b31132207c43b8267075a0ebc49e8077070502ce3828899103e0f6443b83db113a1e04133889b10b6224c54587d9112204b43888379125224bc49e83ad075e031c03b879503de099c3bb885509b2044406580b3004a03aa079c3a50e221d24712837906de17bc4a185f90c1e180c102842701e6096412980cb000a1d1465e86c681e725d44c180f3130108161328941126624fc079c42d171616bc17685e4808f1d1c4a240038012002c3a583db07b20de4023835706f60ea41d583a700060bf417f82f91abd000e3888001074a000c61c8749043a0c345238a4b12fa3ae407284270e0a226c44c885b103e01dc52587051136216c75688931516287426c80d7173a322c67f80ed01e60cc46e3864904fa08143638744861b000c61c871110a60c342138705113a224c44d88990f021f64545885b103e099c43b84851d5a01dc3c9848919aa039438288931516035c67e8b9d191633fc0768825066219240da8de505a51226429842701ca035c5ce8cff01da371c37b8982890b21dc133871110a6257c4bf83c319aa014c02c8791105e3d0c3578bd905a61a345438734884f17e4308860f0c06258c4aa8961165a2522186c71110a61d2468788f3145a25944c2821f0e0a22743c087d90786014c02c87910eee20bc42a87051136216c4498a8b19160bbe2c1848d172d087e30a86010c16087c6a0421d8e8e13640888a4d130e214c0cbcc7d03a201b439a8073090a15ba07fc4270c0e2e9452f40038e220f5c4b5899d0e92268c3a389a500be1c1444d889910b6207c03b899511861ddc42a89a50e0a226c42d8893151622743c0811101ae357c5ce8b2701fe0d5400182150165017e4d185ef14ea184453885af1656252a023c3a50012002c3a5871107b60f641bc805f062e0be43a48047136e27044dc89b1118e26fc429875f129a1c1444e889b11321f6442d881f00ee065c5ba82a1053a1b441128661037609ac39a896d00da348a0cbcd111381011e02f82f9074a0024005874b0e220de426c8c3f0792011c0b0c3911619011e1d2800906f2017c17c8c3f032e002c388836f18721d2c1ed83d910a60c34023816105420bbc12d87051136226442d881f0da2198439a85490ae2167c10e82d285df0be44298c3f032e1d2418b82c705dd05861d2871105f2214c0cb8c39062e058412d8705113a226c44c878110b6207c1338d0b00ee0fce6888b7484b717bc2fc86110c06258c2948961164612ca0b0c3a50e220be44298c3f0e920c5c4798a2d04b602a45ba8161173a0b1e4b2848f18923ac4169425b87920be40cb836f18720c5c053825b07e5011e1d28046838f221c78e4047832e0be418b82c7038e0be43a38197187e1d2453480470912389418b82c70296045c29a8c090f5e327c3a244898bfa184c3038a65142a2edc52f430d8e220be442981970e8e0c5c6878a5712be1844177c3f3173a071e0768d7480bf017c14840b3823a322c55685831b8101de25c8b5d11da169202fc3a50012002c3a5871107b60f641bc81970e8e1d2402f86fb133a268c4618995118a0e94712813305f630fc1b78d5f0296096c70f8c09014e29c405487051a222dd444c82a11bc5017e08883a50e220bec1b783d7134a0eb41d7805f042a0d545e181ab18f9017e47b89ff11f228c438882fb06de09047128133025a30fc2df84070296068412d825d0e6a302405382d31bd202a42418a5f0f26017c3d487ab018e2a2c673405f823a045c0138b93038e102c13885a109bd002e004800100be002c059807705dd002e02f800b00020bbe37c8a6c855714f4155400b80be13c4000800906f20e9426c875100ee270c4a382fb06de065c1b88c3f0016135c09986f50b2e06dc716405f800228d447d800907b60f641bc83a509b20f5c527805f0e060bbc37486ed0e3a1c6c38c80b3168e156c1d483ab074e120c4a389a718f63be41868a590642227444d87810fb2216c3b386c9086e0f0c02c80530f221ddc4178855097a315a21bc5ef0c1636c4530440f83ca2bc2190c70516ae18443058a17064229aa186c6ed18f60cd407287190e36156c241871d11fa04442cc85890eaa159c53580730c221384382889d11321e043ec881f078601641868a170dae14343308ee11cae2284128886285df0004177894687db24342c142ef80be000452780090e060f6c1ec837900020e941eb82ef05f2214c4b4840f0d9218443b387050b32162444e88990e8a1e043ec881f0d5e0f0c36a86d100b219842448a1707da270c1d483ab0619103e1bc82f910a629ac2bf8b47086e1afc36e86df0d7a36c4207801d09a616ec37a443785f2214c47e87450b2a0b6c21b457f85f2214c4b4836f001615fc17686bf0662299c0768601173915fe17c874501fa14d61b78d75036e13dc37a44578e0a2d5c37b85ef0c16285c5338c4d14c10fb636486af06de002c32d82af131230643638f1d0356212453042ef800215620cfc6bf07d9017e004800114da017c0598077894a0e9c4d3405f800229b4527800906f204440cf8947074a017c17c8ca906721fd407e405f8e9e29ac1d289a7074e)) (q (ReplayFast.packedGroup 6 0x3cd45578a788117000426c8111033e02bc49788b7126a17fc448889d11261fb44068a9907ca0f8c0bc817b030203fc0458f0b12561cac2a4802f05aa0a4c1b040af833e02bc37c800104b20e6c1c6819b0ffa00040cd831709b204441618d6b100620143f68a991e221cac2a4802f02f21e944dc875502c102be0cf86f907360e340cf8001052205841028b81015e292a102c2f907ae1eec7b7897112ee22fc1028c07066a1bdc38289811c72260c2f781df1d5502be0008161049a0be426c8b8111e6259451689fb066a38e459a80a9015e1ca43308c2503be039476281fb169a16cc31a85d70372108c23a8260852309340cd82f905221d54523895f066a38e459a80a90b82066c4738a2113de02bc39486610cfa29443178efc815f000445188af11521fb4406883b07c633ec15c80af06c10a461c6819b18a107763f68360833f00044a28a9f14ae0e6c4c38755170229a208dc1bf0236067c0d1c6fb1251067e0d1839b0eaa067a0d1c19b0529067e00086fb12d62e044d1416192da2e044df412f95421ca208dc945071a0e6c4c3800113822a7c4d28b111d0900360b0831705f200344a38a6d016604660d18001023229640c2825907ca29ac4038ac3033e115a08cc259132d02ce77c896901ae077418a400d82c202cc37c819b000204440068ecf13de2884473893d11d201fc12c8a5502322274449880d15320f941f18ce51ad605ec15b82bd12fe118c097835d0d260a3c1438bd300f2054412a856107ed04663828b570dee17bc261897280ff3b3c4af400d8002003449788b7126a17fc44e8893101a2a641f283e302f603fc3aa894280530be403f400d800213640888755043a16240068259023623d401481188237000412c85890eaa136408886eb0e3a0a4408d802f02f216ac1f284fd100e03b45618cdd0e0a1bdc02788c118923044531411985f230e40008589001a096426c8111097616243a282f9187200040068259145a166418b83c907123b2415782c309c2029c0548118801b0be4000831b1702003419a80d71e120c52006c00117020be426c88bb12a2255c6568949129a081460387050dee25842f7896303ca16bc630800d062900a610a83cb07a20f4c17c856109c200bc01485490aba0b4c2478894849b0be4126402988e600a218dc965066a0c3657d8ec4852315242b3872b023609f65b888ae843b0874525895d04b30b3c30887e8849f2b0c5ab424d9c7a0cd445e421d8d5a035c79940b3843a000452b818507ca02cc402421d82c225140f780010b323a143aa82cf07c6201454c87291d3a31f400082cf07c6201454c87290cc219dc4c381e50b66175c2008b4083df259c19a8e9682c3058437c81610e0226920b0c1bf02c200041eb8111153e07bc37d899b131e230c4ca8929133a16243aa89a3180e2e044cf896b03ca035c7108355040a1c142f785e10c1e29d44c9850d18cd0816000889d1126203454c825883df00040b08a9f146227fc47b8945134a293452b8e850b121d545888987043a09f43f6836306c204b412081ef0e761cfc1028c550c9209344028a990e5219847358e9c849b09044c388f714620f941f18b7b056e0b3c78089670fb6075c12780d7050a068479d41ef82c226940008a3113fe23dc54f8e8504fa1fb41b1812d128a295c3aa8b11130e08745268589049a1d1410281ef18a909f60008803114609661f18cfb01fd07be36181ee843b159c040821d0e52198474e81e51742218c15b824107c61fbc1b0424d82c2000408886fb0e321c6c37686e909b20f5c4a28e8318aa1b245888567130e0394040821d0e52198474e81e5081e0c545d089e504660d5210ec8a3115e1fb44068363175a0f92102c4d11c8107be37f8a648393035c78c4161852205840dfc55914d905860b081bf000205d20dfc31b0337000454f416182c21d54000819b13462e04778419b8df616640008e8517023b6a0baca9f1339058608a892881ff050c78884028117022c7888a8c816729b45418a5680ab182c683400b873e1cd2004cdc100aa0fb2000c00905f20bec00580010df227041d381c88013002c000874700121be44a2400980021be400440539c4a04cc61f81608013002c00483790e960e94388874700020f6c1ec8a57146227fc47b874914d202cc4e0835b06b20dec1d483ab074e261c4d28eb919aa259c07f817510be215c3c087d915160f0c029877703360b4c53e8ba50e6a297c33081be833727fc5188649194613720baceb912ce1c4466a88f713fe28c475681090e6a33cc330868d14be0b4c2968c7d0342066c03b8175191d066e56c81bf0f521eac32785c715d2066c3cc41bf9d5e2ee40cdc0ed15220cc469481bf03d61e7443041098a92093425c85a481670e9400587110e8e000427884d91c4a034c21d40038daa168c3578c448003000c00082fb05f20422000c00312760e94004800b000602cc02380010e961c441bc83d70222066c26c885303de0d5c03985ff0a92340a0f7c003125602cc0058003008e138c0f7800907b6342c1d2800b09520de438888530e920c5c1ec84d907ae044445b85ff124a2264308881f00ee08144938c3316920fcc1d28e2505421b443308735019603ac5bc8adb007908161d283790e22214c49285ff113a18443ec8899103e22dc685831707e60a8414e86d104d6) (ReplayFast.packedGroup 6 0x27047ac8ed6823306f40e4800d06fa270476b82fb03da0e046568ef503360bec38e800d06f200040888217127a250c1678ab910061f9408c84b0842f085c0008ecb041e3b1a10bc00d070200045a28985041f0b3c55242058a9239c20cdc00d07021d4410782051d9a066c0008943197e24ca0cdc0b701ca066a107cf59001908160068001168a261465f897483db08541a68d9483930724006874f1dad066e0cd8c7683931d3c53641bd801a1d4476b419f81f220e426e419b830a0d0c5d740f78a562232027c66f1b09011e2868c3c804b13442c78f68801b0034000804f004a330c54b8046804b013c0068711000204441cf802501ee0be43a4819b04b201fc126818507ca201c56186f90dee1c1410e8603033e25844b1825b0b5e286a0cfc2f9066a035c57d840683371d2417c839f1a1e0c6c0c2821507ca201c56186f90e0a1bdc5258c49058e298c2d78de481ef0034388800109b203c414a818507ca201c56186f70e0a1bec55b89a10bde183c301899f07ea16bc4c9873f189d03c63a48d48804b00341cf804f0e22000426c8025062e0be43a3874914ae29a40f781851efe11241f28a15100a201c404880b0fba2a2c57e87ad0faa207c42d8eaf1d5a03dc52f860700ee03c44c38139039204b20c0c1ed150904e666a8607042a23dc4ff839f0e46044439a86610d1a1b4469482d30a5a3b5408b81971cfa2932078c607038619cc07883b31e3a09dc6948cf90c8103de3a3839f01ee261c0f28cf3025b01b463e40f78e921d1c5348a571d5a0e7c0f78eaf11ee27fc51882f909b203dc2a48a7d0b4a167c32485b10dea0f1c0dd8e730186134c52681090afa208c542824304d903de132839f05f203943a381ef0e9229a447b89ff146223e452b872302221cd466f8c091bd214b407b8a650b5e18746f286f5055613541fe8c2d1ce6082435981b90e7e0e4413040f78bfa2b7436b86d10d62208c13b81bd190a2a12012c00d073e013c00083d702221d243a38a57134a29a40c283e5100a2bf4012896706aa112437f8a150e02299452680f714be321c1f3898681ef376c60f40258002013c006874714ae06141f2880b10b6201c3d6880515fa200c3f687110e9229a44d2839f004a297c04b8a15018e1cd4671811b1db6261c4e08cd50d1a315438080f7149a13442a3812d06c5046e26c811104ca1bfc532862b02361a9c32987010ca2313c526411b892a126422f852708b1031e53e8701149a1bfc53285b50c56122a04bc1850e222f2c302854918122fda012c001001a1c443a4874714d206141f2880b10b63ab440387ad1006269447b89ff146223e41cf81df012e285431a80af0e6637a434e898701ee031c0128a4c818f206c4d240258a5a1fb408884d1027a151c4e0812d157e04e4063835f0a0613f41248247088a2a142ea8025070903de2c780f58e022932057c7351d6e174a04bc1df030a0e7c388800109b210d45e585490e6a33cc33089870592367c2f78dab19b5013e3a5800d8002044400680af128e013c17c833918f6262404b82c30ea229640c283e1100e1eb408e8059142e1d3c53580f5192a256407e40f580020b0c0c283e1100e1eb408e8059142e202440f880515fa2a2c10a8339140623ec53385fd01e229846578631149e03d40c282c30002399207ac33905f203b407b8ac7065a322c1e88add041e19845a640f18bfa27f204bc0af128e013c17c800d067231ec4c4811112d21d3c535809714b21b94404881f01e2140470c40f1942e27e45308aeb03f603f2027c0af001a00044d3875114b2061407880f514d60b3c65f83e5142e200c40287e515fa1bfc53386270e02293c289842d18f203b418e8c0b03d6086c10b804f1716116c6528a608233189c289842d18f203b455f831d06e207ac39f85ea81eb1d3c00640f1815e00343a88a59030a269c5018a35000213644b4834d0e9e29ac1f28803100a201c40587e50fda2bf440e885b0e023ab45278501142e12dc5e5854b0d56176c0788a610c0a10145fb843d0cc6364421540f1869a251c74089c30e02293c2808a0311f604440ef8aeb13d239b40f5802507360c744c480f501e20d841b182470edd02be0068001015e046c0c087510231060638180010ea21d3c0ba89c1153e358c52a86771b3a20a20bac33905f238f438e83cb071a0dbc1848ca90356101a0b0ccc5041d046e08d809700021c040ba411b815e003404b811b0e9e00040b089a3133a0b3c2e483e282c30854000819b13de288452a8e9b1ec20f8c2ed8803100a201c40487e515321f5440e881f1b96050c7888827103210ac0b08a0d1a7e144c3138c7901da0c740f585e90e7a17aa0b0c0590c263284782843e8237066c5234119953e24f207fc3cb065102be0578097033624f2057c00d015e000407f8a9f0ea217043a78a55059219dc1f18a9b150103fe0008751153e01fa057c00d0e060004057838d13822a7c3a780970b822954588899c815f00340008097153e09d204bc7510019022e2a48c34801b003408d808b14da0464006811b011625a417c83171df20444000894714da0e344e1839b1312025c2788e18812f293c04b8a6b05920f8c4038ac30dee1c14533860f0c06308204bc8fd1c72293c59a809701520b7c3aa8a59030a28d418b83e51006201c3f687ad0dee0d841b18a67048a))) (q (q (ReplayFast.packedGroup 6 0x9417b807d005225344d78dc5113a20340238d7b00020fa468d82b7137e1a646934031801a00c401e8947008f0df4495403d8062251c012800d06f200041c085ff124e227444d880d10b6011c1e58b4918662d2c6208a93124a01c4661893d07d2346c6b382b7128615ec3b686bf0db2282401e80cf10e901c600683790702249c1e58b4b169216643aa8025001a17fc44e82fb07960de41c089271526249400089431a3618441678113101a33c444c881f11262a2c3ec8935116e24bc34088b5126601c404c893f0cde39c433386d70aae153c15a4099879630cc17d81e5019612fc35786c70da21984424407182f60b3c0068f010d6e204c36b87250cde19d45004047808e24a2018c0310132270c47d8a03146a00340388317168e009400080af14b2061406089691a3629ac21b80c38df206145ce8705113a1e045d78001101a0fa415e8eaf19e2226c42d88910fda346c79a80c310f6058c67785510b4612f441988310ee2344c17340c38e0a224c5458c8b113a1e045d7889b10b60dcc3c88851105e0bba060c8fd05f204440eb83351c7203f40fd86ad162a2cd40768ab31bdd02be0188099004a000426c8111015e25a44cb8d1b02f202142a480250c22341a057c00d006201c45a38379005102660068031004a0df404c89b9001a0df44d78d34813300341be8031004a2d1c03889af0e0a22743c080af129a224c54584d9022202640bc8a87005d02be17c83351a4607ec58a817301da3cfc0e54099804a0034018837d135e1c1444e8781101a01c45a380010132253468d8755137d026600081d7066a348c0fd8dbe80e300c401280710ab101f6006837d063d01ee2b685d680e300341be831f0049011e37d80248063011c012803105f6039405b80d719fe01240258a2b0df62312018c07b001a2d140c2802500620f2c0384031801a035c072803105f600943818379000213641eb811106de02640d581b7062a0d5418b8d7501da05947328381058602ca03dc00d004a0de407280d700622bec19a80718df63d744d3404785f6011c03880b701ca035c67f8025001a01240258a2b00f501c6006807d05f60de4061800d00fa0bec012870306f213641eb811101ca035c67f807101320f2c1aa8315035606bc057837481330dbc61f81b71c8501c6006807d01ca0bec06b8cff004a0de41eb811100e20f2c03dc6fb01e501c62c480c109c210641b783710eaa0974099814901320b4c05384c100e100c601880fc808f0bec006837900f601f402380c38ace157416982fb01ca035c0a58e7919fd01ee012800d06f2099401480c2808f00341bc807d004a136406382fb0b1201ec06084e1008e157c55580a681830f341b782af0e8901ee2c484190eaa0bec07b83cd0e7e157c270807b05a60bec07280d7084633fc0e68afb04ba16e4352865f04621754178407b85f6130403d815301ca035c1b58cff039a2bec07a85b3045e06e411680c081ef162420c836f06e21d1415782ed0266196c60c84e1014e0b4c3638015098201ec25685ad09e6368c07ac2f1084a1282063c6f9018d03ce77a8381134d031e527838112f9030e37d8ef4815f034c37a407d8032004400d88fd00630e04436402580621d1c01240779a621a543428984804b2514012896713fe28c447b80310e2200341bc800109b21d2c3a48a5714d206141678cbf07d2285440288071012202c57e87ad0faa207c42d8eaf1d5a01f45268701134a0be402989c106f6261c0798077015e15240968a7d0212167c0dd8f190c9215f411280c3030102be3a48a6919e604e452f405385f20f2c029407d806200341bc87230e22009426c811100fa27041bd8197130d01f676d8031027a0bec00683790e96295c0c2802512ce1c443a48a6900020b3c1f4880515fa2a2c03e82d3150e337c1f38a5e80fb15c47588c09077e297a012c0310e8e251410a800d06f207bc4d280f5042a00c4006837903de03dc38883d7022202bc4c38edb03ae3354012874100fa1ccc3468c5509a2151c55f816f180a39741ea82b1018d01f60eb812d0e69009666a81d7042a07bc3a4807d14fa315439a84d10b1e00945ec8547085a2afc6648c051cba0acc063c2d7047101f60eb88f90d1a1cd4063807d03b20a3417082d70cb6029c2ca8744818f035c0368896815f00c400683790e96295c388874914d2061410a81ef134a03dc000837b059227041f4813d100e1eb467180af0236031c7be40af83be18d46f480ae81ef08540188711001a0de426c811102ea27041bd8987128a3ae40eb874b1d2e269418580f501ae23e40728cff00da1cd42b784d10b1e303c07b4175928a00c450a8711001a0de400084d90e961d2476d8a5714d20b240c284b707d22024405881f10b627e45e58a5f0a92077c60486d718fa17bc6d5411989a2163c27e4031801a0de426c8111006229b408c84a5067232a44e089b3006e03240ba80ea823300c453681c9001a0de408c8dc314d625a416789a700021d4452c8185197e0fa437f8a17100e299c28987ad0c4e32ac6b44119869a39b2018c00d06f21364088838106fa270438e82fb1dae046418b81750796249c0188370823300341be89c1070207240de811903363bd40f6893d033e24ea0f6c001042e083c76381ec842f3b2c0f6c00d07022d144be819f8aa6067a0cdc00d06fa) (ReplayFast.packedGroup 6 0x275c00080e7147d067e1b18ab10e51066e1c3836e80f71bbc267807b07f902b63ec880d07c60894114815b053a02b20cbcafd1add015602a89dd01ce273c2a987270dee1be445489d713a22b0c5ab87051392182c308842d13aa30344ec405593ba198402a896f0cfa19dc4ea89d90336065c4e4405593ba039c4e7855300aa1854683419b8c2a039c4e78d3513b9015633089dd1392015433789d503ca212437b89d680ab27644e4866101ce273c4ee805513aa065e31680d7169a38ba02ac55300a90606035862b047505ee2d78ba882eb1824302814b13b505b62a08b1e82cf05844b741658dde16e420941638902008409b87eb07f20ff427741618d1a3aca0afc6fb1319052e3a789d88197032c1b8413d8802351a09cc38d125904d655d89de825b1c7c6d2411b883e1b6c11f411384c206e2087c33905f2058466341099c2e242207cc39d03a215bc14740f78a2e176207ac7d7044903ce31286b481e321941f340ef8a121fca070c2c50765033e4ea89dd163225ba063c67d0b89030e4ea896f0386253a005c711001503060f381d507f902be1618f7281332d1c4ee896f06fe26a204bcb6b03aa079c1fd408582ce043a03ec7191b7901de38d854680e306a40d6832880bb0be41998328809b0034381800107ae25ec52280771332013451d8767001a0004522838100ba1ca449c866100e218bc5a68c74809b000403b89990eaa0004006897b148219dc1eb8e0f07021ca417c88af101a01346e440778df6003202ec2f9000222bc406883f009b0e9437b8f82801b005c3a38009801a3d54004400d802e00240068001022201dc1a0804d17d601f4724404d8682142426580e1009a18a402e8d9a80ff03e449d4077802e0024006800100ee007c03ec34d1e9d01de0888509069a03843148cca80bf0c141744009800229144ad8017001a00041a6874f03ae36645208b77138200246bb89988013000400480258e0228e2004c3a70002279c46f8a1909e214045058ae5030a12dc31c83e51006201c40587ed0f5a216c1b18361023a33bc2d285330b061554004884d0496209200bc0011ec900360068925002e00343a88747004a1d3c4a1405d8e721d045d382f918c50096012893c8063080c5694025800224e44a38927070219dc16486e510120d3440f8dd5126612dc4fc86d70da624fc2f785fb0d5e0db45b78940802f2514006c00d0e8e005c000805c802f00940008016804b0034012805f00621d3c6128a6b0ce62982038ca450cfa28f202fc0e7001a0004522874f001a00041c083d71482383c3a88b7d147500c600083d706821d3c31982f903be38e471d81fb18e9009601287470019009601280010f4d009600680310002009402ec0e712f50096000802501ce2912012c001004a06141c083e5100a2a64073874f1c6a2902012c3a71382009400b40318002003400b803113823a1c3a88a5912fe1d3c5888a5480630004012c38d069a035c7a580e71cb1005e073895a801f039c520400d99a2000600b800f006200943a4874b198600344fa82650002250c68d844d0345014e1458079014d00f62c98134801f00f400b80310e460094006837909b204443a5800f02f2061403f8d0f0c220f74042400f806200341bc874b007a0be400b80250002014c68d807700fe017c0388eb9084e1c14448889d1126226c3f6880d0f022a2c57e885b07d23c7c1608ead117625444ab871119aa00341bc8001022e0474645809905a62e942b189610e6a025c33085c300560174556878502ba03bc0078671034a0d9a038c949066a2bec07288e080bf25b475c894c80a700c40068379007a0c5c00b80251a1e1d244df89fb145a23cc18d8053043e030a01ec031004a1d2c01e8185052900f6012801700e200c403e86c9007a02bc44d885b1a163ab4000889d101a0fa4160878104ce3c7c4498afd15161c4466a8d1b001a0de407280d7022e047404c86fb00be223c0d08cc119fa2e942b187350cc2267c5fb85c308163a9204ccd0b0e2200341bc86490d1a33b4229407d806201f4012403d8002003401e807786f60b244d783e9152a3712038c03101e20092029c9bf06f6261200bc0310e2201c4180800d06f20f2c1b8802509b21d2c00b818507be330c03f8d0f00a618443828899103e052c5e98c090a6a057c3684017801a0de4018871100e20f2c1808c39004a000426c801700ee346c04c844c81670c041b8885302da3a9a03bc4d9000200341bc802500621c440388301079630e4254801787960c043a5830900a6214c00b8d1b04b632b438282c915e9005e18083cb10a630fc3a4831b058e1c1444e880d07d20b0c4c28077016e335461980171ef902be37d805f0e0901c60128071034502661648af50bfd01c6018802500e2061403ec74b052901c60128071016e1bec73b4071806200940788031001a0de4388802500021b2403883e9100e2b0c37d8705156e29c4307813d1d62264c2258cc080e30b2401ec6fb12d500c6012800d06f2000426c811100621bb438e871b0e322d1c01e855b128e156418b80b300e205e40c281f7010901c63768317016631ec38d87190ab61ba468d8a6b0d32349c15b8af5064100f600680310e3a2d1c012837909b204441be804705ee01f4014894d007a05e40c2802f0ace26e201ec00d06fa00c438e8379168e)) (q (ReplayFast.packedGroup 6 0x255c25d8a3108b628642958a350962215c545855308d2119c2308091011e022425384a30dee29dc45284390cc209740ef82a30ba5093e25d8a3108b628642958a350962093c42c44bb8e0614ac51a845b143212ec2a0c553119a2a0c42b447d85261c3a03ec4cb00fa097423e44bb897e28c222dc0e712691156234846708c2024404780890df21502178c2910976025c20b82f108b611540ef81e701c6399a29dc0df109514ae29d86f70a55150627f80068a7711a40448091011e1184233853b073e02c229dc71108d2119c2308091011e02243a38a310df21bec0038d010a76286407380b08a77265429d80011222041c19b803701aa0f5404e453b85f20c5469283370a6b272c00089108a673414443452b8e8e28c2067c099019d14a619c89cc867b0e0468c4011867a00420cec5990339149e2cc85768a4716642b945218b321d9a262c5990989147e2cc857483c316b40f04199833207820c7c18f03c114662c281e08a2f15740f045058a0a0782288c51103c1143628681e08a2b14840f0450f8b160782281c5a703c113fe2c481e089fb15940f044f38ace0782272c75503c106560ca81e089c715a40f044e18eca078226fc52303c1135e3a581e089ab1d8c0f044c38eb20782260c50f03c112fe3a881e0897b1d740f044bb8a320782259c2d504cd12c62a988cc895b147c0f042e19c1e290216bc2e105ae029a254c2d51b75129608089b2894301941de4305860a2842079c2b503fa03ca247c2090b9507860f08bd2891b1abc13c41e19c2624640f08a57127a1bdc37d899d01ce082451d80010b96274a245c209037112261a28af8890f0cfc01883bf00d610ba242c52515e5120618080fe88fb37944ef445f8492097420543ed84ba1bd20f0c3ed08bd046e1d28bb280c303dc0f0863300c22fa4217817b0236098a1f6cf51147600043a989d286870d341f64309856a2aec22641b3899e0304272409781b6025a09ac25d055e098c1ef830904ce0d0c39b85d5036604d223dc215001911c66da8bbc88c701b4075445f9c26246222ec1b506510e1610183af099e0e1222cc0650255115e15a83030de90d461a883ef1b9e0b72229c8691a75113600e8255016e3a42116c4cb0de90046008822c80f7004403d40c180220302029c01100a510160088404889700447ab4449802218ea222c0111e1d106e008841a817b004405e443f802235120c8c01103210efe00883be8877004463142dd80220b7221bc0111c1510ce008856a85bf004416f4431802233fa09fc011027d0fe600883f887ff00441ff442d802211ea213c01108f90ff600883fc884b004429d4419802211c2175c01105d50a9e00882a685b700442b0424380220b6a11cc01116c1029e00880a6821b097415785d4813f26343ab89a2813b00443d18cfe812b142400c404990ea227c00080e71161006e16286d08033043427f40118472027c04e809515da012400d80190022090a024c753009223e2059c5db0165103e2ed865c834337840d0417b82f60682087c5db021d06060c081a0812f025c0d040f381e6068203ec07d0341102e35a81a0806300c40d044078bb612c2202cf750341100e72981a087ef38dc0d043f59e3606821f9cbd703410fb66e981a087cf39840d041e18bb607821f0c45d03410f7e59881a087bb2cb40d043d99a3e06821eacdf503410f464ac81a087932c3c0d043c7958206821e1ca2303410ede1db81a0877f2cf40d043b3959206821d7ca2f03410eb63d081a087232ce40d04389960e0682031c063034108462ed821083e707cc0d0412382460682093c12703410e1624381a0817f02fc0d043839b1606821bbcd4303410dce62781a086d732540d04363983e06821afcda703410d765e881a086b736a40d043599bae06821abcc0d03410d0e6b681a086832c740d0432d8f920682190c84903410c7e46881a086371acc0d043099322068217bcc9b03410bc65b581a085df2e1c0d042e997160682103c2070341082e10581a0840308040d042e78bc606820fec1fd0341082610481a085ab10b40d042d18d820682163c6c503410b0636181a085731aec0d042b58b6e0682101c20303410ace2ed8642855f186c0d042ab8c4a0682151c61f03410a5631581a08527189c0d042918c3a0682145c623034109e62f681a084eb17ac0d0426d8bce0682133c5e90341098e2f281a084bf1afc0d0425d8b5e068212dc5db086509362ed863e8497176c21842498c320682123c621034109162ed864483df070c0f7404b8002012a121c88b000208ee64b887480931bec024404b98ea21d2024c8c5013e027404a804b0036004402480190f46363471e8f850666222c0008e3115d908e6073801b0022006443a42318042098a117c7cf0d7100160028376845b01ac08381a51616064210fc4b905a21b5a0d2c515185506864a081a5034108762a68726843719dc5024217858a1632107c37f1c6907de18a86f118c107be4348c82834b06943a98a64834b069437d89a083db1c8c39841d984f20a8c12f41ad85b22212059c2f918a61c5c1b780b31b59069643c8e551ea606b4199801d002a03ac1cb81a503970f04038407b899a139c03d41c98c16065c5e341ad835a275a0dec3cb18a506b64a080e701ba28fc000891c834b0c5417e88788343068406e891c8343) (ReplayFast.packedGroup 6 0xa3414281b913aa195432882b703d6084430689c903e60552042c4d90c221c140178205112501ce06e80d701ca222c0e8806d129e1b240a589db00aa01cc34c868718b901ce364814b13b6035c072888b016e07441cd80dd010a090c0e08072810b07441cd8dd1026101ce05086c90296276c05b828d04ae08c4123810a80b700b4062894f01ae039444582fd03a203741cd84d9029a016c03986c90296276c1aa80550ade03e414682a7048606c423b808480e7022c0b0807280b7053406b80e511160bf40e8839b031e06540538251050a090c1538239024e1ba42818744805b031406b80e511160bf40e8839b01ba016c4e884d10252053c0a68147005a14640c781950a8e029c3748251024e090c142402d828e05340a784d108fe11cc484816f0e2a151c0b5819d017600b4142416f82f2253c4ee80550aa6276c0a586c90116351c39386a3080222b42d985d50e1a306a094c05b018a035c072888b03a2037426c812900da01ce6fd89dc80db02dc03680728253253c06b80e5111602dc06e851700e604a4364814b005e276a094c9d10a32145c268847f08e6035c072888b03a20e6c0b786e90b660ad420785470d4604a2039c72300e505be4e880d701ca222c17e85190a2e134423980b703a20e6c06e802f13b603ec65484c102a626340f080790dfe12a42634127829a063c0ca80a704a23a7a02dc05b01ae039444581d1073632a409341698a7a11ba093c701131903ee2a185450de9022e0a6828f01160a32062c0d701ca222c17e81d10736136433080fb13a20314239812702d227540b783b913b905be337814b00b505a644584d906ca108c20d83210dee276a093c1510a7214dc016828c818b198406b80e511160bf40e8839b09b2052409389d9018a277433789d506ca06dc0cf815d092e0082093c39b01ae039444581d10cc2136407d894f016e0374364814b13b60d540ee80858d92052c4ed80b705fa0e6c0d8825104ae08c40988243048e042c02a873503da021415383308217063c01740fb8cc2253c06b80e5111602dc17e81d10736037407d89d90296276c1aa8127046606c41288257046204c4040824302160cc40b7816902a6091e2b8805509e508ce33080b703bb0a340a681c182a200ba0a4c5b3056a103c2dc88630041049e06b80e5111602dc17e81d107360374268812703821ba415a840f050e0a34121814902a216442a341c189a21bd438a853900aa00bc0a6818f04860a3a093c4d105fa16cc5a68365024e1bd207dc661129e035c072888b05fa07441cd86c9018a277433789d50b660d9407d8151092e0a3c211815d083600844ed80550a2d03ee2d982fd01f6203c0cfc5b3016e0bf40e8839b036e2b6c0ae8145033d06de1cd81b681f707441b28b4d05fa0e6c09380fb036f311c09840fb8b6602dc56d80fb02ba067e0108bd510c6022c0a9415d8f6e095c152828d00f20bd2093c6eb08e614fc211844708a213ea07dc545028903164a780d701ca222c05b81d10736037403687350e261c540f68d330262218c045cadb0176091a02dc6f913b500a606e803d02060e6c06b80e5111605644ed802902bd014e37b80f2807b0374081839b01ae039426c8001113e074405b803d0cc2014c491871100da235c3a4856f0e8e135c48d891f1242180c02d8f471a41016e491874712421c1444c881f113a20342968711120e22cc4858901038201cc16781790da20fa435783a507562f643a28add02d6049a029c007007a198406e800101ca035c44f80b7120e0bf40e888b307360df4029890101160c5c65489210dee1ca415a8209115e22a43db81b9101a1f64432824104a233dc06283a507560cc437c89171bca3d042b682310152246c34c87950c16247c3c387cb17ee126c167805b0fe103161be872903ba228a045c90106fa198417e81d1120a07040db808b089e1f9a045c905074e22cc37f82b5037207ac18e8701000e0e9c1be819f170a057406282cd057a03ea029c00102b224840148d20807b037400080e501ae227c05b8907073600f4127892300a60b8c48f82b718fe00a41198905169a381c5c240538002037407280d7113e093c491839b00a6022c0e0424f83a201b4005408b8002037426c8921120200f415b80e501ae227c05b890705fa07441be824f07d605e4045802e849f000405b890706fa13644028a990e562cdc37b8549056a082401781b90176063c123c251014d070617e81d11a6d014e01e80e501ae0374000889f05fa07441cd8ca900a61d1c4914053800202dc4838905120206dc029828c836f0df41d38241036206dc1234053920a09ec03c805303721bfc15a40538422081c0e0403d81ba000407280d7113e02dc48381d109b20e6c143828f174209040d8825104ae06dc0a681510462312c029803d09a21cd4491837d049e240401789210a5224141d3824786c21fb440186ff0fc6247c123840a849f31fc000834d00522adc4904103920600044b7409183be2bba047c2e51251022621982eb03fe0172003c103140e14ac51a845b1432150425d8a310dee11a40448091011e118423386f9000e0b5437d899508b6286428684550986307429a4103897628c422d8a1908d2119c2308091011e022412786f70df21bec22a8007132a130c4e580011222144419b810702060f5429d424f849e)))) (q (q (q (ReplayFast.packedGroup 6 0xa96000891a851b0ad41ff4219922e000451c41db83b601c20b1c67704362b2c39640d982c61d3c14680d9054a039c10c8943128e15246a842a7933e283c1d38bcc854b0a940b1870301c600360068900854b1c0c0b1847b04310a3617d838b01d21c7421d8255084a11320b1cdfd072a0d2463f84d5051a036c0b181e3083210b4073852682c7036c26c8f4b02c50a361ca8c7f0519058e07484e902c50a3628f80d701ca0a2620c842d0a450a1e33b86d0850b15545dd406d80da080c05f42838cde308a13ec25d055e098a13dc2db0651096e13e872c84a30d1c0474205840a1d4c4a2424f95f63922102c205034502ce1c780b2849b24542828916830f05fc0c38084848b1c4427188d682270be437784cb099e133406085d30bae277c20b8421084e10bc12282090226310a090c2b504120c7c090423d85962d6a11bc51b082508d600b89a48463105c148804083ff17e456e411d8af603fa015c40d0056047205ac34b00d602d2089c65b04f103fe1608744815b19842e785cd015a1b3a048c09102f501c6038896b0df603fa038c113066601c20d2c71107d9019e03381a480e301c41e0811280e307fc118807100be00dc436423181fe1be44be41ff82263494669811283fb14143f941fb89960be419a80e317d610ea0e7c4570875066614584b307a1040e14a81fc81ff261c07f81110ea6040a0c8c51b08f906063188d7e822703fc088810382063d7c4bd40ff9d46240a05ac635047d005e00b81911e19005e66d801712ce12241cb8944802f005c08980ff1242259c4ed800114860be419a80e717be38e40cc848102e60ca40c080a7039e08dc6638f67099607ec1d180b5146616cc62186971bca08c205ac235016a08dc12681ff0e761bd20ffc40f0dc20a220fdc4cb0e221bd42d987490499073e4ed896701fe24840008a4306262f7a0ccc96701fe24844ed80011ef6290a0c0c96701fe24844ed833505f238e40008a4317be005c0b980a700d20c4c11a401781fe248400b818112cd064606b894483030b74792896706760be40b9411381fe044c4908017802e276a089c1f312cd03ee07d854681ff03fc00e8cd881ff3c340c88967011213c419f819911b638e407f81cf04060604182842f0226225a0e7c6fd011103fe46d833f094a3de407f4113856a0ecc0894199802a33620c8c96719b20cfc18184a1003a0c0c0fd8b3b077905de382889d101a0294495412b8a62251a092c40b04be0a2c090c42f04f1047e2f7860108163122082c33702d904063398e0315fe3c72044c0d51b72041c19f8b151d41020e17c83f680cb020c6dc8107067e144404486f3171a07fc10180650a16029c092817704963072032c065033204aa044cdb90a22020c083833f1be62c140cc83230a15020e5d98db88023081411e80110106022406a8a7a8077154c58b4011811207cc19f806b002218f46ea84850a4a096c01d40838322040408f8082820304840c840838322041416e8089067e020c175831307e1020e0e7824f01ba064408282dd011200dc080843503ae073420c84c5010630a20b1c427085a10642938162849f1d8411ec0890322040464041cf867e064408282dd049e0c9411e84e1011200dc0c88101086a07cc26a8897039e0932127c089067e00dc08282dd020206ec0f984e107e212f426a8a6906f229b444b8a8f039e297a0c8c753067e022401b88db08d504960358515025502260f98125049e07ec0ff82f90322022437e8e4481130cfc08384590111093e19f8351046a01941758121065d0496102833f024a0bac1f78065046a08fc0fd870719b1049609282f9175507ce17c81f282a314142658150848f096c0ce4243899e0ff20fec2b503fa12ca02ac055125904e664e8387027108e65738909068a2402119c25d0ba508660718b4e84231a3c39a420798fe3922102c2f90dee07ce1e083f483db0cec1018e5e83cb0bfc50d41e184060ebc02d82a3070a0f0c0b984cf05520b7c16b83831c75077633e872c83a70be41018173077d0706155820306bd06de5fc88928363137c6ec414d87020df40a6419f9e9a25ea0cec38902020f820cac3350761063e1bf8d60809b0854026416f85f205b41fb8107090d05b617c8b2482d70dfc39441619e96035c72c415d83ca0c820aac1d7066a080c15582e3046d054e1d58d7c82a313fc27d414f8df6290a065c2fb0195053678b897a80bb082c02e41499cde287a0a3c2f90de905161c0867716e504c6409840c815b1abc1314007800e02b2094c00711a9049e0038a848217001c78040f9800e161a013c007004d031600382188177001c56c40b7800e11b2050c00716bd024e003882c8117001c3bb4085800e1e4a040c007012501ce003879080db0f9c1018bc9085d016e10183c6805b0e64692402981ae039406e8103073600f444581d105fa00a418a80d701ca222c0e880dd09b2031402d806d13ba37ec1cd80d701ca222c0e880dd121202dc4a780c500b6136403689dd005a01cc4ec808513b632a417e808b01760524040825702ba0a1a040c0b7073600840988081014102ee05b80bb01f2008424f849502a605b438581e081f311d412b85b90caa19440dc815509820a1403c82ad040e07cc05384c70a1e078205dc28301432b6c0a281528117253c26c815109e6317412b85b903a6) (ReplayFast.packedGroup 6 0x26071870301ce025425f874701b21d3c00f807d001201dc03d84cb0a121bd438c811880f71c0c03b810f036a03a403d801f00fa03bc4e0874711fe251c3a78164836b078c0e88242821f1c0c00f807d01de27043a38077097e03643a780090dea1c6408c8707021e0744038894711fe059625f8e27124a353c4a14119846e2af427789df056503be38e86f50dd63c2c07483510485025623d88fe80fb1c6c55d4077880e002200fc6e9001212fc3a380d901b6038c21d801f0a1203bc03b833908ba2af43a08d9b088e092a03bc5090dde025412581650b1e046455f8076803f1ba4004843b036a038c0738365198e007a004c07d00110a9e383873704c501f619c82f901c603a406d828d009208241e883290e7608b2004c4bf06ee1c8c06c8008809f0b3c0274009897e0ddc3918703070a0bf4073892901c623fc004830913821c0449d874f0996142407789430952100403e8d4f054d0c2617e8f0b06110e161c280e31c7d0e1607480db00950dde3a38f5a86cb0ce420343098e3a0c221b0c02911fd0a9615289d486bf0004496432f86fa24b2038c32f0ba5008e01180708087010c0384245848a01c2132ced300e1081e103807082ab0554038404d84ca0132184c30900e10d46226807085c309941704347875a01c203dc07b00e10d0663f807086770f74038401384ca004a04cc2650131033e13280ce81870994061427384e601c2176c26505d90cc61db8070865f15b40384325988201c2191cb4b00e10c7e570807086371f1c03841a784ca069a03cc07900e1095e12b8070862709943544281850201c212ac25500e107a613281e885e70994179426184ca0982186c69f00e10a3e147807085cf09941d142e38d3a01c20e8c1d100e1078e0f1807085b70b8c03841d783ae01c214ac39b00e10a2e10d8a690ea627644a18a4100021272129c21b097e29a2011c395068e035406f8c7f0045086e10d8f12849b1c5c1b7421b9286290400089d90df6268c37b848f1d89003e4a1800f13b20e5c186834504350886249804084372764007c0dd123e000400741fd84a601c20f2c029125901fe03f88fe828314bc2d1401b8cc21a7400d413f827e050200dc01b00e1071e05f8d20819707ac24640bf80621d1c49040b39d7201c202fc2c51721010e1da8717188200b419980b3088a078c065828c8067080c14a8dee806300cc48f80310e92248a018c033123e00c43ab890880632d3c48a8033123e00c43828893153213943918881166d00f6145837280671be448b8033121e0c4c01e857b09fe010c4918b51096e154c2ee8acd114a246c20080538cc219dc4f985d680871be448b803d09fe0c4c37b8711038e051c27b831f0412079444f403d862600cc17c86f9122e00c437b803d074a0f04484805f12461c440e3822d028e2454021890104b21c141bc805309ad010e48782f9066a080c1fb8b21017e13e4038891b04f20b243398bb50d5e010a02fc03d16a20f2c48383c112120df416d83a50066243c37c89170dee0964480833504062f2419182a310ce246a01ec0330d920be437c891700621bdc38183f5120200f43b6874517b2241c37587110e322dfc491805f098624241be821b122a093427e8479086e07f418d841d0c8d086e26c818f912a22e42a4822080bf248c17c86f707ea2404019890f0d921be448b80310e0612dc290818f0666123c038805f05cd00f617c86f707ea2404019890f00621abc01e84b702a224243a683331246086c4428a99064a01c433b8e4f0e4d0c9637c89170666017c37b848f05cf227c1ca81e31a49086e367821b0cde2f920a8cb5718262c2201ec6f705f20c4c37c8917007a0b9c19884f90e6e1bd201ec6f70d5e0be41fa89010df2245c0188151122a135c261892312121c141678899103e0a1c01e88fe86473ad46f743138dee0c4a18fc5cb12120be401886f706620fdc1d289010e0a09641bc8052863b079c1488b98806700cc0f2c0151c3500ce37b86f9122e0b54019891b05d20974148820906e6227c728874303c900ce37b803306270ad470d41ff8aa619bc6fc40338df2245c0ff850d0a0e24540188033113e071c491827b8aa619bc73f41c78e220792019c6f9122e1bdc019890105aa0be4018801d091e08244848279059e1c1435788990172207c03881c70da107fe37b86f9122e00cc48082d505f200c41a0889f051a123c1c8820904f2242414886af059e246c05c8071038e14cc36841c7913e074414686610cde248c388839d0e6a08b423140b981e2071a019c2d505f20cd41018103052a09ec05c8bc91bde00cc44f40318df2245c37b87030062247c3018f490c1e309c48d40318df2245c37b825f00620b5448786090c2a246c02d890080631bdc1ab80311236182c480405391fe22744498899101a207c02989071516039c48a81ff1506248a0ffc0e7122a322c1eb803d192e1c7438188b312161d2448f82c907d205fc1898c0903fe13742cd86d70da617bc35784031e910c4e77f8ea880a7227440688ff07ae2d3c48a803d192e0dec41483e312020b24029891e86072c9c03842f599e601c2172c69300e10a5e36b82970d9d0b7e220841108790b761bb807085af3a3c38742bd800233820aec15d00e10aa64878613123d04de49986131285008601081370fd60fea06cc0d900e1)) (q (ReplayFast.packedGroup 6 0xf44a3812b17861c44164892b03c224a40528a950bfd00f60ef801312720a8c119824f000a2514391803d05020bbc37d8203125100f60ef82a304ba004c49c85d504661264364824f05ce0c4c17d84e711b1007e0098939049e0bec1f98369003d004e04e892d000223fc00289450086004c04b892a80270274496800111fe010c00289450bfe224c54c889d101a004c4a3803d012a24bc45b837d18021bec5f38f111b962f8c3308929012624fc048833705f20f2449280a90fc633dc1d5808a813b130c0098947000a251401e85ff11262a6402185f10cde24fc5b481a2808700144a285ff11262a6401e8013128e210c4968013128e00f433b82d9098500f6021892d000223fc04a8943007a24940028945069605bc0d1403d807a010e3ab8942807b250c496803d127e004c4a38005128a17fc449860b032e010c0238001012e23fa021c013128e00144a285ff12862e0c272403d800223fc00289450026251c2ff889d101a025412e82dd1ad60e941ab803d086a10bc5d981a2807b025412f8005128a24cc01e86f91275004e04a80eb125202741c78013019a24b400088ff066e376c21f4013812a03ac494809d09b2010c49681ed0025010e0758929013a00040de88fe80270e3c1da83330086314c00940eb800a045204ec005128a068c0028945013a32cc00088ff01d6249437c808881d70274659800111fe025400289450bfe22744068cb301be035443a8123074a35c204ec09d0e9a24b2066c25d0e2200b40a380cd0181027638880eb0e92250c00088ff013a354c492409d800a251430882cf02ee025400088ff000a251449482f9066e035418a80df051a02741ea8209024607340838125074a249412c894281d7000447f83d7000a25140d18bdb1259025e0d183cb0e3a3c2c19b832301aa0c9406f816d027d025600286f7128900164f68097012a001449f80eb04ba0abc1ac80ef127206cc1b68135054e051a077c00901d61d4c4968381097e1d3c4a18677012a249416280010aa623fc39681a1115624cc09b881f184503ae25f874f1286025449285fd000a24fc0048677058a025c07588ff0ea624b419e8001101224e440f8c23030224ca075c005127e002404b874f12861d4c0718485125a24e4499824b0aa612dc03e40058e9e250c0048677012a249416280970c0e070c0758e0510d6219440687e10fb222a43a984bf125a04040b5838103ea3734357892b04de24a447f876d094a090400240eb812a24943a789430c0e002433b82c501d623fc0d08933032e12fc4428c2281d71d3c4a1809701d624cc0c8847d127207fc25640eb812a249400481c30e9e250c30382c5191a065c3e94097869e0ce447f8095124a1d3c4a18097127e1d4c25f8747125a251c00483811ee1025e20388ff012a24943a789430ea612fc3a3892d128e0004004833d1272201c09a881d0852025c62d8932812b0814496870308f623fc0718095127e081449684bf0e0611ec47f893901d6377449940eb8e9e250c2ee89ec812b1d4c04a40d9880239d204ac6330e9e250c381892d08f623fc07b835303622f045688747126610bc49c8947096e154c004807d87020b2433b872d17da22ac2fd881f1c5609f2009cbc30026364a03dc9230002291203bc923122a154c5aa84da80e31bfc00e4061921e00045054029801e2592012c5b904ae197a00fc2f903f6073a00cc5f30c06055410d401593e60b8c2eb4009801200541a7834900c2002400a8339069e0d2400e8019004a12fc004801506720d2418887090e8e1d3c1458019148a0d344ad89cf069e00741858703127231d413289c11a9e1bfc51e825d1bca01c200cc015069200040f24015803200540048753003a32d40308009000238a200ec98d1332000448240198e8e03744a3801501ba044400c8109125203740888009097e3b4460189388033005406f87a301aa002425f83d719a6007c18d8029068206ec723807d10e5005600a8703003a27047858341192e00640f182fb0e3a10c406a88fe803b00540048077003a01861b08914803b002406e893901aa037400e887501aa005403b81090e8e00243a7828b1bce037419783a7097e2cdc457880d0fc63c2418b834100f601842d9893e80f712fc06e85dd00f624ca03bc01d002a334c1a08c971d2a334c1a08e1a803b005407280df11fd0056004809500020054014401985f63c2c18a4015812a000400e801901ca24b403b84bf012a007400c80150eb607fc07e4077803a006404a8077002a392a03bc00103c6036400f80770629036601c81e3097e005437885d70cc20b8c6fd80fc812b002400e801901ca24e200ec00901ae24e404a800105fe044400e82a500ee289200ec09505fe007418d8e4a812b12fc00080d705fe002404a80d90aa600a41af801f03762c5c1b58c5881b3000406b892d003a1d6c07e40958002035c5cd84bf0002035c00480290bba24ca014c14b0ec20a2a00cc111062e002425f80eb052a0d0463a804907f20fec1fe80291c1a1d6c45087010aa6222400c87070a260c7c42e87d110e501f62a985dd0cde217439381a1115221947014061852a24fc1a7853100123dbc242863300c2279203dc6ff034101de14a892c80133a2426c80090692334c7a58206801300246fe401f99a61ef2004c00905fa0bfc07180e90091) (ReplayFast.packedGroup 6 0x1bec05c86f7008500ae6f8802b0012290a015ca3d017629143a4821b01ce291401586610c06135c382889b10b622744068185136a1c4429887350a92167c2d2857b0d9a0fa41d283a7000626642b182f904e61bdc07f402b89ae26d446f802b12b602cc1d8402b8c061c1444c881f16ba224c57e889d0f0220340c282cf15721b5c61183ab075212d403988110056170a05dca3d0176086c07389b506fa301a05dc003033e13940c2837d01760f9437d880713322b0c06a40bb86fa28f4272818513ce237c1d583a70752266406a889d112620343c08a991a2e19a46db8cb71d7602ea06ac7030dee1c140aa877c816b037c0ef80d5116216cc5a689e50dc602d2073c265000503761eb800301ce037415240e781ce28f207cc2c3032e20146e440f7852a000a079c37d166d03be16882b104e903ae48d8607123d03a66128dfa81cb09740a340db831a000a06cc37f1381035e06c85d4817b158c00140b1841609b2057c07b13b902b64a7800112b502ae03089c88153138c0014095939202544ee409d8586069c4ec40958096276202ac9db00aa253a040c081129d021e03e8967012a253c1998086812b0204480407d80a2256c0488009013a1d3c01487030ea6253c000809512021d1c4b483810aa61cb445488ab10ca207c03e895503422efc31889611c0a06ec65485f4814b039400140a381ae000a006c703069200344a7409d8e9e00a433b874712d1025e08d895c812302447b54095897e259a048c065129e00043ef407d92ce1d3c01485dd12c212dc2a980090cee00040578c23120217bc03e8ae305ad022e2a9872c810f1bec4a5408180023daa032c3970005018e38882f480230cfc008825d04060a8c0f0806300ca0c141c189e480cb0194278851500d6091c05e404b858a19dc025407f8aa612dc0b1406f848a000a02bc39f0005014607380028097184c611404781ba000a021c705002719cc0e1889d11261f6457e80e119f219ac694822f03f100162008899103e226c4108c990159000e002894500061bdc37d8929091e004c7248938807b0e040ee4003800a251437b8002803f021c02b87f08007000c01e801f01e6249200fc043007a0bf415a8003000a251400f85ff11262a640098939125a011c02589470e2e08b437d892902420ae436c80a31ef9012e00289450bfe227440680eb12520cdc47f833d09c9011e4958749128e03ac60089290cfa082422f893e808700f417e82b50006001400f892d03a203cc492804706aa08240dc825500861d244a3404780262d8a021c92b008e010a01ec01312720e144964003802624e44968385125a250c001803d000a25140a285fe807b251c496801f1286000c01e892b0e2e004c49c80e311fe00144a2804b061e0b242ff889d0f02203426b818507d2045c1d280ed00fe35d4494403d800a25142ff889d101a0dec537803d12520cd4492404b85fa0ad400989390e2208b2001c005128a007c0018925066a068a001c92d000a250c00f80131272085400180e905f60c4407180db070a0d5414682550915000e496801f125600f41bc832f128e014449f8003074a012a028c01312720974388801509da0bd2001c92b125a007c01e832f0006012e49682cf000a251400f85ff113a2034495803d065e004c49c83c515722db2001c005128a251c1bc82cf0c2217fc44c881f1136216c44e87d9002624e445b83a907560f6c1e280e30e2223fc0f88003096e12d425c8085102610340db86610e6a1524037811d0b3d00f61678005128a18442ff8899103e224c57e889d0fb220340098939116e36bc05283e319ee24a41d5833711fe345c672810b01f2020403988130f9621fc41787f100b201444998f4305e21ae449f84650c9610342e1401f802624e44968005128a007c49285ff113a224c4068a99007a081c0958f0b06f224ac60086fb0e561984494854905f2010c4a187e317c60e9449f832904ba27cc2eb8113041213ac2254043800a25142ff8893153222744068cf705ba24fc334804307c60b342728005128a17fc4498a990e563004248889d101a054c6db80b0808724bc00289450bfe224c54c872b1802124444e880d19ee22dc1d584e51b6e360c05d403d803e2494496803d125627c402183a5074e24a417c804b0651010e1618042809724b4009893904120e1201ec2c3000a25142ff889d0fb2004c49c82fb007a038c06d831511fe03a40dd804b051a3b640d481ab1266022c4a181450156251a045c005128a06640d1403d85f60b0c00289450bfe2274406801312720e3c4a38d6b074a03ac494832903d608240a28943007a182c30a893f126609741188579063a1a0c62f88750e42353201ec2fb000a25142ff889d0fb2224c0098939032e089449f81bb04ba09242ea8149025a13b4273816901f5007e0098939003e250c01e82fb0e3a03cc21d403d802624e4127801f007a250c15582e70e4603ac49482f904060fdc0e081d304be028c1368275080a13d46f5403d928600144a281550345007e0098939049e24b40028945007a24fc045866f003e3c2c4958c01099222a200fc08b0e46004c49c824f000a2514173801f0345022e4968005128a004c49c824f06f204ac16486fb12520be41f983a50087010c40383e2808700142648944807b24b40028945002624e4127837903be))) (q (q (ReplayFast.packedGroup 6 0x139401f40eb8ef2224a01fc09d13b2182c0e1803f110e0a1c37b870500271bec0094007808e031c26b800700f7014403d4007808e001c06cc0d90185001e02380c70216030c016800101d6001a08dc4d71245042e023810b021e045608a80c282331be410c4049814a012208ac00109b2044e37d80310039043e0f280c28217011c06180c701eb00040048920818f00e44ed40078702070c161800710d6031a06ac0f701a903a638e80b481ab03d406a80a6800f203400383ea81bb0eec0cd40b5860e02d2016c0e914c203744ea810b133e0ccc01681cb1c9503d617d80f481d303744ea84c30216267c06e89d501d2043c69240e981d2297c72581af039a06a44b0811f0e0a224c0288a831479042e07486fb14bd03a606e89d509aa014451e810b14c21d3c0748008821f037403289d4821703743ad89d4820f154c44a410180161c741e5876d06de0bb419440d58e3a0f3c06a40f58e3a0f3407a40d59e1603541b840bb80b202ec3e18b5681eb07f41b740e789da3932002c001000903663a786c9005600044ed40d3814a109a010c6e90e361c6401082628193036453640c58002014400240bd88a62752012c5310e6a02f407a8c5d0582009403c40b59e16095405a80e706e9030e028805a807300e46ff40838dea034c1b8403b84f213fc21740398f7e00e46598e0113b900e601d80091c2e052c01c83391952030c4ea803702b20f444a7836b03de272201bc03703d2222c0648082818700e40628ca8807300e406189d5018b075403c40c3807206ec062810080730314004803913aa030c080c03b029604244a780090e9e0274339847113920a4c0808107056a01e2083c26704c607ac35780e10f36017a080c14b021200243a7809d0ce611c44e4803b020d00e601d84d9055e08cc08684990072108c080810785aa12ba080c25d055e00243a782630e8e194418940c582b201e60528e088077398c3a389dd018a1efc03c814b055a0ce46548caf037600ec4ea40c586f21efc004814b00ae277404ac67719d6022a03cc7bf001201e40a5874f0e8e277404a8677035901e603c814b139217ec08480091c2e1364465894f001a18cc0ef87bf0e8e07dc25b89dd06f219dc2a9808b17da22a445682bb059620ec42d8d7317961ac40be80c480f327240a589d50f7e1774708400380f2000a07fc193000503ee1c9800281eb15c400140e78276000a06ac133000501b6026806c8177183c5f9405f8c0e017a05cc33503a502d61838350811b097418e400d869a0032044c00f0ed101ce0d581d880b700144e7404d81120f9c278842e805724843a7891e80231264189400580e6290c37b800480170e34001400580e6290c015825d000a0c7402d86fb13321be40a38a3909a60ba410488b0800b00140088a0b000a01cc52184e50436002c4ad80b500e6290c307804d113a20340a68daf0fc6056c3ec82cf00b233947a2808d053a1bec09440b5922a01cc521800509ca086c505860f0016256c026889d101a05343f183a5016a266417c80b8816b01cc0a7404d80e61c14521401189ae2912005c07314860ec4015800500b6004419a806c800b01cc5218a0b0056002c4ad82a3009a086c25b860f0e0a226417b82c903b60d1c002817a809b00ac005895b05460cc43a4804d016a2452005ca0b00e6290c015825d16ae224c54c80d50176002c1ab824907b210bc2e88a450cc21a0c0a68c010e5a1ecc4da8549178a000a005ca0b01aa01cc5218b571132207c44d885b113a1f64406861500b60f5c10d84b7059e308c330852101ea19e400180e7044a002c135854907c61e7c2ce40f580e60f5c50580d50a4202ec015825d1c9a005206ac07314861abc12f8151043502ee241807314862d5c44e87d90c2a035405d80e780e6290c5ab8899103e226c4108615005609742de81eb08be09e410d8429096e054461182df053e192c408882b0d7103560398a4300560adc16782c304360b9412482210dcd02ee02d802b04ba01cc1eb8225037602ec290869b0bae125c02b873481771a441ae405b805609740398a4307ae1c4438c871b0f661cdc02d852108be09242bc869103d608cc0208a0b0376124c37382b70456256c5ab861501e9016e03983d70e3a1cdc521802b0e22291438c871b0f6626d412e84e5043602ec5058291065a10541368661061a17540f58c0105c206ec457880d0fb2084c4cc805b182e256a05dc07314861c74272821b0e6e1cec0158711148a0534376860f0df6266402d895b031e02e619b80df06520cac1048f8680e71c0c57280090eea1d3c520838100e619dc227407380e6256c3a78a4100562014442833d009624546ef8a0a80e71c0c23d8df080570f5c51e802b00e6290c3a78a4105c21dd425f83810172282c25b851c817301cc52180b912b611ec1a68bc1122902e6015807314861dd405c84ab147902e60398a430e8e29140398a430e9e29040158a3d0ce612fc05c895b08f60d0c48a85251d32282c4fc888515322a0205cc073148612fc01583810e9e290451e867307ae0b84303819702ae221448a82830342282a039c02b147a01cc10d80b912b61d240e48a4481730ec4039821b00561be404489150e920132039c02b00e6256c05c804d122a1be437d8089133102e6001807312b60e7c0ca816080e700ac51e80438c06) (ReplayFast.packedGroup 6 0xa016c5d7000500a60ef8002804f10ac02288190306213c0a0402585ba000a011c0db01fe0bac02e80a6802f023c1a2894a802726341288904800f019401f83450085000e0118007009e00a401680170006004c01286fb0c161c14449866f05b22bf4796889d0f02014405180a5199e26643d188b107820ccc19580e901da26d445a8b9d02fa009a014c0070006005c01181110062004c0168757005219bc6fd805119a6028c0528341116100c61a280868047001c00b8013005a00c401180471c9e19bc019860b1cfd008e00980030eae008c48f4031802600cc00183d704721bdc37d808f006207cc02440278c061c144498a990cde1c9c1428899103e087c10e8afd1a520b6444e878111221fb401381c500be00dc15f86670da2049c14d82a11eda0d9a02fc1830b360a5c01bc0850262170a013c66f0c06009a00bc013000600b400b803700be3d8c03389a707820be4030832b01da13640048a6d0c161c1444e889315161e04088821501fa045c0748179064d0186199806080cf00240c54061801206fa02fc0171e7100de00b89690026000c1a28cd3068203f2009c025009e00b40098036809f01440018025000e013c016875303fe290a027c0030ea61d345364025809e0094028821a809f000c012875314d100de003802d002e00dc4b4867d1bf63daa024c6f90df625744a583c1176500de001803703e60d1402486fb011d0126001803f068a01943a9804395f6336a01bc6f7002e011c0018007005a009401b81c30bee1d4c4ff892114da3a745348d57058a21ac43287e10fb222a4443820f043a017c11e86d713821ac425a83bb01ea024c120878f04e2085c03a40378ea61bfc11a40258eae000a00bc74d0005003e05180d28007003c0218057004a000c00b86f70df6263419a888315f600da021c047004a003c028805b0002071a012c00f002e031c02380c300ae08541d081590079003e012800f008e045200cc0010061003e00b8019001e00940018007005a01444ee867d00b6154c021872d115220ec43286fb131a0be419a8e39009217cc0ba80b9040627240348173014d012602d86fb131a0cd417c85530df2171453b89d10376272409084488087026437d898d066a0f2c5d38078803300b40128003000e011c00c807b0c060b2402883811a56044a00cc025002e2774028805b017a272437c86f700322742012c017004a003c02380d8804b031c00b8215000e00b40128235008e01441a6805b003a02bc2ee80610a021ab401e402580a2031c00182c9005a19cc003805b0002011c49188b30702022c457880d0fc22dec04d83e307d62e1403b8187074a2704204878b025209041344003804a000c00b80470166014400e4025804a030c37d8032804b000c00b80c70166057a00cc10300f1000e08780c31e72043c00b8007005a010c028803300b60094330801903ae003c16d870511262a64079804701ee241c147800301a9006600c81228087001c016803300a2180c13d805a804b37ec02d4017802e02043ef8017802e00b40218049004a004c0618cf48027182c16280f10dee19cc382888700261b42012c0430186005c0218049009e019c37b8711004a059c268845700f1019e08e8048809f1c0c0888355060601e2024c0c70186010e00b802d00920424027804300a21d2410d404f802e1d1c6704049802e012402380be8093002400b8109008e0d54181803d8146012200bc01701860402013c0eb0e09005e00b8b4f01c6005e016804f02f2009c4a789691202019c03e8017007a19f41c086f9012e04ba033c94b00fa03e2027c1190202016c003802d004e25a4480807d002e0cdc082803d0702042c4aa86f70df22ca4083895d0bde02245d980ef00cd00f619b8091194d009e080805b000e00b401380e10c161c144498a99039203cc02380b5120d009e08c810100b6001c01680e10066070c16182f90aa6013c33e8381007a00ac13f88af11520cdc0bf880d0fc21f6441d8dc904ee09bc1d28299065207ac26d82230812009a08cc101005a001c08d8119005a016c00380e1024a269430581c90e0a2e0c1be80b5131504962a981250586070c33e803d07022e14457880d0fc2372413783a5048204a40e489c082531c7417d800b06dd04960198123808e348208dc05b0e9e01f4004828b12a6013c50b80af134e361c0d041018202001a08cc94b01f31bec4b340b58e3a02d405180a50475038602380ae809f0b3c303804f0cde00cc38282d91125013e0e186730c0e0e042a9819701f200f402781630fa622bc0bf84b501c208a43f0829d004e09da080c03900a90226381802d0c060222003c4c3000d03d61c3871d1d79033e0478349134900ce0048ce0800f0144067805b0002001c01680f5008e046c091810b00c2046427f850d02020be419a8ee11c72048475a80a70dee00ca08cc0cf008e016c08c81238002047e25f892082170e0433e86091aa903d6067805b0002011c07a803100b603d4080c0011a4103d607a805a819f135c063810b021e001c01684e5001e180c08f84ff018e1c1444982f9066a2a6408080ce82430f4c61d411f818e047637c89d08217057c06340d585f6035201fc07d12cd001e023800701022402003c03f008e00b408580070392046c061c001018500fe01f84d713b900fe01680070216)) (q (ReplayFast.packedGroup 5 0x23c18083cb01f6020c126837305da0202007c047000e0c5c028804b001e016c0578043004613941298019015600bc0008881059e242c00f402f800e012c028804309ca094c0558b571132207c4498a99113a1f64308808f1212043c02c809d050e083c7a286af135207ac01d876c80330144003800f004602bc272825300b600640438051000e012c021861105f2023c382889311322a6440f810f041e02744d48139050e0f2c38e86af0179008e003804b001e014402d801900a9003e028833300ca008c1e08d2500c20fc402280a3001e130c0398069051203d4017404b85f2080c03683350102331a00fcb5711262a6444e87d9101a18441f188b91b963c440a1815b014202dc3dc87cd003e0622024c04d00d6024a021c0ad120100f604782c70161001e01e80511486009400384c2807b011c02880070986027a009c03d00f1001e003801300a2290c3a68024804f134404d4007802601445218007004b0af44ed400780a2004c5218a6d0aa6001c4b38025004e28543ab804b14d1009e02880131486001c5368025011a357403280270192300a008c087011e02141b9808900860b040088048804f0144047871d07760374041820d01010096009896700a2290c4d2808f006600945348097142a016430984b700c622bc45488ab115a1e0440e881f10b6193462d84430802014c14b8701004d018e25b861300b2154c0478062812f004c05280511486023c04380b9012d012e02586771c6502ee0218cda8173198409e804880c717c402984011079001e0098215000d0056298808f002a029c05c80628027004c0238051013f1bec00e40138e9a004a00bc3fb07bd004e1eb8051011e1bec4cc89a7002e004c04f86110e0a224c54c80c1132602ec20080530be103060288999134e184438288931532030433b85f08183025c33085f0817b0dcc041402180421d12048c2c7012102e624b80e68113023c04382d507be0222018c7110e6a013c01882d281230804048402d896e02ec162840118ca00b2036c33500d9000e072800280df01bc00140b581ae000a026c04d000502ce0668002802b0054001401b8036000a053c33b000502964f9800280a7014c001406380c6000a036c06d0005023604680028137069400140998422000a04bc15d0005024e0ce800281230f1c001408f84ba000a020c0410005022e0fb800281130c8400140878522000a042c36300050206174800280f70abc0014077821a000a03ac0c1000501a6591800280cf279400140619bb6000a02fc35b000501766578002809f337c00140498baa000a022c1e70005010e0ea8002806f107c00140318d36) (q (ReplayFast.packedGroup 4 0x406f8e8f0722098c39b873f000610c4068832a80030144005800f00b6001c01c8001001a1c0c00f803f097e1d3c1458009015e02ac44082a900fd0036003800b06720684007805d07a2004a005c007097e011c003874f00a20a2c004807b011e004400b803900b602bc055800107020b242a98677096e1cb45f688ab115a0aa440f885b00fa0034369859d00520244357857b00ee019c0458037006a002c010823f15120bca00bc00700f6014404780650692018404580a30052011400b4011800e1d3c028828b00121c0c047808d001e00e402d80af003a0e042a98677003200fc008825b16220e944e0831900161c740414019800e00241c086770aa61cb4454883b00f6023c01480b4801f1d4c003c00f00a2290c0128007001e005603280bb1a49003e003800f0032007c02880b300b61c4417c808f00ae011c05f80430156016430a8b57113a224c44c87d91516207c011821b002a02a403780310e6a0274013801b044e10bc065401580a2086c30a808f002a02740b8802c8033011c0288007001e02cc02d8057014e021c00f80bf0086001400c8cf5007a18443828893151600bc2a4873309b61004020402f811a029c388800305f2023c018804f1a9a10b413080750915008e388805f182a026200fc04900950066043871100a2) (ReplayFast.packedGroup 2 0x11c000800300120144002811e8003001c0288001001602ba000c007000200240288005017e01c2005c00700a2016c0018009000a00ac00583810129002e0018033018a002600380390006276a003c7530006000400a86ff019d000e37b8001800e1d1c003807b011e002c19c82f9157a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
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
  intro h14 h28 h44 h58 h59 h64 h74 h90 h122 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z950,Z4098,Z950,Z950⟩,Z1712,Z2656⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,Z1117,(R u101 (R Z1904 u69 69) 101),Z2778⟩,⟨⟨Z522,Z3940,Z522,Z522⟩,(R u121 Z1274 121),(R Z2221 u123 123),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z775,Z4011,Z775,Z775⟩,Z1515,(R Z2407 u63 63),Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4118,Z989,Z989⟩,Z1758,Z2678⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),Z1957,Z2799⟩,⟨⟨(R u74 Z574 74),Z3957,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1375,Z2267,(R u121 Z3150 121)⟩,⟨⟨Z811,Z4045,Z811,Z811⟩,Z1546,(R Z2459 u64 64),Z3405⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4136,Z1023,Z1023⟩,(R Z1843 u44 44),Z2695⟩,⟨⟨Z386,Z3902,Z386,Z386⟩,Z1191,Z2052,Z2839⟩,⟨⟨(R Z647 u69 69),(R Z3975 u14 14),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1429,(R u101 Z2317 101),(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨Z876,Z4062,Z876,Z876⟩,(R u127 Z1586 127),Z2560,Z3477⟩⟩,⟨⟨⟨Z181,Z3775,Z181,Z181⟩,⟨(R Z1073 u69 69),Z4156,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u37 Z1873 37),Z2753⟩,⟨⟨(R u74 Z481 74),Z3922,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1220,(R (R (R Z2142 u10 10) u41 41) u58 58),(R u128 Z2896 128)⟩,⟨⟨(R u7 Z722 7),Z3993,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1469 u25 25) u61 61),Z2362,(R u128 Z3308 128)⟩,⟨⟨Z906,Z4080,Z906,Z906⟩,(R Z1627 u28 28),Z2633,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,Z4104,Z958,Z958⟩,Z1729,Z2661⟩,⟨⟨(R u7 Z306 7),Z3829,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1125,(R u37 Z1908 37),Z2784⟩,⟨⟨Z535,Z3945,Z535,Z535⟩,(R u121 Z1280 121),Z2252,(R u128 Z3096 128)⟩,⟨⟨(R Z780 u14 14),Z4015,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1528,(R u127 Z2414 127),Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z996 u28 28),Z4122,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1765,Z2682⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,(R u71 Z1165 71),(R u37 (R u7 Z1974 7) 37),Z2803⟩,⟨⟨(R u74 Z587 74),(R Z3963 u14 14),(R u74 Z587 74),(R u74 Z587 74)⟩,(R Z1389 u123 123),Z2273,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z840 65),Z4050,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1555,(R u128 Z2473 128),Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3746,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4142,Z1032,Z1032⟩,Z1849,Z2700⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3908,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1197,Z2061,Z2859⟩,⟨⟨(R u74 Z683 74),Z3980,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u90 Z1433 90),Z2329,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R Z889 u26 26),Z4067,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1591,(R Z2567 u58 58),Z3500⟩⟩,⟨⟨⟨Z186,Z3782,Z186,Z186⟩,⟨Z1089,Z4162,Z1089,Z1089⟩,(R u37 Z1880 37),Z2758⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3926,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1224,(R u74 Z2156 74),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z739 71),Z3997,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1477,Z2371,Z3317⟩,⟨⟨Z913,Z4086,Z913,Z913⟩,(R (R Z1631 u28 28) u64 64),(R Z2644 u123 123),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z968,Z4109,Z968,Z968⟩,Z1737,Z2665⟩,⟨⟨(R u7 Z316 7),Z3858,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,(R u37 Z1913 37),Z2791⟩,⟨⟨Z546,Z3949,Z546,Z546⟩,(R u90 (R u74 Z1328 74) 90),Z2256,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z790,Z4037,Z790,Z790⟩,Z1534,Z2421,Z3382⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3690,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1005,Z4126,Z1005,Z1005⟩,Z1814,Z2687⟩,⟨⟨(R u7 Z343 7),Z3881,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R u101 (R u71 Z2000 71) 101),Z2807⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z3967 u14 14),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R Z1393 u123 123),(R u37 Z2285 37),(R u128 Z3187 128)⟩,⟨⟨(R u65 Z849 65),Z4054,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1578 u63 63),(R u121 Z2519 121),Z3437⟩⟩,⟨⟨⟨Z155,Z3754,Z155,Z155⟩,⟨Z1050,Z4147,Z1050,Z1050⟩,Z1858,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z428 65),Z3912,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1201,(R u121 Z2102 121),(R Z2881 u64 64)⟩,⟨⟨(R u74 Z696 74),Z3985,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1437,Z2340,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u90 Z895 90),Z4071,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u127 Z1597 127),(R Z2588 u122 122),Z3508⟩⟩,⟨⟨⟨Z191,Z3801,Z191,Z191⟩,Z1099,(R u101 Z1890 101),Z2765⟩,⟨⟨Z496,Z3930,Z496,Z496⟩,Z1230,Z2170,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z746 71),Z4003,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1496,Z2375,Z3322⟩,⟨⟨Z922,Z4090,Z922,Z922⟩,Z1653,Z2648,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z4114,Z976,Z976⟩,Z1753,Z2674⟩,⟨⟨(R u71 Z321 71),Z3862,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),(R u101 Z1937 101),Z2795⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z3953,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1358,Z2260,(R u127 (R u121 Z3142 121) 127)⟩,⟨⟨Z802,Z4041,Z802,Z802⟩,(R u90 Z1539 90),Z2435,Z3388⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3708,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1019,Z4132,Z1019,Z1019⟩,Z1831,Z2691⟩,⟨⟨(R u71 Z367 71),(R Z3898 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,Z2031,(R Z2832 u63 63)⟩,⟨⟨Z632,(R Z3971 u14 14),Z632,Z632⟩,(R u90 Z1424 90),(R u101 Z2310 101),(R u128 (R u127 Z3240 127) 128)⟩,⟨⟨Z859,Z4058,Z859,Z859⟩,Z1582,(R u121 Z2532 121),Z3469⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z1058,Z4151,Z1058,Z1058⟩,Z1867,(R u101 Z2738 101)⟩,⟨⟨(R u74 Z473 74),Z3916,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1210,Z2117,(R u128 Z2887 128)⟩,⟨⟨(R u7 Z710 7),Z3989,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1449,(R Z2353 u14 14),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z902,Z4075,Z902,Z902⟩,Z1608,(R Z2593 u122 122),Z3515⟩⟩,⟨⟨⟨Z287,Z3818,Z287,Z287⟩,Z1103,(R u101 Z1896 101),Z2769⟩,⟨⟨Z503,Z3934,Z503,Z503⟩,(R u121 (R u90 Z1265 90) 121),Z2211,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z758,Z4007,Z758,Z758⟩,Z1500,Z2381,Z3331⟩,⟨⟨Z943,Z4094,Z943,Z943⟩,(R u101 (R u65 Z1692 65) 101),Z2652,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z952,Z4099,Z952,Z952⟩,Z1723,Z2658⟩,⟨⟨(R Z298 u69 69),Z3826,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1118,Z1905,Z2780⟩,⟨⟨Z523,Z3941,Z523,Z523⟩,(R u121 Z1276 121),(R Z2222 u123 123),Z3052⟩,⟨⟨Z776,Z4012,Z776,Z776⟩,(R (R Z1525 u14 14) u26 26),(R Z2408 u63 63),Z3351⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z991 u28 28),Z4119,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1760,Z2679⟩,⟨⟨(R u71 Z331 71),Z3873,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1158 71),(R u37 (R u7 Z1962 7) 37),Z2800⟩,⟨⟨(R u74 Z575 74),Z3958,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1378,Z2268,Z3158⟩,⟨⟨(R u1 Z814 1),Z4046,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1550,(R (R Z2460 u44 44) u64 64),Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1024,Z4137,Z1024,Z1024⟩,(R Z1844 u44 44),Z2696⟩,⟨⟨Z387,Z3905,Z387,Z387⟩,Z1193,Z2055,(R u127 Z2843 127)⟩,⟨⟨(R Z649 u69 69),(R Z3976 u14 14),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1430,(R u101 Z2320 101),(R u127 Z3251 127)⟩,⟨⟨Z877,Z4063,Z877,Z877⟩,(R u127 Z1588 127),(R (R Z2562 u49 49) u58 58),Z3485⟩⟩,⟨⟨⟨Z183,Z3776,Z183,Z183⟩,⟨(R Z1075 u69 69),Z4158,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u37 Z1875 37),Z2754⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3923,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1221,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u128 Z2900 128)⟩,⟨⟨(R u7 Z723 7),Z3994,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1470 u25 25) u61 61),Z2365,(R u128 Z3309 128)⟩,⟨⟨(R u90 Z907 90),Z4083,(R u90 Z907 90),(R u90 Z907 90)⟩,(R (R Z1628 u28 28) u64 64),Z2639,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3618,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z961,Z4105,Z961,Z961⟩,Z1732,Z2662⟩,⟨⟨(R u7 Z311 7),Z3830,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1126,(R u37 Z1909 37),Z2786⟩,⟨⟨Z538,Z3946,Z538,Z538⟩,(R u90 (R u74 Z1317 74) 90),Z2253,(R u128 Z3097 128)⟩,⟨⟨(R Z782 u14 14),Z4034,(R Z782 u14 14),(R Z782 u14 14)⟩,(R u90 Z1531 90),Z2415,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,Z4123,Z997,Z997⟩,Z1791,Z2683⟩,⟨⟨(R u7 Z335 7),Z3877,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1167 71),(R u101 (R u71 Z1988 71) 101),Z2804⟩,⟨⟨Z597,(R Z3964 u14 14),Z597,Z597⟩,(R Z1390 u123 123),Z2275,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z843 65),Z4051,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1556,(R u128 Z2480 128),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,Z4143,Z1038,Z1038⟩,Z1852,(R u37 Z2703 37)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3909,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1198,(R u121 Z2093 121),Z2872⟩,⟨⟨(R u74 Z685 74),Z3982,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u90 Z1434 90),Z2330,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z891,Z4068,Z891,Z891⟩,(R u127 Z1592 127),Z2568,Z3501⟩⟩,⟨⟨⟨Z187,Z3783,Z187,Z187⟩,⟨Z1094,Z4163,Z1094,Z1094⟩,(R u37 Z1885 37),Z2760⟩,⟨⟨(R u74 Z488 74),Z3927,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1225,(R u74 Z2158 74),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z740 71),Z4000,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1487,Z2372,Z3318⟩,⟨⟨Z917,Z4087,Z917,Z917⟩,(R (R Z1632 u28 28) u64 64),(R Z2645 u123 123),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z4110,Z969,Z969⟩,Z1749,Z2666⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3859,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1132 7),(R u101 Z1932 101),Z2792⟩,⟨⟨Z551,Z3950,Z551,Z551⟩,(R u90 (R u74 Z1331 74) 90),Z2257,(R u121 Z3136 121)⟩,⟨⟨Z798,Z4038,Z798,Z798⟩,Z1536,(R u127 Z2424 127),Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1014,Z4127,Z1014,Z1014⟩,Z1817,Z2688⟩,⟨⟨(R u7 Z344 7),Z3895,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),Z2011,Z2810⟩,⟨⟨Z628,(R Z3968 u14 14),Z628,Z628⟩,(R u90 Z1421 90),(R u37 Z2291 37),(R u128 Z3198 128)⟩,⟨⟨(R u65 Z851 65),Z4055,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1579 u63 63),(R u121 Z2523 121),Z3439⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨Z1051,Z4148,Z1051,Z1051⟩,Z1859,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z431 65),Z3913,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1202,(R u121 Z2106 121),(R Z2883 u64 64)⟩,⟨⟨Z702,Z3986,Z702,Z702⟩,Z1440,Z2341,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z897,Z4072,Z897,Z897⟩,(R u127 Z1598 127),(R Z2589 u122 122),Z3509⟩⟩,⟨⟨⟨Z247,Z3806,Z247,Z247⟩,Z1100,(R u101 Z1891 101),Z2766⟩,⟨⟨Z497,Z3931,Z497,Z497⟩,Z1232,Z2198,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z748 71),Z4004,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1497,Z2376,Z3324⟩,⟨⟨Z924,Z4091,Z924,Z924⟩,Z1659,Z2649,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z4115,Z980,Z980⟩,Z1754,Z2675⟩,⟨⟨(R u71 Z322 71),Z3863,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),(R u101 Z1938 101),Z2796⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3954,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u59 Z1360 59),Z2263,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z807,Z4042,Z807,Z807⟩,(R u90 Z1543 90),Z2450,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1020,Z4133,Z1020,Z1020⟩,Z1834,Z2692⟩,⟨⟨(R u71 Z368 71),Z3899,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1186,Z2033,Z2833⟩,⟨⟨Z635,(R Z3972 u14 14),Z635,Z635⟩,Z1425,(R u101 Z2311 101),(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z864,Z4059,Z864,Z864⟩,(R u127 Z1583 127),Z2537,Z3470⟩⟩,⟨⟨⟨Z163,Z3762,Z163,Z163⟩,⟨Z1060,Z4153,Z1060,Z1060⟩,Z1868,(R u101 Z2742 101)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3919,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1212,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2889⟩,⟨⟨(R u7 Z713 7),Z3990,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1450,(R Z2354 u14 14),(R u128 Z3303 128)⟩,⟨⟨Z903,Z4076,Z903,Z903⟩,Z1609,Z2594,Z3519⟩⟩,⟨⟨⟨Z288,Z3820,Z288,Z288⟩,Z1105,(R u101 Z1898 101),Z2770⟩,⟨⟨Z515,Z3935,Z515,Z515⟩,(R u121 (R u90 Z1268 90) 121),(R Z2217 u123 123),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z764,Z4008,Z764,Z764⟩,Z1502,Z2382,Z3333⟩,⟨⟨Z945,Z4095,Z945,Z945⟩,(R u101 (R u65 Z1698 65) 101),Z2653,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z954,Z4100,Z954,Z954⟩,Z1726,Z2659⟩,⟨⟨(R u7 Z304 7),Z3827,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1123,(R u37 Z1906 37),Z2781⟩,⟨⟨Z525,Z3943,Z525,Z525⟩,(R u121 Z1277 121),Z2250,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z777,Z4013,Z777,Z777⟩,(R (R Z1526 u14 14) u26 26),Z2409,Z3352⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨(R Z992 u28 28),Z4120,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1762,Z2680⟩,⟨⟨(R u71 Z332 71),Z3874,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1161 71),(R u37 (R u7 Z1971 7) 37),Z2801⟩,⟨⟨(R u74 Z576 74),(R Z3960 u14 14),(R u74 Z576 74),(R u74 Z576 74)⟩,Z1384,Z2269,Z3178⟩,⟨⟨(R u1 Z817 1),Z4047,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1553,(R (R Z2461 u44 44) u64 64),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3742,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,Z4138,Z1025,Z1025⟩,Z1846,Z2698⟩,⟨⟨(R u1 Z398 1),Z3906,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1195,Z2058,(R u127 Z2850 127)⟩,⟨⟨(R Z651 u69 69),(R Z3977 u14 14),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 Z1431 90),(R u101 Z2322 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z880,Z4065,Z880,Z880⟩,(R u127 Z1589 127),(R (R Z2563 u49 49) u58 58),Z3491⟩⟩,⟨⟨⟨Z184,Z3778,Z184,Z184⟩,⟨Z1076,Z4159,Z1076,Z1076⟩,(R u37 Z1876 37),Z2755⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3924,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1222,Z2145,(R u128 Z2903 128)⟩,⟨⟨(R u7 Z725 7),Z3995,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1472 u25 25) u61 61),Z2366,(R u128 Z3310 128)⟩,⟨⟨(R u90 Z908 90),Z4084,(R u90 Z908 90),(R u90 Z908 90)⟩,(R (R Z1629 u28 28) u64 64),(R Z2641 u123 123),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z964,Z4107,Z964,Z964⟩,Z1734,Z2663⟩,⟨⟨(R u7 Z314 7),Z3832,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1127,(R u37 Z1910 37),Z2788⟩,⟨⟨Z540,Z3947,Z540,Z540⟩,(R u90 (R u74 Z1322 74) 90),Z2254,Z3098⟩,⟨⟨Z787,Z4035,Z787,Z787⟩,(R u90 Z1532 90),(R u127 Z2418 127),Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1001,Z4124,Z1001,Z1001⟩,Z1799,Z2685⟩,⟨⟨(R u7 Z339 7),Z3878,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),(R u101 (R u71 Z1997 71) 101),Z2805⟩,⟨⟨Z599,(R Z3965 u14 14),Z599,Z599⟩,(R Z1391 u123 123),Z2276,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z845 65),Z4052,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1558,Z2483,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3752,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4144,Z1041,Z1041⟩,Z1853,(R u37 Z2716 37)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3910,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1199,(R u121 Z2096 121),Z2875⟩,⟨⟨(R u74 Z689 74),Z3983,(R u74 Z689 74),(R u74 Z689 74)⟩,(R u90 Z1435 90),Z2332,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u90 Z892 90),Z4069,(R u90 Z892 90),(R u90 Z892 90)⟩,(R u127 Z1594 127),Z2573,Z3505⟩⟩,⟨⟨⟨Z188,Z3795,Z188,Z188⟩,⟨Z1097,Z4165,Z1097,Z1097⟩,(R u37 (R Z1888 u5 5) 37),Z2762⟩,⟨⟨Z493,Z3928,Z493,Z493⟩,Z1227,(R u74 Z2161 74),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z742 71),Z4001,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1494,Z2373,Z3319⟩,⟨⟨Z918,Z4088,Z918,Z918⟩,(R u128 Z1636 128),(R Z2646 u123 123),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z4111,Z970,Z970⟩,Z1750,Z2667⟩,⟨⟨(R u71 Z319 71),Z3860,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1137 7),(R u101 Z1934 101),Z2793⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z3951,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,(R (R u90 Z1336 90) u122 122),Z2258,(R u121 Z3137 121)⟩,⟨⟨Z799,Z4039,Z799,Z799⟩,(R u90 Z1537 90),(R u127 Z2427 127),Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,Z4128,Z1017,Z1017⟩,Z1818,Z2689⟩,⟨⟨(R u71 Z361 71),Z3896,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1177,Z2025,Z2813⟩,⟨⟨Z629,(R Z3969 u14 14),Z629,Z629⟩,(R u90 Z1422 90),(R (R Z2299 u41 41) u61 61),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z853 65),Z4056,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1580,(R u121 Z2525 121),Z3443⟩⟩,⟨⟨⟨Z159,Z3757,Z159,Z159⟩,⟨Z1054,Z4149,Z1054,Z1054⟩,Z1865,(R u101 Z2734 101)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3914,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1205,(R u121 Z2109 121),(R Z2884 u64 64)⟩,⟨⟨Z705,Z3987,Z705,Z705⟩,Z1445,Z2343,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u90 Z899 90),Z4073,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1600,(R Z2591 u122 122),Z3510⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3809,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1101,(R u101 Z1892 101),Z2767⟩,⟨⟨Z499,Z3932,Z499,Z499⟩,Z1233,Z2205,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z749 71),Z4005,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1498,Z2378,Z3327⟩,⟨⟨Z926,Z4092,Z926,Z926⟩,(R u37 (R u1 Z1666 1) 37),Z2650,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z4116,Z982,Z982⟩,Z1755,Z2676⟩,⟨⟨(R u71 Z327 71),Z3864,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u101 Z1939 101),Z2797⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z3955,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R (R Z1362 u25 25) u28 28),Z2265,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z809,Z4043,Z809,Z809⟩,(R u90 Z1544 90),(R (R Z2456 u44 44) u64 64),Z3401⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨Z1021,Z4134,Z1021,Z1021⟩,(R Z1839 u44 44),Z2693⟩,⟨⟨(R u71 Z369 71),Z3900,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1187,Z2034,(R u127 Z2834 127)⟩,⟨⟨Z641,(R Z3973 u14 14),Z641,Z641⟩,Z1426,(R u101 Z2313 101),(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z865,Z4060,Z865,Z865⟩,Z1584,Z2541,Z3471⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,⟨Z1067,Z4154,Z1067,Z1067⟩,Z1869,(R u101 Z2745 101)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3920,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1213,(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),(R u128 Z2890 128)⟩,⟨⟨(R u7 Z716 7),Z3991,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1455,Z2359,(R u128 Z3306 128)⟩,⟨⟨(R u90 Z904 90),Z4077,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1614,Z2613,Z3528⟩⟩,⟨⟨⟨Z290,Z3823,Z290,Z290⟩,Z1112,(R u101 Z1899 101),Z2771⟩,⟨⟨Z518,Z3936,Z518,Z518⟩,(R u121 (R u90 Z1270 90) 121),(R Z2219 u123 123),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z765,Z4009,Z765,Z765⟩,Z1504,Z2383,Z3335⟩,⟨⟨Z947,Z4096,Z947,Z947⟩,(R u101 (R u65 Z1703 65) 101),Z2654,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,Z4103,Z956,Z956⟩,Z1727,Z2660⟩,⟨⟨(R u7 Z305 7),Z3828,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1124,(R u37 Z1907 37),Z2783⟩,⟨⟨Z529,Z3944,Z529,Z529⟩,(R u121 Z1279 121),Z2251,(R u128 Z3095 128)⟩,⟨⟨Z778,Z4014,Z778,Z778⟩,(R u90 Z1527 90),(R u127 Z2411 127),Z3353⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u28 28),Z4121,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1763,Z2681⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3875,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),(R u37 (R u7 Z1973 7) 37),Z2802⟩,⟨⟨Z578,(R Z3961 u14 14),Z578,Z578⟩,Z1388,Z2272,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4048,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1554,(R u128 Z2471 128),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3743,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,Z4140,Z1028,Z1028⟩,Z1847,Z2699⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z3907,(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,Z1196,Z2060,Z2855⟩,⟨⟨(R u74 Z679 74),(R Z3978 u14 14),(R u74 Z679 74),(R u74 Z679 74)⟩,(R u90 Z1432 90),Z2325,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z883,Z4066,Z883,Z883⟩,Z1590,(R (R Z2565 u49 49) u58 58),Z3496⟩⟩,⟨⟨⟨Z185,Z3780,Z185,Z185⟩,⟨Z1083,Z4160,Z1083,Z1083⟩,(R u37 Z1879 37),Z2757⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3925,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1223,(R u74 Z2152 74),Z2908⟩,⟨⟨(R u71 Z736 71),Z3996,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1473 u25 25) u61 61),Z2370,(R u128 Z3316 128)⟩,⟨⟨(R u90 Z910 90),Z4085,(R u90 Z910 90),(R u90 Z910 90)⟩,(R Z1630 u64 64),(R Z2642 u123 123),Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z966,Z4108,Z966,Z966⟩,Z1735,Z2664⟩,⟨⟨(R u7 Z315 7),Z3854,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1128,(R u37 Z1912 37),Z2790⟩,⟨⟨Z541,Z3948,Z541,Z541⟩,(R u90 (R u74 Z1326 74) 90),Z2255,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z788,Z4036,Z788,Z788⟩,(R u90 Z1533 90),(R u127 Z2420 127),Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,Z4125,Z1004,Z1004⟩,Z1813,Z2686⟩,⟨⟨(R u7 Z340 7),Z3879,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨Z618,(R Z3966 u14 14),Z618,Z618⟩,(R Z1392 u123 123),(R u37 Z2278 37),(R u128 Z3186 128)⟩,⟨⟨(R u65 Z847 65),Z4053,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1559,(R u121 Z2516 121),Z3436⟩⟩,⟨⟨⟨Z141,Z3753,Z141,Z141⟩,⟨(R Z1046 u5 5),Z4145,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1854,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z424 65),Z3911,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1200,(R u121 Z2100 121),(R Z2880 u64 64)⟩,⟨⟨(R u74 Z691 74),Z3984,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u90 Z1436 90),Z2335,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z894,Z4070,Z894,Z894⟩,(R u127 Z1595 127),Z2579,Z3506⟩⟩,⟨⟨⟨Z189,Z3799,Z189,Z189⟩,Z1098,(R u101 Z1889 101),Z2764⟩,⟨⟨Z494,Z3929,Z494,Z494⟩,Z1229,(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z745 71),Z4002,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1495,Z2374,Z3321⟩,⟨⟨Z919,Z4089,Z919,Z919⟩,(R u128 Z1641 128),Z2647,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z4112,Z973,Z973⟩,Z1752,Z2670⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),(R u101 Z1936 101),Z2794⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z3952,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1341,Z2259,(R u121 Z3138 121)⟩,⟨⟨Z801,Z4040,Z801,Z801⟩,(R u90 Z1538 90),Z2430,Z3386⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3707,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1018,Z4129,Z1018,Z1018⟩,Z1830,Z2690⟩,⟨⟨(R u71 Z366 71),(R Z3897 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,Z2028,(R Z2831 u63 63)⟩,⟨⟨Z631,(R Z3970 u14 14),Z631,Z631⟩,(R u90 Z1423 90),(R u101 Z2307 101),(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u65 Z856 65),Z4057,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1581,(R u121 Z2529 121),Z3445⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨Z1056,Z4150,Z1056,Z1056⟩,Z1866,(R u101 Z2736 101)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3915,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1209,Z2112,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z707 7),Z3988,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1447,Z2346,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u90 Z901 90),Z4074,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1606,(R Z2592 u122 122),Z3512⟩⟩,⟨⟨⟨Z285,Z3810,Z285,Z285⟩,Z1102,(R u101 Z1895 101),Z2768⟩,⟨⟨Z500,Z3933,Z500,Z500⟩,Z1234,Z2209,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u71 Z751 71),Z4006,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1499,Z2379,Z3328⟩,⟨⟨Z942,Z4093,Z942,Z942⟩,(R u37 (R u1 Z1672 1) 37),Z2651,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z4117,Z986,Z986⟩,Z1757,Z2677⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R u101 Z1941 101),Z2798⟩,⟨⟨(R u74 Z573 74),Z3956,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1372,Z2266,(R u121 Z3149 121)⟩,⟨⟨Z810,Z4044,Z810,Z810⟩,(R u90 Z1545 90),(R (R Z2458 u44 44) u64 64),Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1022,Z4135,Z1022,Z1022⟩,(R Z1842 u44 44),Z2694⟩,⟨⟨(R u71 Z370 71),Z3901,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1189,Z2035,(R u127 Z2837 127)⟩,⟨⟨Z644,(R Z3974 u14 14),Z644,Z644⟩,Z1428,(R u101 Z2316 101),(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z868,Z4061,Z868,Z868⟩,Z1585,Z2553,Z3475⟩⟩,⟨⟨⟨Z179,Z3764,Z179,Z179⟩,⟨(R Z1072 u69 69),Z4155,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1870,Z2748⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3921,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1215,(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),(R u128 Z2894 128)⟩,⟨⟨(R u7 Z719 7),Z3992,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1468 u25 25),Z2361,(R u128 Z3307 128)⟩,⟨⟨(R u90 Z905 90),Z4079,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1620,Z2632,Z3530⟩⟩,⟨⟨⟨Z292,Z3824,Z292,Z292⟩,Z1115,(R u101 Z1901 101),Z2773⟩,⟨⟨Z519,(R Z3939 u14 14),Z519,Z519⟩,(R u121 (R u90 Z1271 90) 121),(R Z2220 u123 123),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z768,Z4010,Z768,Z768⟩,Z1509,Z2389,Z3337⟩,⟨⟨Z948,Z4097,Z948,Z948⟩,(R u101 (R u65 Z1704 65) 101),Z2655,Z3612⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
