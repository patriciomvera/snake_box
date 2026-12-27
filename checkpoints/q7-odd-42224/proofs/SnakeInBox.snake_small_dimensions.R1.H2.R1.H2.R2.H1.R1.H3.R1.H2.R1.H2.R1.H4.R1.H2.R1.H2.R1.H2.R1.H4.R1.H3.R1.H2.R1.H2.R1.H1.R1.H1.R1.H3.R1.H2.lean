import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (lf 155653) (lf 101717107875993) (lf 136904835916005) (lf 116560312827956)) (node (lf 1812127763) (lf 110514274869385) (lf 974935) (lf 16643981391)) (node (lf 32437539397651) (lf 122060287959238) (lf 3350935) (lf 32437539397651)) (node (lf 127004935774371) (lf 123709890928797) (lf 10201194520) (lf 127004935774371))) (node (node (lf 4630683653) (lf 103916399665309) (lf 130857723322538) (lf 136351656640566)) (node (lf 46731190509573) (lf 1794243) (lf 68727664902236) (lf 126458870415456)) (node (lf 990895282651873420) (lf 66526426865737) (lf 3318163) (lf 990895282651873420)) (node (lf 102815948431523) (lf 1008928926708908190) (lf 109961632350236) (lf 102815948431523))) (node (node (lf 1630343) (lf 1614019) (lf 7449960551) (lf 1695811)) (node (lf 117108525670533) (lf 1827023) (lf 3187075) (lf 117108525670533)) (node (lf 794653) (lf 123709622395033) (lf 12214255623) (lf 794653)) (node (lf 3691421747) (lf 59930162520133) (lf 13423149128) (lf 3691421747))) (node (node (lf 95118293049477) (lf 8412670172895966150788) (lf 549504032302579762) (lf 116561655005256)) (node (lf 6715326495144419672198) (lf 414377900465750036) (lf 3326223) (lf 6715326495144419672198)) (node (lf 99517145063587) (lf 53332555767885) (lf 15301927012) (lf 99517145063587)) (node (lf 30239925518358) (lf 130857454854342) (lf 1409103) (lf 30239925518358)))) (node (node (node (lf 1204357) (lf 136901614182553) (lf 136904835915945) (lf 126455917625396)) (node (lf 1220629) (lf 8560262142083443769540) (lf 2039929) (lf 117661971955796)) (node (lf 102814874558611) (lf 999917878962077846) (lf 3227975) (lf 102814874558611)) (node (lf 127005875298467) (lf 121510330736797) (lf 123155503644696) (lf 127005875298467))) (node (node (lf 10000375941) (lf 139100906021021) (lf 68726792478821) (lf 109963645616186)) (node (lf 83418980732527781374738436) (lf 6241755205) (lf 16980484317) (lf 136354743648356)) (node (lf 253975) (lf 66526963769369) (lf 3187075) (lf 253975)) (node (lf 130303739076749) (lf 436900847076180048) (lf 117658213859356) (lf 130303739076749))) (node (node (lf 92918464454789) (lf 55531042054213) (lf 909393) (lf 14362001475)) (node (lf 1237015) (lf 6510223433) (lf 3260675) (lf 1237015)) (node (lf 2885984291) (lf 6376104027) (lf 1105987) (lf 2885984291)) (node (lf 3959873587) (lf 486445941139456068) (lf 14362673238) (lf 3959873587))) (node (node (lf 1302673) (lf 98531217821735768159698950) (lf 2039989) (lf 126457259802696)) (node (lf 84122774184073) (lf 121510330671253) (lf 3211543) (lf 84122774184073)) (node (lf 95119098552453) (lf 68725987057693) (lf 16644104312) (lf 95119098552453)) (node (lf 64874877337622) (lf 130857387475110) (lf 15033794656) (lf 64874877337622)))) (node (node (node (lf 1335431) (lf 32438948806682) (lf 136904835670185) (lf 12214362166)) (node (lf 46731190509587) (lf 8560262142083443769480) (lf 8389615723) (lf 136353669906516)) (node (lf 1286173) (lf 48934106603593) (lf 3195211) (lf 1286173)) (node (lf 828755251310133384) (lf 6510338135) (lf 138548666662936) (lf 828755251310133384))) (node (node (lf 1105927) (lf 105015911309471) (lf 68726792429645) (lf 117660227125306)) (node (lf 99516339626131) (lf 14832738501) (lf 8188248174) (lf 138555109113976)) (node (lf 14966579355) (lf 136904298930391) (lf 10469212167) (lf 14966579355)) (node (lf 8707709974640019669132) (lf 1153045214564942032) (lf 136349911810076) (lf 8707709974640019669132))) (node (node (lf 110512261111941) (lf 55531042021381) (lf 974931) (lf 15301640259)) (node (lf 84022336846697872777953286) (lf 5704933395) (lf 3350935) (lf 84022336846697872777953286)) (node (lf 11208532131) (lf 14967070875) (lf 1695879) (lf 11208532131)) (node (lf 3959840787) (lf 1062977070777794724) (lf 16644374648) (lf 3959840787))) (node (node (lf 1433759) (lf 8486466157489704943750) (lf 1876181) (lf 14228774996)) (node (lf 119309428007061) (lf 52232641470487) (lf 3195163) (lf 119309428007061)) (node (lf 125905424130181) (lf 68725718491165) (lf 11275534360) (lf 125905424130181)) (node (lf 105015642742935) (lf 57731273498697) (lf 16912842876) (lf 105015642742935)))) (node (node (node (lf 873787397950718084) (lf 104466222637226) (lf 7449960491) (lf 116560447045686)) (node (lf 29138736029701) (lf 1679555) (lf 1007707) (lf 126458199326806)) (node (lf 121506572230805) (lf 66526426882121) (lf 3178845) (lf 121506572230805)) (node (lf 1044936279962452104) (lf 6376054815) (lf 100066027552796) (lf 1044936279962452104))) (node (node (lf 581639) (lf 565315) (lf 139104127393965) (lf 136351925076026)) (node (lf 117108525703317) (lf 778319) (lf 17249042680) (lf 117108525703317)) (node (lf 253981) (lf 123709622493337) (lf 1409031) (lf 253981)) (node (lf 16040452267) (lf 7181492323) (lf 12215189558) (lf 16040452267))) (node (node (lf 110512261243017) (lf 125908377215173) (lf 1007667) (lf 16644595832)) (node (lf 118207768879251) (lf 51132995510293) (lf 3211535) (lf 118207768879251)) (node (lf 55528894275619) (lf 68725987057755) (lf 14362402902) (lf 55528894275619)) (node (lf 29140413874196) (lf 4353927054535982596166) (lf 12483657786) (lf 29140413874196))) (node (node (lf 14026940553) (lf 3837283095438648967176) (lf 8121147495) (lf 15034081376)) (node (lf 7969822186296669536392) (lf 4353827965996922093590) (lf 3211559) (lf 7969822186296669536392)) (node (lf 56628540137507) (lf 123709890977949) (lf 102264782405656) (lf 56628540137507)) (node (lf 101167352037526) (lf 8121032805) (lf 13087703092) (lf 101167352037526))))) (node (node (node (node (lf 286739) (lf 136901614297257) (lf 128108608659657) (lf 117659824472116)) (node (lf 3422740499) (lf 128107668906183) (lf 974903) (lf 16644694136)) (node (lf 10404368998033204142098) (lf 999917878962077846) (lf 3178821) (lf 10404368998033204142098)) (node (lf 100617059377319) (lf 139103322218701) (lf 13892780056) (lf 100617059377319))) (node (node (lf 4630814725) (lf 139100906021045) (lf 1941613) (lf 138550679928886)) (node (lf 46732801187861) (lf 1925315) (lf 8389607532) (lf 136354475212896)) (node (lf 8117414155484147122316) (lf 48933972287513) (lf 3342687) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 1843297) (lf 10469629980) (lf 129205167038635))) (node (node (lf 1122313) (lf 1630403) (lf 131407344681134) (lf 1695939)) (node (lf 117110136348821) (lf 1958095) (lf 3195139) (lf 117110136348821)) (node (lf 794649) (lf 136904298930329) (lf 12214919222) (lf 794649)) (node (lf 3959857203) (lf 59930162520101) (lf 1376335) (lf 3959857203))) (node (node (lf 112711552966797) (lf 1630279) (lf 2072825) (lf 117661166649416)) (node (lf 1253401) (lf 414379549934518292) (lf 3178773) (lf 1253401)) (node (lf 125905424130211) (lf 68725987057749) (lf 15435874311) (lf 125905424130211)) (node (lf 64874877435942) (lf 130857454854310) (lf 1695916) (lf 64874877435942)))) (node (node (node (lf 1335429) (lf 1116994424628740264) (lf 128108608430249) (lf 136351522422836)) (node (lf 29138736029715) (lf 7969930299079227113608) (lf 16712016089) (lf 123159530176596)) (node (lf 120409073885339) (lf 122060220711062) (lf 3260743) (lf 120409073885339)) (node (lf 127005875364007) (lf 139103053652125) (lf 125354526933016) (lf 127005875364007))) (node (node (lf 11074183301) (lf 103915996946589) (lf 8389501029) (lf 12482895930)) (node (lf 86321931657363) (lf 7315497029) (lf 1153060608667254972) (lf 138553766936676)) (node (lf 778271) (lf 136903762043093) (lf 3219847) (lf 778271)) (node (lf 846771849111306380) (lf 141302345490641) (lf 123155772080156) (lf 846771849111306380))) (node (node (lf 110510650499205) (lf 46734143692805) (lf 893009) (lf 14362894422)) (node (lf 47832447000599) (lf 123709085524113) (lf 3285391) (lf 47832447000599)) (node (lf 3422855203) (lf 6241869907) (lf 13422878792) (lf 3422855203)) (node (lf 3691405347) (lf 486445941139456036) (lf 15033761888) (lf 3691405347))) (node (node (lf 1695889) (lf 127008023060679) (lf 2072805) (lf 136352864600136)) (node (lf 119307280507029) (lf 990910679573102740) (lf 3227927) (lf 119307280507029)) (node (lf 125905692598437) (lf 68725718556749) (lf 16912449543) (lf 125905692598437)) (node (lf 105015777091751) (lf 1908841) (lf 15302230116) (lf 105015777091751)))) (node (node (node (lf 1335443) (lf 67074169126954) (lf 1117020815994978472) (lf 13087719478)) (node (lf 46732801122323) (lf 8560262142083443753096) (lf 8389615707) (lf 138552693194836)) (node (lf 1946378261) (lf 66526426882133) (lf 3244363) (lf 1946378261)) (node (lf 1044936279962468516) (lf 53332690001951) (lf 11275567132) (lf 1044936279962468516))) (node (node (lf 73735) (lf 105015844126878) (lf 130307900350637) (lf 123157785346106)) (node (lf 117108525670547) (lf 1695823) (lf 8188248158) (lf 117108525670547)) (node (lf 12819095703) (lf 123709622509721) (lf 10470088732) (lf 12819095703)) (node (lf 1062952877763625100) (lf 6913040483) (lf 138548935098396) (lf 1062952877763625100))) (node (node (lf 92919001391241) (lf 97926090784102505085681668) (lf 974899) (lf 15302418532)) (node (lf 84023517438318590189256710) (lf 5839151123) (lf 3178761) (lf 84023517438318590189256710)) (node (lf 11476983971) (lf 122060556427418) (lf 14227767303) (lf 11476983971)) (node (lf 1482805) (lf 1892455) (lf 16912810108) (lf 1482805))) (node (node (lf 1695903) (lf 1646665) (lf 1876149) (lf 14362001487)) (node (lf 828746454143238280) (lf 52232641372183) (lf 3178785) (lf 828746454143238280)) (node (lf 8412526040113757855906) (lf 105180088500219139439820828) (lf 11543969816) (lf 8412526040113757855906)) (node (lf 855785096552431766) (lf 8121032807) (lf 100067638165556) (lf 855785096552431766)))) (node (node (node (lf 1089541) (lf 104466222637210) (lf 16040960235) (lf 117659958689846)) (node (lf 46730922074117) (lf 1925325) (lf 1007675) (lf 136353804124246)) (node (lf 846763051944411276) (lf 53332287332425) (lf 3244381) (lf 846763051944411276)) (node (lf 1400875) (lf 105784551419033653416149022) (lf 102265050841116) (lf 1400875))) (node (node (lf 1122439) (lf 581699) (lf 1957999) (lf 138550948364346)) (node (lf 99516071190661) (lf 909391) (lf 17249042656) (lf 99516071190661)) (node (lf 253977) (lf 119311307448473) (lf 1409159) (lf 253977)) (node (lf 12819226791) (lf 6913024035) (lf 12483625018) (lf 12819226791))) (node (node (lf 7379454313395251101828) (lf 125907571875973) (lf 811091) (lf 16912449603)) (node (lf 100615985504407) (lf 414379549934633028) (lf 3244303) (lf 100615985504407)) (node (lf 55528894275589) (lf 68725718605909) (lf 15033171975) (lf 55528894275589)) (node (lf 3557064724) (lf 4353927054535982596134) (lf 1409091) (lf 3557064724))) (node (node (lf 1204243) (lf 3837319124235667931144) (lf 8121147479) (lf 15301640271)) (node (lf 972878684850667656) (lf 4353854988144777674774) (lf 3227943) (lf 972878684850667656)) (node (lf 1324087979878400006) (lf 121510733455517) (lf 10201096216) (lf 1324087979878400006)) (node (lf 104465886920854) (lf 7047258185) (lf 109963242962996) (lf 104465886920854))))) (node (node (node (node (lf 9518817198302440767492) (lf 136901614297241) (lf 128108608659625) (lf 123157382692916)) (node (lf 10403094675) (lf 119310502125705) (lf 7986798679) (lf 16912449615)) (node (lf 87421711769747) (lf 122060287959190) (lf 3342661) (lf 87421711769747)) (node (lf 127005875314855) (lf 123709890863261) (lf 116558433779736) (lf 127005875314855))) (node (node (lf 9463472261) (lf 103916399599773) (lf 7315742821) (lf 12482797626)) (node (lf 46732801122309) (lf 1053962173398220994) (lf 8389607516) (lf 138553498501216)) (node (lf 990895282651824268) (lf 66526426865689) (lf 3285391) (lf 990895282651824268)) (node (lf 129205167022243) (lf 6510338141) (lf 13892812828) (lf 129205167022243))) (node (node (lf 1188963496369373188) (lf 1613893) (lf 7449976913) (lf 14227767363)) (node (lf 7822230218758660702340) (lf 53331750395977) (lf 3227907) (lf 7822230218758660702340)) (node (lf 1297089471254331416) (lf 136903761928345) (lf 12482723847) (lf 1297089471254331416)) (node (lf 3557187619) (lf 55531981545509) (lf 1695912) (lf 3557187619))) (node (node (lf 148439304486918) (lf 56630687899719) (lf 2040037) (lf 123158724870216)) (node (lf 1677910037) (lf 121510599237829) (lf 3227925) (lf 1677910037)) (node (lf 125905692565667) (lf 53332555767837) (lf 15436144742) (lf 125905692565667)) (node (lf 64874877435926) (lf 127558852591782) (lf 14228488276) (lf 64874877435926)))) (node (node (node (lf 1597573) (lf 1116994424628740248) (lf 136904835899561) (lf 138550545711156)) (node (lf 46730922074131) (lf 8560226109437932765320) (lf 1153058409375531192) (lf 125358553464916)) (node (lf 102815008776339) (lf 1777753) (lf 3342663) (lf 102815008776339)) (node (lf 8486285992611741450374) (lf 9298167940976811344076) (lf 126454038577176) (lf 8486285992611741450374))) (node (node (lf 13221666949) (lf 139100905906333) (lf 7315693645) (lf 13893058618)) (node (lf 99516071190675) (lf 7315628109) (lf 8255299679) (lf 136354877866086)) (node (lf 6375596055) (lf 119311441764505) (lf 10200743943) (lf 6375596055)) (node (lf 1062952877763674276) (lf 1013431976714764496) (lf 125354795368476) (lf 1062952877763674276))) (node (node (lf 92919001325701) (lf 55530236715013) (lf 1007735) (lf 15033172035)) (node (lf 47832446984211) (lf 5839167571) (lf 3293443) (lf 47832446984211)) (node (lf 6644097059) (lf 6376087579) (lf 1695751) (lf 6644097059)) (node (lf 3691405331) (lf 468429893160960036) (lf 15302197348) (lf 3691405331))) (node (node (lf 1302663) (lf 7896134315035445444742) (lf 2072789) (lf 138551887888456)) (node (lf 119307280507017) (lf 1761367) (lf 3277079) (lf 119307280507017)) (node (lf 99517145063557) (lf 51132995575837) (lf 16912539772) (lf 99517145063557)) (node (lf 105015777091735) (lf 7047274597) (lf 15436447846) (lf 105015777091735)))) (node (node (node (lf 1597587) (lf 67074169126938) (lf 7449976939) (lf 12214460470)) (node (lf 29139004497941) (lf 12175328519692063703106) (lf 8389615675) (lf 123159664394326)) (node (lf 51129237069845) (lf 53332287348809) (lf 3260747) (lf 51129237069845)) (node (lf 8560118005452542083208) (lf 6510338079) (lf 11544002588) (lf 8560118005452542083208))) (node (node (lf 188423) (lf 105015575691422) (lf 139104127639725) (lf 125356808634426)) (node (lf 86321931657349) (lf 663631) (lf 8188182622) (lf 86321931657349)) (node (lf 14966579351) (lf 119311441666201) (lf 1376263) (lf 14966579351)) (node (lf 11745452199) (lf 7181475939) (lf 1409192) (lf 11745452199))) (node (node (lf 110511187435657) (lf 97926681079912863791333380) (lf 1007715) (lf 15436636262)) (node (lf 87421443301523) (lf 1744981) (lf 3326217) (lf 87421443301523)) (node (lf 93469629776035) (lf 1810525) (lf 14228185172) (lf 93469629776035)) (node (lf 3557179428) (lf 61029808365607) (lf 12081004596) (lf 3557179428))) (node (node (lf 927837191354318982) (lf 44535120453701) (lf 1745077) (lf 14362992726)) (node (lf 972861642219094152) (lf 4353854988144777773126) (lf 3178789) (lf 972861642219094152)) (node (lf 8412526040113757855876) (lf 105181121531399715726917660) (lf 98966247473176) (lf 8412526040113757855876)) (node (lf 104465954168998) (lf 7047274569) (lf 102266661453876) (lf 104465954168998)))) (node (node (node (lf 2483101701) (lf 103366643761306) (lf 15906726059) (lf 123157516910646)) (node (lf 46732801155093) (lf 1794255) (lf 8255135803) (lf 138552827412566)) (node (lf 990878240020267148) (lf 66526963769429) (lf 3277149) (lf 990878240020267148)) (node (lf 163834346430498) (lf 123710025162911) (lf 10469531676) (lf 163834346430498))) (node (node (lf 1237127) (lf 680003) (lf 909419) (lf 13422362691)) (node (lf 117108257235077) (lf 1712335) (lf 17249009888) (lf 117108257235077)) (node (lf 794655) (lf 136903762026649) (lf 12080021511) (lf 794655)) (node (lf 16040452263) (lf 1876069) (lf 1376323) (lf 16040452263))) (node (node (lf 86321394720901) (lf 117111747289221) (lf 811059) (lf 16913031292)) (node (lf 118209782161559) (lf 414379549934632980) (lf 3260687) (lf 118209782161559)) (node (lf 1315106069256880132) (lf 51133398294557) (lf 15033491552) (lf 1315106069256880132)) (node (lf 846777897163456660) (lf 4353900032388126785574) (lf 1597612) (lf 846777897163456660))) (node (node (lf 1543675923) (lf 3837319128084159971336) (lf 8121147447) (lf 15302516836)) (node (lf 972878684850651272) (lf 119311441649815) (lf 3309863) (lf 972878684850651272)) (node (lf 1324114368157466630) (lf 139103053766813) (lf 13087473688) (lf 1324114368157466630)) (node (lf 101717107974313) (lf 66527500738633) (lf 12080242740) (lf 101717107974313))))) (node (node (node (node (lf 1106053) (lf 101716973658265) (lf 136904835915977) (lf 125356405981236)) (node (lf 84672462880915) (lf 128106595147913) (lf 7986667575) (lf 16913129596)) (node (lf 102815008792731) (lf 118761685827734) (lf 3211591) (lf 102815008792731)) (node (lf 100617059360931) (lf 139103322218653) (lf 117657945423896) (lf 100617059360931))) (node (node (lf 10000343173) (lf 139100906021037) (lf 8389501035) (lf 13087752250)) (node (lf 83417800140907063963435012) (lf 5436448837) (lf 8389492828) (lf 126459138850916)) (node (lf 253979) (lf 66526963769417) (lf 3252619) (lf 253979)) (node (lf 95119232770189) (lf 6510338137) (lf 116558702215196) (lf 95119232770189))) (node (node (lf 84122371432581) (lf 55530505183301) (lf 909421) (lf 14228676692)) (node (lf 7822230220957683957892) (lf 6510223437) (lf 3252619) (lf 7822230220957683957892)) (node (lf 2617548835) (lf 9150593986187843240136) (lf 12483354682) (lf 2617548835)) (node (lf 3557187603) (lf 59930162274341) (lf 14228455508) (lf 3557187603))) (node (node (lf 1187975) (lf 98531217785703672605851654) (lf 2040021) (lf 125357748158536)) (node (lf 396330512580509704) (lf 14832836821) (lf 3277077) (lf 396330512580509704)) (node (lf 99517413531813) (lf 68725987057741) (lf 16643981319) (lf 99517413531813)) (node (lf 531454995955236886) (lf 1071984270166769830) (lf 14362706006) (lf 531454995955236886)))) (node (node (node (lf 1204359) (lf 1531963) (lf 128108474212521) (lf 102266795671606)) (node (lf 29139004465171) (lf 8560262138234951729288) (lf 1024123) (lf 126458065109076)) (node (lf 981871590655615122) (lf 53332287348821) (lf 3162443) (lf 981871590655615122)) (node (lf 101716168335497) (lf 1826911) (lf 136349643374616) (lf 101716168335497))) (node (node (lf 7231862348606289805445) (lf 105015911309487) (lf 8389501005) (lf 116560715481146)) (node (lf 117108257235091) (lf 14027432133) (lf 67078129041502) (lf 138553901154406)) (node (lf 12819095707) (lf 123709622509769) (lf 10201653272) (lf 12819095707)) (node (lf 1062952877763674252) (lf 1153045214564942040) (lf 126454307012636) (lf 1062952877763674252))) (node (node (lf 110511187370117) (lf 55531042086981) (lf 974947) (lf 15033983072)) (node (lf 47832447049751) (lf 6107603027) (lf 3326211) (lf 47832447049751)) (node (lf 3615787041520735256611) (lf 14832853147) (lf 1105999) (lf 3615787041520735256611)) (node (lf 3959840803) (lf 486445941139210276) (lf 15436415078) (lf 3959840803))) (node (node (lf 1433735) (lf 8486430125394151096454) (lf 2072757) (lf 14227767375)) (node (lf 119307280490633) (lf 52232775721031) (lf 3326231) (lf 119307280490633)) (node (lf 125906229469349) (lf 68725718556701) (lf 85772107743256) (lf 125906229469349)) (node (lf 101717107859607) (lf 66527500755045) (lf 16644407416) (lf 101717107859607)))) (node (node (node (lf 1597603) (lf 105015911211163) (lf 7449960547) (lf 13893025846)) (node (lf 46731190542357) (lf 1695949) (lf 1007723) (lf 125358687682646)) (node (lf 6241361941) (lf 66526963769431) (lf 3342667) (lf 6241361941)) (node (lf 1044936279962468488) (lf 6376087639) (lf 98966515908636) (lf 1044936279962468488))) (node (node (lf 319495) (lf 1597507) (lf 130307497500845) (lf 126456320278586)) (node (lf 99516339658901) (lf 647239) (lf 7919747166) (lf 99516339658901)) (node (lf 14966841503) (lf 136903762043033) (lf 1376391) (lf 14966841503)) (node (lf 12819226795) (lf 6778806307) (lf 12080971828) (lf 12819226795))) (node (node (lf 110512261177481) (lf 112713432342661) (lf 1007699) (lf 16643981379)) (node (lf 100615582834835) (lf 46734814781461) (lf 3162383) (lf 100615582834835)) (node (lf 1351717) (lf 53332555817045) (lf 14362001415) (lf 1351717)) (node (lf 3557179412) (lf 61029808136231) (lf 12215222326) (lf 3557179412))) (node (node (lf 9731940489) (lf 3837319128084159971396) (lf 991351) (lf 15033172047)) (node (lf 972878684850667668) (lf 4353854988144777773078) (lf 3309861) (lf 972878684850667668)) (node (lf 1368103) (lf 139103322218715) (lf 100065759117336) (lf 1368103)) (node (lf 104465954168982) (lf 66527500755017) (lf 12080144436) (lf 104465954168982)))) (node (node (node (lf 2483200005) (lf 103916399665325) (lf 16040943787) (lf 125356540198966)) (node (lf 29139004465157) (lf 1925327) (lf 2072701) (lf 125359358771296)) (node (lf 990895282651873428) (lf 53332287332377) (lf 3277151) (lf 990895282651873428)) (node (lf 102816082665643) (lf 122610245099679) (lf 13087506460) (lf 102816082665643))) (node (node (lf 1368199) (lf 811075) (lf 909415) (lf 13423370312)) (node (lf 99516339626117) (lf 1695943) (lf 3162371) (lf 99516339626117)) (node (lf 237593) (lf 136904298930377) (lf 12080701492) (lf 237593)) (node (lf 16040583343) (lf 59930430972003) (lf 1597608) (lf 16040583343))) (node (node (lf 95118293082253) (lf 8412670172896167502018) (lf 679987) (lf 13893173320)) (node (lf 118209782145171) (lf 396363501956268052) (lf 3293455) (lf 118209782145171)) (node (lf 95119098552483) (lf 68725718605853) (lf 15301640199) (lf 95119098552483)) (node (lf 1499191) (lf 4353927054535982366758) (lf 13423181896) (lf 1499191))) (node (node (lf 1812111379) (lf 3837319128084159954952) (lf 974951) (lf 15436734566)) (node (lf 1269787) (lf 122609976533143) (lf 3309867) (lf 1269787)) (node (lf 100616656707747) (lf 139103322218709) (lf 109961363914776) (lf 100616656707747)) (node (lf 101717107974297) (lf 8121032777) (lf 13893009460) (lf 101717107974297))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3432e471585a20b72386c46f0c151bde04e81d689ff08540eb80ff0f09067616386c6800b001427f819c8da3040c36880d28d83005c00a852489eb005c27a465d802e00542a5465988c61956234860c8ca70adc36082688c9f120c0f1464b844a017c0d546478c9a19dc2ad84c68c87109c363463f891e1d1c252812b06920e6c27085228c2706840af817f02a9035605780d701aa03cc37c805300e917e6084821a8bbb07140e384c48b7f0edc230410d8856173206ac0d5021a021a2cfc1c103c915f60e081e289eb0054295419f833e06841528074886312fc26284f50a2610c40ae4561844a1c3200cc55d003115562b685f88a5f14bc2be454b8ad2177229dc5430b7d14ce29f859e8a57155432345298ab214aa293c5650a51149629985268a43158429245118a6e1482284c53b0a2114062a5850888370afc20d42438082090a11bc549046d09c615f827084db0afc136426f857e09ba152c5510a0109a615b826884cf0adc1334269847609a2133c23b04cd005e00b82a4801b00341524015802a0a9200cc64f003117e632e80188afb15f400c45dd8cb200622dfc6130031167e2fc80188a57192c00c45298caa0062293c59f0031149632980188a4316fc00c45118bba0062284c63f00311406321801885430a8400c42438486006211bc23700310a6614c80188483090400c44cf8a02133a26ac50109a901962908064800b148400244c98a4a132227dc52709f513ae29384ea89cb149c27244df8a4e142226dc52b0a21130e29584c289af14a426b406589be019226bc4d700c9133626d8064800b133400244c989920012267c4cf000905e6242817884eb0c5413a46db844a1c52243c2010ded0e4e2438392877308fc1dc41b9858606e2157c6db055d100e21a84028837090c20d471383921c4a0bdc03702f5034601a80d082fb00dc0be4255847209521cdc2b90735094e11c8252808b00cc0224269807209a2133c03904cd034e01a80d280b700ec02d40e1807a03820c6c03f03191ade3b786b687430b041d0425f8482097a221c2c3088509c6121827084db090c136426f848609ba098c2c102611e3621f83b307b51e2e13583e08f1313b426ec4dd00c9130e26180048f0f01240c847858112047a3c1c36309411e0622e83ca8eff068410c42cb85960eb23bec313064a161a063c00f007a001c01d80c701e51dee0b48190860703741814779807a00fc0f947778346086216bc2d705b513ce279806484eb0ea413a82f48eeb0c8418e86648ee710ec1f444f389ae14a4279430984d60c2226ec52509b91dc618e83250b111dbe18e83130d291db631983910c611dae02f811a8ed302742b74261848209823b3c2cd06260b6a3b2c06102d206c216bc45b05ae0f323b1c2c3057e0f9a37bc1f703ea036c37b476181ba03da3afc3f307fe19a23aec43b096105d60c281750b151d6e02c80fa8eb3032417b47578112075a3aac2cd05f11d4e24784a48ea303243a7c38f06091d360af874b834206aa0c0c15f03021d260d081548e8f123c259474580be049238ac715024912fe29484bf00091d0e0c2874180b2065a149c34508220164149473f86620c1239cc0a30a2f1ce40eb42958a2e0a5239ec305050a0c2a188c2cd0622092416f43bb868a104402c828e87730ee41dd86ba8e770d8c16e473988be0b72065c0cb090e079239bc26507b9136626c80648e6b0994399c3b307b11c8621c87208e6306140fa472f81be07e2289c51305291cb61d983c88e57037418342e386360924171472981ba1c9e10081f68e4b027416f472382fe07d228ac51d09970a5426585148e43018c0d94403844e068c0d841e781ba07e20bac26b08060f920b9c035006e079a005c173001605d238fc34f021d143e21584a289c7001405484bf0a52138a260c4c10a1e0a5238ec43f072212d238dc1c303a905e60f281e3019a05e4263441b84e2102c13641b98836110c0df81b90431105e20a8417079104c60988351074112de16682f6896b12dc22684b48e33126c109471788a61164259471580be1c32389c48303c91c461a080f48e1f1164252470d8e0601d4385c1070462086a381c19f0e051c2608480868a23144414a4707891e128a382c46f0ae91c0e11782188e0311bc34346ff88d6181a37ec49b04291b560d0821c89df0cec36a44d189de0a5426885168df70e4425946f9830608bc0f946f7830601d237ac16303291bce23a85c68de306140ca46ef88de1642376c4690ae91b561868341066a1a2c36a86948a1713b4292850a8dd709ac18346e988de1a92373c49509491b96246846309751b8e0bf81f88dc307040ec46df87660fbc1e646dd80321b6e1208243051d1b660bf81f2855f0a4414782af04c11b5e18986d5859a0b7a369c26b07c91b4627484f18a5613c2367c33b015e03e2323c64700311b3623785b68c4f155433880748a8f189c2a380188d9711bc23a86928d930d1419a869a8d8f019414a84d90a561442362c40507c51b0e0c283e48d831434270c06509a2138235fc1c303ad131e0028065098614ac26c44c5800a131c26246bd8382075a35dc005052a131429385128d73092416d42a3854600621c9c0cf07260bdc22f81e4864f1ae418b83270cc51ae634a83190cc91ade34483170d151ad630d83170c391ace1fc83f30d4d) (ReplayFast.packedGroup 6 0x8940d4874d0ba5113e22e844f03c5210611281a1035206ba3bfc7db0ea212ca102c20503cd06c60d481b1030221020d4c22503521dfa420c225078e06840b2846d0ba620fe0868706836308943bf81a9044a1d340d48225034206c40ab81aa836306a411283c7034205940d844378d5210ac35841b188da1e4a0b2c165084206c2219c48f0df5108621984368353068400883c7044a018c02f8017043a04bc2b08235092206fc0d48420907b10e421a8016886f10dc00b483b8b9617042e483f50b9d20e63c286088f2b1e5430e47938b9a174c3c985ce906f0cdc1a2826c8dab027c2ee43c7844a042c36a41d9813a1f741e381d89067042c090482980c206ca400c10b043513ce232868c89ab1354286414589e605123a4c15f0e911ffe10e81371065132e085812289831ecc26540d5801e0352197c2390981012e197804a8a330ae428c44cb8572132a123c239048d1f962408828856b0aec400419d856a0672163c31b058d035610080d48faf12143f247c7861e1ffa129c23904a51cd62d187c682c710140b143ed87da1cd23d8c1c30fad194e18987b0818700e432940b1818602c232ec6830cb9106e020841a84e30104138426f808209ba31cc7f30c7120d60a9818c906706dc11a483183460872417c05901f90936126815b079902a600f80a88fcb1f9417c482d830a20aa3c3c1690f0d20ae20283e4878f05641e3426d808209b239cc183045e07d21fac3f5087e1ce239bc0df06151aee112810902450fc61f883b30e6d091e123824d0d7520a61c886fb08ae0bd2099c1f9026607d2413c13706152096098830a9023123c257480b82ae06423fdc03d007e07e2024c04902d206623e5c7cb05f11f260c281f8894306141f187c903e9111618783630722123c25083a9088a1f423fcc43f09691e4e21583b30ff51e3623f878c875708ac0ee439d87660fb41ed429188ce11a4300428984260524263428387c60a0c1f441bd831207e2013c0f7004e03ea025c26b0dd61e2c18083e50f2600f416181bd073a0eac14d807505220a24025826085fb171c2e5830f0b910a1602081f905fa0a140cb47c983f204cc3fc416382e2058c12183e4850b0a1413646c18b4a1b0239cc26509020e441ec8455095d18ae23b84b287cf102c13583e6892306dc0dd815486a702141a94429892210a4251442d85be116c1e443c7878e10b416782de8a070ed43e444bf81ba0cb4183435f86be2042129c4bf0a06094a047c08f0c5e028c2a286250c56076c0ac815b10151bc618e83650e710efe10086f0811f023c1df43cb8402036c07d43bf904a09cc1df87f30c72151431281d503b607140e3809f097e140c1fc82d5079a0f2c1558252904b023c3f986390c520ff41df81d503b60f3404480a3012a09143178579104a0504319482586720bac1aa837f0e1e18ea411c4470791202e09c84cd098a177440f408f82b605642a286250c56202c04784c302721362405c5450c4a075c2ee85450c560f0609c84cc84f309fc13c831904d10efe1df863b08ba075c051846d0c5d0efe22a84a3077e0f0422e81d50786202a410c15902b61774261881f811e075a40ec1d508ba0f3240dc1590989206605182490dad202e40584a2902f07040ea48158a26051c26248138382032a321c42f0c850236046809b0985204624984a4901f129425182ad06b2144a406c4a5074a1d1a405c45507911e063c081d49013102436148078e1e1bda401c15703b5109e2138802900b190c36388038922128a400c43d0d8d1ffe166873a8ffb027439d47fb87da0f2a3fcc1bf04651fde03e80d08feb0c140fc81bb026e08ca399c3ed08fe10fc399478d87da1e3239ac481087e1cd23f9c4630c761fcc21584650c691fce23187070c751fc6247850e8fdf0da43a947ed831207ea3f5c78508aa0f623f4c2fd07c91f9e24b87e68f4f0b3417a4425884a1e9a3f3c4990d8d1f9622d83d88fc70bdc22b86fa8fc305b415147df811203f23eec15b03b11f6e241859e8fb3126c31d44df89be144a3ebc09503ad1f560ff81f8834b06940aa47d38396073426147d189020e44257431f863e1cea3e7c36f0ea51f3604486d68b7f0d8c25240bf85a20b7a058c0bf016214aa0e7c1cf0b7d049e09382148f97116c1ee47c98a260edc26247c78a62167436347c586c61d4a28ac18907c50dce28a83728f870dac21784a08f830ad415c83a88f7f08f411c82da8f7b05cc2a046cd8d9a16ea3ddc3f90f7311ac2e646cd8b8e15c42e987af0d991ede030802e885b10b421283c7052a133c168808d05bd1ed61c784b289eb19c427a47b188f612da265c7b105ba147426544c1852a13042678503039e16fc12a42c7858e0d841d4451d85ba0aa416f44cb899614741ba45198f62135c26e85190a3e0e6c16686d705ba0aa41ba47b3847a08e416f47b1859e0d2416e47af813a1afa3d6c12b09651eae15d82b9095d1ea611e823f08c10e5624d839509651e962e287a48f4f10b428947a5801a005c00a85108f4710fc23f84ae8f43120434d44f5801a13d2360c00d0d8100ce01a803301cd1e7e0a1813f0b551e7630b8017001a005429d479b837606323ccc49b0df51e5e24d87848f2b1bec30d479387c20f940de84428f23133c3c7c35706c20a5237dc4810df51e1623f843f09611dbe20383e28cbb)) (q (ReplayFast.packedGroup 6 0x1ede0a085b08f3b02b405d854a8edf11d434846d38da608040c281e70ede1a8c3b7869b0722061425a87938876106a3b7c185106e10241f246d38da617423b1c1410b2d1cb60a085b28e0305042d046f58282164a375c7c50b8d1b6e11685b48da71a1c2e546c18f8a1962343c33d0b8e118c341c7c50ba5067e35f871b012602940cf467f815602d42aa467d815602d42944679815602d4295467581ae1c220aac18902aa1fb40d2821700d519c6316870b00e9197e023805d0c830494017838b04bd18b60c5822f03f501ae035811e81bf037c04381310e6d185e0b0816d0a9517fe06f828d010d178e02b88408b8b024c0cf81d489ab01fc0cf426984ee09fc13484d50089153600680170a99015e23b805685630ac41c645a584ae19722b0c04d016a1eda2a6c0150a5d12f603f84e2897703cc211c0b50156152a18dc17f0de90af618d82bc85130a24187831b0cc50a2634483150cc1067e09e828880ab015403a405780ae067c2418620833f119423184830c3e108c311405780ae15840cf858f08fe120410086ad0d360a6e0c281e684c308043e4419f8406067c25d834304c2037410282938e561d6c1374205830a0812130c2030686119425e8409030a2024233804104da106c0fa813300b206fc03a83bf01fa110c03c802b0536098414944bb80ae118c23285910846162a0cfc20300ae15340cf833701ba0c1c3728409082209ba0cfc057097615340cf8057040606a425d454d897a10240c2854d056620dc1f245618ac217422c1c26f0e55158623184650ba6108c2e6454d8902161a278c7450ff60c7a25ec47f09021a6225dc47f0b19106e1f4841b07c512ae1be838b0f3912761be838b0cb9121e21c865c88a7010c13d44378a1e1a7a180c3ff07f2199a12ec2290435063e0068015002e14a2073c08901cd04d61c4825c81c311ac30f404b809612ea004c26b0dd60f94180813501c2063c00482ae8847113428744218d160e1c2d3406b80d61e4a1e3c06b078d05960358164880f01ac21043b180d620f20d8c06b03610036035800c802b01ac00a40d580d6035200bc06b002d0cc60358486865701ac36d431f80d6158203ac06b00e90af622883630d710a36098830484bb030412e82ea80af114c37b847700ae0a34348847105790a3623b80570ba2120c310847f0d5a120434d828d0cd61144236846b0d22045c35442bf82861a8a15ec477054b1ac414fc4370e0d0a360c281e988161b4a02bc48303d2015c231862280af120c0f480570902186c1958619013a0cc430e830d051907a602b830d090211fc0f4869906560cc434786a1013a0a3423186ae851b114439d41e980ae1204146833103d220242e4428d80ae0a341018409030a0a14361428d88c6015c186848108a217242e585d306561ff42e3419f830a080c20481ee80af120c229846700ae1bdc30c405788fe015c14684630fe21aba02bc48100ae119c152819f08ca0af41018409030a064c0ab829e80f301e40cb42bd88a2171c2e085cd022f0c8c08b42a588ce118c15282b3840606a2152c4510b8e172c2e9809d063d015e03585c9040620242048185008209b43b781f5026606fc03a8057032d0a7e22981d483df1fa40fc419f880e0cc40cf829f091a07bc375429f880e119c232804a853b119434f428d88ca1a9a145c46b0d51084625584630979067e20386d2829711ac346411784921c92035c06b022e1a0c23f84830cfe0a7c30b411788ee01ae0358683053a20a2035c06b0bfe0a74380406b853a1a1c236829d0d0e19c403585e3044e08b431685a50207028c35f406b80d619d433881030c2e0acc33e8117013a067c2c1411787f2075c0a5845908ba208c2584103902e212c35e406b853a19c4081862d0d0e0b3418982110146169414582db0bc611ac33e83f9053a1a1c1aa846b0cfa02242e28117024a0184152806b0302108c396867e85170844122809d0b06171415f82bd056619f4124865f00b20a34145840b068219fc38e867885670a74235868684230c4c16682df029719042a682b303ae076c22c814b038e008c26287ad0999040e38d81c30d7e007c04480a30126169414e8687020619e41c3811f01fe1bf2081c6410a9a0acc09e84d9051213c4261849d0206052410842c3899e1432160c08b0132133a14fc5c5030a10243b1429d8e0e1d4c320854d05660a7409e83590c850a76215867d091e19e414e868305861e1433f429d893e0af4160848909720ec41aa8752852f123c406411781120a7414f829706aa045c3608109044a047a425c01f0c821534159859f0afa01f40948849828e131a423c061024510be12783c886e310bc1b884a6833f0afc160819e908b0e4425b46d58daa076a421c061016a0492200c4570f45053e1db814e85871004161482988c61a1a2a8c0d703f107b608485f903da021a0cfc0dd061501ce0b48828805305a401481b280d71544039806b054a067c0af81ac8c9f072432743e1849a138a161c2bf05860f8241fc1c10c9d1e4e1c5837d002d1d2e231874a8e9b17a42f383f50bbd1d2e34381650be10f1e099873900e907a619f833104d906a620486e482cb0f1c11281a903421d340b2883d107e127c3a581570f2507860f4845303c120fe11283c7034206a40b2883d030220fa420c4810c0520f61e38841107a) (ReplayFast.packedGroup 6 0x64430981690a5112ee005818b00b21b4c0a085b1040207e40bf84ba8da7002c012833500b20b5410081f902fe1b4c0d2871d0dd51b4e19a80f3015602d4294871d0a4d062e16a802500161b4c0c58089068e037418687b704de1d243b582dd05be0d9412481b08f370e9438b476b88ae1ed4185418b804a002c369818b0f6d12b622a84ad07b5062e005820105aa0d1c06e81f902fe009413780df0da60f840c547498bf61bc42d046eb8c121bc42d746d385aa0d1c06e826f04021b4c04486db815602d43fd81f703f205fc1508823061608c41d046d385aa0d1c13781ba8b7f19c431b45478b7e151c338c49b096516fe10083e08377037410087fb03ee07e40dd80f300a6209c03a400b8b96002c37982d50b7e01a232fc7c50d61171623986a88b7f11bc00544e983f21e6c0fb438d8f8a1aba005c00b004a174419b834510750b9e1fa8700858b0fd4330400b8016172a161c5a70fde1a4a005c00b05861834173860d065a1f1430042c38016009418681df01c6173c2e185bd0ba604f424787c50b8e0cb419d85c90b820e443e8826508820bec40784eb010508ee11d823d0c920e4417a429b89d2020a141c38f061507ce1d484b3027a0b143f3400b8b96002c06e80c90b920e4432985148017002c2e540d18452054c06841eb8b5e09942d041b5828216a201cc03500720bea0d2c6030b521bc4344419b905216ea078c0f10ca5054e11481528017002c01285cf0e3a1722078c13d010613b409e84dc80d708bc0f981b50431015601d805480bb003c084876b00e9002e196819b001607e401281f7037620d419a826f00ba209c119405d866a09bc114806a801703c40128335065a16dc2e386f10b260174005865e80bb0cb42e383350b6e1bc42c986db01e2009413780df0a221714003826f0e160344117807500ba209408d406b904a0872005c26f02ca08a40a981eb08d60c2c0058131034a01aa0a9c1fb02a608620cdc1410b2e0a5c2d3418b8a4a14cc378852a83130df408f40d183f608640da818c804b1b4c24480d103fe1fec01281850faa07d406e80d7083606fc221818902c21f820c4c1850faa03b406e87ec80b706fc20d4025804a016c2d580d108de1a9424784a506de11d434541278d3a2114349405b81a2009423780d108ea011e0a088530b4d00962e581270da60344012805b04e60cec02340698dd6174a023c46f008e212c24784330b7e1a22023c18902ee11bc05b81ff07a60c3411081dd0cea11cc0ab8047019207c410c819b00d2053e344811d8f8a1a72034c39105ee194c17d845f047a0b4c2a9852b0d1a099c0a7801b0585016e01286d301a212243f44025824e06240c580d108de07fc05b80dd065a0cd40fb80f3008e08cc034812f00b6009408e83550ea6174a023c1ff016e03cc23787fb044219c433a8077008e049414c82a10719049e36980d108de12243ea80dd024e1a9424784b1087611d41418346824f03443ea80dd0da611bc2448475068e049c21d8282824f12c425a848f07221a72068c0d1030a0a6c30286770c9a156c09385ab040207e407681910782055c36a41278da60a6c302855b0cee034424480e30222207c42f83470e9218cc0e1849b024d1d2605c855d0402061433a83c70bd21d243c3801890bf08040c280dd0e5e06f400c885d816a0f8602680f28537034414d83e10ec521661e380d70f0e14ca1f0c6d302820f8214dc0d10402061418688590536180c1c8875890b702d429947598df6115c3ac81f890b3044436980d107c3207c244829b068e0b541f044bd803e12f21f0c185103e09b44158201061a038c0fc80ed06021f940c8815703aa076c22c845d038a071c37d85570cc60f8434b481f8402061402c840b032d0a6e100829a81a303442e547f7838e207a093c1270289142e23686a482ab11ac34f40d18b6e055419d85c70da60c3409e833504e60f4c0ef80e30b920e443d3865304ce142c041c7f701a2020c0eb47a787221e9a42bc43904211f9611d87e50c91213e01a80390eaa155a26fc3910df61f943b383a9092e126413382a709bd05560aa884f0ba61fbc2c948558de2214e3e285b28dab1b540ea48518b521e642cd484f82aa1b4c3b1884d852e11b437ec1410b4d0a5e3788592836311ac2d6415582aa1bf40d885c7065a0a5c425c69d0f3218ea173c4330c0506c637e81550b8e0cb417385b5017219d40d8832b000e15b4219852890830184295483d8bce1e642ec48378f32180a414c7990b911bf60aa851588da171a209c46d068d05560aa86db0d0507b63e2867e82ab1a0c369848905aa0d1c06e815503da022407880ab016a06f441141ed8da60554235848903da197c2fa849b096210ec20985148cbf170c2de85350b76067e0e1849b033d07b60aa848905aa0d1c06e85c5010e03fc0f685b689530b2413b41ed8b7606be0e186fc82ab122416a834701ba1c2c0aa80f1015602d40de87fb04860a841d0830a82ab11ac06e81af02ca002c0aa41af81ba06bc3fd80f30ce2011c03b811b02620424121830a835f07b4288846b05aa001c338805d0cbe0494005837d071612a400681a3035d208e29986bf0a8d17162db85bb0386171216bc24905ae0b8a406c24b05b51ff63e285548b8b16dc2e185bd0a6a16ec288849b003617140eb47ed877e102c3f4c475068d))) (q (q (ReplayFast.packedGroup 6 0x1ae038806b00161d840cd406b8282171c00580710ba21d8418e85930b9208a438583910f4e194c13280c90b8203e4035805485570aac12942978b8e02e437a4071801601c42e185bd0a6a174c14085c901ba0c14143c38f0e8d01c6038851485030e44363425588da1ada0f8c41d031d054623685e481a3160c0a880d080e3174403881ff07a607c40fd85f5093620e20fdc0890d7e16ea0f8c1ff00e216dc3788593031b02d4055851102ca16d20a9c3a709650546118822f020b015407a40718e3a172403881ff0b6d01c603882970f6d01c60058287058a174400581f102a2041406e834507a603743e2815300e2002c2c181fb02ee063439582810b6a0b4c12a829d073f0ecc1f783dc853b18d42af86510cf60a72169c3d1080e0e7c39e415380e208c40fd818d0762054c2f8415180160f4c2c181f1009e04142ff80dd060e01541218187092207ea082c00b07a6160c2ff80dd02ae041402782d30e56090c0a881fb068b04dc18242d3809e0374005830700aa090c0c381fb045e0952162c2630e550a1e00583d30b0607c4143872a853b135435f42558e3616ea0f8c00b020b037407a40eb887e1faa054c2d300fa0be2012c15f0321002e054800b004a1a8419b8695068a19941f6829c809310341f6869e801702a40058201004a012407586e3020a05042d780b50156149a082c345020a0b9c0c5c0b501560952082c3370cfa06d2024c0a9067a0094024868f08c60e32024c10501520cf41a2800b00920b1418680c91089012607680d7007a0d1419b82010916062c391852904020cc4024874c831707c40cb41058152002c012818b020a16fc082834505ce0cdc0da8105840207e40c1800f0db601d40828086831702a4005818b0fe60804371833707ea01343cc852887eb002c10080f284ab0fd4280418b84021b6c37c872704621fec03a40df81761b8c00c40a98152037c23784730d4a1fc434f40ef82c205b400c40df81521a8c01286a10016181406f80c901ba1a54077833b0d16194c1cc818b0b56028c3fb81d703b613bc0e280230c8d062e07181110ab619dc0a240ef8d2a1a8c186866507ee099421f87d681bf1a8c186855b0c9a19dc35081df01be1a540c580890d7e18cc0778273067613bc34582cd05ba147426881bb0b561fdc1ae81d703b611740e28023098a133c26185130a0a13e4220825502f60fbc1ed41bb816a06ea268c6130bd103be0c580ef0d2a1a8c2ad864d0402077c332834707ee099405c80bd015e16ac00c809f02fe202a0c5c20103160164079418b8d2a1a8c186855b0c9a19dc10081df0cca0d1c1fb8265031616ac3fb82f5072e0e6404f80f3008609f413d82a700460ee41ee84bd828e191a1f0c2310db1027e3fb81db03aa027c22e81c507ba092e26184f902f5062e16a855d0ab619340718111031618cc24d81c30e36085435f8213029212f206fc30d04020cb419a86e30d1609bc33280df01121dac16f824b07c216ac3fb81d70272071432343e18a8e06ee055801881bf080437180df07c20062054c0a9001606ec06480dd01ae03ac268846f08ea139635887c50d2113463f4833b08260a0c36986fc85070a0c344441384020da4369841303ba08843cc862e882705840b6852a86d307cc0ee8221045620f20f9c16102da14a20ddc0a9037607cc00542838b520d9423787530d3907ce02c833b040207cc237804683e702dc07941bb81521fa40058025065a0cd413781bb0506104c33085a70c8a154c337830d03e60da42378692897711bc3574413861a11bc25a82bb0e8e196c2b5866d0b660d940f941bb816e06ea17ac82705e9062e10080b90db61be4393823100e902a60c58025061a038c20984d10976032406e87ab1052044405486090bf6180c257c26505f502a605487470d5d02a611d87d105ee0bec22f845705a60adc13284af0cda110440781d503ae139405447d18ce61a742ab86c78ea6204409e836706b2110436344d1866a0cec344868f0d260e4424787a28977104c0c5800b004a0c3413784bb068e13443d5c3910d3a0e943a944d183be038c26887e10ff216fe0a085ae89a320942df87d10476212c09e87070ea6123c4088083055a0d643d5844109a11f8610080b90db61be4393823100ea1d1c2b644bb89761fb2209c18b004a0c343f080c901ba104c19d86890d1e0e44200c40105ed20a60da82f7104f115c259476d904a1db415c83910c06155c32488238386208a412c4b308ae126c17b86308fc3062c01287e1066a0cec344871d0d1d208e0eb81d509ab007c0e1849b09aa08523f0c18b0fc2104c3f6c32d0df91f86012826f0316002c25d84128fa320dc2fa46db80a603ca25dc201065a1b8c33c81ba8317062c32f818b09760cd43e8811d07221b6c06486528fa3214c37887b58f8a183236dc00b00b2080437181ed01e512ee16a802504de0d1c06e82830975151e05a81ba8977002c10082d5068e0374371818b004a09bc25d86db01be151a36dc0dd0402022436d819e8977037410086f90e5207e411887fb00ea05fc029874701e6183433f8854833f1d1c396418b861a062c25d80c9033e2114364419f861a002c0c584bb01ae009419a80c9033e1d2634c86d38722194a0cfc23b109e1fe415c83910c061b4c0cf86308da701641f9839104021e1425685e702ee) (ReplayFast.packedGroup 6 0x49e0c187390fe61e6434c874d004a1dec2944105896e0fd204fc2010d3219f40bf80250e9900e610083a704e203e437180b50cfa149c12083bb03150066035800b00721a8c302809f03ee041434a81850402049c2d5881f0cca09b4415869f10321a2c0fc80d701fa02f40cf8018824f0614100819b033e06ea082c1850aba0804026805303f2035c06d801900ea016c391409f80721a8c302806b00160554352848f013e08440828271064e01641478436820b080406e87610dc602bc05e8018813f01ac100800b0e0e049c34581870b56027c02c810501ba09c4147842b0d3d027e350855b0c9a19dc332826f013e12fc34a41878ea60d5424786a104020f4405c869505d609140c3866504b210da0c3c3f704ca114c0f641278d421d4c2ad867700d6002c1b785ab07a21a5409381b9030e19920dcc39903be038c132875501071e24041415580721a8c302806b001605542d581b908da0846100868b0d6e1dd406e875a8373156c3268677037211b4345410580b2080407c86cf011202f400c86bf0209027e3fb81df07ee0994195809f072e07b4021827b04fa0a9c01183b907b20f74220881483db099407d80c905f2117c3ef81d68373028c0eb81db08be0b7c01185dd0781055601c86a300d6002c1e8825508da002c03583d100721a543508155030f01641008187037605fc0cfc0250bd1061e02c819a82ab002c03580390d461a2c166866507ee099417c80c9030e010c13d824902a9061e10080fa824f080419584b70cca03243ad410589a218ca01cc10500d6002c01c86b1091e049c0fb86fb0d35049e35886ad030e09c434d83450d621f143488127062a19ac02c828f053d049e358812701921f1434880b90722080407e8059095e19aa093c7c5024e1a420c3c3d1068900e6082806b001600e40fb8187037206d20c3c187040202e409380c9033e20bc193419f83ea061434e8753074a1e4c40841878d6e053c13080c903e900e608282110072061c1c8819e80730414108827100d6002c01c83170d6e0c9c34e8059051e123c287869680730414108806b0402002c3fd8039024e032406d81ed00a601d439c876c83db02e40cdc20101f9049e05c820101ed00e60a78391033608ec1958039052601640f680c9024e0bec15b828083db080437181ec852719b43e2866083db03e40f68678842301ac100800b01ba0a4a0dfc6cf017a090a08cc85505850416082811908da06fc3db41f587221f8a0dcc317037106fe005806b03ee1adc0d281b9872201ac10081850eb10466005806b020a08043fd81f7030a106c09981f5037e01d41198053045203f40dc84430422107c08c821c83ef061410080dd0e561cbc371802704850416035800b020a1edc35683d10e3a1a6a082c46b08da01ac100800b03ee08bc082829700b20e7a082c0dd0e5607e41318177020908be34686070de216b20fbc46d00d6002c1e886b7083a0e44236820103ee016407d80c90ca60bdc22b87a30d1d07de3cc848b072211b410081f70d1e19a43a4824901921f3407b41f784021fec236840705ea032413281f70c5208c411780750923014c07d448b87220804235846d0d1a12dc06486e310ba03dc0558520883b180c10087fb071a1ce4114870b00ea179c02981650cfa03f21e8c2010ec202ac1e8440d80b20a3e12c840f051d101e32983f585f60994330439f834a1edc1c881410b4e194c06480fa820b0e7c082425b80b20804207831b051e096c36e80d701f50a5e0d2828902820a5a0d2c1a50d350f4610080dd0ec21cac37180b504850e9e06b80ab01f10e3633985570c92208c318432b84ca0bd2169c7990c7101ae03585ca858b11640ea42978b4e07ac3d3406b80d6119c14b429b844e175214bc06908c601aa146c0d701ed01ae03585ca83ff07fc06e8761060e06f413ac0ad03f702ec121418d83fe03743b081bd0f3901ae2e8806b031a02dc37a418d80d606342e987c5052d063628a85b70a6a16f42e1806b0de2208c2c9818d0b75066e1c6868e820b1bac3474071828207ea035c06b08de174c3e286f280d701c42e4839100d61d1c2e9406b88da01c42e48317033616dc1c8806b0b9e002c0ef80e30b8e1bd425b822901921c2c3168275020a170213ac317072212dc29a85bd0b86087c1b0835708d6173412483fd0dae024c0528503079a0564261813d0535087e16682750ecd01c606e85b70a6a16f42e1800b104616ec03885d30fde1d4c2c98355060e010419585b480e316dc0058071109907ee2cb859b0b3a14c42d1882281e3087c2f840d18222061a03bc46b0bd501c6114870b01ba0344183862d008201d407a8077051a046a035c5cb01e201ac038800b05a602e40fd814110a107ee06e87f503ed03c603883d3001603c416281fa868b1fbc2d842d3801601c43b080f103f717242e985350b7a170c14041878d3a1fbc2d440f188da01ae078807100d6066c00580dd060e07ec05680bb0faa07dc1218187068a08ca0fdc1fb0f2e17d2078c0f100e2002c1d3868305a50e9e1e982c481e317442e3846f00160f4c03882c50d6e077c078871d0c0503c642780e30b8617241c880f0858b037418384e903f207dc13781870462015407d406b80e2002c03584e50ec21adc16282d38cde154c322868905021a4a162c761023a0e4425b80c901ed)) (q (ReplayFast.packedGroup 6 0x6e408580b50b4a00ba00dc04f00f60d1c139824103820c340b980010fca099c23582450dc2006c0bc81d3093e06941c6822f076219f2122c267061a1f9413981c102e60224052822f02f303a41c98178845f01640e9849f034a0e341d8811b0a5205a4030802f0806095c082818e80f70904176807b045e11ac354815902b6167c2b3865701c61af404984c909da04f4069422f902e090203dc33505da0904000830d093e013c378803508d6099c40b807b0c7a1684411822d0c52098c1d8811b016a140203dc1570fb6074c071825900f6024c16882df048a0924117829d07621584290401b83a6127c00d815b045e0a741d8811b0a41096612c826785760ae425a4263893e168431483b10236140412dc04d02d2037a12cc035027a09563c480d2800300042f24049849203ba000c30d0482038c2f785db0a72178441f804905da0cd42ef846b0bd601ac1fe80ef02b2056c00082c904d1000617687db019207041e983b304de00043b582df08c2024c24b8790809317bc18683470bce09cc1c887a7009203a2082c229020903be1fe80ee8483118c00586190476002c31086150c22150424f804f0de216642eb8823045a183c1d8811b0a7605a405a8061080612ac092423b88de17ca027c04f0b9508ce237860483ff196c24787a8833f08640cf821c809f013c23381fe843f18340538602842307943a8874683ff07fc2e885d30417123c3a983a50c5507fe236804e824f10fc093404f8b8e013c34141fb87f6092413b41f7856a1f9c25841f5896a12cc24c82b483e712cc16387e683db1f9c23041e1859a0b4406941bb81261c520cfc12f021d046e11480ab021208740d1811b023e018c1be8014809f118c027418b821220c400a404f8282164c02785c708de174c247878308e604320c3c7470fb218aa091c26b061203240dd405b806a000426c81e50fa6117c406404f8016013c2e185bd0a6a171c2e885c905fa0e4402d80e90c56125c10f806983161e3a027c069033e002c10581870b8616f429a85c70b6e208c2dd87db02aa032423581230b8216d40b28511016a013a091c5cd02aa174418e85b502ca048c05a8510837707840f2817708b21dcc258404f809e03e20dcc0b5108d067e00585b882ab02ac0aa4115822a0b6a0c3c5cb030e1bd20cdc5b3086616a20c5c13d09c100d601a803703c1061e0c385ca831311d43024187830e0cf419681890ba217242e980a78722029a083c107023d062623681878b961a1c2e3868308de061a077c6df01dd061e00581890a6a16f42e185b7030e208c2dd41898ba2171c1868273066a172402d80e8830f002c2dc85b70b3e03242e3830d068e170423585cd0b6a059409180b501561442091c165049217441fe822902aa14440308187024604c418582630951061e1aa838b06fa0b5c3d281570805055606c8708814f123c315409f8992139c053400182521364266809f09d600040694133849e1d9c15683ce820b042c0c440ef84920f3c16b83cd055a0d5c1da83b7089e144c27d817c81d30bb43f287a70df60adc13384970932137c283836109b5037e030864081a30184092811b005e0d3c158409f8f7e130c3e982d103ca01f416e406b8bd609242ef405b872216e42e385d10c5611640f187a700930f5c25a403b8c3200e63e28622805b007c0a384e2803307140e384e280170064234801900d6080400580390076014c23a802d03fe0614198813300b601d2016c06b00320804005802d015a0a32016c00b00d600e402c826f0e56010c00c847300921a8c350868b0cca1a5434f86b707de0994016404980b2014c026803b0402012404f82d30a9605fc1e3409f8402027c293817f078e1e6431b409f87220a24100832b0282140406885a10dc603242094049809a080434d85290dc603240748413050500e600c806b0402002c04f84750072012420586c3077e05840b68242809308040c2809f009203bc0c84049840206140ff87d50192027c23a828903ea07cc0c840398092002c03582010032027c3fd810504e2096c01c869f0d4203bc21f839d02ee064201cc0390e3a037c347412787b611543d1403980720a0a082c20101ba1d8439586e303f5037e22284ba81a302dc380404984de002c03582010032027c39580490d461a8434586650d2a1adc13287550192037c07c4049801601ac137872b00320a2402483910e3a1a3c33482c907520d8c25d409f815a035c07c4049807216a423780d08073080405b83a706d100b6124827a8033002c0358019056600b41008039013e199201cc2b300721a5410086a100921b9201cc72b020a0164137402d8032119c005801900d600b402c826f0e56014c01c82010ff6049c06d80750e721fcc3cc81b4824f016410080f70112118c39681b50f8e0b9c347402d8032119c03582010032002c232810504e2049c20883bb105e00b4157412780d6002c01c8105036a0b9c2df41058402037407d403980d600e4026805300b2002c03583d1040200643fd810501b601d439c87f30f321e5c34c410584021b8c07b80ab0cfa062c2934039801601ac1e880190072119c100809f051100e600c8467001601ac10080190072027e20886e48073002c035801904021fec1e8803901b603241d3812701fa02d404f81050a4e1a3c39187c50e9608ca082c3910209) (ReplayFast.packedGroup 6 0x1a6000804700d201ec37887690a2d01a6000806900f7050c2c240698002011c03e804f0f82208c28b8089013a15e42b8857300a202942bb40518452020c24f83b10e161c0c02e40498fb6032441f817703a600040ef820d020a0704235849f0ae6162c1d8805b0092056403d82d1017e0f14230849700d101260e0805b0ae2099c1ab83610dc20124044809305b215fc3848503079a14bc1f5816900a2065202ec05d024a01842974083893e0ec41c5837d03161534297843503461d9203ec23d04721914392857a809f050c296404786521dc42c24039816e0eaa005c01f0b3e01f4424857c8003000404181890106000401c86a5001618740278047013e1a840e0848f0422033204fc55b0cee123c04f859f0e8e0bc431f4083800200e404140cd907e12c40bb8792813f0704230883f07aa12c2041c68b0d4a123c2ad867701c61f3c040c7ad028900e6236803880e304e401d404783820cb434a859f107e033406781d7102e007c25e4039800208cc000868b001618742ad867701c607042cf81d7025200b605181448003000423a800108ce0204000800b005a027c0718039008e1ac4219869a808f0b540718047062e036434e40398c421ad401c402d810200b4306820b0c1500b6000800b0102020c06881c1005a0844358402d805a0444038402d85aa038c0e081d7041607fc2b5883f005a1f6a068c0d10c450366247815281a3123c238850f0c3d020e1968083013f087c3054083865a0c3416a80e3008e00e2040c46d000101c60e081d7107e1f6c3de8267027a050440b807d0b3a051c00f84c6808f07040b981d70fca20fc3ed8141005b205c03e802c8077136426688210da900e609e861b072218542a0879508ae020c17b40018072000401d8691052200e40008693008e10cc3444047801600e430c800100761a4419b8693091e1dfa01dc20b0d2500e6023800100721f1432a4039800200ec023803901c6050404087c50e5a1fcc11285f0808f00ec000800b008e038c3e286b10c4618340a085b3044218ec0c381c9074a01c2023c7c50d62046407a822501dd00ee02386c10075011e0a087c5000200ec005804f008e00e410480e30b6602043f9859f019217c41d8867f01ed00e60058038808f050419b819b00721f1410480e30cb202042cf85f10fe603241d8867f01e619fc02687090aa900ee000804f001603a40a0803b063a197a01dc03b008e197c3f281050239011e176803b01c600d407a80470f6a081c0b3817903ba016404480d90e760d8c22f8130808f011c07780d1009a02d404f40d98b6602dc0ee80f902c205b406c855481d30504074414f81120772074c039061a053c074830d066a05bc0aa81798f6a059c0ee8089016e16cc2d0847306c60b8c2d6416f90a61ed40aa80b703ba1ed40b781570bde1f14133865b0cda01243554155840e1ed20a7c85301ea053c07780d1009a02d40aa414f861a03a61a38273029e1f1407486b082ab214c07a80ef013e0342077c7c501dd03d63e285f081df196c2b58685104618ea068c15502ca1ff204fc16901a10006231800081031e64040401b87f60f22000c01b093e1b2c02782410002006c33786450aa6127c300859f104603240a0862f0b4e179408d83b10a5619e407a401b88de006a038c31d006a05e4098401b8482038c04f80710c1614f42fb831d020a04f40a08597045217d424d81c90c560e9400d4071813e090407180ef045a089c03840a582f20292077c0ef0bde0d5c1b08365027a0e94315803504ce126c24b87e70e6a08a431240ef81de17bc0bcc10504721d9a077c0a50bdd027e120800101c603bc30585f7020a027c3cd86030bee14f40f280c900d2125c3a7862a813f182c18e85f70a7a11ac3038131039a050404f4131827a006e00d81e4813f117c0e582dd05b6094404f40ef848203bc0a085b102621a6c2cf80cf0bde013c18783910ace195c2598799092e126431c819d02f20d541d44081893607043ed8215072a12cc040834d0da104c60778131048105e6235849f02f20ec408d854b009a05a405a8061005e215c12f41318fb6038c0d281c10261069609482ed0ace1a0412a41318126075a077c2410002127c027831d0fb6032407787e5020a0e342f381a50762046c33e852901eb013407a4105863a099c01a839101d20e4c0f940ef84821f6c06480350de2000424f800b01c60bb43bf8305060e126c24b813101de02941aa80690b3a18940dc83b10236090a034c26700d103be2ca85d90ffe0972052c31d04ce1f6c01a81bb0252095202dc0a50fb9000624f800100b61b2c300405b80021c341208001061a016c1a3827303c5016e23780010ec60cd400085fb0bee0bb41208267020a0c3402780e3045a11ac303824901de055c02d85f5045e013405a80de80b70ff41248267006a126c32783950962051c20b805b09c21e3a117c49f0762046c29941e381d211bc30140e9872203a43d384b50e2e0f5c0f14105800211bc2ea401b84ce006c16e878903c1006e133807d04a9000624f804f0002006c2a986450cde208c3178141044e169c1d8811b0cf214ac026816900c211ac017840304b6095c08284f4817f024c05f407b899213b409480d280370004027807b068e006c36481410b620b4c0bcc22d00b2127c1d8811b0a9605a40308403093a)))) (q (q (q (ReplayFast.packedGroup 6 0x11ac049831f0e8a02ac0254093801e02fa02dc0470a6a099c1d185bd028a11bc23587ad025616dc2e6845908aa125c24c84b50126075402d844702b213141e4824f0a2501162b483b1063e108c3a2401d803a00e4004804500aa041404dc46b012308041f586b30e860c02034c2010bda1d0c2ef40558012163c1fc80cc808b002401dc7bb0ba1007601c808501ce08040888009008e0b540828267027201140e980a3018e076c0eb815708b21e14258843b088e112401d82270e06007404d85630462061403a804980a6064200ec0a303ae07140ed813900ca13841e084f70a1a01540ae801d08d619443538049103e09e43334055823a01c201dc5390bb617b401d81850d8a17aa022c2670402041c23785f70a7a175426b84d90e06134c03480890142024402a84c3008a17ec19086ff076e09241e4844b04fd01a61d186130a7e0804235860700d2061442c81f880d3099c29e84dd0a3e17dc3048839087e1ccc24c8069096a0bbc1cd410784460a6a082c6570ace1a04237860b00e20a2a073c03904ce14d42de846f0b6e01c43dc40858012163c2c0852d03be011c1d18139099a021438240db908614ea066c46b0b15020e10087310ef21ca42ca85af0b5206c439981eb0682020a04dc52d0e52026a05fc0070a41024e04980bb838e075a04dc10d0626155a042c52d0b02137428f84fb0ae215ec05181d7009200ec22f81c50dae0b8416f817b06ba036c1cd81268107016410082270e06086c02a83cb010a043c03a871f06a20b2a024c6d5020a075a01cc009008e0e8c083856b0cb61a143588027064a00e404e813f008500e608380270c1a00e4311856b0cb61a1400486b1027e012404d8082814b0b3c1cd408382a603943e981e480930c9402383a3008704ec0414039819a041c01380090d620c940fe80390d5e06140fc80c9027e16cc2f88167045606440ee804301cd00e606681fd020e009c00486b1064a011c1d1843f0f0a1e5c25a863b027e17c4052804902ce053a013c107019a00e430686850cb615ac01380f50c45009e2b5868500121ac401686af0b22196c02383a30402061440f866d0642009c34e826d105a1aac0388145025604a425b40278666037439781bd004e1552016c047074610fc25884b508b204ac01681d68073033408380bf0c46164410380090d621a142b58047074617c40b380390b6604e41e084dd09d613ec28f80bb087e0fcc068c785096a03ac22c849903ca0bcc1cd40bb8b221abc05d863b09361c4c32781c903c205f40a68460817717c40b38207014a06040ee80bb015a155205fc591040e002435886850cb615ac02380bf0d3a0b3418985f102ce00e42d98139022e12c424d87e70c76034428e4117887610fc3578185083503c61128165100208642fc81a30a96197403080f0820f123c04f405d820e0172086c52d0e52213a06dc3210b1a1df40ba857e819b174c29a85bd0b86123c3a987c306b61eb440240cb824a01842a5400988ca118c234810d00121aac303848f019602740aa86a7019a1af430f40cd881206143ae83e2819711a4303848f021a011c2c583430412055435380db019a187a025c0b50a410026234810d008e0b540a080e302c21fc430686af013a10240b686230196115c08b866d067e204c34e804b001212320b6c40908d2183410181851006064a0b0c7f1028211a4306878508b21bda0a0c469021a011c0a087f10b221834357820901b6188c20482090686167c41f80c902ee0f8c1f2843b096a0e3c39f875b04d903363bf80cc8283043402387f10ad6196c34285910c1a1e5c1a182090fe617c40a080710b65055624787848197043420481550cda0704258843b0f16032c34e415583820274342865b0ad60c8c12483fb03b210b20a9c13b09b105060b2867f044a03f402681010aa90436231810d0ba504f609d84cc82630894278411d847208fc1e4410d8e0e119408641198256051208ac165024a047c03081090a6504060848101023d041601185dc82030de41c2818a81eb205c2cf86bd001704a400540f1870a0492077c49b059a0c4c25884b301d210f41cb824f04a20cbc0e88101042903a61e4842d08ba116c08a821481b70614102880908121d0413640d98156216a02ac34101ee03f406d805481a3022405281dc817f0ccc06e8761017e1b8c13a40bf86661caa052c22301e1011e05282d5008e181437480a500021624326855b0cee123c09d875309460d6c32140a585aa011c00080a502861f1400086ee814b050c2ba408380d21464259406988ae14743f3405184ce07da027c4490961011e023800100a1011e03480470002013c0a18001009e027435285cb01061af430e409f8962111c3834083891e020c3c286a08107080c0c2840910120a140d4404f809e162203ec435034606b203dc37d106501a623180478002011c028c58502861a2a023c047000201442c486770c9a156c35186a5013a1dc40eb848f100e117c1ad836b03b61c9438380230bba144c20a84b080a3050c027c7c50b21011e0008047057e163a023c001008e1624326855b0d1602743b881d703b6145c22f851d0e4a008c2ee879f0a36127c088837506921c5a024c457092e1302023c001008e013c03e806900f6000437881430ade00042c088230af215c402485730aee0144044879b03ad) (ReplayFast.packedGroup 6 0x2423180358fe21a4a015c02b006700a4300402d87120dec050402b80521dbc0e982908053000c015809d005204fc0194029805600a400187af0c7100ae014803b005a127c00180e305aa17dc2fe853d0bea126c0158477008e1e141d18609096212cc09f843b00661b3409d80e502a61384389808d0a4617cc0c286c50c0e073c16680a4805700ec01a802c805300ec0168003008600a423b80470066022404e8597070e04142ea4029807600b40228043007600b400180e305aa011c00485b100ba17bc1c3822902ca00a4025802b0a95012e08485f9043a06dc0d182350242036409b806306a61972015c22902d2018403e81b3087201ec32e4029870e08a42b4831f0052017c09081250212085c062802b0c95011602b8034805308a440085f902ca03c43bb854b090e00a2021c13f000500ee237802c8067000c19280330f66000c23b832504ce011c1d1802d093e010a01cc1fd0f9100b6001803908a2015c23f848308ee00b430585f30c12178c2db84090406128410181850e5e10240fc80e7032601e40b181ef07ca181c0d4826b05fe17ec1d6832306aa1ae2016c03908ee120c01684690c4100b601c847708fe113423486b10f421ab42e8818503fa1cbc30b81fd030a064c202850f0d51000e001805708ee0074016803588c6182a016c46f003b007400184770906120423f8057006a182c0168620806b00740018477090611fc2348034803b000c23b801c806b015c30585f30b6e182410285e2805b11a435887a10d5a063419986c90d4619ac15e85c4803b015c376858e8007011c00183a3005a099c01a804b0289000e02383a3003a00b400185410c2a016c30740038076011c0048039005a011403283870452000c1fc805100ed000e01c8065008e0e1c01d8055001200b402283a305aa00d4133804f03821f6c41f80c902ee0204035811b02ca11ac03482370a42000c09680cf096612d42948455087610fc22383c90a4e09241f3850080d705dc3ed8083025a033c25984b50bce115421d843f088e17b41f386c500d60f242f540838bb61f6c0e08267006a000c03b4081845216d408d816510861442027c46f009d01a602680b502d21c4406f4065808e002401c802d008a01941fc81b080cb01540238009007200b4022846f0b2e20fc3ed81c1074606c40bb85930b3a14c42d18003025a033c25984b50b52115421d843f088e16bc1e483e70492168201dc02d0ae201540238009007201141d1846b0b160fe4237857503821f6c41f8177007604b406784b3096a161c22a843b087e111c2c683c907ce09242bf403b87f215ec2c0852d0007019427084dd09fa148c276803b03c205f40018147029a034c09981ec80ab011c01c801d005a16642bb83870452175c08d816501b501162c785b1070e17bc114804480a3046c0b2846b10861482027c5970baa0e1c11780b50209012e09487ad08b20792022c11b02ca108c065402d805a099c051801d00721af4308854100e20382016c01d0072002409c870d005a00e4023823b08de01a42fb803508d6181c02284b3096a07d422a8447085d011601a85f7074601140258499009d012e1c783a304ce00d42708523007618242fb8045072e180c0618333021e17ec19081fa808b099c270852300a20e6c1b6824f0ecd00ee21f80d0805b1c1401c401d808a015401d801d008e0e8c01c80090102026c02383a3003a011402580550076080401c802d010602141c3822d011e207c048849b038613fa048c2670012011c1d180810a8a18a408c814506421c5c09484b703ae18c404483330ec1023e133856300b618da042c2670a62016c2cd408384ce176429c805a810318e42b3868100b5012e0228055007600e4237804b0be901a61fc86fe8097126c10084b1107210ec0c281e70835011601c801d00d202040e980470012015401d804504020e8c16a809b04ce00b404183870e1602140b2804b0e06023c0c2881f02621fec0fc80e70f0e022405580dd0a020a8414c82a30622063a047c2670ac6159408c80750e2e1d5c3a24085840217b429c8185023205140fc812901ba194c2f34083810208042ca8083018e16bc0c08703046201d40c2878703f2035c292402d84ce10fc3c2802d096a00dc06640818452089c2ca4069808e00e402a801d08de175408385970a7e059418f838701261d12022c49f0b620e1c11480450bdd00ee01d801d008e0e8c2e185350b76016e08c8670807700e4004803b00b5007602a808104020074042808f07d60fcc1ff809100d205ac0cc810d00b21d7a047c20101d2028c0eb86bf08b2023c3c28635021a18da074c267007211bc2fa849b096220e421d8447030a1b1430380ef0642092407440ef8a7a17ec07781e90c05021601c801d001218e423781030c15020600e80390b7611bc08185b680bb00242e84055808e0e8c02e80550af2126c2c0852d0101015601c8055010a00e202ec039003a15bc1148047070e0e8c23785750ae61c0c0b2805c821f120c09140df845a037a086c405094104161128114820311fc09340eb88fe03aa073c7fb078d03661128100819b1134256407b845201ea03ec22700f902fe0598674816f12141f840a1844a062a049c0b701b101762b9856f0b0214b40a2805d0f5a022422c81d680b7007402d80388097127c0d883870762)) (q (ReplayFast.packedGroup 6 0x54100855101ce014c0c9831b02e21422019c201007a00fc2a880410325007e2da8201003e177c02c8033007e00d40cb40338b6a007c2ef8059077a08040718009005e14e41f7801d05aa013c405802183aa20743c081c5038e0084155401f805e015c00485b5000e0c641fe820103be176c29c801f08ba117c0e281c7049a131401b803f006607e40ab80c90f020bdc1cb809e806f00dc05b401f805e015c00485b5000e0c640ef85db03ae075400f815702b200cc05b8265015200da019c5b50402005401f804901cd005602d8015005e176401980af0b2900ce01785d90bb614e40888038802b11b400a85f08023176c29c8010802b176424a802f0386176c29c84710bd600543d88046802b07540ac81d7094a0b041b3835900be0052017c5d5005211d42f2400f800e029402a4007805e03740078335007600bc007832d000e017402680ad01120374185838f00661c5c0eb400780ba00bc06e830b026e01d410086e300da001c049406d805e0374100885d005e003c196807500521bf2007c05d005e037410080fb00b2014c0f38183007e003c036407580ba00bc06e8201011e079c0c1803f092201b4040800f826e003c181405d8e5200ba026c2010ec2023c06e80870e6e04bc051402f805e1a5c2388074805f00bc02685a901c60ef400e80850c0619242ab80390c6201742f34039893600e404c809b0965017605c80bf044a05942948061026a05a403981ab00ba07c2017c04d0b52038c1de801d0172021430186490aae080401580990c6202ac05f80ed0bce08940b2852900c205a4025808d005d0136071804d00f2180a026c07501621a5c026802b0fde11ac34e40b18c92155c03840ab84021be405a80ab0db208c4036805301f602c401540b5840202c401580f6816306d410086f9017e02e436d885d00da0f84294404d815e18c403a80d500ea080405885290156013407e40b1815e18c430985e6815f06bc08986be80eb00a4344405580ea02142fd8055015e035c04380ff035e0354314408581c601e6239808480eb0804014866100ea198c0588501009a02f407980fd01920c34015839100f102c63cb86290c26177a055c0af017a14a2040c059010203ea052c31904ca0fdc23c87ca80871a4c05e85548047016419d80fc8043008c01081da800b010c00240a18386084c38d86bf0106052404e801f0989001631786010386015c2a986450142001438d409188d61a4a021c6cb08e6010a03fc165044a02c40b2811f024a0424420400d812201fc00640a386a2024a050c6bf0c01002e133800a808f099c023401184ce004204fc26708490196133806480e3099c038409d84ce04f204dc267023102661338822802f099c123401584ce0a52006c015002e00340334037806e092a00dc01b0841024e1d183a080030ebc000409186ee0002047c333000102061a0800080ff0e0c000406f87020002034c387000100ae19c800080370dfc000c0010b95002e0e08057102e075c00581e4800301a4351801b0b12000402b847908f611f430286950c3a0374015400180360002023c0810e35006e037869f008e01a435180290d1619dc326855b003609cc0c4801187f210ac01480630946056c0ac84550792020c00882a904a5006e037869f008e00a434586770ab6199423a860500c6020c213850f02b211542498247003501be238806e808f1a94023823280eb01fc00784be808f142c023400180021622037c0290d15011e023868a8027004c0d08165033d001e00382a080db001c03a406788da023a008c42901061c3c25284a703aa004424981590861014613283f701d500e623b8008805700e4015404182c600aa01fc185005500f6202802a806b102c015403187a609c2007c3d304dd001e004800708fa003c033806f00da00c416a8090806311d4313401181321f72007c5490a9e00c407a853e800f150c020803d001211dc003800f0ada0a1c1854007800e15b4007c06700de01b4014846d0c4d001e01e803f03f2001c1008536800f00fc008800f000e0024247855908ee0104258843b006a149402883e90ac90146247800908ee12c422084b3072e1bec01485490a9e04443a980510e0d00d6008813f006902460088007001e023e014852a805700ac03b86ae805711b4015400589360012046c2e505d203f2045c33b0819011e02b8046810b11d400e404b80c2012a00dc42b0035020e04580ba8103070c37b84950386015c373842909460ab41b983c30696118203fc059065a080406e84bf0dc606fc07c407b8216047a002c01f0e3208542588419029201fc00240798902100203bc48f001211dc04f406b88d611b400e406989120022032c35f02722012031c42b058a128a02fc4290bd501761bd84ca808b056c40d40278d76018c050401d805217940048585008a169c2e3801d08de180401383870c8a154c33783a308ee03d430c8201023212cc38b849b03ae18bc0448130808b00a4022868d0c8a154c337846f00e2180201ac00f000e14ba013c00908ee00040238584803b002423b8027003a00d2013c0270d19016e01485e480ab00a43304051855a0dca027c1770f19012e0608124808b1a4c021c7f10d1900ae014868e801300ac238802b08da0024152403b84c209ba015c00900521a42004c4670056015c00484f300ae) (ReplayFast.packedGroup 4 0xbc02384f500f6022400fc09d010601140ed4017805e00740ab8017003e019c01a80510212087401c8120806b074c01681da803700d401b803d002e0102006c1d301220074002862f0d26003400d803d005a200a030c09102860072020c02f043a01c402880410212019a002c20f0009013e2af8651009d017e01484750d1901760928050805b025c04a8600804f00b4013405b8172014202ac06f00a300a42d3846d08e216cc3f885ac809f0044026c49b0141012e014868c804f01ec013400380fe000a013c0270005004e00980028093012c00140478e42000a016c02d000501060398002807b01f40014025804a000a01dc165000500e60d38002806f068c0014035886a000a019c061000500c60d08002805f089c001401f82d2000a00bc15f000500561128002802302bc01c400f818202cc29040038006175c01485e50bb614e423a800b0ba9000e004802f0a72000c2b9800f0bd600442ef83fd002a17c421480830a1e018c21584550926056400b83c8802300442f8801580520542008c273001e17ac001857300120044017400f805211c42f24003802a05dc2da800705da007c2f580330062038c004802f00ae0fcc001843f020217941ef82f30116003a00ac5b5003e17ac01980070012005420780510bbd005600f85eb0b6a))) (q (q (ReplayFast.packedGroup 3 0xc32d856b0021007e23a8016802b05fc02c8024802700340188013002a087200ec11f00a100660198050802b042c028400f82120142001c029000611c40148003001e005423687f10ad6196c0264015827e01440148003001e1fc40a1806f003618ec00a803b0032009c0248554801f050c09f80510052000c037804f0c6a005401d800f004e0124290401b88da005a00cc0c10166155200bc0290005003600a8050800b076c00c81d4800701dc00180510d2619142a9846f00d6052c00b860080070014317869300c201a4001800d0c01005e016801e801b1a4c002862f0b8e024400e868d001a005c2a986450036) (ReplayFast.packedGroup 2 0x16c000838f001a19c431a400d8026003400e805d001e004200ac49f0009004600c8520800b005c00f801b0d56183400185910ad6196c012800b0c460b542e98201000e004431d80d5000a0fb43368023002a010a002c003040200fc07380530322055c03881d5000a008422e824c804b0fe400440118c1a)) (q (ReplayFast.packedGroup 1 0x400a86ab0012017c30380030b16002c30f85cd014e001a005c05f0c0e19442af800a8003005400484890972017c30380570006162c02580550056) (ReplayFast.packedGroup 0 0x1708e200043f880048003005435580010ca2157c1b880648003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h56 h58 h63 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u24 := (R (R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u16 := (R (R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u8 := (R u24 (R u16 (R u7 Z342 7) 16) 24)
  have u80 := (R u16 Z758 16)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1428,Z2675,Z4025⟩,⟨(R u1 Z398 1),Z1848,(R u63 (R u57 Z3011 57) 63),Z4126⟩,⟨Z605,(R (R Z2217 u105 105) u123 123),Z3613,Z605⟩,⟨Z947,Z2368,Z3949,Z947⟩⟩,⟨⟨(R u1 Z44 1),Z1532,(R (R Z2748 u113 113) u125 125),Z4047⟩,⟨Z458,(R u101 Z1898 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4148⟩,⟨(R Z702 u80 80),Z2237,Z3756,(R Z702 u80 80)⟩,⟨Z1054,(R Z2432 u127 127),Z3968,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u65 Z1692 65) 101),(R u63 Z2817 63),Z4082⟩,⟨Z484,(R u101 (R u71 Z1999 71) 101),Z3318,Z484⟩,⟨(R u32 (R u16 Z774 16) 32),Z2267,Z3905,(R u32 (R u16 Z774 16) 32)⟩,⟨(R u57 Z1239 57),Z2547,(R Z3987 u20 20),(R u57 Z1239 57)⟩⟩,⟨⟨Z290,Z1763,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4105⟩,⟨Z540,(R (R Z2142 u58 58) u170 170),Z3390,Z540⟩,⟨Z892,Z2340,Z3928,Z892⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R Z2641 u113 113) u123 123),(R Z4006 u22 22),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1440,Z2682,Z4029⟩,⟨Z440,Z1865,Z3052,Z4132⟩,⟨Z631,(R Z2221 u123 123),Z3645,Z631⟩,⟨Z958,Z2373,Z3953,Z958⟩⟩,⟨⟨(R u65 Z66 65),Z1536,Z2758,Z4053⟩,⟨Z462,(R u37 Z1910 37),(R u122 Z3201 122),Z4155⟩,⟨(R u16 (R u7 Z710 7) 16),Z2242,Z3866,(R u16 (R u7 Z710 7) 16)⟩,⟨Z1121,(R (R Z2456 u64 64) u176 176),Z3972,Z1121⟩⟩,⟨⟨Z179,Z1726,(R u56 (R u24 Z2869 24) 56),Z4087⟩,⟨Z493,(R u56 Z2028 56),Z3323,Z493⟩,⟨(R u1 Z817 1),(R u37 Z2278 37),Z3913,(R u1 Z817 1)⟩,⟨(R u57 Z1248 57),(R (R Z2562 u58 58) u178 178),(R Z3991 u20 20),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1791,(R u122 (R u121 Z2976 121) 122),Z4109⟩,⟨Z574,Z2161,Z3424,Z574⟩,⟨Z902,Z2345,Z3934,Z902⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R Z2646 u113 113) u123 123),(R Z4010 u22 22),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1468 u30 30) u31 31) u157 157),Z2693,Z4036⟩,⟨Z447,Z1869,(R u57 Z3110 57),Z4137⟩,⟨Z652,Z2225,Z3663,Z652⟩,⟨(R Z1017 u88 88),(R u63 Z2388 63),Z3958,(R Z1017 u88 88)⟩⟩,⟨⟨Z88,Z1591,Z2770,Z4057⟩,⟨Z472,(R u101 Z1936 101),(R (R (R u63 (R Z3233 u31 31) 63) u64 64) u191 191),Z4165⟩,⟨(R u71 Z746 71),Z2255,Z3897,(R u71 Z746 71)⟩,⟨Z1127,(R Z2485 u80 80),Z3977,Z1127⟩⟩,⟨⟨Z183,Z1732,(R u57 Z2921 57),Z4091⟩,⟨Z514,(R u57 Z2074 57),Z3328,Z514⟩,⟨(R u65 Z840 65),(R u101 Z2317 101),Z3920,(R u65 Z840 65)⟩,⟨(R u57 Z1254 57),(R Z2590 u113 113),(R Z3996 u20 20),(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z330 71),Z1817,(R u122 (R u121 Z2980 121) 122),Z4115⟩,⟨Z588,Z2183,Z3443,Z588⟩,⟨Z906,Z2349,(R Z3940 u20 20),Z906⟩,⟨Z1384,Z2650,(R Z4015 u22 22),Z1384⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1495 u89 89) u125 125),(R u37 Z2716 37),Z4041⟩,⟨Z454,(R u101 Z1890 101),(R u63 (R u57 Z3117 57) 63),Z4142⟩,⟨Z685,Z2231,Z3742,Z685⟩,⟨(R Z1022 u88 88),(R u63 Z2401 63),Z3963,(R Z1022 u88 88)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1666 1) 37),Z2799,Z4062⟩,⟨Z479,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3312 u96 96) u120 120) u127 127),Z479⟩,⟨(R u32 (R u16 Z761 16) 32),Z2262,(R Z3901 u22 22),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u71 Z1171 71),(R u57 Z2499 57),(R Z3982 u20 20),(R u71 Z1171 71)⟩⟩,⟨⟨Z187,Z1752,(R u57 Z2925 57),Z4098⟩,⟨Z523,Z2135,Z3384,Z523⟩,⟨Z873,Z2332,Z3924,Z873⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2615 u179 179),(R Z4001 u22 22),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1841 u164 164),(R u57 Z3001 57),Z4119⟩,⟨Z596,(R Z2194 u171 171),Z3500,Z596⟩,⟨Z932,Z2359,Z3944,Z932⟩,⟨(R (R Z1391 u89 89) u123 123),(R u56 Z2658 56),Z4021,(R (R Z1391 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1429,Z2676,Z4026⟩,⟨(R u1 Z401 1),Z1852,(R u63 (R u57 Z3012 57) 63),Z4127⟩,⟨(R Z621 u5 5),(R Z2218 u105 105),Z3632,(R Z621 u5 5)⟩,⟨Z948,Z2369,Z3950,Z948⟩⟩,⟨⟨(R u1 Z45 1),Z1533,Z2753,Z4048⟩,⟨Z459,(R u101 Z1899 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4150⟩,⟨Z703,Z2238,Z3757,Z703⟩,⟨Z1058,Z2435,Z3969,Z1058⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1698 65) 101),(R (R Z2856 u120 120) u127 127),Z4084⟩,⟨Z485,(R u101 (R u71 Z2000 71) 101),Z3319,Z485⟩,⟨(R u32 (R u16 Z777 16) 32),Z2268,Z3906,(R u32 (R u16 Z777 16) 32)⟩,⟨(R u57 Z1242 57),Z2548,(R Z3988 u20 20),(R u57 Z1242 57)⟩⟩,⟨⟨Z293,Z1765,(R u122 (R u121 Z2973 121) 122),Z4106⟩,⟨Z546,(R (R Z2143 u58 58) u170 170),Z3412,Z546⟩,⟨Z894,Z2341,Z3929,Z894⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R Z2642 u113 113) u123 123),(R Z4007 u22 22),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1442 u96 96),Z2683,Z4031⟩,⟨Z443,Z1866,(R u122 Z3092 122),Z4133⟩,⟨Z635,(R (R Z2222 u105 105) u123 123),Z3647,Z635⟩,⟨Z961,Z2375,Z3954,Z961⟩⟩,⟨⟨(R u65 Z69 65),Z1543,(R u56 Z2764 56),Z4054⟩,⟨Z467,(R u37 Z1911 37),(R Z3208 u125 125),Z4156⟩,⟨(R u16 (R u7 Z714 7) 16),Z2252,Z3868,(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1123 u88 88),Z2469,Z3973,(R Z1123 u88 88)⟩⟩,⟨⟨Z180,Z1727,(R u56 (R u24 Z2875 24) 56),Z4088⟩,⟨Z503,Z2055,Z3324,Z503⟩,⟨(R u1 Z819 1),(R u37 Z2281 37),Z3916,(R u1 Z819 1)⟩,⟨(R u57 Z1250 57),(R (R Z2563 u58 58) u178 178),(R Z3992 u20 20),(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z322 71),Z1799,(R u122 (R u121 Z2977 121) 122),Z4111⟩,⟨Z576,(R Z2165 u105 105),Z3425,Z576⟩,⟨Z903,Z2346,Z3935,Z903⟩,⟨Z1372,Z2647,(R Z4011 u22 22),Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1469 u30 30) u31 31) u157 157),(R Z2699 u120 120),Z4037⟩,⟨Z450,Z1870,(R u57 Z3111 57),Z4138⟩,⟨(R u16 Z653 16),Z2226,Z3665,(R u16 Z653 16)⟩,⟨(R Z1018 u88 88),Z2389,(R Z3960 u20 20),(R Z1018 u88 88)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1603 u96 96) u127 127),Z2786,Z4058⟩,⟨Z473,Z1958,(R (R (R u63 (R Z3234 u31 31) 63) u64 64) u191 191),Z473⟩,⟨(R u71 Z748 71),Z2256,Z3898,(R u71 Z748 71)⟩,⟨(R Z1128 u88 88),(R u57 Z2490 57),Z3978,(R Z1128 u88 88)⟩⟩,⟨⟨Z184,Z1734,(R u57 Z2922 57),Z4092⟩,⟨Z515,(R u57 Z2080 57),Z3351,Z515⟩,⟨(R u65 Z849 65),(R (R Z2325 u105 105) u125 125),Z3921,(R u65 Z849 65)⟩,⟨Z1288,Z2594,(R Z3997 u20 20),Z1288⟩⟩,⟨⟨(R u71 Z331 71),Z1818,(R u122 (R u121 Z2981 121) 122),Z4116⟩,⟨(R Z593 u80 80),Z2188,Z3469,(R Z593 u80 80)⟩,⟨Z912,Z2351,(R Z3941 u22 22),Z912⟩,⟨(R Z1388 u89 89),(R u56 Z2652 56),Z4017,(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1496 u89 89) u125 125),(R u101 Z2729 101),Z4042⟩,⟨Z455,(R u101 Z1892 101),(R u63 (R u57 Z3118 57) 63),Z4144⟩,⟨(R Z699 u80 80),Z2234,Z3745,(R Z699 u80 80)⟩,⟨Z1023,Z2404,Z3964,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1672 1) 37),Z2806,Z4063⟩,⟨Z480,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3314 u96 96) u120 120) u127 127),Z480⟩,⟨(R u32 (R u16 Z764 16) 32),Z2264,(R Z3902 u22 22),(R u32 (R u16 Z764 16) 32)⟩,⟨(R u71 Z1172 71),(R u57 Z2503 57),(R Z3983 u20 20),(R u71 Z1172 71)⟩⟩,⟨⟨Z190,Z1754,(R u57 Z2926 57),Z4099⟩,⟨Z525,(R (R Z2138 u58 58) u170 170),Z3385,Z525⟩,⟨Z884,Z2335,Z3925,Z884⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2616 u179 179),(R Z4003 u22 22),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z387,(R Z1842 u164 164),(R u57 Z3002 57),Z4120⟩,⟨(R Z597 u80 80),(R Z2195 u171 171),Z3501,(R Z597 u80 80)⟩,⟨(R (R Z938 u20 20) u23 23),Z2362,Z3946,(R (R Z938 u20 20) u23 23)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u56 Z2659 56),Z4022,(R (R Z1393 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1430,Z2677,Z4027⟩,⟨(R u65 Z418 65),Z1853,(R u57 Z3013 57),Z4128⟩,⟨Z626,(R (R Z2219 u105 105) u123 123),Z3641,Z626⟩,⟨Z952,Z2370,Z3951,Z952⟩⟩,⟨⟨(R u65 Z62 65),Z1534,(R u56 Z2754 56),Z4051⟩,⟨Z460,(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4151⟩,⟨(R Z704 u80 80),Z2239,Z3823,(R Z704 u80 80)⟩,⟨Z1067,(R u16 Z2439 16),Z3970,Z1067⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z1712,(R u56 Z2862 56),Z4085⟩,⟨Z490,Z2022,Z3321,Z490⟩,⟨(R u16 (R Z780 u8 8) 16),Z2269,Z3907,(R u16 (R Z780 u8 8) 16)⟩,⟨(R u57 Z1244 57),Z2551,(R Z3989 u20 20),(R u57 Z1244 57)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u8 8) u23 23),Z1773,(R u122 (R u121 Z2974 121) 122),Z4107⟩,⟨(R u16 Z547 16),Z2154,Z3415,(R u16 Z547 16)⟩,⟨Z897,Z2342,Z3930,Z897⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z2644 u113 113) u123 123),(R Z4008 u22 22),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1443 u96 96),Z2688,Z4032⟩,⟨Z444,Z1867,(R Z3103 u123 123),Z4134⟩,⟨Z637,Z2223,Z3651,Z637⟩,⟨Z966,Z2376,Z3955,Z966⟩⟩,⟨⟨(R u65 Z70 65),Z1546,(R u56 Z2765 56),Z4055⟩,⟨Z469,(R u37 Z1913 37),(R u63 Z3225 63),Z4159⟩,⟨(R u7 Z723 7),Z2253,Z3895,(R u7 Z723 7)⟩,⟨(R Z1124 u88 88),(R Z2483 u80 80),Z3974,(R Z1124 u88 88)⟩⟩,⟨⟨Z181,Z1728,(R u57 Z2919 57),Z4089⟩,⟨Z509,(R u57 Z2067 57),Z3325,Z509⟩,⟨(R u1 Z827 1),(R u37 Z2291 37),Z3918,(R u1 Z827 1)⟩,⟨(R u57 Z1251 57),(R (R Z2565 u58 58) u178 178),(R Z3993 u20 20),(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1813,(R u122 (R u121 Z2978 121) 122),Z4112⟩,⟨Z581,Z2170,Z3427,Z581⟩,⟨Z904,Z2347,Z3936,Z904⟩,⟨Z1373,(R u56 Z2648 56),(R Z4012 u22 22),Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1470 u30 30) u31 31) u157 157),(R u37 Z2703 37),Z4039⟩,⟨Z452,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),Z4140⟩,⟨Z659,Z2228,Z3666,Z659⟩,⟨Z1020,(R u63 Z2392 63),(R Z3961 u22 22),Z1020⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1604 u96 96) u127 127),Z2788,Z4059⟩,⟨Z477,(R u37 (R u7 Z1962 7) 37),(R (R (R u63 (R Z3235 u31 31) 63) u64 64) u191 191),Z477⟩,⟨(R u71 Z749 71),Z2258,(R Z3899 u20 20),(R u71 Z749 71)⟩,⟨(R u71 Z1167 71),(R u57 Z2493 57),(R (R Z3980 u20 20) u22 22),(R u71 Z1167 71)⟩⟩,⟨⟨Z185,Z1735,(R u57 Z2923 57),Z4094⟩,⟨Z520,Z2117,Z3359,Z520⟩,⟨(R (R Z859 u89 89) u113 113),Z2329,Z3922,(R (R Z859 u89 89) u113 113)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2607,(R Z3999 u22 22),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1819,(R u122 (R u121 Z2982 121) 122),Z4117⟩,⟨(R Z594 u80 80),(R Z2191 u171 171),Z3488,(R Z594 u80 80)⟩,⟨Z916,Z2353,Z3942,Z916⟩,⟨(R (R Z1389 u89 89) u123 123),(R u56 Z2653 56),Z4018,(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1498 u89 89) u125 125),(R u101 Z2736 101),Z4043⟩,⟨Z456,(R u101 Z1895 101),(R u57 Z3124 57),Z4145⟩,⟨(R Z700 u80 80),Z2235,Z3746,(R Z700 u80 80)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),Z2415,Z3966,(R (R (R Z1046 u5 5) u22 22) u23 23)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u1 Z1677 1) 37),(R u63 (R u56 Z2808 56) 63),Z4079⟩,⟨Z481,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3315 u96 96) u120 120) u127 127),Z481⟩,⟨(R u32 (R u16 Z768 16) 32),Z2265,Z3903,(R u32 (R u16 Z768 16) 32)⟩,⟨(R u71 Z1174 71),Z2541,(R Z3985 u20 20),(R u71 Z1174 71)⟩⟩,⟨⟨Z284,Z1756,(R u57 Z2927 57),Z4100⟩,⟨Z529,(R (R Z2140 u58 58) u170 170),Z3386,Z529⟩,⟨(R (R Z887 u20 20) u22 22),Z2336,Z3926,(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1335 u89 89),(R Z2618 u179 179),(R Z4004 u22 22),(R Z1335 u89 89)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1843 u164 164),(R u57 Z3003 57),Z4121⟩,⟨(R Z598 u80 80),Z2205,Z3505,(R Z598 u80 80)⟩,⟨(R (R Z940 u20 20) u23 23),Z2365,Z3947,(R (R Z940 u20 20) u23 23)⟩,⟨Z1422,Z2661,Z4023,Z1422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1434,Z2681,Z4028⟩,⟨(R (R Z436 u89 89) u105 105),Z1854,(R u57 Z3015 57),Z4129⟩,⟨Z628,(R (R Z2220 u105 105) u123 123),Z3644,Z628⟩,⟨Z954,Z2371,Z3952,Z954⟩⟩,⟨⟨(R u65 Z63 65),Z1535,(R u56 Z2755 56),Z4052⟩,⟨Z461,(R u37 Z1906 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4153⟩,⟨(R u16 (R u7 Z707 7) 16),Z2240,Z3854,(R u16 (R u7 Z707 7) 16)⟩,⟨Z1108,(R u16 Z2442 16),Z3971,Z1108⟩⟩,⟨⟨Z178,Z1724,(R u56 (R u24 Z2863 24) 56),Z4086⟩,⟨Z491,(R u56 Z2025 56),Z3322,Z491⟩,⟨(R u1 Z814 1),Z2270,Z3908,(R u1 Z814 1)⟩,⟨(R u57 Z1245 57),Z2560,(R Z3990 u20 20),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z319 71),Z1788,(R u122 (R u121 Z2975 121) 122),Z4108⟩,⟨(R (R Z570 u28 28) u140 140),(R u122 Z2155 122),Z3417,(R (R Z570 u28 28) u140 140)⟩,⟨Z901,Z2343,Z3933,Z901⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z2645 u123 123),(R Z4009 u22 22),(R (R Z1365 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1447,Z2689,Z4034⟩,⟨Z446,Z1868,(R u63 (R u57 Z3106 57) 63),Z4135⟩,⟨(R Z647 u69 69),Z2224,Z3661,(R Z647 u69 69)⟩,⟨Z1004,Z2382,Z3957,Z1004⟩⟩,⟨⟨Z87,Z1590,(R u56 Z2767 56),Z4056⟩,⟨Z470,(R u101 Z1932 101),(R (R (R u63 Z3232 63) u64 64) u191 191),Z4160⟩,⟨(R u71 Z745 71),Z2254,Z3896,(R u71 Z745 71)⟩,⟨(R Z1126 u88 88),(R Z2484 u80 80),Z3975,(R Z1126 u88 88)⟩⟩,⟨⟨Z182,Z1729,(R u57 Z2920 57),Z4090⟩,⟨Z512,(R u57 Z2070 57),Z3327,Z512⟩,⟨(R Z833 u145 145),(R u101 Z2311 101),Z3919,(R Z833 u145 145)⟩,⟨(R u57 Z1253 57),(R (R Z2567 u58 58) u178 178),(R Z3994 u20 20),(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z328 71),Z1814,(R u122 (R u121 Z2979 121) 122),Z4114⟩,⟨Z587,Z2175,Z3430,Z587⟩,⟨Z905,Z2348,Z3939,Z905⟩,⟨Z1375,Z2649,(R Z4014 u22 22),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1487,(R u37 Z2712 37),Z4040⟩,⟨Z453,(R u101 Z1889 101),(R u63 (R u57 Z3116 57) 63),Z4141⟩,⟨(R u16 Z665 16),Z2229,Z3670,(R u16 Z665 16)⟩,⟨(R Z1021 u88 88),(R u63 Z2394 63),Z3962,(R Z1021 u88 88)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1659,Z2798,Z4060⟩,⟨Z478,(R u37 (R u7 Z1971 7) 37),(R (R (R u63 (R Z3236 u31 31) 63) u64 64) u191 191),Z478⟩,⟨(R u71 Z751 71),Z2259,(R Z3900 u20 20),(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),(R u57 Z2497 57),(R Z3981 u20 20),(R u71 Z1169 71)⟩⟩,⟨⟨Z186,Z1751,(R u57 Z2924 57),Z4097⟩,⟨Z522,Z2126,Z3382,Z522⟩,⟨Z864,Z2330,Z3923,Z864⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2613,(R Z4000 u22 22),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1839 u164 164),(R u63 (R u57 Z3000 57) 63),Z4118⟩,⟨(R Z595 u80 80),(R Z2193 u171 171),Z3495,(R Z595 u80 80)⟩,⟨Z917,Z2358,Z3943,Z917⟩,⟨(R (R Z1390 u89 89) u123 123),Z2655,Z4020,(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1531,(R u101 Z2742 101),Z4044⟩,⟨Z457,(R u101 Z1896 101),Z3158,Z4147⟩,⟨(R Z701 u80 80),Z2236,Z3754,(R Z701 u80 80)⟩,⟨Z1051,Z2421,Z3967,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u1 Z1678 1) 37),(R u63 (R u56 Z2811 56) 63),Z4080⟩,⟨Z483,(R u101 (R u71 Z1997 71) 101),Z3317,Z483⟩,⟨(R u32 (R u16 Z770 16) 32),Z2266,Z3904,(R u32 (R u16 Z770 16) 32)⟩,⟨(R u71 Z1175 71),Z2542,(R Z3986 u20 20),(R u71 Z1175 71)⟩⟩,⟨⟨Z287,Z1759,(R u57 Z2928 57),Z4104⟩,⟨Z535,(R (R Z2141 u58 58) u170 170),Z3388,Z535⟩,⟨Z891,Z2339,Z3927,Z891⟩,⟨Z1341,(R Z2619 u179 179),(R Z4005 u22 22),Z1341⟩⟩,⟨⟨(R u1 Z392 1),(R Z1844 u164 164),(R u63 (R u57 Z3010 57) 63),Z4123⟩,⟨Z599,Z2214,Z3524,Z599⟩,⟨Z945,Z2367,Z3948,Z945⟩,⟨Z1423,(R u56 Z2664 56),Z4024,Z1423⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
