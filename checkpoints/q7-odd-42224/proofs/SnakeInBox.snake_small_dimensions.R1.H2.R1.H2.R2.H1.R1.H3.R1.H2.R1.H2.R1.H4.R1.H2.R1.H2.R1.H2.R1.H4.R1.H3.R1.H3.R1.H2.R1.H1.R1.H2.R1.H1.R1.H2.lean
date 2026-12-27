import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2472809 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 91277957943850287122169894) (lf 8855446076609906966672) (lf 69826438291503)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (lf 106115288719513) (lf 6376087579) (lf 17114816699)) (node (node (lf 837756402579759250) (lf 105565330604086) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866527) (lf 1013431976714764496) (lf 3211535)) (node (node (lf 12013887651) (lf 14362992726) (lf 12013887651) (lf 12013887651)) (lf 128107132035209) (lf 128108608659625) (lf 3195205))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (lf 62126769446959) (lf 1810629) (lf 70926084202545)) (node (node (lf 47830433718291) (lf 11274715176) (lf 47830433718291) (lf 47830433718291)) (lf 172627486793754) (lf 68725987057693) (lf 14093889002892771967038)) (node (node (lf 86441664369572614550798358) (lf 12482895930) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953575601) (lf 15906676963) (lf 3391773)) (node (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (lf 1925315) (lf 136904835670185) (lf 3342667))) (node (node (node (lf 756688309946753158) (lf 15435874311) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030833321) (lf 66526963769431) (lf 1085498367919587504)) (node (node (lf 7895918115861830975622) (lf 11543150636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105565599924380) (lf 69825498701915) (lf 70927023808609)) (node (node (lf 35736342732825) (lf 125357211287616) (lf 35736342732825) (lf 35736342732825)) (lf 11953940561512599404548) (lf 131407277777063) (lf 3309867)) (node (node (lf 1333122667527872550) (lf 139653278580836) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 647239) (lf 68727060930661) (lf 3473761))) (node (node (node (lf 1695919) (lf 10201096216) (lf 1695919) (lf 1695919)) (lf 170428463505446) (lf 136903762043081) (lf 1024053)) (node (node (lf 10805780617) (lf 12482723892) (lf 10805780617) (lf 10805780617)) (lf 69823216705583) (lf 9371954918371161129118) (lf 3195139)) (node (node (lf 123708011454621) (lf 16643981379) (lf 123708011454621) (lf 123708011454621)) (lf 57729796874311) (lf 66527500754985) (lf 3473719)) (node (lf 837765199746654370) (lf 101553310987325458780586000) (lf 132507057823917) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 14698602707) (lf 140203907735787)) (node (node (lf 1466515) (lf 109961632350236) (lf 1466515) (lf 1466515)) (lf 136901614297241) (lf 16846135515) (lf 1711438235534458972)) (node (node (lf 1279039888305635340) (lf 13893025846) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 9371810785588751483038) (lf 1013431976446263456) (lf 3326223)) (node (node (lf 15369347235) (lf 15302516836) (lf 15369347235) (lf 15369347235)) (lf 8560262138234951729288) (lf 136904835915977) (lf 3227975))) (node (node (node (lf 22541666164741) (lf 12214919222) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605713) (lf 1540282755513507862) (lf 111225898279995991999184944)) (node (node (lf 47832446984211) (lf 13087604776) (lf 47832446984211) (lf 47832446984211)) (lf 12819325083) (lf 15101305037) (lf 140204578693311)) (node (node (lf 10671579287) (lf 125356808634426) (lf 10671579287) (lf 10671579287)) (lf 565315) (lf 1062977070778040516) (lf 3522847)) (node (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 6241787981) (lf 1925227) (lf 3424599))) (node (node (node (lf 42334217805837) (lf 16643981319) (lf 42334217805837) (lf 42334217805837)) (lf 132503030800529) (lf 66526426882073) (lf 1085497268139327664)) (node (node (lf 1261025489527685128) (lf 13087637548) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1564735) (lf 69825364451415) (lf 70927023611969)) (node (node (lf 53330676293661) (lf 138551351017536) (lf 53330676293661) (lf 53330676293661)) (lf 15369609413) (lf 1044962122311188646) (lf 3522861)) (node (node (lf 11879653543) (lf 139653412798566) (lf 11879653543) (lf 11879653543)) (lf 1695943) (lf 68727060930605) (lf 3391845))) (node (node (node (lf 5435957261) (lf 13892780056) (lf 5435957261) (lf 5435957261)) (lf 105015777091763) (lf 16711950553) (lf 136904835801273)) (node (node (lf 14564139161) (lf 13422362676) (lf 14564139161) (lf 14564139161)) (lf 96114251527134608856825886) (lf 53332690051153) (lf 3375365)) (node (node (lf 123708011454609) (lf 17047249022) (lf 123708011454609) (lf 123708011454609)) (lf 48933703852041) (lf 62129454227497) (lf 3391803)) (node (lf 59926672416811) (lf 132505178579145) (lf 139104127590605) (lf 3457393)))) (node (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (lf 16040452263) (lf 14564352197) (lf 140203773485287)) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (lf 136901614182553) (lf 14698569883) (lf 16980484317)) (node (node (lf 1286299) (lf 126456051843126) (lf 1286299) (lf 1286299)) (lf 70922862469153) (lf 15369789603) (lf 3375385)) (node (node (lf 15302230178) (lf 16107823216) (lf 15302230178) (lf 15302230178)) (lf 12175328519692063703106) (lf 132506789388489) (lf 3424585))) (node (node (node (lf 40133852274697) (lf 13422878792) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446953) (lf 122610110881943) (lf 111225898279994892218925104)) (node (node (lf 118207768879251) (lf 117659019165736) (lf 118207768879251) (lf 118207768879251)) (lf 16980123835) (lf 139103322218653) (lf 140204511576254)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 1728707) (lf 61029808136231) (lf 3260711)) (node (node (lf 127005875298467) (lf 131956428636256) (lf 127005875298467) (lf 127005875298467)) (lf 14027432133) (lf 16040960235) (lf 3391835))) (node (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388643) (lf 66526426767385) (lf 1859795)) (node (node (lf 10330573015638421454856) (lf 123156845821996) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35738356211759) (lf 123710025195735) (lf 70926889525313)) (node (node (lf 53330676293649) (lf 14362001475) (lf 53330676293649) (lf 53330676293649)) (lf 98530627489893313900199942) (lf 62129454243941) (lf 3391797)) (node (node (lf 12416524425) (lf 138555109113976) (lf 12416524425) (lf 12416524425)) (lf 53331750395977) (lf 110016824868412175078228012) (lf 3506535))) (node (node (node (lf 10805715081) (lf 126454038577176) (lf 10805715081) (lf 10805715081)) (lf 105015777091735) (lf 16711884953) (lf 136904768684216)) (node (node (lf 32437673631771) (lf 15033172020) (lf 32437673631771) (lf 32437673631771)) (lf 106115691372719) (lf 106389051217826615441096736) (lf 3482023)) (node (node (lf 159432004911139) (lf 123158724870216) (lf 159432004911139) (lf 159432004911139)) (lf 99135754527523827993837576) (lf 66528037642313) (lf 3375425)) (node (lf 11879686315) (lf 132505178579089) (lf 9298240007368015970476) (lf 3252619)))) (node (node (node (node (lf 188423) (lf 10200743943) (lf 188423) (lf 188423)) (lf 35737416622125) (lf 1728709) (lf 9372026984762365821102)) (node (node (lf 1286297) (lf 136349911810076) (lf 1286297) (lf 1286297)) (lf 1116998273120665752) (lf 68725987057755) (lf 69826438225983)) (node (node (lf 2214846491) (lf 139650191573046) (lf 2214846491) (lf 2214846491)) (lf 11806492703664705503264) (lf 1876069) (lf 3490073)) (node (node (lf 56627600613411) (lf 16913129596) (lf 56627600613411) (lf 56627600613411)) (lf 1925325) (lf 128108474212521) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 14362402902) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783081) (lf 999917878962077846) (lf 132507192074417)) (node (node (lf 100615985488019) (lf 131952670539816) (lf 100615985488019) (lf 100615985488019)) (lf 12953428125) (lf 139103053652125) (lf 70927023841393)) (node (node (lf 53328528793629) (lf 12885549120) (lf 53328528793629) (lf 53328528793629)) (lf 42336097181701) (lf 1612345848116068390) (lf 3424553)) (node (node (lf 8486322024707295297670) (lf 126459138850916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15906480325) (lf 9224444023324234498218) (lf 3342687))) (node (node (node (lf 1302663) (lf 10200973336) (lf 1302663) (lf 1302663)) (lf 837769598262853778) (lf 14564384921) (lf 1024121)) (node (node (lf 12416393367) (lf 136350985551916) (lf 12416393367) (lf 12416393367)) (lf 69823350956063) (lf 140202699612375) (lf 70926620958785)) (node (node (lf 123705863954585) (lf 15435874371) (lf 123705863954585) (lf 123705863954585)) (lf 7896134315035445444742) (lf 66528037642343) (lf 3522869)) (node (lf 32438747504683) (lf 62128917192777) (lf 139104127639781) (lf 3457387))) (node (node (node (lf 14027071633) (lf 139648178307096) (lf 14027071633) (lf 14027071633)) (lf 828762948696850582) (lf 136903761928345) (lf 16980599003)) (node (node (lf 50031738707987) (lf 16643981364) (lf 50031738707987) (lf 50031738707987)) (lf 140200686117023) (lf 106390194929469984315408416) (lf 3227913)) (node (node (lf 1859747) (lf 136352864600136) (lf 1859747) (lf 1859747)) (lf 128107132035271) (lf 108807456308923179341512744) (lf 3506497)) (node (lf 3288719399) (lf 132506252353681) (lf 69826572574823) (lf 3473785))))) (node (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 1761491) (lf 110620845065368920025317422)) (node (node (lf 150634838016019) (lf 102265050841116) (lf 150634838016019) (lf 150634838016019)) (lf 136902151184567) (lf 1558297154291458074) (lf 16846250171)) (node (node (lf 981871590655615122) (lf 13087719478) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551833775) (lf 8302034753247350751392) (lf 3244303)) (node (node (lf 15235113123) (lf 15033172047) (lf 15235113123) (lf 15235113123)) (lf 8560262142083443769540) (lf 136905372803303) (lf 3227973))) (node (node (node (lf 1368199) (lf 425991) (lf 1368199) (lf 1368199)) (lf 35737416605737) (lf 120960776290500) (lf 62129722695761)) (node (node (lf 30238650343447) (lf 100066832859176) (lf 30238650343447) (lf 30238650343447)) (lf 172627285327898) (lf 15101305051) (lf 1720444884026638398)) (node (node (lf 10805829783) (lf 13893058618) (lf 10805829783) (lf 10805829783)) (lf 12953526449) (lf 130307766132933) (lf 3490077)) (node (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 1925339) (lf 8855486620552901755048) (lf 3178833))) (node (node (node (lf 42332338626565) (lf 15436144742) (lf 42332338626565) (lf 42332338626565)) (lf 132503030833297) (lf 53332287348761) (lf 8892402629997261095088)) (node (node (lf 7896026205551422750854) (lf 100067101294636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 138551351525548) (lf 69825498701911) (lf 70927023808577)) (node (node (lf 53328528777241) (lf 126456722931776) (lf 53328528777241) (lf 53328528777241)) (lf 13758963909) (lf 131407143297191) (lf 3375405)) (node (node (lf 1333122667058085896) (lf 131956831289446) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 778319) (lf 62129722662989) (lf 3490145))) (node (node (node (lf 927837191354318982) (lf 13087473688) (lf 927837191354318982) (lf 927837191354318982)) (lf 170428463505430) (lf 119311441666201) (lf 827445)) (node (node (lf 12416458905) (lf 12885426228) (lf 12416458905) (lf 12416458905)) (lf 69823216705567) (lf 9371954918370892693662) (lf 3227907)) (node (node (lf 106113677861009) (lf 16644595832) (lf 106113677861009) (lf 106113677861009)) (lf 44535120453641) (lf 57731273269289) (lf 3506487)) (node (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 139104396091597) (lf 3375473)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 14430134419) (lf 140203907735783)) (node (node (lf 1728659) (lf 10469629980) (lf 1728659) (lf 1728659)) (lf 106115288604825) (lf 14967070931) (lf 139105067180253)) (node (node (lf 1279072873855819802) (lf 117659958689846) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 1581121) (lf 1013430876934635680) (lf 3358995)) (node (node (lf 15369347241) (lf 15435874383) (lf 15369347241) (lf 15369347241)) (lf 8560262142083443769480) (lf 136904835915945) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 12483354682) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446957) (lf 1540279456911376406) (lf 111225344864161882050265136)) (node (node (lf 47832447049751) (lf 109962437656616) (lf 47832447049751) (lf 47832447049751)) (lf 9224227823600260169882) (lf 16980386013) (lf 140203773386943)) (node (node (lf 12819095707) (lf 126456320278586) (lf 12819095707) (lf 12819095707)) (lf 581699) (lf 1892455) (lf 3277089)) (node (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 7315529805) (lf 7449976939) (lf 3473751))) (node (node (node (lf 9887797121270329483268) (lf 16644104312) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607889) (lf 66526963769417) (lf 2056419)) (node (node (lf 10330573015638421454856) (lf 109962706092076) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35738356244535) (lf 69825364418591) (lf 70926889590897)) (node (node (lf 35736342700049) (lf 139650862661696) (lf 35736342700049) (lf 35736342700049)) (lf 1026932878649893058) (lf 1071984270166769830) (lf 3440943)) (node (node (lf 12416524455) (lf 136355548954736) (lf 12416524455) (lf 12416524455)) (lf 1827023) (lf 62129722466349) (lf 3359079))) (node (node (node (lf 2214731785) (lf 117657945423896) (lf 2214731785) (lf 2214731785)) (lf 101717107957927) (lf 15101272217) (lf 16712007896)) (node (node (lf 101715631349897) (lf 647220) (lf 101715631349897) (lf 101715631349897)) (lf 96114251522628260181950494) (lf 70925010329681) (lf 3416479)) (node (node (lf 7084274890716363292816) (lf 13422420040) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 57729796874249) (lf 66527500738633) (lf 3522875)) (node (lf 1351139265060642858) (lf 114912724066449) (lf 139104127590573) (lf 3482023)))) (node (node (node (node (lf 1170973287317045253) (lf 3473791) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 16040583343) (lf 1777875) (lf 140203773485231)) (node (node (lf 14161240211) (lf 125354795368476) (lf 14161240211) (lf 14161240211)) (lf 864792845495894168) (lf 16846119067) (lf 139105000063196)) (node (node (lf 1319069) (lf 131953610063926) (lf 1319069) (lf 1319069)) (lf 1441187619047604256) (lf 15772475619) (lf 3408153)) (node (node (lf 15302230184) (lf 16643981391) (lf 15302230184) (lf 15302230184)) (lf 1695949) (lf 132506789388457) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 1105999) (lf 40134926016521) (lf 40134926016521)) (lf 62125695639569) (lf 999917878962176198) (lf 132507192107241)) (node (node (lf 100615985504407) (lf 123156577386536) (lf 100615985504407) (lf 100615985504407)) (lf 12550774941) (lf 16980353229) (lf 140203706269886)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 1859779) (lf 1612349146718330950) (lf 3326247)) (node (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (lf 14832771277) (lf 15906726115) (lf 3490139))) (node (node (node (lf 1187975) (lf 85772107743256) (lf 1187975) (lf 1187975)) (lf 12282388627) (lf 15101272279) (lf 1859763)) (node (node (lf 1261056276323049480) (lf 125355869110316) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 35738356211743) (lf 140202833862875) (lf 70926889394241)) (node (node (lf 87045020344130017658339344) (lf 14362894422) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 98531217785703672605851654) (lf 66527500755045) (lf 3424565)) (node (node (lf 15637881001) (lf 139654620758136) (lf 15637881001) (lf 15637881001)) (lf 62127843418185) (lf 132507057873125) (lf 3539303))) (node (node (node (lf 11879456905) (lf 131951596797976) (lf 11879456905) (lf 11879456905)) (lf 105015642841255) (lf 136904298930377) (lf 136904768684216)) (node (node (lf 32437539397651) (lf 15301640244) (lf 32437539397651) (lf 32437539397651)) (lf 106115691372703) (lf 106390194929471084095537184) (lf 3514795)) (node (node (lf 1368227) (lf 125357748158536) (lf 1368227) (lf 1368227)) (lf 99135754527527676485877768) (lf 66528037642281) (lf 3408193)) (node (lf 1417387) (lf 132506252353737) (lf 1957999) (lf 3375481)))) (node (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 62125695688749) (lf 14832836805) (lf 9372026984762097385646)) (node (node (lf 10470228114) (lf 138548935098396) (lf 10470228114) (lf 10470228114)) (lf 1531963) (lf 53332555816989) (lf 1720445434923434078)) (node (node (lf 4228128799) (lf 105565599039546) (lf 4228128799) (lf 4228128799)) (lf 11806492703664705503264) (lf 1603340847951945796) (lf 3522841)) (node (node (lf 30239724216359) (lf 17046683727) (lf 30239724216359) (lf 30239724216359)) (lf 1794255) (lf 136905372803273) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 15033491552) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849705) (lf 999917328870719638) (lf 132507057856721)) (node (node (lf 118209782145171) (lf 136350717116456) (lf 118209782145171) (lf 118209782145171)) (lf 16980123821) (lf 9298167940976811278492) (lf 70927023841377)) (node (node (lf 53328528793625) (lf 13893107776) (lf 53328528793625) (lf 53328528793625)) (lf 55530236715013) (lf 13208364209916567142438) (lf 3457321)) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 15906611405) (lf 1941613) (lf 3375457))) (node (node (node (lf 1433735) (lf 100065759117336) (lf 1433735) (lf 1433735)) (lf 2523189) (lf 123709622509769) (lf 991333)) (node (node (lf 14563877015) (lf 138550008840236) (lf 14563877015) (lf 14563877015)) (lf 34638576148527) (lf 140202699612319) (lf 70926084087873)) (node (node (lf 123708011454623) (lf 15436636262) (lf 123708011454623) (lf 123708011454623)) (lf 8486430125394151096454) (lf 62129454243913) (lf 3359031)) (node (lf 32438613270563) (lf 53331750363153) (lf 139104127639725) (lf 3309933))) (node (node (node (lf 14027202705) (lf 92369446043676) (lf 14027202705) (lf 14027202705)) (lf 855785096552431766) (lf 9150593986187843141784) (lf 16980598971)) (node (node (lf 10404368998033204142098) (lf 16912449588) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911309487) (lf 123710025212121) (lf 3244301)) (node (node (lf 11476983971) (lf 138551887888456) (lf 11476983971) (lf 11476983971)) (lf 128106595147913) (lf 132506789404901) (lf 3522881)) (node (lf 7449485359) (lf 8855446076609906966728) (lf 62129856897071) (lf 3506553))))) (node (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 1794259) (lf 110621361578709332567638062)) (node (node (lf 1237139) (lf 105563585773596) (lf 1237139) (lf 1237139)) (lf 101717107875993) (lf 14967087323) (lf 16846119099)) (node (node (lf 1286173) (lf 109963377180726) (lf 1286173) (lf 1286173)) (lf 140200551833759) (lf 1013431976714764448) (lf 3260687)) (node (node (lf 11611218083) (lf 15034081376) (lf 11611218083) (lf 11611218083)) (lf 7969930299079227113608) (lf 132506789404873) (lf 3162439))) (node (node (node (lf 1630343) (lf 1105972) (lf 1630343) (lf 1630343)) (lf 26941055115281) (lf 1761367) (lf 70926084186193)) (node (node (lf 47830836387863) (lf 102265856147496) (lf 47830836387863) (lf 47830836387863)) (lf 12819325107) (lf 139103322218715) (lf 140204578824415)) (node (node (lf 12819112095) (lf 117660227125306) (lf 12819112095) (lf 12819112095)) (lf 12953526433) (lf 15906709733) (lf 3522845)) (node (node (lf 88859811084653856798556166) (lf 131955757547606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1053962173398220994) (lf 9150634525732254580904) (lf 3244369))) (node (node (node (lf 24740957921293) (lf 16107044871) (lf 24740957921293) (lf 24740957921293)) (lf 106114751733905) (lf 66526426882121) (lf 1085498367919390896)) (node (node (lf 1253401) (lf 102266124582956) (lf 1253401) (lf 1253401)) (lf 138551351525532) (lf 53332690001951) (lf 70927023743073)) (node (node (lf 35736342732817) (lf 131954281152576) (lf 35736342732817) (lf 35736342732817)) (lf 125907840344261) (lf 1071984270166999238) (lf 3391789)) (node (node (lf 10920940892388331929608) (lf 136354877866086) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 909391) (lf 62129722662957) (lf 3514795))) (node (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (lf 170427993604118) (lf 136903762043033) (lf 2039929)) (node (node (lf 12416393353) (lf 548916) (lf 12416393353) (lf 12416393353)) (lf 69823216672815) (lf 9371950412022486253726) (lf 3252619)) (node (node (lf 123705863905425) (lf 16912449603) (lf 123705863905425) (lf 123705863905425)) (lf 48933166964745) (lf 66528037642341) (lf 3522871)) (node (lf 1417261) (lf 101553901350691461298487312) (lf 139104396091565) (lf 3408241)))) (node (node (node (node (lf 106663500726406) (lf 3383707) (lf 106663500726406) (lf 106663500726406)) (lf 16040452267) (lf 14698569875) (lf 132507192058031)) (node (node (lf 10403111059) (lf 13892812828) (lf 10403111059) (lf 10403111059)) (lf 136902151184553) (lf 16846151899) (lf 16980599021)) (node (node (lf 1279072873855819788) (lf 123157516910646) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 70922862583857) (lf 15504023779) (lf 3522835)) (node (node (lf 11544101026) (lf 15436734566) (lf 11544101026) (lf 11544101026)) (lf 8560262142083443753096) (lf 128108608430249) (lf 3375433))) (node (node (node (lf 40134925950981) (lf 12886007872) (lf 40134925950981) (lf 40134925950981)) (lf 62125695672337) (lf 12617996333166656798742) (lf 111225898279995991998988336)) (node (node (lf 84023517546408279781031942) (lf 11274936360) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953542829) (lf 15101304989) (lf 140204511707358)) (node (node (lf 14966579355) (lf 131953878499386) (lf 14966579355) (lf 14966579355)) (lf 1614019) (lf 61029942616103) (lf 3359011)) (node (node (lf 127005875314855) (lf 125359358771296) (lf 127005875314855) (lf 127005875314855)) (lf 6241755205) (lf 7449960491) (lf 3490135))) (node (node (node (lf 94568470151309) (lf 16912449543) (lf 94568470151309) (lf 94568470151309)) (lf 8855234388183685070992) (lf 53332287234073) (lf 2056403)) (node (node (lf 1261056276323049494) (lf 13892943916) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 35738356244511) (lf 105785658228184424664121374) (lf 70926889590849)) (node (node (lf 53328528744465) (lf 13422362691) (lf 53328528744465) (lf 53328528744465)) (lf 1630279) (lf 1071983720075411622) (lf 3457327)) (node (node (lf 15637749927) (lf 138554572243056) (lf 15637749927) (lf 15637749927)) (lf 1958095) (lf 68726792429613) (lf 3424615))) (node (node (node (lf 5435957257) (lf 123155503644696) (lf 5435957257) (lf 5435957257)) (lf 101717107957911) (lf 16711885001) (lf 16712007864)) (node (node (lf 7969822190145161576584) (lf 1695796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115691405495) (lf 70925010214945) (lf 3449251)) (node (node (lf 8264866511433774596240) (lf 13893173320) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 99135754527527676485877828) (lf 66527500738601) (lf 3277119)) (node (lf 11068532859376786292748) (lf 132506252353741) (lf 139104127393965) (lf 3506545)))) (node (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 14832787653) (lf 140203773452463)) (node (node (lf 1253523) (lf 126454307012636) (lf 1253523) (lf 1253523)) (lf 1116998273120780440) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 1286285) (lf 136351656640566) (lf 1286285) (lf 1286285)) (lf 1441222253865320496) (lf 15504007331) (lf 3424537)) (node (node (lf 1368103) (lf 16644694136) (lf 1368103) (lf 1368103)) (lf 1679555) (lf 136904835899593) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 1695879) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446929) (lf 999917878962176150) (lf 132507192107217)) (node (node (lf 118208171548823) (lf 125355600674856) (lf 118208171548823) (lf 118208171548823)) (lf 16980074669) (lf 14832738461) (lf 1148555359906676926)) (node (node (lf 1318945) (lf 13087801408) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 1612349146718330918) (lf 3375401)) (node (node (lf 6715398561535624495238) (lf 138553498501216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15906513101) (lf 16040943843) (lf 3244383))) (node (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 14564384969) (lf 1728691)) (node (node (lf 10805780631) (lf 126455380754476) (lf 10805780631) (lf 10805780631)) (lf 69823350956087) (lf 140202833862871) (lf 70926621089889)) (node (node (lf 123705863954589) (lf 15033983072) (lf 123705863954589) (lf 123705863954589)) (lf 98531217821735768159698950) (lf 57731273498697) (lf 3473717)) (node (node (lf 8560118009301034123400) (lf 139654889193596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 62128917192781) (lf 139104396091627) (lf 3178857))) (node (node (node (lf 14026940553) (lf 136349643374616) (lf 14026940553) (lf 14026940553)) (lf 855785096552530086) (lf 123709622395033) (lf 17114833147)) (node (node (lf 50031738724379) (lf 15435874356) (lf 50031738724379) (lf 50031738724379)) (lf 140200686117047) (lf 106390194929471084095471648) (lf 3547567)) (node (node (lf 1400995) (lf 126457259802696) (lf 1400995) (lf 1400995)) (lf 114912455614661) (lf 62129453998121) (lf 3440961)) (node (lf 1417357) (lf 123709085524113) (lf 62129856929895) (lf 3424633)))) (node (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (lf 35737416622121) (lf 1810649) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (lf 1414164371814563866) (lf 68725987057741) (lf 1720445434923434046)) (node (node (lf 2080595991) (lf 13087752250) (lf 2080595991) (lf 2080595991)) (lf 1441222253865205792) (lf 130307766132963) (lf 3244315)) (node (node (lf 56628003282983) (lf 17047347326) (lf 56628003282983) (lf 56628003282983)) (lf 1925327) (lf 136905372803241) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 15301640199) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607919) (lf 1777753) (lf 132507057856689)) (node (node (lf 118209782210711) (lf 138549740404776) (lf 118209782210711) (lf 118209782210711)) (lf 16980123805) (lf 1826911) (lf 70927023841345)) (node (node (lf 53330676293663) (lf 117660629778496) (lf 53330676293663) (lf 53330676293663)) (lf 11953940561512800755778) (lf 128108608643271) (lf 3506473)) (node (node (lf 57727649128487) (lf 136354743648356) (lf 57727649128487) (lf 57727649128487)) (lf 8707854109071898083468) (lf 62129722712165) (lf 3408225))) (node (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 136904298930391) (lf 991285)) (node (node (lf 101715631349911) (lf 139649520484396) (lf 101715631349911) (lf 101715631349911)) (lf 34638576148511) (lf 140202699579551) (lf 3162371)) (node (node (lf 123705863938201) (lf 16107044931) (lf 123705863938201) (lf 123705863938201)) (lf 8486466157489704943750) (lf 62129454243881) (lf 3408183)) (node (lf 58827831877675) (lf 62127843385361) (lf 139104396091621) (lf 3285391))) (node (node (node (lf 7674638256168252833928) (lf 94568469331996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 855784546461073558) (lf 1794139) (lf 17114816747)) (node (node (lf 120407194820755) (lf 17046683700) (lf 120407194820755) (lf 120407194820755)) (lf 140200551866551) (lf 123710025212113) (lf 3326221)) (node (node (lf 12013854883) (lf 139651399532616) (lf 12013854883) (lf 12013854883)) (lf 128106595131529) (lf 136904835916005) (lf 3547567)) (node (lf 3154468903) (lf 8265082710607389065360) (lf 69826572574767) (lf 3539321))))) (node (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 1728659) (lf 132507192090855)) (node (node (lf 1269907) (lf 13087506460) (lf 1269907) (lf 1269907)) (lf 136901614297257) (lf 14832853203) (lf 2072701)) (node (node (lf 18143888236557) (lf 12214460470) (lf 18143888236557) (lf 18143888236557)) (lf 7084410014100092207262) (lf 1013431976714698912) (lf 3293455)) (node (node (lf 15369314467) (lf 15301640271) (lf 15369314467) (lf 15369314467)) (lf 8560226109437932765320) (lf 132506789404841) (lf 3211591))) (node (node (node (lf 1122313) (lf 12214255623) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 1540282755513507910) (lf 111225898279995991999184976)) (node (node (lf 47832447000599) (lf 105564391079976) (lf 47832447000599) (lf 47832447000599)) (lf 12819325099) (lf 16980353243) (lf 140204578824383)) (node (node (lf 14966595743) (lf 123157785346106) (lf 14966595743) (lf 14966595743)) (lf 869299194036617376) (lf 15638241477) (lf 3440927)) (node (node (lf 100616656707747) (lf 136353804124246) (lf 100616656707747) (lf 100616656707747)) (lf 1679437) (lf 9150666052579047833768) (lf 3359063))) (node (node (node (lf 24740957888517) (lf 16107233392) (lf 24740957888517) (lf 24740957888517)) (lf 132504104607913) (lf 48934106505241) (lf 1085498367650955440)) (node (node (lf 48929945346057) (lf 105564659515436) (lf 48929945346057) (lf 48929945346057)) (lf 138551351410844) (lf 69825498701855) (lf 70927023743041)) (node (node (lf 53328528777233) (lf 136352327729216) (lf 53328528777233) (lf 53328528777233)) (lf 15369576645) (lf 1071984270166999206) (lf 3457325)) (node (node (lf 1333122667527872520) (lf 138553901154406) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 1712335) (lf 68727060930637) (lf 3539297))) (node (node (node (lf 2214731789) (lf 10201194520) (lf 2214731789) (lf 2214731789)) (lf 1396149973036613654) (lf 15101272265) (lf 1693423836756508760)) (node (node (lf 14563877001) (lf 1597492) (lf 14563877001) (lf 14563877001)) (lf 69823216672799) (lf 1843297) (lf 3350935)) (node (node (lf 123708011454617) (lf 16913031292) (lf 123708011454617) (lf 123708011454617)) (lf 44535120437257) (lf 62129454227529) (lf 3359035)) (node (lf 26941055131661) (lf 123709085556937) (lf 132507057627309) (lf 3441009)))) (node (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 14832836819) (lf 140203907735727)) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (lf 136902151184537) (lf 14967070875) (lf 16980599005)) (node (node (lf 10805813403) (lf 125356540198966) (lf 10805813403) (lf 10805813403)) (lf 70922862583841) (lf 15772459235) (lf 3277079)) (node (node (lf 15302197410) (lf 16107044943) (lf 15302197410) (lf 15302197410)) (lf 745549) (lf 136905372803301) (lf 3408201))) (node (node (node (lf 22541666230281) (lf 1597575) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 122610110881991) (lf 111225898279995991730552880)) (node (node (lf 100615582834835) (lf 13892911144) (lf 100615582834835) (lf 100615582834835)) (lf 12953542813) (lf 139103322218701) (lf 140204511707326)) (node (node (lf 12819095703) (lf 136351925076026) (lf 12819095703) (lf 12819095703)) (lf 1630403) (lf 57731273252903) (lf 3227943)) (node (node (lf 100617059360931) (lf 126458870415456) (lf 100617059360931) (lf 100617059360931)) (lf 5167947789) (lf 1630363545496281130) (lf 3539287))) (node (node (node (lf 112161730035853) (lf 16912539772) (lf 112161730035853) (lf 112161730035853)) (lf 12550856883) (lf 66526963769369) (lf 2056371)) (node (node (lf 1261056275853262856) (lf 117659287601196) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 69823350956091) (lf 105785658223678075989245982) (lf 70926889525345)) (node (node (lf 53330676293657) (lf 13423370312) (lf 53330676293657) (lf 53330676293657)) (lf 56630687899719) (lf 1908841) (lf 3375413)) (node (node (lf 128104984289447) (lf 139654083887216) (lf 128104984289447) (lf 128104984289447)) (lf 1712209) (lf 59930162339885) (lf 3457383))) (node (node (node (lf 3288604689) (lf 125354526933016) (lf 3288604689) (lf 3288604689)) (lf 105015777091751) (lf 14564270233) (lf 16711876792)) (node (node (lf 1269787) (lf 14362001460) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 106390194929471084095537232) (lf 3457285)) (node (node (lf 2886000675) (lf 117661166649416) (lf 2886000675) (lf 2886000675)) (lf 99135754491495030974873608) (lf 57731139051561) (lf 3350935)) (node (lf 1351139265060642828) (lf 123709085556881) (lf 8855504637150434525356) (lf 3539313)))) (node (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (lf 26941189365801) (lf 1810643) (lf 8855513644349823500462)) (node (node (lf 1286291) (lf 131951865233436) (lf 1286291) (lf 1286291)) (lf 1116994424628641944) (lf 1810525) (lf 70927023595583)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (lf 1441222253865320480) (lf 8634112179769926238370) (lf 3473689)) (node (node (lf 30239321546787) (lf 16912449615) (lf 30239321546787) (lf 30239321546787)) (lf 1794253) (lf 136904835899561) (lf 3539273))) (node (node (node (lf 79790579942186610048679940) (lf 14362001415) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030849709) (lf 972895731106496662) (lf 132507192074449)) (node (node (lf 118209782161559) (lf 126455112319016) (lf 118209782161559) (lf 118209782161559)) (lf 16980074653) (lf 16980353181) (lf 70927023841401)) (node (node (lf 18144022470681) (lf 109964048269376) (lf 18144022470681) (lf 18144022470681)) (lf 55530505183301) (lf 13208364209916567142438) (lf 3408169)) (node (node (lf 8486285992611741450374) (lf 139653010145376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832738501) (lf 16040943787) (lf 3318163))) (node (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (lf 12550824083) (lf 16711885015) (lf 137454121795762)) (node (node (lf 10268893321) (lf 131952938975276) (lf 10268893321) (lf 10268893321)) (lf 69823350956079) (lf 140202833862815) (lf 70926621089857)) (node (node (lf 106113677910169) (lf 15302418532) (lf 106113677910169) (lf 106113677910169)) (lf 127008023060679) (lf 57731273498665) (lf 3506485)) (node (lf 1400875) (lf 53331750395921) (lf 132507057873069) (lf 3441003))) (node (node (node (lf 11879587985) (lf 138548666662936) (lf 11879587985) (lf 11879587985)) (lf 855785096552530070) (lf 136904298930329) (lf 16980599019)) (node (node (lf 50029859659795) (lf 16107044916) (lf 50029859659795) (lf 50029859659795)) (lf 140200686117039) (lf 106390194929471083827036192) (lf 3383707)) (node (node (lf 1466531) (lf 131954818023496) (lf 1466531) (lf 1466531)) (lf 128106595147973) (lf 66527500509225) (lf 3473729)) (node (lf 1941677) (lf 132505178546321) (lf 69826572574827) (lf 3449251)))) (node (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 62125695688745) (lf 1777861) (lf 1974385)) (node (node (lf 30238247673875) (lf 94569274638376) (lf 30238247673875) (lf 30238247673875)) (lf 172627486793770) (lf 53332555702301) (lf 1720445434923302974)) (node (node (lf 4228112411) (lf 109963645616186) (lf 4228112411) (lf 4228112411)) (lf 12953575609) (lf 128108474425541) (lf 3277083)) (node (node (lf 56628540153895) (lf 123159664394326) (lf 56628540153895) (lf 56628540153895)) (lf 1794243) (lf 132506789159081) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 15301927012) (lf 110512261243017) (lf 110512261243017)) (lf 106114751766697) (lf 53332287348809) (lf 1085498367919587536)) (node (node (lf 6715326495144419672198) (lf 139649252048936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16979959965) (lf 53332690034775) (lf 70927023808625)) (node (node (lf 18143888220177) (lf 123158187999296) (lf 18143888220177) (lf 18143888220177)) (lf 11953832472922519257092) (lf 131407277777095) (lf 3522857)) (node (node (lf 57727112241161) (lf 138553766936676) (lf 57727112241161) (lf 57727112241161)) (lf 663631) (lf 62129722712109) (lf 3440993))) (node (node (node (lf 1695903) (lf 105563317338136) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 123709622509721) (lf 1024101)) (node (node (lf 119307280507017) (lf 12214255668) (lf 119307280507017) (lf 119307280507017)) (lf 69823216705591) (lf 8265145767599913156766) (lf 3187075)) (node (node (lf 123705863938193) (lf 16107724912) (lf 123705863938193) (lf 123705863938193)) (lf 1646665) (lf 66527500755017) (lf 3424567)) (node (lf 10994736874783114616866) (lf 62128917192721) (lf 132507057823949) (lf 3309935))) (node (node (node (lf 1204243) (lf 10469408796) (lf 1204243) (lf 1204243)) (lf 106115288719529) (lf 6376104027) (lf 17114816731)) (node (node (lf 120409073868947) (lf 102266795671606) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866543) (lf 123709890961617) (lf 3162383)) (node (node (lf 15235080355) (lf 14362001487) (lf 15235080355) (lf 15235080355)) (lf 128107668971721) (lf 128108608659657) (lf 3178821)) (node (lf 7449468967) (lf 8855378520966094717072) (lf 69826438324327) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2472809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a3e33a88fd06162a3c5bac66313812a3e33a896910a219ec04c8095151e0b025b6c29114390a5e33a88fd0cea2db443c8297143a2dba5b9c2c9064d2db633a88fd0cea25a44ce8ad30cee27f409a8b6d136e2d8c2348b6e852f04d433a899d0cee25a44fe8ad3052e22fc5b889d305220a3443c894b029e26dc2348b6296e319d45b44b6d8286053c599889c852f19d414b891916da0a0c5b54b6f8cba274a5b6c67512d22674569867713fa04d414b891916da21e40dd894b029e26dc5b1846905312d8e3268b6296db0a245b5c9d316d3197447e4297837619d44ce867712d227f4569825d052e21e45b0834916cf27045b2c66311f92d8632680e908450a5e09a8675133a19dc4b489fd15a619340628b61113a050c4db829708d22d8e28583b108452d8615e829296bf1dd43af8b1c96bb16243354abb95761cea378c6f10e752d6e02887a30ffe1bfa5acc6d715692d5e500831896ab06b413a4b538db2052455acab50ccd282650481c68e731fdc39c4b518596067c58e8a79038928265048738969f0f6427c4b4d817609e23cec79d07212d2e0a083169693053c5a3c231006a071c0698b458e761fac38b4b43816e10da5a0c0b704ed2cfe1648274967b11943374b3982862ce259dc5950cd52ce601a80d2966f0a2459ac4770cdd2cce15e894a9663069c13a4b2f83360b6c1304b2d8f8a1c624fcc64b0a1e27e43494b2b94121c52594c465150128a60ac8a28964f112c3334b258aea0f641b94b23816e09e2590c4510ccd2c7e28683570afe152258ec19f04c12c6e00c801b04c92c662ab819f03812c5e50983148253195c15584050252040a58ac19f0ac6070a589c2d50d8e0c52588c58f0cd91e9e40687a685d70144175876d8e0a1f743b64b0b8c9a2c2a587c34908452c3632e887e9617108c33b867906920e92584c5d50c7d2c1e30385130a892c16268840908652c0e26986ac96030b5418a4aff880a108a11dc23b00c52bf6130852d8a5a1a7257dc5d315f3143c2944af78c961aba560c67515812bd61a1842295e7092c11e80628f330fdc03146df8dbe1e641c84af1816e2ada577c5f909861a82576c26304c202a40d181a1140d2bae095810095d304b424784e095cf0b7c1314ae5868e14a23cdc5f90c4d1c8e3cd83908de71bcc3914ae385fe0c040314ae1928217744a24adf89aa1ac256ec2b311812b6e261869e90170bf413b46f78dee202c34f4ad98522168454c4ad78b3619aa56ac3e70a152b4e33b867907492b461f984750a152b3e17b82f900c529d60b981d48f9729d43e54acd81322262565c50d0a511c8640287209593125c3494ac7848217943244ac58a02142c093816a95870c1413b43b987720edc3494ac18c161aba55fc6750d252af6003819095771bc43fc4ab98d020aaa55bc357086d2ad6505831c9567062c4794ab1890a1a4a557c1a704a209e2556c16708ee03b2555c2f50d5d2aa6006832d065e0e22553c65b11e52a960d58aa385e209ea404c7c510112a861028a9f824a018a54ec6f10ea92a6e1e383c907152a6623c86728e4b1bd439247478fd61d1a11cc23900c51f2640287c8952f07540b98190952b13e4376c6ed0f7d2a262888a889527135421a4a9194160c6a3a2c8050e892a3e0c4800c951b062c4604a8b87e6142a544c0950019247648e882b00192a1e23a816701d92a16479859111ed2a0e45589730b2625da398c7dd0e61296652c8314950315f43354a7f8596285a53ec69b14f729443dd4a7994221cd253bc4570cdd29d640687e294e70b7c34f4a71819a1d6e3ad880d0e2129be02883910e0220043cd4a6d84ea09e409780c094d7163c3354a698afa19b2533c2d5142a0c52532c4f314c71de43e1c7c50f85298623886709007200c40287bc94bf100c21b4a5d8c521a6c52dca510fc5296634e8a35946a202a52bc3171483130c3bdc77b14821a7a52ac42914a71e9c37b871101991f363fb87cc8ecb1bd43b24a51901a202a527c7cd0fee2042526c7f70fe9292e094808d017d292626184f2948f050418e4a458462290e18e87518ee61bae375875104b5290637a8816947f14342a34a3d90221d7e3fb875e9477204451cc7f70f5128de2028656946b20343b84a33889225ba3acc6f50eb128c62018432945f18d42834a2d819e1c4e3a888050e2528ae32c897a945305940314a21851e19b2384c78b0dcf0144373870893ff27fc510897a944f053c18b4a258ee6288e4028802944319844744a1f85122876238866e9437103432b4a19901a1f2a50bc223033e0c4c50ac26114271dc4508c80d0eb5283e2ce866c941b0c5c505c7f514131fdc3ba4a078002014437088010e011bee086810b009603cc37d86e580021b8e37286e2940b198c4b949ff8d5a18244ff85dd140725cc33188e893ff27fc3494a018dea1dea4ffc94f12da27f625384b3074927ee17a82fd058127e625284af074927de02a8057060d27d600083910dc61fc43ce49f389561a4a4f8c97913df197447447538dda1d4a4f6c8050ea127ae2c381ad03a90e861d0800c93d3067c29a49e7814e110c21549e58156131421449e387aa127c27c49e1893612fc27949df93be1104225896e93bf267c222897093bb1104227886a93b70d1c21145658aca26e42ac89ba8acb15942a989c293b30b2c4ebc22b0629) (ReplayFast.packedGroup 6 0x18c24aac7390fcd254e0cf8264929f0f043848354926b08ac31849039656034a473c5830cd5232602a824c9153066c13048878c221512431c3f90a1520d630885130b7120b620284d3105920be4f6875c905b1a1424a4821904228cc4324821888a1144435481d8a1e195a406c24f05fa2ae2402c25704aa0e7a400c44d16911ffe2258a94801b211c00647f190761fc23f5c84f0fd51fa640d87e88fb3212c3ec47d790521f5a3e7c82d0f9d1f1641287c48f6f20e43db47b390861eca3d8c81d0f611eb641f87ac8f3f21443cf4795903e1e523c4c8210f111dbe418876e8fef19e45c143a5906a0e92197c025065d0d761e4835c86b30f241ac435b87920d6a1aac3c106a90d4e1e0835286a30f041a8435586560d521a9c32b06a50d461958350874b20bc1d2400b80160e92004c009074900364af800c8fe3255400647eb92ce00323f4c86300191f664b1800c8faf240c00647cf926a00323e2c8e700191ede4a9800c8f67256c00647b1910e00323d6c95700191e7e4b4800c8f2b22a40064789919200323b7c94f00190e7e1cf800c865f0cbc0064331866200321cac39500190cb6196800c86670ccc00647338ede1cca37ec76f0df90e463db839080a31edc028472f8fe21cba3c2c7f10f111c8e400872280032004000478190021e0237fc7ff0dfd1df63ff878482431df409040838efa020a39fc77d0e7d1d263be87488f231fdc3c8470d900a1c323b4c8050ed1120e3e284828f271f143d6474d8f8a1e52393c7eb0e4d1c2e3f5870a80271fac009474b8fd61fa2396c7eb0f9d1ca63f5879282e320340b84703901a1c0a2d7c7d70b5d1c9e3ec85ae89071ecc241470d8f62120a1c8c79f072108063a582008e171d3410041718e5a05c2090c72902411c1e393812081071c3404147038e16020a028c70700a11bfe37f80508ddf1c0c02840138dde004a374c6e900251db6118876c977f2efc5e34b498aea2d2254ec01915392d1e2ba8b46952b15c454a4a8986662a225b1c4a916c527e619989f895df1b145774a99851e2a625c1c40517052ab61478aac834b006c0d24605878a18121f1c3bf07c50cf6194833c8c070f1430144cf8786133a266c3c309990d061948340867f0ca419f4037802e00da1aac01d06a90d4e00e835286a300741a843e1877e0f821f2c3bf07c902b600c80ac97570a345074041803e01021ffc3c707fd0ff61e383fc88030f1c20043fb878e0fea060c0210181030e01080c2817f008405f41b7804606da30bc3cd0c2d06d601181b48373008c0dc44e1879613821a5c32d069518661e686188c370f3430d45178666145a272c3cb09c9137e1e584de89c70f2c271435d865e0d721acc32f06b118761e6861c86b70cbc1ad420d841a2eaa5cbc01f172d2ba61e58ae8949700845254bef85ea0c9a5f6c5f90a691c16382805097d717cc35a46e1814e2492000c6e100012a860cf85f30a691dae3be876a8ecf20343b3407780ee2a8238ec0bb04ed1bde25e86f6846f090c11b80628dc703ec00086e30e392fa652887f297cf12f42194be5817a09da365c64f0d61122624484850d611ade36586b7139d2f8e05b84389763248c5d84be18c121aba5efc3b3077619125eec17d0cad132e0c588be8993132c2648a6e97b7182c3204bd98be615325ebc6110d5d2f562f9862e950f0f2c1e385088fbb008400f8a868edb087c11982e985d21db402847058fba1c1257bc60b15ee2e825e5c9271266130c4924bc7978e2f2a5e9c5850c16191a5e8c09d04c92f3e0588434979b02dc21a4bcb8c8e19241dd85b10749121e243848508652f2604e842885e30bcc1788062978b2f142bb855f116d2f1e196832f07052f16455856112e908e6122823897870c0c1828062978300e403e4bbf879a0f1c32345cd8b9a17244dd4bbd87b218c25ddc02703852ee62868544976f16442944bb5813a10d25d9c50d17412ec64158062975f02745d6c4bd08692eae2db81e2975300f40ea4ba7897e109a5d2c6bb0d3d1b763ff86dd00011e0e3f887829747029c06747f58fea1fdc3f346f98fe21be25d0c60b0a892e7e32782690d5d2e7621387a70f191ea627986ed8dda1ea25cdc5e30d252a9613f8aa4973310dc21c840909c12e5e03880e100812e56585875b01a12e4e22e84349723286439a4b8f8b3a19ca5c6ca01062d1e863d0839097172c2c5c4ca13062d2e1e2b481c6970b0a343394b83894e12525bfc3db06e52a7e13c8277041e2a7a54ac6d507b2199c54a87f496f711e42d0803f07112dc6165831314262c2a5acc59b08e619ca54ec0a3013e281a39dca9d0e752ce622e866e94db069c5364b0b814e098a569c34f0a7127f60a184f8901311345a7471b889a2ce238cc8090e311c563fb8714852f19d44ce867712d227f414b89b716f62704585846916d51bd637a871a951f08ac5ac42978cea23f433a8b7113a60a5c45f8b7f0b2e2dd2380c70100a10a5e33a8a8f10f20a5c4b4899d15a62e141a1897d089a2e0a5c2c67512d226745b889d3151e21e414b867713fa1934211843d08da25f45c1c03511fa2e0612d871301a52dfe33a8b7113a619ac22b89ab087a19b45478879052e19ec4998287051a24644a582cb16fb029c538ca7104c52a3e33a88fd151e252c5bb8b6e96f719d45b24b79869e14ca5bbc28f1439)) (q (ReplayFast.packedGroup 6 0x24ac349864d052e19d42fc8527084610f422b8469124a249c5e5834f0d8a30c2491c41311c2198c4948595123e001c69888a50d22148c4918405084611c4234885d0136249c40082bd123532865088a19194134ce209858f1a65104e209885d1a7e026447086631252350e0c482c09a8305245214d3f8826217469a8a21125d104e69b8d3b083e104a62cc14f046200d41ec857501a61c5c38a874b0eea1efc317831b0d3213da20fc4570cd5104e69f88ff083e24b420989331a6222943358c5f11c2246c23482310d8e3162209c2510cd623843318413125214446974d3f924a34fc69888a5014e19ac6a08763165a033c01a846d123d35063358925014e34c4452882b04ca06540cf892b0a2a152423683589a7315740cf85f904ca33fc29a441f8cd634e4498841f11c2198c49485110bba14a269fcd3f123e10f4062800711c2026c3308663126224a425b8511068e276c2948405124534fe228844d088e24bc4938d3d99be249269dc9311a7319844704d319a6234de4978d358cba2382698cd310b2e34ca698cd311a6724a433188e09a6319b4146818b030e247404b82c09a5f19d432b4d2d82860332677c34f19dd34ae58e8a13063534a63c987d09a4f1dd41894b45838e2d140684d258e521f02691c23118253486689831c9a3f249c1ec86db0462052418e87790f8613e427a843f097a10cc4924bc783120e82491c9230bb217a45e34cdb869e336a68ec50d0a912826504831c9a370a5c6574d1988962d4a68bc2ab055e040a09ec13d062d34563188d138e961dda688c4571461343e10782110d5d34361f483bc849308240bd81e28477092411d4d0b8cd6160c2cd835a944f1b245134d09850619ba683c2d504c5341625e81350a092cfe0ca8b3e8e1314d4299819d0e11340e59687c3019a2ebc27947098e120d42680c19f163a14ec67fc72d0ec133f61a5842299f7128c269850499f302dc52f4cf784a2094c1964cf5814a02845034cf396322fdc39a4cf18ec61e4c2144cef8ac6067c676c5390fa61d9458e4ceb89aa28c252dc69b14b6189a650c19f0a6a17cc650826099d31c543df4ce78ac60d3c1b983cf0c7e17cc2994ce58de22c52671c4c30d35338601a8b1499bf11743354cdd87e611cc2854cdb92be099253eca7d09dd336605d840b156d335e1188a4699ab0d5c2a28549017a08441d1861899a70b7c56d8a3d16153346474858911e9333e16f8b1d147a308a16ec2dd05b61bba08cc2cd02320c5a0fdc1ff03f6070208cc119054133364bb89a5163e270a65bc0a3196d332e304867d0d5932f626a8cbc9993161428a81b10a8d140e25e8502998f17cc0d8854c998b230415c887e99870b7c34e4cc18276028c0684b1b85ea09da413cb1b104d32fe32e88a0997b116c2824cbb8456227a65cc4090cad259e130896704c531860688c61038932de16e826296b72d6c1f04cb59332002c00487ea99670b3c658c231062932be2ee8692981f303c656c5dd0bd232ae4c8800b00120032607c9bb1312178c0058c0e995323dc2ee88f2992b179464a4ca791ae17744694ca5912e17744494ca38cee19e46064ca185921aba64fc2270462231a5f8c8690cee19e45f84c258c6230941ef8700993b052418b4c9b859e2fd264cc0350385325e00c801701a132562f589ba952315cc1188a910ccd324e19883330cad32461df83c309ed323e01481c6986f15fc61b4c8d8ae608c455a4c8b90fe322615f88c0990f0f141e1869a98e7131c6394c258c6218a41ea8c2499070b842fe869c8e6322bc641471f8be6151a07dc2cb062e1dc4508876714a22b9c130829f0542320434f869d013e028c0ff816f090203ec0d287310e3d32162dd86929907002c004879499030b3c6114c7f857a21ea63ec473167531ee09880c098f3065429a4c778bf21a6a63ac5f70b7a18a2639c2e30d3d2ede1a28bb698e30d142bf852894bb15742fc8a5c98df296c3144c6d98ce304a635c2cf169531a62f986ae98cf1bac39b4c65897a10a2631c141148531860ca809d04f9317e141866c981724ec6054c5d806a316e2b781c6817b02f421b4c59924e315e0a78a4298ab0b5c16c86ee98a717a42ec8c0c98a3094c12887c4989f0b3c56d4c0d91da3032626c5b10c2d312e13a8279025e312604280c0988f053c0a08890988b242400580090fad310e2148c418f4e1c4205ec0bd09c210ca61fc7c30fd930f63bd831498772b6c4854c398a8a15241088618986f0d5c2868b1f186b15141088c3382e606d2618c69b147728ec2134c2f840e185a616c2cf18570c54614ca351845309e1ed83d1182930962fb8722984717e434e4c218dde1e141a94c1f8f221f9a60ec1950385306e2308b3a98330af444c4c178576236260ac4c1098e29ba609c0350aea071a0b8c1db02e13046112804503dd303e00487ac981b002c00487c49817002c00487ce98131cfc3cb4c0784c228f434e4c05863e1aba601c4610cd5300632586ac97ff1ca438b4bfd961623ba5fdc5830cd92fe6004800b0f112fde5088b1c97eb088c18a4bf3963a29e40e04bf1801600243f44bc78016002448e4b83801600243d84ab9852619ba54ac035089a2c924b3c19b12cd28ce25e86b093db002c00487d892d307645034967832e2a724b1c0cf0eb62b9a4afc76312b71e4c2154957844e) (ReplayFast.packedGroup 6 0x1e7a747c8e91cbe23ba746c9731d17397c4d04e8987620ffa743c403134d33e621e844d087e21d467c89a69d0b0d3c741c7a708553a0613b8e7f81761f6273ec097113139ee0d68da49ceb27140d68275166239d2176c2ed049e09d273cc2791cef094473ac2530fb1305e60b89d09ce712cc6064e718b3214a2737c3470b322be2736c0970f8936962c08d1c970716045c1449d8d8a170424e84991b4a296a63fcc7f117939ae4df82bd11250d660128358951b08ac5464e698f863602733c085066539962618d809cc7094c3e24c79943231e413a4e61857a220272fc55b0bf234d272ec5150352151a536c00714d9396e3d3842682a30f6c0a884f89cb30f6c27b46ed8dda10b272bc55515a5395613c812f04e9394e35d869a9c43192471086469ca31a0417e86ae8b5f17d40ee85ae9c9f04c46244d538be6354a726c34f014e360c2994e4b84a60302401c44d07b21b3c4014d3b9a76189a724c6af0d5a04cc26f4e478042008c13c48038286128427c88030d1139160d5830304e934a6694842a9c8716d432b4a6d84a229b2598c25116611f2e3e586289c830adc43f4e3f8316234271ec2d70c021a7271dc2b1082538e615b88529c6f16842398b849c6b0b7c56d4e33927a08ac4674e31928608ac46a4e2f855e104a716c6611c57197c4794e2985be308a713c2f70c1e1aba712ca750371387612982f11c3a018a711c3cd07961ab2710c5b10c39387e2a885349c3b02e413b4e1b8d922b6a70cc14f1c09385e01580d29c2b134c33f86b09c2709440d882789c231b4c36d89cc9c1f001c0c74e0d936a382e33088f09ac7130c6b14b4d84a62d325c1c50d030e0cbc2a4488d911a2e0a049c24f0a1a15f42a48c390a8a06c434185b70cae0aac04983309a6b0d3c21f84c31a6933f62018453095633f2616c6c7185938264ca85d90bd227b2703c9950bc617544f64e05806a11340694e038cf61a1465a4cb98cfe32e2700c3a50012002c198832f0f6e135421d843308be02fa6fec00b1bf910362068087092937fe004809a9bfb00241d2825919252a2e2338a8a9bf7126c26084f29bf30f642774df7816609ea6fac0b71be7116452f4df18936130427746dd8dba1dfc19f4def8c2a0bdc357472f8e5e1bba6f6c57b159537ae30385130a8d1e665e9806d0f3137a60078340976715ec5d94de789aa1ab2036c60b0d5a04cc357406b80da01ac27b4de58ee2289a6f1c4570ce12c0635e8b009bc32ffc6c74ddf8bfe29ba6eeca35144d281e0cd8197140d376e053844719b5376626a84330872193420580bf025e1ac26e7cdcf0fa5375e2018d7c977f11cc1f9838b008201c40398cdd0a1212145df4dd58dea205a5d0c60b15ee2e842a58515041f083c0da4dd38d3e29ec2794dd18806115c6be4c6f98de1a726e7c73f0385373626a845d0871301e2a48545032a17cc6034dcb94a2308a6e4c5970ce1357e2be8d5e9b8f15f43384dc58b1e19ca25fc4c5097e29ba6e1c34f085537062ba8035141136fe1438a0e9b7b12b42824dbb85ea2bcc31c8db995561acc561c64f02622b0a6dbcc4904f51b2e09181270d9536d61438db38b2e19b26d8c3cf070536be2b481c09b5b0b5c6d5c2d914dd36a62d08da788da19c26d2c5fd0bee29ba6d1ca5117492cae18b8b2b01a136861ec855b0f35367e2c5854a9b3b065429d4d9b88c216843384d998806276a681c4971a05365e24b84229b2b08c46c9c3151b231dd439c8d22983f00cc1ee8d8f183e18ba6c7c55b069e0dca6c6c43504f2083c09983089b1717e42994bed8aa22fb26c4c5f916f1361e25e8a308d971b2c13b4d8584a206c413e4d839a5210b26c0c3d909ed35f621b8d7d086535fe0ca822b14cd35f60988085017d2f9653184f6973310e421b8b990caa04cc5f24d7b8636344c3164d7992060c6a6bbc231038135d616a82609ae714cc50c878c9a8f351c3e34d718806108a6b7c151063535b61a78a3a9ad7144c32b4d6984a609441974d67943214ca103c58f0a520ec4324863f040e18726b2c59b1805358e2218a270ee235863d384289abf143461acc350a9135762c5866c9ab734ec3174d599426098a6abc6ad0d5e12f416484f71aab298c18d4d53897a1ab26a8c4791675353e1ec85750c5d35362e286289a9712dc1604d4988da2d726a3ca010639351618186169a771f2c2994d3785ee185a69ac5331a631f443c984268f371b143cd4d1f84ca1d6c0674bcb806a033a497c227182524b61098616918b088c679473b8e76304a452c5011107049c272482b84620b545af8b128827238433189291a6a24bc209857d105616541ad891f0cc224c469b892d1a62229469d88c50bd62f2c15d82bf092e105c255841d1236347c4414d3b9a6a24bc47086631252104c2ca891f1a62229469d885d1a6e24b4493c22718d9104e4708661126234dc4968d3b10ba34d449784131a6222940c6866b08d211b415d8927123e200448d4d379a6a24bc69b891f1a7f166c69ec46d0cd534de69d8d3710b934ee2098095123934de69888a5006a34d4497841311c2198433189311252163c48e80971106063412d82bb0eae246c59681410e36034c49384471a79104e69b84131a7534ce234866e9247094413a44139a6624b420988e10cc624a428889231796105c34781770cad2f2e2ca891f0afa))) (q (q (ReplayFast.packedGroup 6 0x2f2e1468db2953724244ce8d751275267678c8999133a19d478549d98dae2762543c2cb062928561a78ea4932b0654457c09d04f5017e02f88ae93130d3c213498180be22bc0d6858b1d7523b65038264873b067c5f6405f91da017c32e89948737053c1188d471b0103260a48a44811b101c198405f91da023449d805f16ee21a202fc39b00be032401a846d12d9032648480611e7a029c21e819f1a3d01861e483cb00c1017e1e483cb00be0186688898080bf023449d8283018a032416481bb00c2017c212839d04a2094c060827b1e6606da1cec0c5084a017c62482768737023449d8d091c4624241cd83c9079610cc4c089891e790e6e06280c90592388c046893b03760f241cd806100be0f3432886550c9a342448482df08260e744c08989131a15340da88cd000e345a4c4c0a71a722642466c17b03690e761e4805f07963cea064c3c9079634440648869011a2ddc49d4393963a28f457740c99c4626444c080c9130a2a1c4b68e5f131a3c6c4c480350886130c50a808d12760e6c1ce83931536205c40a873f0f862e1c6c0822702863c9c4664a87930203244c28e23150e2424046893b08da342254dcadb13012a1e4c88b0b0ebe20446a48aef131903264c0808d12760f1c1e58a8710d23c844848b0b014e1d8c5968bcb12da11cc28481350cc603244c480270b2a2a6a5e5c08d12762a1c434844717953c860468ed112752856046893b1c4626443628985142a3b444844a158cc6262478d8f21142a2632790ce2313221ae44cc83cb078e1b147918984811b0234711c99d1c4619d4798408d9e7a02344c882310d8e30aa046c9911e7a14ac3638f21121208c40dd839b00c20e741c982c9059e104c12786611332023475c8275051221a415b8c6311193cfe689862e9e7b2634799cf331e3715f478d4f3584621b1c3a883149e430c2c0dd825d1e6a3cf44c68f210afa3cca79ec82b13213cd679a899c9e7710e420580be9e7328d470d4a8788ee2a1a789cf1313113cde1a78cec932326444764a1587920f2c6888a1513013cd6030805f07960f343598e230d020c1a4c8c9911e67198c4c44f17813a10b24c8c9911e5e0f341e38f170b1e18fa798c66113313cbe4ca865d11d93cb605782789e570b2c64e4f29833e099a793c2b911193c9676c87fc9e4712ac2804a8782ce2a1a50ac47108da21a474f896c8207088c16a8a1516010236127867b0736018402f82ab056e040c0468007036e09f2790c3c900c20f342a28ebb0a2a06d278fc2f50d653c7601f8a9a9e370f241e68bb89e2f3c5c4cc8f198cc223b278bc39b073a3c4c6074f1582822dc2789c66311d92cf61478b3c9e230a7c3b4875c9e0f0adc7834f0f830e06142f74f0d9e1a198c4784f0d8cc63a3a746c9b91d1a26b2785c3cd07961ab44ce4f07830e3c1c4df4f0988d219aa783c66311f5369e6f18da706b13c16239845d06b13c0e2c586709e0317e447e4efd9dfa273c35e89449dff3a7c4bb4d858362361406c82749dfb1b4435c894a85db0a0c1764d07942229446838b23975e1a7a3edc289164517461c887db0ba13bee1bc854706b93be61c683850b120d7277bc8f70462228277ac3d912f93bce459823113613bc642c88f711d2304c4504eef927e251449b894b1cbe250a773c8b3115622c477388b69ddb23dc61188f4987730ec4864eeb9dd63bb44dc855d13753bb62ab856913853bae45a88b90aa222da774cee90ad215d44b94ee9937615bc4bb4ee79172397c45f4ee585be0982771c71b0e271c4c12d4ee188da276a55dc57316422aec6094edf94762b6a3efc647076a1902028c0510fbd3b765ac828f177d3b6e33e8be09db31d6412d4bcf82f20632210c4210a511c3e2058bce815b1c1438780ac9daf270416a890e9b47289c6d187709dab12840a484c3087e374a769c59b1b4d3b462348d089d9f152c2a2864b0a2a2aac6f781b49d9b177c2e98cb49d970a0413b4ec98eb6098a693c7391a4d3b1e16482cb0d621a042094ced833e155c6764ec581a21d6c1334ec38cc626fa38fc1950e3d3b0632885289d7f0a5c75ec4a70d25307e1198c1e840f177c1034e4d8062393262cc44d18b12a4636b8a909d770f241e6854a984b1b146124eb78d8a308a07dc6c701f53ac62b18eb6983f15d460f4e4d889a3ac270ec4471c99309e1e18c26897f0f0c25f4a078036281a62cc6db18b133d600c8cf489930f0c2644c1587863052659c0031c391b7619486dc95e31b1c6594a9f9c8e2a7a231c46315e129b60028a6c9b1315446c446cb860a1b2a5dfc59b177d342e0128d0a9bdb0a1c6ae4c718a1a31c25dbc5df176d313e3648c4e99031b1c640482d894620b24a7c01d129d32b62ee8dec994f17646564c95992a329a41ac67d1069221e289888697f323345fc49ed932a27b2701c6831c050d76012835c86b700941ad4eb982f606da6bbc55d1aed3ade58a8eb598120dca759c08501d93ac61ed814d06e62ffe5ff80d09d5f1654756c34707060e2403a80409d57165c5c24ea98d9e1a22753c0a7088634b2752c3d90ab60db2751c34f03821cd4750ca190a712e265c482609d3f067c6ed4e9d8b761a2274dc66113a9030e02a8039018603b274cc4a30952002a74bc6eb0eb907460e883889d2b0d3c22380cd1d061c42749c66111f93a464ce800b0012) (ReplayFast.packedGroup 6 0xea46fd8e5914dd406e1a78a3b189d40660c387c49f373d8c7cd827aa02f2c444d850158cc22742809c4711131400e23889a69d73082475c406b80d6071a195c32b20062542808c7f314a2386a807c6d90cce1ff43ac825b11dd40361118b52a017006400e842ca01305247fd403b803e00ea803c5e31819315615a8c549ff7088c18e4c55862a0c5c111814910f9037e06f8ffb035a31548038285035a02dc5a68e130f89401e23783591b4a2a9a7fdc0df1ff6401632e88e29cb3051c72c4ffb81be3fec32e88f09ff711bc7fd413d85b204f2801c4c3084d30861e08c20a003294470d89509ff7037c7ff8ffb01be1b6421e8c5511fa2284474887f0aee05243338d190ffa088c50088c1062e0ad416788e098ab197406f421d8dde315410e831a9ff7037c7fd8fff8cba3ff632c88fa926326a462789309ff7037c36c843d057e0adc32e88fd114223a447088c10aee326c505ca0b0ccd3fd65288c4e97933a6c47e45878cba1f1206fc43d1fea06b41428ffb109626cc4a389d30d92116423789a706b225e426180df1396026444c81491b021eec3d38a51189e104c5e483c681bf0a140d685870a92194c13c8e5501be27aa7fdc2851ab93fd62388ff49ff30b2456d4df98d8a37e27fbc1e503193fd622c88f91366251c4e988bb134e1b2404c88990cc227447f788d9056a104c1678ff3993a3fc651a8c4e9fdf05243648fe69fdb1d3c12d4feb856a3fa646c8fe78446290a7f2c771193935ae33b8d6a9f7b14547de4fdb9fb61ac27f1c32f1be93f862598fcb80163f2a7efc67d0cfe002a7eec5bb0bd6327c3184fd59faa37d2593c577164d2f4e1fb8bd297af19f45eb4fdb89ba018a7ecc5cb009207ba35ac67f09b21ad27ebce770fb206c413a4fd5812a0cba7e9c16302ae018a7e8c5df0ba627b27e7c67f09b21ab27e6c1870fb13f2e00487e89f93036452f4fc78012002c3d64fc58afa34727e1c6750d5d27ae11d89ea9cf30a1473c4fc18c7e3efe03d86409eef12a44f6437597661774656835906ea3dda5f5cbeb0c593ef60d885489edf11bc7b74fbb857e215a7dcc81d1f113ede25e86b2807700ec0314fb58462353a7d9c09911013ec62c585a106b53ebe33b86791f113eb604c888e9d0339dc7404e9989463a627d5c6110a261532730ce61122d3ea604b87d89f4f022412c4fa59cee09d27d1c67d10393e762868f9d0cad3e866b486569f3f12cc7c84f9d835a35a46d24f9b8356018a7ccc4b3094e3a4274cc4a908a63a64004832f14613e5e2298f891ae13e56254846715a9116e22d85089eff12bc7bf4f938012002c3db4f918012002c3f84f8f8aee15b44b94f8d8bc23e2e005818c9f130d247c3c3a50012002c1964f85806a2e027c1c00900161eca7c0c4b31eff17a455f4f7d868e14342bf8cad15ca26946538403094e345a7bdc439134d3de628886569bcf182c6f3480b849e202a4c8c4d50806114c25584350a0a02144c84d9988b612ac6cc4f778c16161431f4f758d02093c32b4f738aee15cc4bb4f7184622aea7b7c57f0a1a2b947048405094e276a7b6c6f51c313dae0108025086d3da65e186b10d5e13747b3c60f00c53d8e0108f629ecb0bd4358843104ee09ec1288d0f036d3d8e011827a9ec318cc5554b4f8db62d3a7abc4971ead3d7e16483169ebb0b2413d4f5b953625ea7acc31f0d613d5e2dd8abe9eab19d43564f5384563d3a7a8c26f0a913d3e0a786db06393d3630585469e9717a46054f4984e2297a7a3cb630e613d162558f1a9e8724fc141890c8397072c6d24f4192ea111c4d1495592aa07120bcc41b0a5205e4329850f00120e946494f3f880a1cc25f2c14f17ca0c5a57bcaf70c1609bc2a54d7b8be635ea79ec4bd1b013cee24b84f4899f148c349447f89f211fc2674ec1868e3b047704f33895a08e62018d16804f009c11c4e99804e3a626ffc0271bfd38060138e009bfb009c6fe4cb3804e32ca3ccc0270f312e660138b989b77009c6dd423b804e08ea004c0270011002e013800a85e3009c1784077804e01da5e1c02717852b8e0138ae2959f009c5674237804e08da54fc027153d2bce0138af293f3009c4fc4a29804e28a2031c02700c53cc628685e115c93cbe28683490cae1a0c34289ec9e4f0ad446c4f23857a026a790c0cd175e360278ec4a7096627b278dc42307720d2a78cc2b511853c4e03a807b03a93c2e04482550fad3aee45b89751cfb0a1c6d44e678b16388a6eac48d0cad24262018457121134e673e87d89a2f11544ed4cf18cee19e44f64cd58046152254dc2bd111126762cd86729333163c66f49918226026a4c6cc9511b617844e64985922e12dc4404981938a269c4bc8b1f137924260308cd490d3226425b89d0875313cc1d484f6879712dc25384b311190f261678316878f093c13c40618a2a194422a8ab70042399a02fc9c50b3a270a013cf2f1e3226641e383cb004e26142348f22804f017c013898d00c225b44344061804e26344c0890900c2110c05383c892db162c1e6c29114c10f2668b899d004e26344c0805f07920f346cf819500c22a6c49dc4c319e1009e0308d171276267402f899107920f1c72f896d0b4234e4434814f088611b41c58e23004e242405382d501a237545774e23850e19c269cc05f0b4211e478e4d1f9e7e0c6a68bcf1300be)) (q (ReplayFast.packedGroup 6 0x399c52b89a70aee403a786ce67122a241459387fd0eb2096c46f431b9102404c43d888f11120b548088b26828b08bc0a2831a9d773ce464e4e798032006c1334e678d921b044a34e31978a27142b189789bf70afc4684dab8c96301a6a0c2d51a8123fe16a82cf11fd35065fb87f296af08bc0e04a619b922dd21bdc0991a82227206bc0d711fa41941bd41fb83f612fa1bdc0d716dd04f61bd835a81bf286429a40d7827a037c06b8b571cce0a145308da90b3a416a5abc0df027a035c7338b571bf60a146e489ad135e29846d4859d1e1a26c25abc13d050a035c06f8dc916ae29846d489df0b3a3a346d5843f12ea3c344bb4dab850a37246d48a610b3a0c225abc0990d9204f414280d701be372433281bb14c236a44ef859d1d1a39e404e80af0612130c6d58ebb00be22543d983d902922cc427b818505921f1c7188b569b573c3444b8977108a25744c78daa9cf30a1455780950f6e1dbc81487b29bf70a147af8b999f6219c24f5c9a10cbe26a2184d0271345035e81280d706120f1e80a88f886133ffc06bc0d71bf503b604a87ce81af026406f813d01da0a1418483c7173223e44d388990292035c21f89791ede0c6633189bc81af269c26181ad1cf202bc04e86c9050a406c3b887bb1fae06b473c80b3050a0b2418c821501ae06b44f581d5139616346c08978a037130c6b04b99827a19746288285035a09e40578b83154d0f1e0d68285016e2e645a683c69dbf198c47c4a9f8b3e410a0bfc1a70f8903b607686630cb623e2076c13d050a0c2406f809902fe277c1ae906b007e0a142cc818707160e245548cf7015e03b403c8a9e93bf0a1405b8aaf1fa905fe09e828501be0d6c5cc906d1dbe130c36488f91046239447588f511d221fc4ef855f069e35b40a48d351cb617fc30087bb0d3e396416c817e9dbf0d6c76f865d138a25e42098cf920353b7e261835b0d920a14127865d1326258442489c512f2226467c834f1b56027413b82c91dbd41b681b89a6878f2abc19743098042008c02c805b1ec60f1c184506b937a41a632e88f2a0cf40ac47a4d8d9b1a2352832c0df2059418e33189ac97232e4429d50618a1e16e282fc661129141763318940a0b70d6c7778f5f127941663bd88a0a0af414c82ace2d11f5414e33190518cc226fa6c1ce57087e0d3c6c1504f8cc622d2826c09910fd2cfe2fc8a1914a2387c59f8aeea097198c4dd50498cc62682823c895112e397c4445045856e223a821c3f7071504f606f902d027940fe76c87c71b0140b6144866e9fd708c46164f5f85122e6605b8b989b1b233c4658e5f11ad04f609e9024979b3c94478413d9bf604f445d86c901be23e404c8899029219844e88d8d08260b3c1e4877114a2313c34f89a71d0e12f45e64d8d8d9223e40a48fea95231d445fa477b8cc222f209eccbf1ffe1b243bd813d013219742098b0d044a0b3c6c6413d8ef61b2409e824f1ebe2c9c04c8095161a052481a865d0cb61f1447788e911e636142208347195a0b2454888f69ebf04f43fe8a010eb2026404a902d1db2093c364887f0f8a05247af8d84a05b096c47a46a18be61a823bdc6c9027a037c05b8099012a297c201902d065e10d425e903f20862c343bd8c9ca0870b241678d85125540fe8198515206b197447a4d8d946a3272112c8e1189e23ba09ed025027a37ea0bfc3a913c229ba035c22500d504f609e80df0d9205fc81a8413059e026444c8d8d1fe6269a81ac17f027a037c6c69037197e158432e9034a06f19744774d8d816e100c8168d8d04ed05fe364809902fe22ec81b88f882ff3ffc65f86c90132025409e817f207e11042b086670ffa280458681490cba3fec820c2b5118140fe45888ef111e05247f38e47856a233a0bfc67b049e02dc20183c71c8e324c0bf9032a07b0d1c2c88382a06b40d4470503b8f4e3fb209ec13d1bf540e632e8946975b130c214413d81be1b2409e903908260b3c06c8099113232743b88a51189e1a7c4d38e87175940e609e88f911761b2404c90379132052480a8feb11f104f636480df027a036432e88a111c2158404c82cf206a21fc4778c9d08061bde3b886f7086940d63648441189e2a165f48666827b037c32e88a101ca026404a887f0f8a3ffc0a4856111d6239441186c90a5640d41ae88ef0986110433387fb0f8613dc1e7813d191a196c4748a85071540d633d824f0806195c2888aa6a06719ec32b50318ea20c5a817c3cf09f13c9e7fd8f26a05b19546b48b4281bf11c406f88fd01be2dba6c5c55b1b15037e23880dea0573a3c47b50299cbe0032746ce8d1375409e4d08f0d1349037e06f902591e2408e32e89b2a03b1f0c3fd4ba594a22e9470d89a881bf037c6fdd005128d037e80e80de9b570d3c261842d147220443d387bb0d9205246fd8e590752338c34f8e3d0bfe36aa06fc4592006130c06f89c508de25e41a7884912c2264c364843d0132404c0a4842718621e9c51c85ff0c021eec4088dfb1cb20ea46d5869ea037130c80d5021812a1f6209ec4c3069e28ec261834f084e052426186c90f5e1e9c50087bb062e04f46fd8e5907520b5c53785ff19c5407e32e88faa03b11bc80e84c30cba1164477501d8d92037c21e865d1046239447588f511d2157c22c88ef069e34d404c8a3b084e17fc300887f0d3e1e9c0a482d90f76) (q (ReplayFast.packedGroup 6 0x39406b8901052229dc52088fb11be0b5456c8acc95d302543e24acd8d9223bc4748ed52099290648080e50ad60a4453b8a410cc226a448d8099113529062b580d720d524062b58901141915ae07280d7148215ac238829112da2e3c5cc893500f6419a52bd047111d15ae06b80e514822b3436488df11f2209416a809910fe052452b831711de1dc43ba840314222944526856b11d2196c47983471a2e2a2473884a718a515ae20182d50d92112c333856b0ae2157c47988f711ea1a7c656850d069212f46518bb50cad2b3652080d708b2237c477891b1482413252bc2d50d92295a520c0e501ae2404238829112da2e3c5cc893500f628fc04c8a410d920b5461b4a4188e20a445c7896d208e3eb251fc91113cb244c4858e5f120901ee1488471007e16845bd838b068601ea49acb991b36344452f8dc9026213841cb84a706970d2c6b849018d92240416a8acd126a240416a86c90806026482d49359202116432e900312360264809491b8d920b5475d490181ae4092387cae9055514e68368a0c80f7100402b807b1c4a3c4a18dc5670b8a0f6449a414583521522072c0e511e2035c072890d127e22cc16a831b028a14e436389b111ce35044d74539828a039449f88b301ae243418d8e97135e239c77982d514ce296433181950be628fc4d6442194d626c20a2d02301cb051407288e281db1e4c52040e5828a417c0a288e313ca1c3c29c814501ae240418d80e505be246c2108f0b01d92eee12b86568843051406b8901063614e438780e505be246c49e88a712860d740cf80950f9e198c33d89410a222eec4a28ae10b1e10846574bbb9286187c2ae8eef01be0d1c2ca873517760e22072c93d114e240407288e7128a1b1456d83939db2205a072c93d0986250c1ae8393163a25143b18793148224dc2cd867301ca198c1c483471281290621f898893cb051429c831b14821b144f28db1a0ba238a520c14511c610140a2870f0a72229c06b89010636105c20c8db1148241726d8c93d12860d740cf86631282279430f855d01be3bbc3f185951d8236c47ee4f4b898610fc6fc4a418afa2b2c2ec8f4a93cb29ac4a2470f8a72051406b89010636100c4718a4113ca0b7c48d80950e1e1f3a520c6c50cd625142c7905c93cb051406b831b11c6100c480821d1fd91c3e4f2851120b914e60a288e32072051606b8a410d920c6c06b81450132237c16a8fb30e1e1dc452885388e1f0b54364870e9f67035c46f82d50d92100c3878d07843a1dc229ccadb11dd051629c80d720d60b5406b8539013241ac0a2831b1fe61dc47d986c90806341a7f9c6c9193a3156330889a8a73035c29c8a4191460c6c52088b111460b5436480991d7621ea520c2d50d92100c04c904310f514e629c80d718aa1b2447788df05aa0264520870e9e33294456d4c558a720514364831b1e320b5462a841301323ecc3b88c9d15e2223c44b84c311ce3d7c0cf889498ab0b5436480991f661dc462a4fb38cc60b543648a1114a235d458e8adb0d3a06544d1900f13413c6629c86c901ae3ecc47f8099110205243a88ffb1e313ece7d986c9193a2fde3b88a51187514e618d809908061b2406b853911be0b543878771142229445fb88f5012a1f14785841316472c8c573470f993a21fa29cc31b0132051420186c901ae1c3c16a85391a0e1dc464e88951fe6239c2098af1112d341e16a8d068a730b5420186c9033e2c743b0875f0e5a204434f84bd1a2210d41a685390a9e03646f14ff38132100c44a8f0b012a1ec2785c51513c93a5e16a8d419d2e2c72387c09908061b244408663121e350420988ff20de1dc43b38a5105421a7c07784bd1a2210d438787f70fae1444785891101b2371a785c52b18460d6c6538d6f8b2a2b926a0c67b080602547858f790fad30de0a4903093cb09548194145a0ca283483288a120ca051447c483d8d923fca0a2cc3705aa051483286c90cb635044d0883d0986110456d8817102a204450087650f2629341308b1d13ca109c5938667033630840de8d6e9a83196c16a86c911de110456d881710221d945268b1d164e199c47a88e90a9e15cc1a38ca9159530de83280d711bd28367ff88f8843b28445288b2304c5051683288a10132109483280d711f2196c46f82d5028a413447986c91419051616a86c9033e15846a08b1d164e2c343b08a110ebe05243968771102214e40a28c870d3e00741a884c70f0a0872506ca0d164e23d461b88e8941b05243648a0ca0e3129c7c4506f8d9223fc64e5065a0ca1b2406b902505aa2b3632e89a715b6205c500831702922b32836c6611ffe2742835c661122d419606b831b0132409416a84030d92416e32e889920870524813c3171a0e1dc2812c65d1229037e2fc80dea0371cb44f450119276098a807c5f3147f15f451f4b8d89e62e343e34fd78ee20c5a7cfc9170cc2237a7b7c2b510f93d7e7728a3d947a1a7a50dc25714353ce647a88e711ed3c961ac8d5e9e1b067c2b08534979b067c7724bb58caa2ed4131431b887a11c4237831b116624fc4d989710d8615dc5e6866693e3129c7cf431b88de11c418d88a7126e27c44714e67833e395a4f8ce67128e10f42bb8f250ccd0c6e238831b197e22ea18dc0d7087a11c422c846f0132399c18d89f11e1935561188d551b0127c64f882d50292) (ReplayFast.packedGroup 6 0x2714718834f195e272c36382310bf2362c6ad87d30f9a0f3c50088111e4e31dc09a85029e8f03ac797c31911f13bbe2558f1b13e610147034ed781d60f1a094c17302ea04a413e4e9781d621d40c390208723093c2018df51ae23cbc1ad437b8a1a15ec2948fbd065903ae34a830b06f6180c07583911b570a446e44d4191ea231633089c6872303ac185869506f6180c4628dab07222a0445b439186161a543018a6b06161a5403d860318fa2a044c589591222270c1ad897505aa08c45898fbb0aea1dc43ba89a314221ce41308263015202ac1c881c696b319844e648c586f603ac4628695061601ec301852b16b2287c63e835b1f7629ac5eccbd9114622e416a86c71b961dc418b89d7026a227c2f589f30cee19e47a34bd997b2244c4bb89a505aa33ba5ecc6c70bf208c42ae8feb082619ec7f989f296b30dec07588c516b222f450f8e97122d2d661bd80eb0cc2231228fc4230a3e195a568c64d0d061a14480cf890845231618586950c06231454088f4918b1a5418588a10c0614ac50f8a6b1ddd22a653588f6874f0b241678275049e2382075c30b0d2a0dec30183a701d622d40efc2910cdd03ae1d3837b0d2a0c2c03d81df137e287c76b890f0c0603ac4dc88e71a922cd44dd8ee90d8e08c465887710eee28443a58261032a1d0433b86791f8e038c5b14741895627cc78d85bb0ca2100c314835917b103ae1bd80eb074e1a5450f890f1dae35021d3c37b0cc603aa1c8c02d1201077e1bd866101d723cc5b68695061601ec32f88fb0956287c46f8603114203ac47a8f3911ce3524474856904621b1c16a8695061601ec47588e516261dc43bb836714221d9c52888a90e96410463a88e11dca0a8414f869f032e12f424081df0a0a14043a0816507220e9c1ff40eb86161a5403d8a1f1142237c16a84ab0c06067c41588f71a163eec47788c511c23b943b0872d1cce23a45ac859b15a20fcc075838a918b23148204fbb9f9229da7d9d07f1b1136ae34a830b1aff2cdc03d460388ee01ea1bdc37b10aa180c63c85970cd531e63f0885897e3100c66f8fb11af9180e1bd885510b21a54234845708da21b443583590d9231e443b8fb310b60b5448d8853096e198c43785970c0621cc657864b17e236ac10346039f66216c234886d0d9211b422b83590c0621c40c58da51afe215a7d9c46910da0a1c50788730c063574438437b90b20c2c0dd8fbb18f221dc1bd82930fc2371c6e28fb286f71f845358873210221b436490830292214c3a88af106f5420e5358a4510e54206255866b0fc229ac2be887310e23fac42e824f0cf61a4c28e85e90bb228dc7e5507f9db21f4a7f7c0bb0566026a7ddc85908d2115c436886b0d92198443b8fef107a313c42988171402326c7dd4fef90ba0adc42982b51fde215a66accd5012531e633088588fc3198c43743678b8a1dcc3ba87770f921ce43a5851b038e0d9c31847339cbe21aa301c45708da21ac72f88648b5b088c2ae85f90d7a17243148c6f0fc60b2463c41a594221d9c5288ee5053e1a740ff85ad034a180c39987e0a0fb0ad48394fe991f23fa445d50738282335c65d831c8307060c28b4ec99d9241ca83dca11161541e60058c92a0ef2c3444c41a5834a3b92454ca1111510476508811d04c53dbe15b8f6e96b70efc5ad439b889a0e6a6b6c4451ad916be2df85ae95db39e4576439b8db60e6a7afc2df1ebd24d622b8934991b1b5c646483d859e20f27dac55713d13cc636d8fb49df73bec1ac4f058da232c2610c01d18412a7e01e8a9e964f1b645934ec18b2a3b026c2c2511b093b762bd8f3099f3112c67c4e379c6e3b72718c1bb1c6127c625589f0931b14644c64ecd8bba3b32685cf051a15233610488cca0eb096c47c4d9b90ea15cc42a43e18ae607121d5c6ff0f4617e46cd86290c5e0eac1f050738282033256ecadd10fd41be36389d6a0cb0a4442c452d88e614b282fc2b7056a21ec44f905b8456318a527cc23149e362276aced511ed410e47b8feb205f334433550259c82104a808c8971fd62252807c6770cf222327f9c5bb0c523f7676c87ee9f6721cc42d882b10e13eb6792845d15013bbe47b88df1dab20ac47a42078732081a5dfc4731a162efa75dce9f11dd3a0674f890e834b0a7c0b7c16f03492d6e2ae82311aee071c0ce802f006a2d6a5c8c01d002e006c5c881c48e331c640664c2b846230aa30ec6470c92175430e4b3196623a02712c6bd0d8e27326fdc4af0d2513266a6904087a70f4c2644d4d845635324fcc5930bba27e42944d9b869e362a6bac08705551c7e5088a511dca1c7c34e409f813e1b8a056c7c31921006600c80ac9a2f102c05d8434986f00d42bb81c6976b40bc3224b999882033a5c7c5dd0b26190a5bdc22318b52b36053901094c3318c4484a419bf62242296c5a11c450dee15b885c80f701ec47e807b136e14b4238837b052229821bdc47106f6273c5358b7486f7252c45f82310db60dea0a2c58b0a2a05124b6c19f1aed24060198a068a5b01ec5b740d785aa2844528852d1ae901ee03d88f100f624fc06b890d05aa03944808471052225b45c789af13621b1c6e58fec920301ec811456b845630b203dc56b11c6417c2b580e501ae290449e890108e20a444b68b8f173201ec7774a4181ca116448082911269240681c856b8ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6478b827c8127035482b8093015a26d40a786c90756104420982cf07b6140c48b845708062c8c7eb4503850e29da208c9b50d92053c2818411122e0b5422b8403204d10466f684108a0725ec4da844d135224c42818916926326d44d484c306b225ec1438e7b049e271c3eb8ba51bc91f5e1a784c3089a053c1648277013a294c21643ab812602b482b80d5117a0eac3eb8413059e25ec6a189b48faf031418587d7109b115c55c47d7882215f420f44118d2a115c70243ab81aa024c05689b520ae0eac20983db92620b3c6ee43ab8d2a26d44d484c306b225ec01a844d0d92053c1d589c70afa14342a4819507b6245c16a80a71d890f6e286857d136a2a0412783db08222b2c6208ecc88230d242088e030cad0f6e4e68b01059235521d5c9a9098625ec01a844d0d92053c4268965132e0d3c2b18e5f1d3e362c69a89cd122e0f3c1e883db0be617fc2c7824f07562e943888e188757053c1648dad08fa2e9c76687af0c861bd439f821518c102b682b80ad0b2e337c0499057015a03541ac89a903960eac4e341cb88d2072c78143ab88d2165c7118917014e25ec22382d5069e257c13140ad812611a482b80d5018a0c2c45e80ad122e0eac4cc89cd1056271c1498dc68757245c45e897b06b226a474f8d5f138d02b6049846912f6415c06a8a6b1c4a27341d58413049e02b43eb8b2b95020d6a3ebc403160a1f5c2548cb51c0620723ebcad115b902b64bd8359015a26a21d5c231059e364a056c46914d6273471284e70d2a02b461589c70afa143466a8dc6815b111c4e685750462389442689970d2a0b2416c82d71602271c2fc8c1f1a461cd439c8a190fce0eaa049d05701aa024c0568db50fae115c2018e0b0cc21af446f82d51a0e289a3ebcdb50932382c33088df11de140e16a8acc817b177c29440ad8126415c06a87d7015a104c28180bd0cc223a422688f0817b100c33082cf114223a44788035165502ee2018f6b14be344405e80bb090a12346b8832d19ee3de2056c0c506162ae434a80ad150238162018f6b049e0d6c52f8d11017a021424286851ae2195c288832c815b2a040568ddf8cc22282620c685146d02b633080ac89330e4424c8970815b23c40a78499015a23bc70d88e9102e1bd470244998722110c4b740ad85ae0b64478814f0d7a02b447784c31882239447488f5006a12623ebc09320ae1f5c06a4503859e19842814bbb8d0a195a24cc4c3069e158c24c8d8b1a6a0f441ed8dde8faf198422b83590fae15f428685450be6115c35e88f111d222844778ce31eda205a3ebc4570fae140e478850311dd1f5e21e8457015a1af4478814f1046239447488a111de23d401a856309860d3c69a84991b1617fc1e88ed6812719840494145828a30e43eb8683177536f618582c699ab15241378b018a1a15f466a4add88062c1440e8f96951b0e9c45b857512e90e9e2ad855d1155024e23486bd20ae035404985971c460e9c20988ff11be2b742868a2911ee1c7c3b88a8d16012b7623486bd06b62b74508875f0ee2204463583170d3e21fc09a84bd1b792b765738b0b013a297c47743a788d2165c71188df05aa3ddc35e8add11ea143451488f7074e1dc4528869d0be639743e28bbb880e2eea1d3c2d50d7a0e9a56ec4690b2e388c46f88a90b5b0b5435e8c23102e28041d3cb01062e08ac0a08adc8127024c20982cf08d21af482b80d5018a29ac77b83150eea1ce47784093a0ae03540498469018a0c2c45088df052637146e38ed48127415c06a846914d6093c34a8825114223dc77b83a71eee16b42be850d0cae100c1ac8f51012516b635e88f50b5a0b246154f778d061a1456884a9181916b64748575006a093c35e835b11ea16b446082b310fe050466b87710eea294438a873918ee318425e84471a2223ba2d6c5f90aea1af42e48a5d0c5212f43f18d1114322de447743a791d211a453588f70aea00d412786bd018a371c47a8c2b0b5a0b241d388c104ee065404e8fef038a23bc39a84471d093d1e25e8d109e6b00d4793c2311411321e6338c5a9307179c32440ad8d7a321c4c18815029e02b276bc3db1b59325e00e801706e5310664b8c4120153a5e0a09030964729445088b229b47088c5044b2b829e1af4595493b92762c2a24ccba709321ea26c5c4f71a4a0dca6c2c4ad0846025c1964d6391de237c4788baf85aa029c6b14b2b9b462ebc5954d43944e331e3ba87151c3128a623488e68697115c2018d11017a0e5c242834a8a07130c6d14391889a111c4cf42fb820a026a0d7c4a31eed04a60ca8a1104c1035607588f906323a5c06a830b01d622ec48a88f90d2a21d403d8ed709563d1c09489cb195e19ec663412985aa3cd206ac0d501d621d404a8fcd1e8d0356075887511f21a54185807b1dae12ac235809511760e4473b87d901aa3d1c4ed85110132062432688d915220b2409482c081ab03ac43a8695061601ec25580950fb2212c36389cb07e62a2c04c8a2901c603540d7827b05f601dc10982c10bca19121c8ced701d60c2c43a8f470a060e44663c0951a861f621c8c0eb10ea1a54185807b095611ac04a87d90a2222ec33d8391195e0d644e586c7046230ac52c8cc71389350e04c8d428a0703ac43a8695061601ec76b84ab08d602547a387d912f222ec16482cf082619ec1c889a71b0a) (ReplayFast.packedGroup 6 0x32ea350c8b90d8e22c445584471166053c3504a4186b21a54580849915e2341c66a86c9144e29043b88ff512dd341e2c788e7195a2c1c20d8f890cf232ba66ac5dd0b1e187c2108bb90d2627c460fc41b15f12ee632586770cf2081c7c84a41983e1a6401a85dd0b1e29043b88775143229443c88ce70d3a26bc2f98bb8948331ac5fa8a40983f350c4cf4af1994a307c4b789711fe22bc2652c9a50d3226c260fcd9115e12c062348a8116021b1c7f58d9512e92c0623484ab120227cc2ec8519181e101421185230cd5240632686770cf2240251fc46914d50c4633d8311115622c42238a3f1166053c3648acd1146093c3508caf14d612cc253840f103a1cc2350c8b11166130c45583590d2a22e47738d810afa14342a286a10f7528fe33d82b708d212ac43d8a81195e22dc45c86c7185241f2188c311147e23a44b886c9056e2c02350ca510d4128fe1888499006a0adc62389030d922e044784903988e240a1d5ca3f12190c4633d82b7095627cc657831111d225dc44486c71d2d0c4628c803506221b1c47b89a5194a111c0a08b80862314646ca88f71d2e32920a5c0ad012603540a5841314061a5460f831111620eac452c8b30d33377462743ab8c3e139c23484ab0d3219dc33c88a50e610c4618883ab107b1b243a043ab8756053c3a0d06311e10eae1d583c90ee2294433189a1189e26b21d5c8ef11e220f41d58c8a862300d460f861f0296335423484ab14522f642238741026a0c442858505079e12f468386631372158c1a78b9d973a0dca683c8f31e7215bc1a78eb518b51d0634a846917b2111c01a8f8509560c2c479874119120b042f289f30cf2328c452c3ed114a2d8a66ac03508d212ac5ec8447120604d40a08505097a1a7c40b8a011936322c6308663057e234a630c6631125240e4818316983f307c24c8add045e318445888b3190f0f642618be498c32f6401a823115e21dc43ba8a510e72313c5c389ac983f307c620c8b50cc6228260fc03517b2111c60f8c3d8d8e08ba60fc22f095611a41188d79026a141425e8c3c97b326845e7c66311dd2e9644788811d3e22523a0c2231a4e316a0a5c14b056e1d04474897111122d563648e968e83052c15b8c4709321d0436488b31f0a23c23a0c14b056e311c3a0904f056e00d418b87751d2e1ce44498b7b1edd2c0674b888895bb1b2436389b0957323bc73288f08e830eac820414b8cf6031423482b713e63d1415a84050cd6052c2f185d51bfd052e2a782b70b4608bc363814b11d20e6e444905b119508be82588f6829719ec0a5905f1141052e01a8231062a1dd43bb87390e9607140ca8740815b024c06a80c50d2a0b2416782d5082602b4117814b08060e6c6e8835b0a1a0c3e785903304ae0cba0a5c67b06b20c3c0a589051216111c55c890d029e1b242618add195e125c34184f295bb0d642cb8695147e14340a24ab98cf612ac15b89f303960ad465788810b76244446189130282156c2fc86c704563484314414b861e165c33d80c5050e093c15b8e2304ee1474623843d013a052a117c0d501260b3c20980ad018a1a54185822f08ae0e6c530c2931b8e1f5e1ad8dd08737100c22b867b049e40cc286835b1c0a12ac56e422f81aa024c1678413015a0b54062830b0fae228c482890b052608bc48684c307362c44489422f861603540628093059e104c3eb829305920b54056822f08d237145408bd912211f5e16482d5015a08bc33d80c5049e0adc28e87d70b1e29ac2ee8caf056a106c5e785288faf311c24c835905921a545808ee70fae25dc4d289c3136200d42618931869e034c72d87108faf1a5477386c704620f6c62c82310d8e298228ec46913e619ac2f485d90a3a28dc6ff422f8cf6237c12787d711e224c45358caf0966129c207822f181924c61ac86951602419a3ebc469095627cc3358c53080a147a056c67b05aa1a5405687d708ae100c7a28935050e0f923ebc0ad05aa0b241878a0505aa02b449886c90d8e2ae43eb890c957311a433782870cd616744894931856e0b2416a80ad061e2ae449889990faf36fc3eb49998cc6243a3ebc2d5122626943eb89b09263311c24c861f0822416c4988998957311a43378287056a19ac44088c30b3a416c48947d7850e093c6f687d713852666485890d098640fa498cded056a14f66c688d08823223c44088911bda411a187c8df050e093c5078b5520ce34cc478430d8ade00d416bcc67038d02b605686950616031433d845708063d1453b866b0526093c1a590330a7a0d6a056c67b018a1a5418582d70d921b1c056897112ee0adc23484ab13e619ac78d863b080a2b14280805509c902b616b86c90d8e02b4186830f0cf61a6401a8411088e2e0234cc8b3117211a425589f31e36178c2ea8f3e882300d464389a0815b0b5446f88a111e623ac41188ef11e223dc12780ad145223d216bc2d708224102341ced90f8d104633182b511a50f96487866311bd0b5e16b88ab11d2088c15b83db98c6222216bc2b705ae198c45a88930446318a1d5c8a111e615bc01a8da285af2284479856f006a368c15b814110fd08be341881c8127024c1e3414b8e260332056c2d705b20b241a78447006a15bc05687110e6a1e341b88373066e0eac117814b18c10eae37f87a307c902b6164834f0f4e286472b8533032a)) (q (ReplayFast.packedGroup 6 0x11cc82a80ad11ee072e1f98d0b207902b682a88fb0d7a209404080d50616187c056852d11be0b5405d88f51dda16b440b82c50eca3ccc5fe40bb88e6062c0e58187058e0cbc2038d84815b020482a859511f61af4273830b114202ec25680ad1d82035e0fb82c28177187c77b88a1010223ec35e882301aa0c2c43f82c719ae1dc452880d711ea3bb416c80ba81af0d1c0fb8aca81771ddc3a587750e721af42fc855d0c5218bc2e38b5a815b11cc7bb84ad1dc2044404b86550f8a05d415582c91a9230ac47a4093984626e2040c0d5002e23e44bc884912c2024c18580bb08260b3c05689b3029e1b242268a270ee21dd43b38a510e2a0a8414f8c730d3e385c260808101ae236415f8e971131035e0f281db05820414371408181020332056c0bb08260b3c06b84030126035400b80c50956114c0568901195e272c363824911b20afc44c809b18d6021437b4249802e024c05684ab01ae114c4808caf13961b1c05d8413059e100c47c822b20de2a446168771117627145918f9d122902ee04980d5002e23e415b8899017626cc3648e97002e02ec056834b01260ad433d80d708061a5416482d5122a093c7ce9033103a0d6c2888e7f049e09f421d82490e1d0d2e00b88f901aa024c15b889902820ad433d897911763fa401a86c90d8e2e044d989cb087a12ac6578eee828b03c415040d7802e03544d380d708260c240a289b286130b3c34c4145802e23e406b8413012602b406a814511b217ac15f8899044a1b1c4e584ab13e619dc33c89ed1f120fb40fa83bc844b0b3c74b414581ae024c05680170616079416084b1028a1b1c4e585dd195e19dc33c89ed07da06967c48115077905160568017012605140d289cb195e3ebc4fc41a5828a035c2098017059e02b41ac89a701aa41bc1158c2d0ee2271483d8e7b1229051606b8413002e23e41678a911175035e00b80bb13661b2406a814f015a25e44d3835901260ad415b88f91132246c48a8fe91cf62714223834f04b6130c72d874e8177005c049867b015a035c36380ba81af005c47c80d501260adc44c82b511b219ec056905b0177272c2ee89f2815b3cbc00bc09301aa031434a80bb002e115c04f8935050e3744267835a813f115c59c828717e1005e05d80ad012603541ac809f034a126400b8413028a341c6df822512de267c36480d6844b1a5434c890d1772029c6578ec9096e224206bc97f12a220dc4cf890b1346053c5138b890ee21dd40d081a31422294406b87150f222b9c34e869f1c2e17fc2988c27153a00c41b9414589320d6456e8ca5044a10440a28c8706110c461ec8be4861324345858a110ee241bc71f4145933e242c0a2814f171206546d2422595ba12641ac8e7b028a0c240c5853c828b267c4d18a27146a320200bc49906b219ec6da81451a0e32bc15b84970966129c1a58c470932104418b89030ee21de400b87c3044a292483d890c844b25444cf890b13463e4c27984f9171216a40d18c26828b36d424c8225114a2b742cb83590d2a0c442868c0702890c461128add09320eac1848acd1c7d089656e835906162694485818b044a38cc6d2819514cd0c2683787710ef229443e18309029e130c5778d8112e90c266e589ae844b0c2c4b7899f134a268c719814f07b2156c2fc8d1e834b02ec04f80fb8b2e3c2204fc0bb037602b404980d506220c242098a0301f620f430f8499082208941cd810520c6053c51387710eea28443b38a5120021c5441382a1187631cc34f8e1709022e240d28ae70342027a112c8ef11e2334c46f40fb893206ec56e8ca5044a0e6c0829063029e289c07d8bf694070d641438a0f15ba32945018a270ee229446408c4f0d3a268c2f981ad1b3d280e1438971133e26b45278d5d135d089624c88e911e2053c1128a7b15710c2624c83091b7e0adc1cd434b8d92267c486834b11210e6e1f28bd9014e2b347648890861312641848ded08220e6c4d288a593622b344894411882224121cdcded15ba0e6c3a0814f098636043dd8a5120f630ea1cdc99f11de2d54822430989323a3418483ab08220e6c4d28acd1361104624c896f159a25c21cdc499179e029c56689af04c633fc6c4430984ba0a1c1cd8309056e1042184c24f1d1a2b74184896f12e225d464e8b3f0ee10c267468309114a2d5483348a591e23ecc4d7439b893225dc4d289b11386130c1a78e5b1bc90c4605d80ad01260354234866f050e133c18884130d420e6a188c46906221a862ce866a899f162c335439b895611a461e83c9073624121e4c3c916162f621e4ca110ebe1dc4408869f1a0a0f221cdc9131216243c5278910862311a43378287056e0ad4335858b07ca0c4436384cf12ed0c4618888e9073625da188c311099f269444b84470697029c76443118296111c05383111d92224a188c447062223d444a905b11a90c461a78d291b11052e4778e4720b6223a05dc3110296024c06a80c50d2a0c2c22b834b099e2cac05d44cf88ae29821a5c45719be12ac6b88901099d0c46620814b01aa031434a830b0d420c4422b8a7711ce0a4c1ad834a8d430354188822f140631643a043118296024c06a80c508ba100c67e84ab1e362d8c0898e0f0135052e056809301aa052c1888413148222c43508a3f11491a8652088b90d4211a42558a81120222dc4f98c2d0bd6) (ReplayFast.packedGroup 6 0x19844774a41861603141e38a6114812a4632f88d294c32a4453089b4952719844604a91949e382a545c66111e9299e2298cea94c323ec78485971d85293e78485971c5929260538e94948322cc1498d32946b34cc4d84a2f8b2e2662505c2c91d8e1abc25e85f31c39260e48689831225280e74a89ae93f323c447b898388d21a8249dcd59062d24d604e80a7134e3a1c2298a9290c718dc28044e589161392161c8630585229668983148e1f3a7c47446f78b061c3c47386f70c1619b4217826f0d651e8e75388de81fb2afc7038fcf0812136430784950d620aa457580fd060d0b0e5e182c288b7229455f43018cba23da097cadf09aa3d541098ccb1bce246c18087a3060e116c097835b0876195420484108603246c26a8ccb15be10941808e01094a102415484949237178c6fd4909943227a2481c65d139523fe5e180790a0112e67bf85d91bf912c62588abf056e12e42ea88ff1bfa05542698e15060e183c7aa48a595be135445281251eaa084c18348ff89622afc15b84b90baa37f42698a2f1ea9229656f84d5197a27dc7aa85070c6a20da41ec62d0be6355a41bc3b507fd209e6538c0f0baa26ea3d1c125060d0c4625e86db06211d7e01e83868e1f160c57b866c88b70fcc26a845a8def239c2c1860b0a96151c2178c008dc711cc335866f0b420a4a184c03100560c22363c77106251af65ff83708d3308c42b985c794160c522d6c4af0a7b17b455f453189620b02296c3b90bd22b2a264c4d5172512e62f184b9157d10461d28410890318cc349446199d213ca208c00920f10f960cc81708753088c820424387e2090c4c1439b80ae0a1c7228e4b1f350d2e0538a5485871ac435784d71ecd09260ed829e844b21640d7c65d00c1035647a835711dd020600187e880c3035403082490d0e089448a82d511f20204255886916aa26ca040c06104920f944de8081035e23642f58239134e0e6c4d9834b13e506be040806107ca26f4112891505aa035412481af094e3c7425584b71c12143c73789b3188e2b9445d86c9062e16442bf87751396271439c896c835f020403083e5137a0d1c112891505aa092411c89a7073626cc23381af0696276c6578405139623e470486c715220b0a1cdc061044a245416a81cb01a90c2613082630346068454e422580c20e6c12480810612236447c80d50616031414c89b30d920afc15a8899044a104a184c1e500c20c2c06a80c5010209241cd829913661b240a7830904723c743488e6f1fd10c2603088f901aa0c2c062808104920e6c14c89b30d92053c4c9884906be269c1848413056e226482d8c6304b63a5c11482190eae0b6437f87c307510a661a384ab1b32119c0d789db0caa101c2028e091ce20a643ec817318950f960308ede879303bc25e87f687531e8c22184c309ee0ea41f143ab888629221cdc0611e5d0d2e23384ab0c9a2bd467842c39ce222ea124c061049223e20d7c4670ca2143c0d789da8493018483641cb814e110c49d414b88da3aba06bc42300d70d0c7c34061810201ac03080938b42300a030c08100d60354062830b18362134040814b00d6024c2308d3f03961b2406a869500c2104c167822f144e1dc45288c8101ae1a7c25e8a3106ae0aaa06bc35f11ea3344484406188061b2406a814f01020ad415b824f20660184775824901ae227c43d905b1171092636488f3208223d447b8f531a2617e46a641cb810201ac60d824880d7024c04080d500d60b0c6b181cb20c641245d78998839711b42d081ca8587020473e806b810211b459d808108da19ac03580810492052c2cd904f0d9203540a780d708260c245ec40d7856a0adc06b8fe711ad01ae040846d04921b2406a814f0296228447788f30612110c2618413056e410443f8223063a1dc43ba87770ef2294439c874b0f8627841d4866b0446130c472882311d61b241af854f0b36334403588f715de31d46d6424981261d020e8c22b1171072e6a483470ce60d740e8414b810202ee82b80ad8b2a34f204fc30b0589024e0408c7d0126020423980bb16ba02b404f85a119be0d74255814b02263374825414b81020354062830b20960fcc54f8ac4813f024c04080ad01aa03145df904a8127020463e86c7010211cc05d8b5d01aa02b406284ab0396027c2968093082623fc1e4899881271b1c15b83e502960b54585875f1022198c04941cb810211cc05d8b5d01aa02b40e5841304920afc82786c70c3e08c4631901084930924155c6631371072e36382b720be035e1188c6318c102ee04084730616035c1a5839b055602ec0e589cc8557062c16140bb8d8e0e6c185808101ae0d2c42780bb138e14b448b82d501aa0aac44d814118520c5a155c4ad1e0e3b8404b833081af03540568081018a2efc5ac8081069603540628bbf1c4a02b4185839b117a0eac2568ec101ae12b47708655109e0acc46d8a9105920aaa1d5c23101aa318c44d42ab88e612b45688111012e0aac0ba8c9287371984056434ba0a602b6040847301aa031418580ad09560d2c47b83f3177e342c5458a9f02262b121a5c081015a352447a8c7d11e612ac23980d5018a1b1c2fc85510696027c29688ef11be0b541e4907b08261f8c264434b8d8e187c040835f01aa22848218413056a0adc820887f1a9a344c83942499fd632ec61640ad8102))) (q (q (ReplayFast.packedGroup 6 0x1b4482d88f0853b08ac7088f530eee1d2c14e89bf0b8a0f22274c0ef03060a1c6d48ded139a28d446b85cd0da62ae21b5c18301de0a640628a77050e21ec44f88a106d622f44c888b3091e20b445c448f8cea29dc143840308ae34fc37b8a6b06b63c6c52f84b3094e09c439886091f850dae0c180ef14ee0a1c6ef429d894228920c1c0ef05320f1c44c88d9061623e414e89b3030620b44e541838cea1a544fd82c10d621abc56086091e3a2afc68d8e07080a123c7ba818310190a7647c867513e627ec70a823b9c120c6205ecf89017903be14c830b018a03bc45d88a310f6050414e88b1052608ec337429d8616031442641098db60f642268bd51aad03f669f80fb88ae239c3eb40ef86d603bc07e829d01f6230c46f822b021211a448686db18c50426517866a81f704240a080fb119e079c21e84470cd6168446540fb81f61b1c33585a109d11b1e0a0823a89d308ac0a086750cd6133c2a7859709d2079c2238a0489d323a447a8a0b09d21b1a07dc8ef01f620b636d905a81f7267c07d904883cf029c0f3431b8db60c6a14ec0fd01de0a6443e8a910456053c36d8a4310fd03f61b580ef053203f414e891311be1674350817913310a76084805f09ba19ac21e829d08b62f62389c7111d4d1376273859d0b42269424c845a853b165c335843d053a116e053814103cd05e67c086750d2a17745308ebf02f10a767c08695134a17745308ebf08362be47c9405f828227e414e805f1e12418a14ec5970cd63c2423689b1148225c41ba80a7140508ee053843d03cf2df40668ec70e2212f46b04109818a03fe22b866b1f62374207ec8970b3a1a8443f8c610bba298460f83ca81df0dac14c88d9113203bc11580fd13661b6c63188f881fb08ac07e88f9063219d44f98e09105a03fc7e640fd8956245433a830b0826116c78a89a681df226448a830b139603bc47c810901fa269c097c7131d4d04262c9831881fb212c33a80fd094e3c7470386091996190426e823a81df272c0a089150cea0c2c4d9893513e612ac0978e07134e1014269849501de042420982a915821acc4e286351d2a140423389788213050478a82cb04c61d743908769053a079c0844af1889a3c82512c5c91ea628947544aeb9136198443f4a9191223c242cb898398c221fa02fc983018a16742d08fb10b1625dc6e8805f14922692520c457133d0dae6de829986d60a645488a41113e12dc0c9883d8cea1a4c2dd86951a363e042ec88b90e6208ac2028ee111562b44459814f0db63d4c1ec844d107a1dda568c4691e12148c2114a418cea0a1c6da8dbf1aba19bc336843d0a9e168452088d711aa232c25b8d3314ee1a4c46888cf0b761b6c1ec834f1a7617cc188cfc30d5a0b241884a418cda16842a78d5d0cea12dc69986930b7608bc11587410db63d4c52087770e9618c41ec8a0495232b4446d80c506d60a6444f8a91050e165c6f18a6d012e1e22568d05905320dac1438ad11b6a283c2e689cd0b8a26fa568c36b05320a1c5078da915a238446ae8ab895bb23a447b88f306373d4c689831a95a30dac14c82871a66383255cca4116b208ac7a987770e9619841e4c97b0792271a520c8e911ee23d44c6c3d904563d4c2ad8d1485330dac45d88d9078e23e418c84b70616031453089cb053226cc55c88f887930f642ad8630853312dc530867513e60f2414c8e090bb20d642698e151cf635147aa43c98806114c26a8f331f3a0d6c518436b86d619d452083c91186227c46084b7056e1a4c20982cb131a2b1633188d2931b1a1c2cb898d0cd63c2422b88d1119e053c36d8b8a87930dac5208687020a0f24451898511be266433a86930b7629842cb89130cd63c24115843d08da24347a78905029e1b6c3bb83d9107b1d2c41e43c986d6290425b82b708260f24568904f059612dc33a8ac515ba053c5758bd916e208ac8254aeb85962b740a784e70cea12dc5628d3f09322df48244add8cea12dc562830b018a41240538b0b0ec61e4c33189ad08d21b8c26789731372111c6e14ad18cea12dc15b83c905960c2c450895f11e2053c56288ef014e2b362218a70958b115c20180931e35257e06284690dc6264426788e911de23d40538b0b088e0d3c4af43c98cea1a4c18580c51f0229842ec8dfd0792053c5628293117229dc1158b7111612b160a78f810cea1a4c2ec8dfd080a3b8453082cb0b76165c335843d08ae2df44b789a507b208ac36d8d7b1aad0f2620286750d260f242cb8523116611a421143c9859619ac784843d08ae267c0538b0b0eba1d8c3b4879305420f242144a4186d6236452089b3020a1a1c43488f90cc626f453089cb157308ac54fc6db18ad298633a8cae948304143438869122a19d418582b713e6116c20988f9134e0b2c585875d0ed2198c15089bd01de382426987f686d73e7c1b587199526236a1b5ca41078e0dac45e88fb1d86061c04b87ea86d70dac71686d3029e0c5c3b88a110cc22c2c45088ef0b2e107a274d07b11dd0dae6ef8e2d0596104c34082c90da6165c20f8a61014e110c330871906d623dc7a985c904561dc43bb86890f4e1d2c274436b8886029c16584130d020b240a78d3f1d8e1abc47484bd0be6182c21488f50f5e1e9c70e86f50f7603441b584f68e33029c38c44e9885212f42748bea8e33110c0a7871894c3) (ReplayFast.packedGroup 6 0x159420c844917b11066180822b0dae171a1a1c2b7095627cc2338891054a0d0c211840701350d0e1a18419101a16cc32b489193e612ac23386b10d5e135c2d8880d07722b541f3816b00ae01c4626838d0a7e0e12405c84d058227ec4058e4f0d61213623381130a163e541fa880d0b621abc5e1883d8cba2092416c4ab08ce10144ed83a3072e173c14b89f30bde0ad415f8b6709a633ec3fb840d0136056408045cf8956119c14b89f3123617542e7880d874a002c004832d0662108a2e7c46709560a5c1f9850109a632bc5b343af8b9e07bc1d7851a8fb7031402f89ab13a60b1c45f446588ca1f6c32a8b4290070b7c591476d833e1574680853b0fa61d9439f8265038202ac3b647d78be618aa383c2c904c5131626280f1085a28e438347418ac6373c72b41798b1e05e4535442f885e0d6238eccb711d91b8e508826480e701cc02b83f71c411b1e516825a8d7b029c74146978f4e111c053907b0d2e10b2302c035089a2e022e8c2931b4d04260a781088b9b0fdc32345bd8cb201822dbc007013502364ed81870119149e280812709c91476261842c8a072af404d44dd8afa317c7d641f783ee24b470a448f8cba216220ec4a71fc10b1e28180fe858b17d429942998cfe2c0a103c149063907de2698f5481cb12ac23389f313b617642f484051bfd025e63489e881170a9c10581e0810f238c81c808b114e238c2de8941040e025c4a580e510be02b412d89370eae1d5459686f1182616dc64f8885013607cc0fb871b010e24fc7848d330a4e0a4c14c880d0589039604b894b0b7a250404a809908e21f3c3358511031205dc292841d058d025e24782070b7a250404588a711c6025c42f80ad04b624dc3ab8755165a1bc42db888501361c6c044893f0a3a11a42558900812f1a542de8941011611c407280970a4a19aa247c4dd1291081e4a285bd128213744a485cd040e19dc33c8f891959081e2e6864b0cea19dc33c82071815107614b8d2f082e1a4a04bc46909561a4c24786770cf2038c5b18c0a8117238c045818720b9022e3e7809701162524163818b0cbe2502045c08b031636c2045d005128e1f3c04b81910582165c20e867b0112022c34985218a42195a20ec41d0cd517362ee8693083a29aa2dec66311c516de04c809710be1f3c6098189193d16ae22b835889bb1984471448f966a19d403d445b872e0e8c2f743c988ae35c2188c4531ae10ace21484270156308214ec2271b5d0a6623484ab13e61934211424185962c720e8c22303a1048e09180c0844305cc49141e78c5e18c42d585d0813f19744604051878a0144302405f80be2284827805f048222c406280ef0532027c34a82bf10f6050415a841304420a74459844303ce22e42f58f81157e3afc24b87310a1e35bc4558b4f06221eec2f98611143222dc5468b78853b0afc40f8675095611a42d689f30bb637fc2698e1511fe33ea120c05f01de027c14c88a1056a104c15f887b028208848278a770806115c33a86950bd6306c5408f811d7e0d6c3988a5f04da2072110c30b018a228c149866f14ee0b2c21e8b7d1161079e33a86950bca2afc4f98ebf09661cc43048ccb1f8604cc26f848f01f9017e14c809f01de0afc02f81e704420a1c6da8ded1a6636a43368a77188e12642a7904920c6090424b8663137225cc1a78311169e17cc6b387ba848307dc55f422181de0a6404f805f03ce0afc18580c501fe0ad42098221053a062c82482410886116c4cc429d921a0f241594241988e224444086db046b029c14e42218cea11a42d689f30dc617ac2ed8f45080a37f20f3c2bf056a104c41188e510fe05040f382871b6a37b46998da90cda29dc47988f511e223a424c854f11de0d3c36d831107b217cc69d8d5b0a66170c2de8221046a1f4425f8e6883cf0afc43f830b018a03fc46f88ef05962c2c508877116961b6c4af88f080bf027c077829909ba017c6da8dbf2095017e15f82b5018a03fc1208913112e269402f81410886079a120c6750d2a17942ce8241157e3afc32084b30c1237f226ec29909ba36fc47b44dd81de0a6404f81e50d2a031446f80ff191627e447b84dd0bca09045638abf1d7e19041d986091819027e04f905889d3094c1cf43c988d222443638a408567311c486899f0cd6079c2d08498830b1014208409f813e03bc0c59052813f0a6407780c5013e0a1c6998da9141e140c53688fb11e223a447b8e6d10fe200c2e08ab2813f23ec04f82c90532031446f80ff11de061452788f0830b029c0a78acc813f0a6407782b30826027c52788df11e223bc165814f0da62e2a04fc09f0806115c0628d7d012e061419742b381de0314159809b0d0207cc1b5c2571ae90c6e129871c853b0b2c49d4299917603bc47c8663031626f20c1c33b00561af2096c66111ed03be0c180ef05320dac14e831b117a2284827889f0cea0c2c41e8f810956129c39889fb05823f0c35885b709be04b4406431b9bbe0a761b5818301de0a641438ded1b7e36d46998da90cda12642a7829d07920c6c46788d511a2232c460834f062217cc83f8532862319d4188431b86361d0436d905b15b90c6e4498891063622221e4cdb51b7e08ba14ec299030603bc1438d331b5236d46df8ded09d22bac14e88db11a6234446585c110050a761438da91a6636d46df829d136a)) (q (ReplayFast.packedGroup 6 0x21c401a80c9135e23d4421825b17021d5409a86f10586348c4e14263819226bc2558ed1122211a443888f50cde19ac14688b704c6109405382e912ea3d0401a86c685d303244d78ed1095611a43358263084a0d74337828d11ea052c1554263819226bc23489a30622100c4d9411f8cea0bd435840c99a8240d44e2811f10e211c413188f509ce1ecc03d8681126a270c17488b7128608c436d80c9092e12dc44a816d02921ddc3bc874b0f86198c4dc8b3b12ea0f646a78d5309e91ece13182b11a81098e47a826311891d4e1658f0484c724ac81a89c5023e21c41318b771285098e47a84e7206a271408f887105d222dc064893513860c2c36d8061046201ec14b87b312220b2c18a86630ee21ddc4dc8a110e96098c04e84a708e22cec1ad897514be1d4c79847b3a06a271408f8a1f10e11d4e2f98e488d0711045d642e991ea0aac08f8871206a280a08fc8f504b61a0c49a89c30d8a1b3c4e382970db6250c36a89c50192272415d88d5096e22540a182e9018a125c3a787570eaa284459686f30f861bc4085811f12ea0f6438d84f1116e12f416386b113460bd43d98910823f250c4c58959108211b459d866f1a1219ac4dc828d1222153c45b8227023d0ba649a89c30d061b544e288f5087a1134335875312e9047e5c38daf191e00bc0cd8967023e0ba40798a068d0723d432e80c91516271c25984a71f06278c44a814311ea125c49a89c3138a198c4dc850f0bb235bc4ba86831011278e54589c7096e03221cdc05d073527864a78a9490031b6c6a38b4e86ef0a3c337416d8462081a064c37702da10f481a89c513c2026444a8801134610fc4ba8ad9116e24d44e188f516ee03244a1480188060f2453b866b100221324f0c16d11ea21c4221844d134625d411c82aa86ef05b421e9035138a24d44e186db0cd6250c5bb8d0910e2110c22689a312ea100c1e483771af905b681a89c5126a270c0b686db0d9e1b144a189c713920a5c5bb82bd157e21c444a814313c2115c20183c91a1226cc33549e190e2268c3d9891105062aac626805d0422312455147b3814e2df41648a3314a905b681a89c511ea05b44d184570806198433189c713723b84480835b086e02143d985110cae09446be884d143926ce6be880186ee0d6a0b6c16d12ea40d44e2846d11ea2cec15547538b2a0aaa0b6c8f502da0aaa0f3c2311e9d05b649a89c3206a1d4c49581e710e205b444a8a8b138e0af44a1880111d905b643889c511ea278446288710286041449a89c313c636043dd87c714a21bd40b68a730e3624446da88b682db24d44e189e31b021f043a5887107b20d7c27389c9052e2afc2dd85d902da1abc4d982c916fa24420b6c5f30c2e30bc313816d05ee2a34146832693c724d425e84c313920a5c55f86b10d5a176469b49e1926a270c4a188ed198e335a0f3c519126a270c1ec835f206a271447a898b12b2026444a8a03116e2a345bb8943046205241038fe70eee1de4330874b0f8627844f181e6940727144fcc4711b5526ce4e4829715551d4e47a88c50ea621c44d988d511ea257c49a89c311ea199415889430db6053c7f388ec8ea726cc46a8935138623d404c8895206a271433089c716da22dc12d87530eea0ac44a186db201126ce47a82b5118924d647a8663126925a65678fda9277163c62f49359276225449a894311ea0af4462493b937223d449d895e900f096c54487530a52201c74e493b927602b44ba493b926a250c49d88b712d226661468b1092d3257c47a493b91ea24ec4afc65d138924ee49a89430b1e288443881430c0a23d249ad035138a01844e488f50cc626e40bc88c4925b1644572416d80ae01740b64923837e033a397c5d51f0505c60cb817082df17640fb8f82828b0b8c0a24119859628043b2876b150e0c5c130829f023207e403781bd0e5e05ba47fc7f30ccd23b6030805f1391229e332828f12860184072489182862e02204c40908662c1426c807a909b03a406c84368163102c0588436905b0a8414f80f101e625a2405c5830c163b3a3fac65f11f51f7626180ed81da1d8a2e7c65f1375171e51d86a28b67165c11745ad8cc620fa089c67d1c861aba072c09f02260392293c2ad08250d0e26a8adf1ae219f474c411398fa415a072c09f078d038632e8aa6813f119c14b85cf105a027c25589f301c220342ec8b6681c312ac23383b915aa0f9c2118d710a4d027e255846713e60d0c04f809901ca0b04089880d07722b541f38d7102ca03841c2838d004a0d7429f8ae30d5d044e2ec85ad01c60594337811315c620fc32d884a8b5b142c1fa811315c6159641f84198cc62092089c5b10d5d0396255846713e60d0c0b38f95101a17642d880e50516064a072c46702ce12ac28583f50fba2b3c357409f895627cc04f82bd01ca044c14a8325954e23e214ac6630cba26f2089c4671a660c9418f8f950d5e16c4406409f93e6027c11d89f308ce0d0c3358c7d0b42064a04fc09f08ce27cc1a184ab0cca0a5442689fb1121027e23389f3068619bc089809f11b10d0e25585ad0bb62032089c08708ce19bc4f98113047708ec47c4113891e07944c884ab13e616ec233880b06860b04089850b0a0a3e541e784d7101a176420c8bd70aca2f64224830104561b5c33387f50c6110662d885b305920c1c6878efb1f56) (q (ReplayFast.packedGroup 6 0x20474f80c90045007e0028003003e1fac012c6610f89007e0028003003e1f3c1558b771e45007e0028003002a1fc41ec80530f2a12e441e808100c208c400f86db0f3e0a5c6ab85f31e62347c3f68ec70f863cf2010c2ab004a008422b8a5e80a7001400180150fe20094010843d087e297c3db401f800a000c00a87f10292053c3d880990fd1005615584690556001400180150376007c3e7823f16da1fa200fc0150d8e0aaa00ac08104ba0aac012801f000a00840018015155a014c6e887b680a700140018015004a0aac029800d1c6e1dbc010801f155a1fa43ca80811d3e278a029c00500060aac010801f002a2ab43f487950102097401280530ede12e42b284dd1d3e1edc6ec805881cb1eb4064c6630f89014e1558015000a000c3ca80c90f3e03943d6805310c503961558021003e005455680250295032641e869501c90056002800305561e5400a876f1676063a00ac00500061f3c064800d0832008c0408005000620f4030879f09621edc67782ad01020d3c41e8061000a000c3cf8833002a0b2416586af0be61db2064c00500060aac53584190f59008e41f8023019107de29581f680e714ac0394a2997f6032226ec4dd0191202e40580c8944b3d340644a0b8a563132296c52d01911bde37b80c8940f14ac5d2430f861e0322267c4cf0191280e68380c88e3f1c7c06449f3960e032230ec52b0c39278e51480c886f70dec06449c996ba03224e3ce7b019127162958a56938714ac718413d8a5604f24dccc35019126ce79280c8935f357c06449a39c2603224c5cd6b019125d67be80c892cf2f4c064495f97ae03224acc52b1ec9250e7d580c8926b3e74064437586ea0322495caf7019124762958eb892373b7406449118a563baa47acecf019123b62958eec88c7118c06448e79b4a032246acb83019123166f780c8916f37b406447998f320322453cba10191225661c80c8910f2b2c06448719bd60322431cd490191214656080c8909f32b4064484b9aba0322036c06d0191211e5d980c890873364064484198e2032241dcbdb019120e666480c8906b20d40644831910e0322414c8e7019120962958bc4903f2ca4064481b963e03223d9cab701911e2654080c8836706cc06445438a8603220d4c1a9019106c60d880c886af0d5c064460d8c1a03222a0c5410191185630a80c88c23184406446078c0e032228ac515019106b60d680c88b4714ac2d1453f8a7e03222bec57d019116062c080c88b17162c064458d8b1a03222d2c52b0b4916262c480c88aff15fc06445858b0a03220dbc52b036d185e2958616837314ac0dc454d8a9a03222a5c54b0191151e2a380c88a93152406445458a8a0322305c60b0191186e295861a8a2f14ac28b45138a260322286c50d01910d76295835c86b714ac1ad457b8af603222c1c5830191169e29585a68ea729a406446c9907a212c0408e9f103e0a343644023907a212c01280231f891cbe41e83cd109508fe0028003107a018402f879e8323008c00f883d10960a340ea823f000a36cc0c846c9907a212c6d9865f107d1b1e146866e8b5b19d4298c4b30d250ab60028003107a01843cf80810cea1a04427891d00b70b2c5af875280b30204428819f01be1cd467040538102067c5f687d30e7e1d9402d805900a60014001829d1dca1e241568bb08973153c01280230ac615bc4218d1d107d12c641e884b004a00846e644658ba618fa174c2470b2619220b7c0a717590206414800500060204412816f0f3e0bd425c8f6282df0aac0408825105200140018ed1050629dc33787f1107211b441882e902de211a174c2830a6105be4128e5f1086198c534883e8103001400187cf05d220f4258800500061e7c3e78829109620942328289050e05bc3f885ad000a020440f867502f202b4423883104620e962ba81091a263d3a0b7c00500061e7c33a846913e63c240b78663107e2a047bf85d903ee0e92232c84b08ca34cc41d4465800a000c41287cf08ca212c414881f1b6a16b2232c6c9108e139c4148021004609ec164884b096219b42a78675104a1b1c0128cb104621ddc3a58663107e165441883d902123cc4318881b0be616ec23286ad15623922364c84b0a622092363c4b110520014001883d10961b1c41d84ab1da220943e780610f3e2afc331883f15a23e042ec8405074905be2558abf08d2246c0b785d507491b1e002883d109612c400186c70f9e1b6c36488470f3e05e42b246c7905220f4425802300420a0c412827b05ea214436288470a632c442d644b98506197442544b1909e0c46330882485d320f403042c381321ec2155c83d10950a663308a0c84c721cc45c89a51dfe244a064c8f50192250c1318b7712bd032647a80c9118905be251829909a6218a064c8f50cba03244d784ab04c611ac155867b138a01845b68f091392027c4f9816f1e36168c202891b0e5d05be06489af02f23dfc0b741f7874607da155c8f50cba0aac0f2830b04c603244d789c500c211dc59b866f13920a5c3358291114e0ba416184b105810b0e16185a285d314c455f42c3819226bc2ec81f709710aae46a88f5058617ac15542c38586272433a80c913e626ba161c1af11e9098e47a895f11ea23143328871019226bc131894311da01840dd8d3313920a5c04f846909560a4c4c889751e82) (ReplayFast.packedGroup 6 0x126453589868b5716745c2449987821264676409f8cba264c1e183c508d2027c030893905623b44490890705be1a8c40b8765163a263204fc3c30782266c04f8f0906b6153c533897f1a6216aa3edc65d1326265c3ed80d3136e07de4cd81f713e3198c4c341f7895611a451f8f810fd607dc40649b7932611a41e1806112720ac47688921120e3d7c0cf898d8d8e22b23edc65d13261f6c4c687ba8fb71f6c4cb498d94321e9c1e183c10b56109c2a7841f12fd1f6e648865d13261f6c4458149028624e45bb88668fb7324415e8939029e026443345ab87820f1429944cf91b2235c53588d28843218c2d5866a80f7263432e808700c2274c03d80d310f2275443187db06b210844e78a0316e91086431897d099e0a5c30f8663138215f428688950bb2108434944cf829e20a433584cf139e153c45f86db1e691f6e03089d310c625f40a7842508ae1f6c41487891dd200d44e786db1e4d26d62a288950b62221a4cfc50d1129263632e808700c201ec0698879133e25f433189c11d36132e226806113a6053c14b898d113a26c44e789ad11ba17ac3498497100208c426549b194d6346c2c784b3094e106c57d8e90935b053c03089d30db63d4c7f38775117e1f6c38a8db51d4e24624c6c297057e12dc46e8d1b0d26273c2dd86db1319267e03089d308da2cec5ba471f85be1c7a453c92b114d25c6286857d18be26e24b4c34d0a91000e713800291e3094c79640d381a623c249fc1b704e9106607284189263080c61942f1876e0ecc1c6403f807e061c04a82f081a71984069490d8af6143451248d58a1a195a2e4c55d0b92089c2fc86b918dd034e06988f091a306ec02f48b38aee2c82436c4550f6520fe20183571af920f64f880d6906716440648ae490630d1c427482d8cee144c30385b8901306b449a840711a9201e2ec8e6e8493092441648058a2a094432b408d88de0232102c6af0d5a19047e0813303be081411b83068fd7176455f479f83221ac2069c0d320450e4611381c0802b28642fc8559069e367400a40ef88f22722069c665136a034c030893f072227c415d88d120c62ddc4368bcb116602b44b8879f0c9619e47c88f890bd214a4077857c8f3f00d465789b1044e15d416b4799814e2b9a1c8c6770f320e4434985d920c51e66831873b8bb2143c6b7449985be38ea1c8c9710cca018449f82bb11a22ddc43680ef061a22cc01a8391135a17643c4857d0843106c443439184b61d54378856f038e070c11381951362160c438430d851a212a077c66500c2418c49f8bcb1166096c01a85630eaa1bc458a81c71e86089c80b40d3936a19944db8297084221b4186841301de0afc3cc8971057624fc02f8c47093206ec01a86630d5a1ac44d682c902f217ac7798abf062627c43ba86110e2a0d6c0698d11072112660dd84bd12e20afc6238663135a05e42f589b11de62afc2ba89f109321e242be842f106112664b8803506b62d44486849908ae1cec53b449992e2267c24c89308e77100c52f826d1f4503be4db89b5084221b433288d10e7624fc0778799044625c433189ad02f231b44d8473ba0c621b40bc89b1179622cc056822704b61cec4b8430d856226dc15a842110da199449f830d01de096c3aa86f11a4625c43ccc46d0f3d0c364db842110da199402f89b1056a1e640bc88d112e226b4111830c884326dc5bb847116da287c49f88b3121a1084335854f0fd60b247e185f30cc626b42be819f1aee1fc648487348843108483147eb8f621e2483147b1833e2c743b086f11aed1e7e59d90628f3334fc4d847959012349454a422f845e1af60dd8665051a0a444a2887300c2017c4e7422f88ae372411745b38d8e11c443985b30d791db63d389888ebf14cc397c7d10f262622364c03116fd1af6146809d0d7a26940538c5f12251af622b8de31f62297a122c2451781167e20186568acb095412b800c8a5712cc2538caa8007000c4b444e98006201a046c0030119137600184e886f7000c1bd44b980063f4a258c0031ed1009e00180268833000c3cc43a1800636ea1cfc00319ed0e560018bc68667000c402432d80060cb2198c00306650c46001839e85e3000c55442ad80060e82155c003066108fe00182f080ef000c03b423780062f0a0efc00315c506460018ace831f000c11b40e580062bca064c0031511018e0018062810305cc0db405388aa10ca012c00300421fa41858395073e0e8434a805300f500860018395073e0e84010858713d9008601287eb018a1994030879f004212dc04d405988aa3ab2029c4e708d627c4406402180060e541cf83a10f8a161c3ec80210f9e017c406846d087a11a43b787f1006a053c5c04021818a3c8a00fc59f07ee1d7a00ace85013a1afc7ae8dca800b183c17b86b28007014c15580050006007c0dd80c90fd208fc3e780150fe216843b7844d00b2020401087b7069e1b2435e87eb0e220af475387b081930aac238801f03be0aaa029c01f0556014c146866c80a7007c0dd80050006014a02cc01f0376001400182ab0b160644029c7cf0e5e08fc3f44023859634aa00fc003000a0aac3e2801f0ede11b459d86630f59007e00280030556007c00683110fd6008c3cf817901c9008e0028003003e0034155883d00c21f3c01187e91442163c0724023800a000c01087b70f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69604286770cf23e2449081cd034a0a5c474868f035e24da0d2c6770cf2074c003800b09662404237837f034a026a0e9c6790cee3e2404281d3096624041bf83bd03ea06320e9c297010a19e433b8009004b00943e783cb1819073604282970cf219dc32685190b7617a460785eb0d160024005873117f224043b782270afe165428284551c121b043db84c314b9021604281cd0b32074c474430998160024005802483a7062c04281cd0b32232c0dd8519150619ec48f8581052e1a3c2b58936839b021433b86791f12192c29485e90bba1a2c787800912021dbc629846d0e65021633b86791f12192c042868d0a5102162c985810b2e19dc0c381cd03a60214184841c810b19dc042830989663c7432e8ca2810b153c14b867b0c9e0c2432e88e111ee1f1442c85f90d7e021413c88df19862fa4590430980f6240421e82970cf6193c4b088f900c2104c4a388750fb2240c0428279122a096c16f874f14222c2c18489a71122114a20ec297120211ac22c809520521eda1e5c9030cee19e47c48921079625fc20e49038cee19e47c4864b057a403c2f485290796197444c441d8cee19e47c48921083a15ec082896b130e240a4b5c46912d611ac4804987930e0a5c362867b082619dc33c8f89052e197478e890116c2116406d9021134e268c12d89150e9e294471a49878cba21d24bfc105018a25ae15d85b703190f2e347835f0cee19e47c482970b1e165c2be85a7083a0f2c45c87311cbe12cc1e488b08d1f0a5c33d868f0b1e104c2cb85950afa169c4bb88ab0d8a17e4667825b120a1d3c1418a5114ee338c4b7468f8d1e04144bf809b12d603140c3841d0afe261a4bfc6770cf20024259890112fe261e32e897892ff19dc33c82970c9a15fc2c8850508aa19744e589a70d8a17e449c496b8d1e041404d876f018a15fc2cc841c8d1f1a3c32e8c1892730e4c67147338cf21974704468f8b2a2a6a1e5c5a70cee19e47c482971dc60f2c1e482bd1389169e23483c51201107614b86790cee3e2449085a70b1e16545bb8873083a219448083c90e660f122d3c6770cf23e2449085a70b2224ac33b86791f120a5c33d864f05761a3c4808b6108b2036c235818d02e609e432e9003122a104c45d89790986067c16f80ed04c1169e2d3892b891e21d22d3c6770cf23e2449085a70c9a11bc34789da924319e433b864b0a5217a42f58f8a8927122c6ea44918922124c32b49078bf6086c31748eba03a13ca456c15b00c5222e22f8be290cf0fd40b480d2908312142458422907b0fe40c847db8afe1434572405386ae014a364c4fd00f213ea34bc4ad1995162e22e866e8a17298c795450988d213ec262c6350d5912d636b8f7080f701ec47541a5896a069209cc13909890d9e2b38366817b0e5c05e450782f226c201fc46f007d14161e1883c8a031134364439b86060e6a273c28317dd09160b1824486870f0c1a142998d0e0a6225dc4e7097511ee273847a87fb139c1fe440189ce10021fdc4e707f5138627384e089bf139c26f44e389ce138a069c50901a513fe28380d289fb141406944fb8a02034a26bc50b01a505960b280d282d305a4069415582aa034a0acc15901a5056e0ad80d289a3134406944a5894a034a251c4a301a5059e0b380d288a7114c069445f88be034a23ac47501a5135627f80d287df0fbc06943f987f2034a1fac3f501a50fce1f980d289a713f406944c989ae034a257c4d301a512b626a80d287db0fb406944a98952034a255c4af01a50f9e1f380d2893312b4069415d82ba034a0afc15f01a511de27d80d288d711ac06944698956034a233c47701a5117622e80d2878b11a4069416182c2034a1e1c46701a50f063038b08877f1764572436f8bd221021a1c64d0cee19e441e41f786ae152203dc07b0cba264a04fced90f2d01ee1e28867013e22b403d81f71272218c4b580350cca01844cd849905260f041df83c30f2e162c4c3856f06e60dbc21e8447089a0cd44bf80d30686100c13884c88b17218c4b5866500c2266c2be878908423c24495843d01a62d244c743c380f60f1443381f71272218c4b5809f115a1bd439f8e1901a6278c691898e83ef126414183c312fe01ec22b81f687870f14433809f115a26344b58035120e0f0c1e08447014e2e64216447388e6034a24cc07b0ea627c21e2c07b08e207de3c489f0813f01ec2c5866d0522219c0dd8665051a24e4030805f133501ee330865d1326265c03d843d013e0d6c4b581f710ce113422380d312fe100c59c8991133635f40308283127107de1e289970cba264c50e865d13260a3c49c806103ed0f1604f896b06b601ec21e865d13260f141e080d3087e25fc53b8a1f080610dc14889070cd60274456819f0a9e14ec67f8264813f01ec21e865d1242264a03dc65d1326265c3ed809f01a601ec4cd8499111625fc4db835b0d2e115c2018b771a1235f24dbc65d1326306c4f8488b8cba264c445896b131b11b4490cb3b13e1222e04f80d30cba264c490886716ee1a5e49c86db131e05e44f844998cba264c4cd88ad16da219c02f8939179627c203dc9970fb6027c069865d13260f0434a86c500f6263c24c847108da115c433896b12fe24844568dbf120e0af4053869711161c44696492187860f041df80350ac62e7224cc65d1326342448385ab115a) (ReplayFast.packedGroup 6 0x17c4e9452f8a5e22ea34cc5e90bb20022192c4af094a13fa142c6d70d3105fe0708060815f05fc0579019064a0a1450e40f181ea03c4345417f812a05fc142870d11e21f12386c285155d1ade4ef86b68d73119c81646b797b223bc32e89f9134d1a2635589fe8c4719844bd460185e637da2bcc52f012a161c297818701c114be50f83f5812a0f8e3ec88f9030e0c621ebc9c511390eb62508688871f121426f436186a6274c35c89d086a71afc35b89d4867b0cf436a86c513a50cf64e586c1139d0cae2298403131d0ace0b2815900c50aae20382aa83fb209c55f41ed87ea018a0e5c3f509ad065e235808d07fe13ea08cc189001b025400641079ffe004e00982df00cf0b54033408d88de276a034d04111c1019e32e804388260ac4471401b85622382009c4c308821b0400d87bb0fe61964333865b0cba2b6c40b88150eca1e4c73c8261084e004c29788fb00d2019c0a38e5909ee0d4c1ef877d008501a6360801b0fe6110432c865d15b6205c3b282610cce130c40a8793084e14bc47d8e7900d2023424d806780ce2c32046c069071e1b0400d87f30882196432e8adb102e1d941308667098620543c984270a5e23ec73c876b101e1eec3a18dd309de1c341b082b306a607f40fc87850f4a0f8c3118067053e2c34209810703da4102034c6c10882006c3f98adb102e1d9413081950cce153c26188150f26109c297834d0a9617cc00984250656204c32d87bb00d213bc1b082b306a607f43c3877d0faa15e431183d50e4e1802034c6c10396006c3f984410cb2197456d88170eca0984333801311f6125c32e865b11e62164450808d11d215c44bf88f680cf197415e82b70826046447140438faa15e200dc6c11e31004e0cb819b033e006c36084c3088210942bb856d037e2b6c40a881314a21e4c3e1832b085202a4159842706a61e1c3c0800100860cf4009806700d213da021c3d7008613bc1d686e89107059c19344e5878a275414b846906be146444184e50cd618ec349499b84623482272c9d506be146414b83c508d2220c3498f1b076a100c1ff805509ca1b22441c3c508d23c6c26b84fb080a100c44149978d9e2ef24c9c9d5057a227447e825b0eae2cb44cb866b1806317c4c98472932f16545ba499392323a9c4d5499188d21a4a480c7530dfe0a4a462c4ad0eff117421946dd8c12332c26489868cf70794160415f82be018a20cc5d9106a257c4a1817b01150f2e48089ae81730bcc05c827a867f231420c41db89561a4a028c1dd00a103de2b4822b0b8a1b6c0a78f4f1b461dc43b9877706ce00bc01487670e8a1f243a581eb075e146c6a681db03ba076436e833f0be61dfc7e1867b07960b2407b82a08dcf03cc07a86e6931f12b421940238292008a4c6c357090d261e0c7864482b7056c0b4806291d723ac333497f802e32ba1c5c05707f901ce1f9838b00e601024b5c45d0cd5256e13d8251036d24860cf8ce1123f29e4130490399421cd2480c47308ba0d62464c50d068e246c5db8afb1f1620be20284a313b5207e1138c1318122a52232c60708c9014e20180528e471e0c1e446258db62ef21edc0870e460f6c2dd86650e0a031400b862511a22afc1498497096e11a44fd814f0db63d3c35887790f6f12f43e184f48c4b16ec332806111ba018400b87b687b716ec3328061002e18941ed88dd0f6f1a4c25b8469135a22721edc6650e0a2afc05684b708d20f641ed47a1833a12fa391c0870e46199403087a100be22fc2cb866b078a11b477a47a18cca1c1403087a10f6e0f3c00b80ad12fa0f6423483c509f61a4c33585e90bb2148c4208e908f6f1edc54f83c48f6f0f3c398814f0db63f9a398cf8108d21cc23d0c3cf11ba02b47c088cb07b211a41e287318fd613ec257880c8e47021c062872303760a4c7ee87310cca1c1400b862b0c6217cc36d86ad173e12bc399479d88e62cea399c0171f0211a43f584108e631c8c332870500c202b4636897c8e471994382806100be22fc2cb871d0c621fbc5008f4f0e111c7636d8709878a19aa382c061046208ac02f88dc8e030d3c4ad46ff81de207c4d9424988ce19ba03dc07b0491046603d81188ddf01ec38e46e780f627d200cc07b0031127603d849c8dc301ec67a46df80f61c22347c07b18490b7603d82dc8d1701ec537467b80f61b7a300c07b0e45169e03d87a08ad701ec373450580f61c1220ec07b0e010f2e03d86fe879301ec3ce43bd80f61bba1bfc07b15390bae03d82ea842f01ec576418d800e0632100c9c7035a2d341ac41f58ae222aa0e9c2df033e2fca0e6c6bf199d06be11381ae834b20bc5e640db9dca0994370885c810b0174464402583b2085c0ce82e10c02080200bc085002e069465f8017004a12cc480843d039a14942a782970cf6069406d80870d86199c3f987fd14a228043ac825b11c20b3c64d8699062e1a7418a8c8911ee17cc10a887f0c8a05241f640db802e19dc33c8f89004a12cc0d28901087a07342a78085052e19ec32783cb057a0aec4b588e1031a1b040b985b716c2116406d88ef04f2130c46f8a8514e50696042829711f201841e58946802f009425981cd034a0d7c04286770cf23e2414b8665002e163c2be85a70792021c1e5902a804b19dc33c8085052e00240058024839b021433b86791f1224820d7c6bf1575)) (q (ReplayFast.packedGroup 6 0x3d402586fd0b4d044e0388665073a238c030829711b640b442c88e9167623cc33788fd0ce2228456b88f70aba3bdc47288231f8617cc2d88abf1322125c25b86db029e079c43f87710ee61dd43bb877914321c8439c874b0f86323c3148d4d0c5e13cc2e188f107be110c47088ef0806044c1368437069a14dc0cc86fa80e319941ce88e300c20a5c46d902d11d223f456b867100e2185c02e8d0f04261ac409e806b181a12cc55f8d71076a137c77c837d972e135a09ec4d910820e7c624827c80e319941ce88e300c20a5c46d902d10b223a459d88f30cd619bc47e8ad711ee19c445088e510463f0c7288b9f0d5a08dc182827111c201c409e8c0d095e28dc07b8517191216da09ec3b909660fac6b88ef880e30e041be8071027a210452f8c0d09be240e25984d691b723a41ce88e30cca018447e867111422b5c47b88df11b6238416587b091b723a4332839d11c6018447e8ad711ee236c47d8b3b11e619c446f88a1033e3bdc48185f31f6a1f4c39f829d2081240e7e182c919e523c62e288dd856a069a46dc8e90cbe236a338c6650b42234483286708487090c0d347cb8f963ed21cec8e915ae23a41ce88db967623ca433d01b0ec10e76337828d114223dc817855d1a12237c0cf865f11f60e7447e82970576069c481829c873b067c1ce87d30eca1cfc5e6829d00d11e7e433879e91b31b1467148d782ee3e9a106c2b9034d082610681e10412151a469c5c50e45233e1e2866e8e470aec0d343419cd62502194c3290e460d02465c6e501560ef2463c9910cee19e41848296918b114c51844c189821a6a0b1c60902c6332a0afc06d0c161904072820482ab05540af48959f7e0ff20c2c0170afe143444a8d69030a23520b7c4430e9e1e9c0b740d788da035a461c8df020e23ba460c2bd010d22b6226844b10e9229e013891487bb0f74318489f8d5a1abc17c84de827715cc0cf80de823b04ec173811c8fff050c3ff482f894227f20f6c15b09fa135c26481ec843b100c10e4121878620ba08ec0a3023a131c090487d8a22095432b4857949610d20b1c6af0266137a03ec163049601f23ecc0a704c91f562bb8c988f6f005c46a44cf8806115426747b384a23de23d2c00502b613fa211c4531ae107de2548422834f069c46041b1836214542c281f68e3312f4261846907860fcc27d41a78cba069a267c3570f66133c518458d8a1a26e2267c13109c10e9621089b8847f29dc22b8403050635f20d3c71911b223040d388cb015a2b120d3c8c1047e163446381a7113e018414b88d911ba133c1d288d70a0e2b123c3ca290b06108445343a5993e0e923c0c1090fde1df650081e68b1b230456288d91796163446c82bd10fa02b444f88c30efa08fc46c84cf119600d4226871b0e2e1bc43948ce10f1214343c088d7164a0d344dc4781802e32bc20d884e8efb08fc26788d90b2a15f446580350e36339438b458d913e236415e887d099e08fc1418c5f1a1224ec3a98595087a235c46583d9006a1c6c38b87291b1e29dc46744cf91b20f14267866f11b1133e46c83c511b223043c084cf1196165456244cf91b208fc2678283051a227c46187810b1a1df4467835f0afa0d6c0628dd68f0319ac46c477d83761d0e212835f1d3e26ca292c28307432fbc1d0866c899f149446c823f078a19ac2a7866f11a6133c4608a9307b6236a393c40311891c3636d816c8c3b1b6c58b45c7851e2c42203c2f50d621acc327867d0c2e084413a423f90ae2364203823f11ae163c2c6c8d30a4b198c4604521894e19e42028f1a847f215c20388d9143e230c238823f113e2a4c46d8521118e327c03082971182149456286db11b2018446e8f810f12165446583d90b1a2afc24b84b710fa05240b68d2b0ef21edc763458d8bb2148c5fc852f894e2bfa292c40713221494562452196ee2362203c8d908e219aa11fcb6d11b106ae2348f1a834f018446888dc817311cc4e44045808e011403d4027917614bc2c68027080e02e402a8c4904fe08fa05cc8bb0b1a02e40d381ab04fe1c32203c27f05ea2cc211fce77163506b617a8aab0d6601e633f84de804f22ec0d680270b1a02e447c81ab04fe14847978593047e101c0ea8079202a25fc30e84b307f901e613f8593202a0c9c03c861c880f3cbc47c81a704e61f64203906d002e25fc40e8f1c847f164c1a385c7047e00f41fb801f0c370e3422a835c8b8f069c13f87d9068e06ac598835d003e32ca290c8bb035a163405c829913a20aec0d5829913a2186c0d382b10a42101c3ec452191f2069c0d581e10cc626f400b81a70a421a4c8308f1c8a43005c70484dd0a4108061d1861683ab07544568326817322ec2c68027035a0a6405c827f1f4907560b483268173274447c827f047e075405c8663137a164c2ee8f130c9102e647c82f513960cf41c980b883ab0bd411f82c904fe05a410081d50cc626f400b85251321080623489d300ea00f426b84ff12f210f422984bd134e07244e5897f063107261a785f90b8d02e616482f51846274a013c52f10ea080445d81c91176009c13f80b907c51c3665987d88b1b14bc1008874835b14bc43a81ad04031c344a341ad917606b410089788663145419841ad84fe06b42c68e7504fe0bcc11f80271751080645d835f1e5e09fc1008fcc8923124424a470d80c2) (ReplayFast.packedGroup 6 0xe6c20384e70d9606b410084de8213029c380403181d2014447b83d9087a04244508bcb061a23cc2a8823701d22f2c479830d00a223dc2a883d9018a239441187e30fce1e9c50c8791058e23bc6c7834f1cae00c475282c50a6607fc19b84bf13110426105810911e6014447b857501d20f6411bc25911f6115c11b42598b82265a11bc6950cea234c31585f3113e0e5c1d18ebf057617ba105c10911e61fbc39f8c5c8213014447b81bb01d204243f38791152a0d344b8805111ee04243f38791152a07ae1a7817188ae23ba084c35f01d2014447b845711de0d6408488fb0d9e353c2f981131d3e237c1418aab035a2b0c203410986be115c1ac88ef006a014447b857503760f640748675021218ac2f98aab11be3a7c089c50d0afa1512084c2bb1f0219d41af845706b223bc02888f707b210f434a85bb157e3afc158841b081e303444f8fa30a1e106430981770a520634040834f1b1e19a412c878d05ea22bc74140e980a223dc33288e311a2228477b80e908ae0f1423688ef06b223a401a810911e6044c2ba850d0afa15142a485f3032a2554798411387b2113401a8d8f0efa1e5a074c04b06be0144471866511a23bdc45080c511ee19ac337829301d215f41ad81130e4e23bc0b8864d0cfa19fc6068f8903ed05c647b8113035607740b888fa83bb314c4c84171888e00d43688dc1026a050443f849909fa135c25e83cf1b1e1db43c641138aea11340a787810c9a19f433f8f891b2e2002074c04b0cca238c468805111e603a4084c1090cea1fd2074c051009623cc47b80a59c5a0042028c05114d638ac0288a6b00ca05c442c405188da23a40528b1111e603a442c83c51c5a0142074c0a51622044a052c0a501d22162052c1dd08ae23bc334843d018a02941498171078a11b447488e30da6053c332805f014a1e1c2b1834f006a07ac10585f3046e19241e78d7306e508de47182151411082e31f8fc1079e08dc7db8d8a83d707ac2f08e2c83d700d42b1814f0da6368c0d341dd88ae0a0c46f828f10b22eac45088ef08da1c3c3c341ab895e128c36482370d6105c647d867502e214640d583c51a7e264429081cb8baa401a0d5c051031f23a4236804a82e305e4479411388e20192028c0a500a22282052c665175623444714051818a23ec33a835f0a3206ec3c3835b00a2238c052811301bb12cc5cd40a583761e1c33a869506be148475f845711de3a7c46f8f6118bd01460dd878706be0d6c01a856f089a031430f88fb0cea1a5428c8823029e037408985211d7e115c2dd85e511de069c74f834f04462dec39a87370e7a1ce45a2874114321d143a68775014a067429981eb0a020c4c02882ea8227303430481630d5e115c53b8f4901f50426450856f029e23dc77b86db1336042206ec66500c223f42598abf0bc617b447b81a70db6368a008c51911f60d7c332861f0022238c03088fd052e037442c88d111420f142908469119e06ac4c8866b0526100c2d188ef06b2111c0898c0d076a135c09a8b468227257c137894281bb119c0324011878a0c2c28c88fb00ca342442c88df0562238415d80110d8e2282008c0350ace239441181a711821714113887f18b61cd439b8a1102e21d143e48b2f075e30440f581ef0a36077400886e706fe1c0c3774071888e2e8a032d02d00ca01c406e905511fa19ac7e186330c12063c55f40f7834e0b7c29340718cca01c402588f311ee159c03288df018a0d7c335866f051e419447185a31dee415447e895f018a19bc83288a1051e238c0258fc3052e17cc30a86b101ee3cc43f78a010226063e2448e7282271b6c09e82cb063a104c0a48e4081ef0acc26484af00c630341f7890280cb237c06288f300960d7c1648e2d11f6037447e866b052e19bc2a7828f20ca238c450806511ee168c77b80f703ca044c2348abf031e27dc160815d106e135a0c7c8f711e6079416482ff03be0acc36484d7095a0fbc1ac85ef1286065448f829c82271b6c1b3831481ef23dc47182c9009603dc1ec8113027b1b6c55f85bb114a1892089c4970db6322418a887f0ef205243e184f51aa6347a07bc1a700960d7c82089f701ee044c255853c82270ffc60684af094a13ea07bc5db0c2220d4356820b09920c1a032c8df00960b24337828f11c6031483288a110523cdc477835f06b603dc58a8b190446069c15a85e51912238455f887f0482125c0328ced0ec605241b283630f863d1c27840f786be0d6c39a8a111e52027452f40dd8cca01c6030837711c50196032863707da134c3568ccb0cfe3032032c06500e2132424286ab031e2f7c606407186be0d6c16480d301ba10e479b88ee80cb175c36e404ba05e23a459d9055073a238c332806111b640b442c88e9167623cc33788fd0ce2228456b88f70aba3bdc4728823052e01c42d4804b0d5a1ac42f985b50b620b2413482371a5e2afc4c880650806125c36d814f03ce23bc68f877108860f5450c8e1f0f422e32025c0710b520e74471866500c2236c816885911d22cec47988fd0ce2228456b88f70aba239441184bd02260b24181823705fa0194470804b157e176c0d389fb01ee05540e5404b897a19941ce88e300c223a447e867115ae3bdc47b88a111ca208c24b8469096e1b6c0a780f710fe0c543b987750ef21c8439c87c3191e13d41ea810b021a))) (q (q (ReplayFast.packedGroup 6 0x42e330803081f324e44b740e98316069a067c3fd1e26015c03a8a750371032e02f8854814b0edc178853f0709028e0c38ae880970d1c06a804a80b700c447c844f0892114447788e900a211a411c80e080a32834018c18f0cca004447e806111c600c447b8051061a2284514828f10b200d42c18c5f11be20a421e83c508ae23bc26180a71886033a028c03111ee063c1af8665002223f403088e3014a1674450805110b2016c1e28d0911be03ec75d405b831e00c447b8051002223f41af866500c2238c02d88ef01460a0c07d40a380b629dc477405b80a221640c7844d002223f4261898900a2063c01888f70cca004447e806111c62164052859d11423a7c46f8283069e113401a80a311e6155447288230f5e1eac39287290e5a14041b88e570a660cec19b8195033207fc2ff82ed11c2016c072863d022e395432f841d0d16193c47d88c100021a4c43f80f9092e050c085405b802223f4332806111c6063c0288859006223dc052859d11423a7c46f80a311e61eac3968e57069e1554141805b006a11343948373147220443d786f5019604d42768ff9064d029600888fd0cca018447180a514422162052c03111ee199400888fd00c2238c62f88df031e02944b588ef1d3e22841e285aa814b031401888f70cca004447e806111c6317c0c7835f014a03ec47740a5806223dc332801111fa01844718c5f11be028c479818f0aaa0d7c2618e9f014e38744508d830be60a3412381950c8e1f7c78983fc814700c447b8665002223f403088e31332004447e866500c2238c01888f70146171c42c40a3814602940b840d185be2482052c665002223f403088e3006223dc49d88a111be1d0c0c740a3806222a2032c3c514d500c6332801111fa0184471803100ca0c3405187530f120a0c1e540a3831e00c405140658062063c03280a3814a23ca032c05110b2063c1af835b0cca004447e806111c600c41e28d0911be3aac4508e9f047e23ba02dc09d032a314413c4051802223f4332806116ee238a018c665002223f403088e30062004447e818f089a1b141ec835f0cca0184471805b11de3a3c261805111be0a0c336830d0a9e228401a806511f6230443f814309ee1eec3e38a510dea1cfc34f80d10592027460e827a80cb199400888fd00c2238c0c7835f00b63a3c02888df05061d4c715405180b623bc00888fd0d8a029c66980510825016e02d840308ae004447e818f089a1b141ec835f0cca018447188e51046027421a8a5f097a0d341ad8d090cd60c343c488df0a9e228447980a3006a2a546c5878d0f22050c0a688030f7e21fc2098df9056e127447d405b88ae004447e818f089a199403088e314ee342414688a1006a033c22b80c50e2e1ca454a834d1bad014600888fd031e113412e835f0cca018447188ef06b23a3c261830d135e23cc621818f0cca004447e806111c60c344508035089a03440a1887f056e1fd2025c50d1369008e2f981128023004442c802308e21e2403240238022216402580e911c6014447b855b04da01944fc902d11423bdc46f819f004608dc47d86d100b6104c3408259097a12b4477834f1d421cd43b887e3038a09bc1b4862f0be61abc1648f0484df0d3c0cf855b19de0b2435785f304d31cbc29d42598d621ab410985f30566034c1e7862f12121f8a11bc02304da004442c806500a2012c1af86751f0211a439881dd07fe12bc364402384da004442c8065205a237c02880e911c627e477b88a100960d7c1ad88f70db609a433a8237087e23bc04c825910fe008c47042378022216402582690cea09b403289f9114240b446f819f01d201444718ef706be0d6c47b855b046e28447508241069e104c12c88ee84db00442388858846f19d43f182371eae1892025c8e908f2012a134c8fb01d2238c008885900a223dc1af855b06b611c450f8b6d00ca237c4508ef700b6067c209868104b23a8c47742598162100c43e87c4846f0f6436d87bb0fc613bc6a98f3081d30044018cb7710b1004606280e90062004447782371a12374211bc031009603a4337866b06be0d6c3c4853f180a19d482a40118062012c0748d090cde237c14688a11d3e1e24716803101d2012c68488df0cde0a344508e9f0f1223cc01a80a7088e014447b88fb002219d415e887f02860344388831f0f4e31943584031878a00c423688e8811f0a0c17a84070d4a080426f83a30c2e343c5518275011e0302100c2f500ba04c40f5c95b1635042634082ef0d5d00c6074805111ee00c408488f3179622841138cc500a223dc08488f301d200c45e588a1044e069c15d88fb0d9e050c2508795069a07ac5e58970821300c4074805111ee0f6421e856702120c344508227034e08042f982b910fe08dc15d88fa846f1b3c2e0882f187e189a100c10908ae014447b803101d20c344508227034e00d410a835f087a23bc1ac88f50cd2080411b88df014e01e416482b910fe050c5ca40798d6601e4357410980a223dc2b3851900620854074835f087a115c477834f02121d8c3e885330be6188412c88a10b46399c62f88de84b323bc074805111ee0a3410088df014e096409a8707064d09660538259097a1c1c35942598dda360211bc2f90d66082e09383268403139c36581ac821323bc1a780e9018a014447b874d152a2284146810911be) (ReplayFast.packedGroup 6 0x123c43a866d0b2a219414388550aba0ad411886db07b2005c53b886b05d60b241828cb1027a0e3c3bb86ad0e9617cc6a742eb869e3f0c2f98d5a858f219443982b514ee21ac72f8879011e2aaa143c48f10ea0a1c6d98c78858317144ab415387b2141460a868b0e5636046f88152857f143c49642b9844a217a15ac097125509e611683dc812f025c42f8225052e21e423483c5132219ac63c8f810fd6148c2978fca812f0f1433782bb034e216468482b110ba216c13c8873063e0a3442a80970f121f8204bc19f0cc615741c8886f0e6a005c5088a19179a025c43c427984f221e4112885f08d20aec4bf82bd0a0509e62348abf0bc617547e584af056a13ec13c83c510e909e613c8abe856b178c2ea8fcb095e19d4262429b8ffa1fec50087c3063a08540c542798bba196c437426f8cc621620c5c497176905e643c806110e60a1464682cf029238e442e41298bc2069a07fc25d0b2e0a6c332808700c20b2c336829110f203fc0bc866b10e611b41e2871d10ca062c1ac81a704de275c2ad87710252239a137c66500c221e40bc8873034e08ac6a5813c83c7106c294415f911225bc026c143009904564df859711790136261834a809708ac7a9820710a5007e34a803111f2196c0708fff19523e0475f8c0c80270ad40af854f006223e447e865911f6038400f88f70ae21564474850d0fb60dbc02583bf18a60614090801311bd007e01888f901c2005c2ee8991006223e4070801711fa1b0c2a7830b003e23a42af85770a1a22840c387c5055624d446f801305aa23bc13c859f04ae238438f8fd6803f177400b854f006223e43ed8347125a158457d85111142062c3e2801f181a129c11c8e6d081a138c160805d0266078c1b5401f868e17743ed84b31a1a08e408a835d003e01320afc03111f2196447d869502be15642b0855f0aa632a445088e911e63afc73785ad1819057e01888f90cb223ec2a7803111f2196c070815f0a1a187c2b98571114223a43ed836f077e314c78784050f8a022413742b5806223e433386cd0db21b5c47d846911ee0a764bf80e0815f02bc46f415f8cea23dc654815e84f3053c0a4904d10b109be33a88d4837f17e43628a1914a21a6c2ae85f907b20f7c26184c70dbd02961b98de906d900ee01d80e1007619640cf80a5084a00ec2bb854f032a06fc7b9897b06b2152c303818e837f00ec2b981bf139a067c01d85730a9e06ec00b850d04ba2b9465384051372235418788d6837f067c28681950a9e2894052803b037620c44ea8107037d09b640d887104d905be22a883e814b00ec0ca819f0cb215dc2b9854f014a1434666854910e205bc136c97b031f25fc838884e82df197406a40a58ada41a201dc19f02de00ec2a7819504f200c4384818f12fa15bc05289c0831f05bc2a7841f04f205bc136830b031e067c2a7819506b2152c2a485f30a1a19ac21e829d0cc609bc097834084df130c0538e5304de205a14ec96f0ade268213cc16f033e218a137c6f5124509b60c780c5033e05bc01d854f032a09740dd826d010e06f4030826f0ade25f41498ed284df08dc28685d10a9109b60c780c5033e05bc01d854f04ba06ec2b482370ba226ba0dec259139d063e0de816f033e063c4318ee884b301840434237938201844a0418f831e05ba0ffc421135d07de0858876837b067c0b7803b037a021c03088790c0620a20dec19f0a9e05bc51081bd10ee218c2108865140615bc43741bd821605be47c8319053206f41d189d102de07b678e897e82df14640de803b033e06544e585751302272c2ba897913a20e8c4e981bb0242101478e808d1b3605bc83a41bd8a9e067c0ca81ed037a272a0f6cfd1110e21c47c441bf878623220dec57512f201ae0fb87da8077153c0cf8195037601ac286890d0a8e18440df89cb0aea25e401d83c302421f6c1a389ed076a0eec1be838c807700ec0ca819f00d624340df89cb0db6153c2868575037a151c30889790fb616ec28681ed03ef38241e341ed8cfe101432b81771f5222640a4831d0ee6288c0f683ad13a107b62028f1d011a026e044809a838b0afc0d341bf80760c2c0cf806b04ba06ec48041898312069a01dc06b031e00ea0dcc8650aea21ca0ccc8890aea225a0c7c19f0a9e0654052c50d08421522036c00b00120cba01dc19f0a9e0654035850d0a8e184448689cb0aea25e40368875007602944e884051e3a0232052c687072e1f6c2f88189204100ee0cf854f032a01ac2868547128e24344e5857512f201b443a803b0c2227b41a2836f13a21b3c04c889911f21284274403b8c2a12e4308847503da063c4f683e7014a034c264803a831f19fc257879e80db0654035819f121a272c2ba8979128e153c28685470c2a184403687db078604840f683bb13d901b60ca806b0a32067c48689cb0aea26042a7850d0a920d344f3819500d614640cf890d139615d44c08443014e06fc5cc406b833e06fc2a78195033215a42b7818f139625e4512860b10e2192c328854b06ae269c0e288750d5e1ab403682c9037207fc25783c300d607dc4f641ff814e110c0a78b94838b063c0cf8199032a153c2b489cb144a145481041b9867e251a0c7c19f031d06660cf89bd031f06ec43187871dd105c62b487ca822f050c3028030817702ec4bd40c39d66030a089c6630061)) (q (ReplayFast.packedGroup 6 0x19fc17643378d661ab4164867f1f962484622400594d6202c305890d066e10bc35680051fbe06d219dc663040204ec0c8828d0d2a141c3bd4201864606463318b110276092c0c882010d5e09d631c866c84032c4433a905083d709d40f541d5967a097407e413b975622d409d8b771c5a26fc42881d5040234fc4b94201921e21bc74f80fd1341075633a8e2710a20a0c6848c5f0402075219bc60b0b061f7a09dc13b175622d209dc19116ee187c0dd813b0c16160c19b883b1f9e209c4df8661002104ee18f82f5121e0b244378b1d0ec21bc47698ce112e501e6147813b110601743078b3d00f104ee147813a866f202c4b3835884eb0cdc3078274866f0a0c78f84310cdd09d617a828304ea256433742758c9e020413a4123866e0bd41418359035a202c307800703d6048c1d041eb85ea07aa003c00704a624fa19bc2831da506b617a8db9035904b6367812c865f08bc45c402180160082189c5e909562afa183c4a51815008600480208413245c1048876860b22245038852804300843f4420993523a7c4bd41e583ca0822181c1e508b50bf60f2870485e307941ed41a7930e069a08cc119034d02160f2808485db07947c5418d83ca0632175c91b034d022e0f2808a85a7079454b41f183e2069a027c1e5009d0b462ed81a6858f07942f7424d83ca09320f0c1e503c10b062f681a6832707940c942bf8bce069a15dc5e5034d0ab62f581a683e707cc0d3426b88be13f2117c0f303070c044e540f381e6251433281bd11a221cc35e8a1c81e703cc20988f705622d62079c183122603cc44b82bd139a36d42e740f3845e269435e8da912ee22dc1a7857910e6111c2d988cf0286294c216851d097a09aa041c0f301061ebc2154183845e26942d986bd12ba211415688971796233c6d4866d0cde2db418689bb12ee153c21e8873069e376c0a18e4d034606840c182bb0dca03cc04187af13cd0aee16e813907790ab618588f70cc223044e6428781a613f41d983fe84d7101c4e7426588b235c404a832c807f166401f41dd86ae26e2037c3df0c5e01bc27a41458bf20072063cfff018e11a40a2865d0376238c0708241002e32bc5088ef70ee22a1a063c0c7028a19744718241059602645088fe51619031e2b080c70cce073632e8178828b1584063865d0cce05140bcc05b10b1051621e801d028a03840b3801d0cb619747ff801708d21a4c0ee84fd195212bc78041458cba17cc22584411ffe038447488ef002e08e406484b3094e1a4460680950b7205d415640c78cba3ff406386750fe6284458e82c918d2007209ec6591351031e3f98a11033e3b945b4401d803a09940cf85610381007600e8231200a0074113801f834e0aec7ff401d9ffe0c0432e801d0cb611a44bf88f2803b05e413582c9039a00740a284410896031c0cf85610e6a197400f8fff01c223bc47b88e90472129c2598095181a0e5409e81c0803f187c1438413179a007a143c61f0cb63ffc1588941126e2b84419426b839a2c7200ec1cd163a067c2b082cb003a14ec3e98a0108263ffc32e83a90db20adc1038b0c803b15844f487d30e7e00720e6c56110cd00760a2844b08820d443c582d3003a0b442b58561033e2d5a0a9c47f09ed05160a98144838716ec2f5813d0c5105162b0866713d21b5436087d30eca2c74164801f81c219747ff801711fa23dc5f0801e827712e419340c78ac2123c070813b018e113c13281530cce1b543608ce11ffe197428c8b6911ee23a400f8ca9057d04ee0cf8561028a14d2063c659091e04ec0cf8561018e1f4c4f440c78eca1cfc063413b8386187c0cf8561027626a40a9866706a627a42018453095a1f4c21a876517a104ee247826501c211a4670813b02420f0c4ed82390caa073439989aa839b20ac0e6893d0562249209dc56106b625bc195897d0d7e199c09d87f283870384247826519c2070a132c5610fe1070e1328469002e32bc0e1426592f626a44e68591068e048411c8afb095232d20e1c9a5047225da0bcca191e19054e2b089090fe505163e987650fb1031e13280c7038504f611381a6823f0ad42478875027a05e41418a2910e619bc62f811f10f21b142c4886507b20a1c3a9886f0a9e10f418588551032218446988c114ee214c43582b10986217452d85f70bfa0aec0d3822705821f8c3f787e50fda1d9c3a487c90f86051460883af02a5047e33a811f05ea2aac2a0827504f6094c2188c7a82f3123c43a813d10be089443c817910e61bdc42c83750fc105e642f885902f2123c43a8225052e21e409e828710aa0ad4431886504e2214c33184b710de1fac286857d1f023f2c2108a3704d61522138c3d90aea08c436d814902da1ddc3bc874b0f863cc431285f30b761ab4349826f897a3cea0bcc48f10ea04f43a987e0827b123c43a817910be04f449d8c78840319d408f8aab12b208041c7848082f321643f08225027a123c2838874827b31e42478875027a02b4432413d891e21d40bc828310be089443c885910e60a1c42a82b50aba0d7c1ad813d1f8617cc7ee8f30827b0ad41ec848f10ea0a0c42f8225052e21e4143885504621b6c164830504e20c5409e87770ef2125c3a587c31a9e17cc35684bd071e13bc21e8a5e82f30a1c42a8873091e21d415a866f0cda10f4137886f002e1654163885f02f2) (q (ReplayFast.packedGroup 6 0x140438061000600c4330866313aa141c11b4005806201dc002830b1182414a002c079050600c403b82bd20d603b403b82bd0062071c03b82bd0062000c74d8077055e01e414680ad012e00144b7806505060d644d780d10825001604b8079051a03b4056835900ee0af42c7806505060014104858c800b01dc00286bb019501de0328079051a0a0c0768077015a025c1ac80bb060a26ba05dc07700f203b4056806500620a0c00280fb00ee025c05680650062001405d80db02263b8c4b740db80ee02ec04b80ad00ca00c400280030f1210f4771815f12f902ee04b807901da02b41ac806500620a0c002800310f202ec50181c6817721ac432819f0fba036c158834480ef00c407680730fc2019405d886300ee01e401880ed050603f400290490227029c753875b12a501de03c828300ed03ee42d8ee3120902ee076806500620014089819110dd01ce630803080cb001403c828d000622fc03980ed10aa0194455844d0506228c018809706b222c4053903b0a3a0d3c4d7409788ae29aa039c079051a0afa032c0ad06be01e4018828d0506228c07688550616001445a8d651162197c05d88c1025e21ea002c0030cca01940fb8005010e08dc03084e51a7e25f2002c15b04d200142cd80731aca0d72002c03100ca28140028079050603b404b80fb1215025e16b800504d2019404b80ed0006067c670873514220bfc4f589ab0562036a17fc07906b60a0c0768dd085af056c03282bfa09e00c2002c15b00ca00c4827826900ca00c4502842500f200c414180ed0cc6001213ac919117e3a7c4be4269878a20a20fbc03100ca1a1c82941178216042610488bc80e703b40018072812f03b404b81f680e711cc03940cb99a638ba03cc10b0cde0f14065808714ee044c51480ed141e042408b8673133a34242c7807883233b8c4b9411788da044c5078109019603b4588886f0682045c4b94109962222d2065c0030cca0c2c58880ca81db000c08480ed0b1e180c33541098b8e03b65bb80030cca032e089823680ef044c4874003819634fc001808708e2287450f8a6b0cd620a42a7835b04020424487897300ee104c12081910ec21cb40cf8ad280ef032c23888290cd608040848a6b143e243c0cf8d3f12e60d6c2a78a1d00ee1a041348b1d01da06460c889a081db1d84396834f01da354c29d4269819611c4414866b040204245358a1f121e067c69f897306b6153c50e80770006021c1648ec70d5e12f42f98191134210fc1a782688323100c42640cb8022032c0c88275038d032e0c880110196071e3308876819736fc00180870cca00440658191057e198400180871b7e1e1c331822300ee053c69f897b137e113401a856314d628240e384570e6a1cf44d487a70e9a0d3c1b984eb13110afe6df8003010e199400880cb0f0e064469f8077057e29ac2c78129087a115c330897b135200d470c87110e2e28643948ce6857f00440c8905284eb000c04380771a7e199446880cb029e00441498b110cde10f47c28a0483231a5428380110fc2000c04386950a0e34fc00880770cca053c02f8605140904ee34a8ebf0b5a008203cc00512e501de03c8003010e004409d8077078a29ac384854f040221bc4b980350322414c0f5c675057626420c8c22305ad034e2b18b7880ef004433180771db6119c53580d30d5e1ac430784af05663f1c1f684a909ad034e008846714d619d482940778322119c4148a6b119e0a2409d801103d619f433f86a90d4e198c7e383ed01a613ec03b8bde83d704ec0088003119e0a242338a6b10520644164835b04ea0afc331869703d509d6164840904e90afe2338a6b00220afc1f686631f8d0afe0c88467105229ac467828902760044001808701a604d4159807704260bfc32284131bfa198c15f8a7f121d034e16480d3095a09d633181eb934233bc487419188ce29ac50280108277233c00180870cca017c00881910cc604ea0eac0e309ad064642a815b878a1a8209dc29108ce29ac45a41238cd6119c04b88768213163c2ce88b480f311cc56b4003802201e433a80031a7e188a03cc0790646064413a8079800601e469f8bab115501e669f81bb0322182c2f980030212056c588813b03aa25bc0918905033e3ed43e980790eca0cda03cc19100061a2403c412385ea01e409141d58322182c713800303aa07ac482415b8322182c1ad828f047e06443058003050624140cf80110be61a544b7833b0ec21cb47da813b0a0e188a084c0650322182c0018e2702b61494482819f0be604ec0ea8fb512de1f4c3b2810906770a3c19bc7d910c90806331801082130424008419180221abc17c80e5063e042658886630275000e0018010800b2684740886e80070d7c331819105060a3c14682010276163c19d80050212177c32483f107620ecc2948abf0c96000c1a241098cc6080409d858f03220a340848609066e192c33f8fdf067e002419681290a510cde08486090cc6080409d858f03220a3419b84110012002c329832d1f1a14a219bc35f03220a0c14682010cc604ec002833b051e0d2c18f86b109122afc19b434b86760d7c0c88283051a0804331813b000a0a3c2ee8f59066f0d7c1a5410986be0644141828d0402198c09d80050676163c14781090c8217742e98129066e0cfc6fe834b89b20d163308208867f) (ReplayFast.packedGroup 6 0x26842b9857712ea25ba02cc00500c215842b9856d0aee153c02c86870362005c1548f7304da213c0b9832d073e01ca154c0610ac215cc4ba41b192e626ec09284550362133c421831080b3001403085610ae615b42bb805912e626ec22a81b110861eb202cc00500c215842a781bb08060aa41ab846300b10aa600280610aee28aa150c00500c215b42b085770a9e06ec482890b121e0d5c2c6429f932217a42ec8110816f0a0405b89a31fa90a262688857092909d6268840c839b03140e6426b90061fca134c4a9161d08de268826a83bf18343204125824a1294001897f1e5e0494252829c821f000c09284a512fe043c0ef800483d70d0c4c841df81c20832092c1250baa19dc4c841cb8cba237a092c003024a27b400184ab12fe3cba0b5c6630425055614f82a103b203c2092c12509560a7209dc64f0d25049632e8c0c822311a4235880c821f000c11b810f095e381c32e81ca821f049408787a5107a0442092c691046d043e33a89910276043c33a8003024a381a09dc65b0bc6177408782690cea3f1c092c4af0a11043e13480030c3e043c25781251c0e196c6074125821e11dc55f410f88d6043a088c6b30c6a2afa087c675021e13546578003022204944a34111821e0fb413480210cea0fe44c881eb0fee18d435981df022219ea087c6750d62043c001894704ea049632d8940821f11ac134813b021e015c13485e30576008419281550cf60aa43fb410f84d219d4234899108d613fc2f1812502d6043c46087f7004109d61348675195e0c4c18342698baa08de33a8990846b05d40f04213806223e2106c061128d0826116868a83ff17cc2a241f78f52109a0c9c1bb032505760ae80108187294446c40398072030a0dec97b1cbe26a20b8c72302db067c3f88390800b07fc5b489d3000a153c47e866d0006273c0b68575117e0a344a58567138203a4148887905fa2a7a0b6c97d000a153c5b48d3d13a5032e25b815b002100160ff81f711fa19844ea86631382005c5b489d30006273c00280cb0d2612dc7cc80110e7625f40de866b0f12165c45f8927033e089c43c81c102e21ce436d877502d906f647e866113aa12dc00881ff16d2274c002847108ae21e409789aa819723f433089d50cc627040ff8b6913a6000c002825d0d2217a42ec8e91080a3b844be820108e2115c43c8359019606f42cb899e840319ac291852e83ff23f433089d50cc6270400b8b6913a60f1433589910bd21764291852f1d2107de47e866113aa198c4e08017055a264447e866113aa1c8c4a5800511ba24cc1658663138207140088b6913a6000c4e786db029232745c487750ef21c543e181f7046a26ac22b840318362bc44be41f791fa19844ea88dd12661c8c33189c116d2274c002887901fe11c445f819f0f1106f65b489d311fa2f2c265894a8333249c391417196d2274c5bb894a82c30834008400596ce001445f89191b6a2daa096c2b70021001648c817111fa2dbc5e4812d000a23f439183c502c22dd2096c00516d6000c09689cf13aa1b6c391894a83230a0c4674065857a0042002c8fd00ca00144e740658332252c03288790c3e064450f833c832323f4140824916dd01960cc894b11fa01944e7892712fa06444ea8361025a11cc59d8b66832323f4343819116dd066647e830b0cba274c00181bd1dfa1b6c4ea83c502c22d9a0b8c91911fa05c40cc81f703fe2d944e08e9b11fa21e4185865d13a63f9c0a783c502c107fe00888fd038a3a6a0fbc171035b0264008419982e200445998bc882e324645b489d31d2627540b8894b0e460a0c337819108e221e20c8c003139e23f44c9892712f905c64e98003139e08c447e830b18c635fc43c4161802e000c4e788fd1322287c337866b055a21e42a782f082bf10fc50a415b82923f9a089c2271fb103de0e2801081db058400840cb93560d6413a89ae8117060404540bb8db2113c0a7829a811f294471e8c1480f3100c436407388162352008d0770006225c039889d011e1b143328061110a03b42fc80cb1136004403c887b14ee223c1eb846d0ce634242ca88811126067c70f88d30f9a05c4408822701ee2bba047c011119d01ce00888cf002219b404788890b2a01ca047c0110cde03b4332901314ee023c05d40ed806200443a98c60819700c43438c54811f214c008807910f6000c503808f035900460188c610cca0044147888500c2227407680cb0006225c03c887b04620a244408d510dfe066407e88dd08260b2c30e824081fb067c1c887b10e6a03ee1648a1915423f0a076cc550061032e0188c5500221994147888500c2227433a89910cca0044147888500c2227433a84670d22032c25786b10d5a13f410982b2819700c4065888d0bd23182065c6910cca0044147888500c2227401887eb18c1004606580110402224a008c85300220a0c442803100f221ec0018897015a222406dcc671a4502ee4298885006201e443d8003112e1d440f3401180e602ec065801100f20a4c3318893015a222403c887b10a60d7c50380d186b608fa065c07910f6032c332889d00c2221414180d1060a0d6c6e840d18062198c05688928197199444e8061110a0a0c0188c61017701e404bc57d03fd01e64c185970cca2f2c4428061113a23441e6885280ef0e2c321406591fa00165b780038cca))))) (q (q (q (ReplayFast.packedGroup 6 0x25c01180031c22291445e40db9426275a04cc0990095025e011806f80062d62035c00300d6008c5ac406b80d6017c07580050f3a012c233878906b619ac2a786b9004619844bd8917033e0cac4d4834f1d421cd44b6406b8096119c33585190046198408a404b80be071c011c05f01d6001433a800300d6008c0e282ad0082237400886931aa2287c4fc86ff0826052424b804b00de0b2c0cf8b890db60462037c675122609c4482404b829227e450f8003065e228c04b86db0a15008e02f80eb000a01ac001830b00de0cbc11586db01b610142538ebf04023b842dd847108ae219442a811f10b60d641ec80ff10ba0adc02587770e96008c31240db80be03ac00280db1f021fac7e584711019036e02f80eb000a01ac001806f065e1b6c1158497096e00440a482070ef21f0c06d89f9012e287c37f40db81d600147c088550042165c348850f03c619aa04bc003065e1b6c2388d5113f222ac1ad83d9019213d46c388b080df017c075800500d6000c28c822300de025c2388a1f0cd61e242a780db03fa244c25b819f002207040a4873501f6285a06dc05f01d6001404b84710cd6153c3c48a1f1aa201bc0358f810cea1a1c07e8905188a09c44c287ea812f01bc02f80eb000a01ac7c0800310e6008436d80cb0fd501be0dd805f01d600140018405094e3afc1008ee108e221cc08f81b910b603f404b406b8cea0ad44c883c504020a7a02fc30b018a1974030800500be06ec06d806b0cea05f4087899103163e042ec802100de04844e58193924e25e20c5c0db0cba0184002806b0326017a0bec14f0cba018400280db00d6017c7f380db031612dc0a7865d00c2001402f86db157e05f45308ca7139602b41008977087a3e120bec65d0db605f20c5c65d00c2001402f80db00d600440ad8ee30db6058c0c581a7015a272c4bf859115f63c720d3c65d02f9062e1a3817da096000c18c416392f2000c4bb40db8cc2036a037c67f00dd036e829865d13a2000c4e680db015a25ea06dc65d00c2001406d805e826712bc002406b818a19d4020c65d0082018475f806b00c2001402f81bb008204cc33182ad00c200141858c95137a1b6c0374133855a01ac030800500be06ec02084a707460c2c3318c95137a07140088cd70eea1c54037871b12e611b4431852f0cde16dc14987ad073e145c249840c80df0f1446781ab052501ae02084a70d260ab43f04041808200841608530808323740e2801106160b4432e841300c200144c8814900d61b6c349849700de017c099816306be198c02041638c0a25da099c0030c12058c0be86af12f2332c38d844d097a04cc38a81a70f7e0f3c2784163884a058a0bec6090006269c74384550d5e332c1028133034e0de41fb84b11af901be43a800310e501ae00882d100c200144c8806b10ea01bc3f040c9887e2d3a037c11f10b6000c439830b01fe02b442a827110c901ae1688061000a26440a4805f0cc601ac0018abf0c1226f4287892d0b7225e40f8871b089a1c543df818a80d70b444c886631d2e2b24030800500be052416482cd12be1ac435784bd0be601bc020806b03ce110c532406f8e361134230406b80c2001402f80410462079c2ae8b910ee21ddc3bc8a190e961f0c03786de8083272c4dd873b12ed00ee01d804113961574286806b080a19fc32b808d82ee4084046406b80820aa44e5855d00d501062a781bb02fa0d1c57d80c9041e143428882bd13da0fa415f8ff704860102107c20f02f903260be80c9041f0acc496417d8076153c0dd89c30a1a28943058847017a0d64201817d13da3f447d186971ad201da0beccb90d6a05f4139820e817b0e6405e426985960982011c62d0ab6008a0f6c12107860d1c1f98591207a2bec03680bd0ca209a20c2c4ad000901ce44a863e807701cc2a78185055e00ec2ab855d137a272c1a38afb053207b44e842bf8c360e1a15ec21320da026e253897e80770abc039803b078d02360bb8fa9013500ee157818500e600ec2a782bd139615a44de850d0fb6005c1df8e091e3a2304202808d0136195a15ec185106201cc1578f2e856717741e342af830a11b42a7866a855325e42ba89ca80ef24c403b8c32854323342dc418580e6093c133818484db05dc7fb42678cc2084a127cee9000625e42b789bc830b061412781bb0ac60e9c4bb424f8a1a0614039803b0a9e06ec133857512f2093c49b4267810e272c127cc5f07490616039854f0006270c4e8824f024901ce2a785770ac215b42b980e10cb206147b9897b00e6093e42785dd031e0d24303889508c906162868ae501aa093c09083a3072e00144e68975020e061448940d5904e3b344e6405991be041c06a403b800a0184070800500c215cc1808005007601640308561084a15dc2a7824f06b225ec4f9818e849f1f6c2ee901e8363093c5dd413d8602040e0928ffe80e715dc7b9812512f501662de800480770014030856d0ac215dc3618059054200ec16a8073020625cc201886d00a6027425e8a3d04cd040e00280610ae60c0400280610ac2143402c82a100e615dc2a781bb03ba143400281bb020616f44bd826d109e17741a489b9126230cc2a180768207001409285bd12f501ce01d80610ae615b42b0857712de26844d2897505d6040c4d44059800a018402c813d000a01842b0856d00b2) (ReplayFast.packedGroup 6 0x35e07088b511e607dc4378723137a000c4dd822701ae243c684846d18da25ca06bc1d3116a1c8c4de81f710de03f406b806481fb000c45a891110c603f206bc003137623cc12d8ee30eaa25cc37880d710c5074e4de81d30322243a0e9c8b50e4626f400189bb044e07dc43788f301260ac43468929124e25cc05c81eb1222074a0fbc0e103db2ddc4de41cf894a059c11b40d7833e0e42049c0e1137a2ddc43789bd056224a406b867700ca1c8c00189bb1322073c4b9846d10c6342448781eb0d8a333c66988b5012626820f5c46d1a12243c4318003137619ac33782cd0a9e0c7c45a82910be605b20e7c14311e6000c4dd87230cee0e8c49388b5051a212c53b89a11cbe19b474a89a1013a029c48781fd00ea09ec26f81cf0415035e47981c11f8e12cc34987230c9a0a5c83489bd00062ddc06b89bb10de25cc49388b5051a212c4678a771d15070633c8ebc831f04cc03a413b81d22282050c2131ffe084c09d88a1031e049411786bf0bf21a74409872d0ab2028400b853313220d3c629812111d1063e09d821308821b042618adb1ada205440888e90f862934039801310b2238c17a849709e605460a180648277084c7ff813b042615840a886c1150a2b6a0a8c2130ac2049447b85f90d7e2a1434e413b8142084c0bc8441088a23a410981ed11ee1afc2fc8561011e089c2e48c6f11f616ec0f5408f83122ba2039c21301c200fc450402580e61b0401280e080e70e8c1cc82a9011e175433b81e700e60a4403e832107ee1912039c3a307320aa404780090cee079c04088df033e175415888e10376199403985a5012e075c14882c91e220982040c1fd052100961d1839905521754287892d011e0ac447080090e4619dc2d480c711be00940fe81e70521009600480c711be0d6c4748497004a04d40a18859050237d447784c3010235b45b9869e804b031c46f88e908960d6c41188e5004a22cc42c8df511de0d3c26181f6804b1fec52687c309f213cc0128c26811f0e8c1cc82a90baa125c41188e511c61b640a480e10a1e24b4474844b164e1fec3e1815109f20f4424b87fb0f8613cc3f985d50b52063c0e0808f03cd04c620a839f1f7102ee36a814311d502062b081bb01ca08f419183210102043c13d813100ea123c360844102860af4333405b830a0a4a028c17700be084c05d83010dae092c02d80130ffa28040288b4b03fe398c46f4051853a03dc02840bb80a20a7415d805f0496238402d80130ffa2804109830b018a04ec07b80bb0966129c0be81e700410a7602f824b00a2016c00987fd1402084c1508301024a053c36c831703fe0a72150c24b00be238402d80130ffa280410989d9053b237c126c25304a2161a125c05f0409090e02f805b00261ff45008a4680a3017c028420584ae09543e24201927a017c47741ff80be0b2c47041e184e20714150854c83bf092c19341b5836a0a441938205049906d60f18290830307f4193417b9292017c47d40ff835a089451382cf204903ee64e8315024a08ac197406185aa018407d87710eea28445288a4d15fa199a029c98d00a5039e0c288c480fb093c121806280430084605407583fa0a4a004c00903c60a5c148824f01ca090c031807d03fa080400281250e4601d426f84031bfa03fc0c0898a80fb178c1f8864480eb01d4004829703c60a440328723049e0394121806305ee063c00284850916083c1cb8297024a000c78d8ebf08f618ec073804f00f901d6004829703c60a4418f8723049e0394121806305ee063c0fe8201000a19043ef86470baa01d46fe848b041e0d642a5807905a606d202cc97f01c2000c7974009801225fc0018f2f00120a72005c08905f5002614a858500061a4441884b3094e002c00483c11f8e196c78e400b847a077a004c3cf024a0a5425380530966161424b87230562000c00581e101fe3c747c9806d00121b0438c8441066207fc53e400b852a129c25985850016181c07f883902f6152c14a8831024a000c02c8f2e857b40741d540798a2a2f7202cc65d00b1014e03c82bd00a50a5614a8213031e038214ac18f00060a520d9c1b303c1063e0928017031e17742bd852d0c0e01ca0c0c18103c10bde2c285cc85eb084c36080a112fe23dc2ac86668283016c32c8141025a23ea178c40308a6061421a403d87120e0c01e840085df1e9c05384c3088610a216bc5f3097a0012166c46d0b4219aa15fc437057b04c414f42b78be609ca159c51304e200142a6818506b10abe0c2877e820b041433d42a9820a12ea027c105009d04060828100802312dc008429f8d2a138214dc6950c310016356800485271ac400242918d5e0012139c6b3000909c6308800484c7136c002424f85f20012121c2f70009083e26c8004840b1854002420185de00120fec2f5000907c6307800483cf182400241e38c1600120e3c67f0009071633e800483830a6c09240bb817604920dcc6bf1b9502865538212802b111400a40838142020a0a0c141151d06ae07d8a58834f005c14f418b845e098a0bec0fb18d504663428a1a822b143c1df40978cee025a06ac51901a9043e140860081ff175441640fd9f1e093a079c00301e503ee361806081d7029c37140998522092204bc5d920c101ae09288f680971adc4e3842506b1008e02589f90cc201ac04c80110292)) (q (ReplayFast.packedGroup 6 0x1c447480891142089c55d4089830e0aac3e2808905e103561758297080a0bc40bb82051f4d01de0658077052a0c0205ec00911ed01de17582ff01aa101417881770aca3e9a038c07100be0c82038c16905d603a403b813106260c0436a86670ff61f0c3a687fd0e7e1bd446f88e900e2228203dc539002e02f40e589151092083443a816f08d20c944c8806512f208ec15882250826269c16f80a7088e2c2c5be89630eba04fc015876900f505be0e58539041a00244e586c510ea245405e8017059a084c0b7826d059e0f8c12d874f05de269c2cf871f04ae104a136c12d10e905be1098875122a05bc4d381f985de3fb20e5c53900cf07e405e826d056a072c19281250512019c117432588d20bac09083c305a20c8e135880c8513049409881cd06021afc33387f30ffa284450090370f3219744508043044e2c4a136c469002e108c112829d04d62642033c6bf039a27bc2b886670fe6284481b907b0f32019a112c40508a60a220fcc539044a07e405e80cb04da237c0e2885b114624140438ee31cc109b60838017059a09b42cf9036846725dc1978ee311ed0896189853903f2123c0e586c1020e19740c382cd059e005c47487c511de167c12b805111c2238c38f80090fe608bc2b8866683f305bc08ec1cb020e40da05ec0cb017a305c10640bd82d2005c4c880bd044a0c8205ec16905d603a432e86c111be2284474810711661fcc3fe87fb023a1cfc3a680bd0faa30dc47b81f904662782190c723010d078e0f1822e863f021c011c02300610c660488100862f21d402f8946862710f44ee883f060f0734456886480a7014c11c430583124082098cf7302620cba181c1871a7107d634282f482633dcc0fa4005826200120d3c1a70009026e04d800481ab03540024097812e001217fc831000900ee01d80048097012c002402380460012174c2e900090bf64048004855b201c00241c3838600120b4c2ad000902960b480a485f31a6400242f78f66001217ac87d00090bc63db800485d71f6c00242d782d20ca200bc017000904860908004832f065c0024115822a001201fc03f00090b4e5e5800485a30dbc00242cf8b020012166c50d00090b1e4438004858b14b400242c191ce001215fc57f00090af62be800485770dec00240ad815a0012159cead0009052e0a580048553147c00242a1971e001214ecf89000908e611c800483130624002429798a60012147cca7000909ee0b48ca884e7306c002426f903a0012135c5d90009099e2918004830f061c00242618b220012125c5e9000909262948004843f143c00241e38b2600120e3c5dd000906c61a3800483371664002418f8b2a001205ec0bd0275054e0e3818e825310140d840bd800a1fec3a687fd0e7e15ec0bc885904261434175812911d2221c01a8577066a1f541b8819512d101de002850d0af604a40f180bd00ee151a051c0a30009023e0478004829b071c09984a3080a1242074c0e9000901c601a8a9507b233040cd807106aa253c3c2814d0f6a054a0cdc19b043e0f8209dc13b00090136221804c815f02bc450406b80d623ea054c0a9119509061cf8d70847b121c105c2bf086507fe042832683df0a3c124404585be1d3c3aa876714a21d1c0228a730d4618840f741f78d8a2b6c53d8f4a83db01940f841d5838e083c14940b38166075402e808103da09ca0f8c9d1000627320f6c64f038e2d0426f41eb8b5e1f3416241df8c8207040f38c0c83ab07c405941d383a622ea059c28103fa12e40ef80b300c5074e14784790cdd071642d805f11bd032636d835b12f20f645a780c909ea10f47438be7134d06d61ec8d8105ae189a0c9c223156905fe14b83010576070434980f7096600960128c0c82d7010442c41698cb605aa096c8bb1396064c109403982d211ac01c4123838e128c202840d0202125201cc28b007102ce059810f036e09447654111838a09c414840f380fa06d2077c09d014e0bc44d340e1852e264416082d111ba044409980e10fed038e330809881c311a4235809501c5032e32c826681730c04092901e81330ad443b4005800a196c0b5800481270a0c2c5400591e641440708093128202644de800313761b6c002822b11e6017c4378a1f16da243c45a80b9040e2fd409682cb125102e6049894102fe26f4479805f10de11c4335854f000a2db445a8a1f121e026400189bb0db608ac14b87750eee1ce43a5896d01de25cc0658c850c49026607080931282001409289bb0d0e23cc02f886f137a026409182490d7222d42a7890f08ce05fc092829708d2264407982c70b620a4416487b101720acc0ca891f072103ce1da81d4800b038400240e389fa0564080400581ee024c4a0817f052e23cc02f886f137a000c4dd80e302921b6c50f847116da243c33588b50a9e1c3411887710eee1de4508874b0f862374494824101de25cc1ec86251a9e16ec2f9869304de0012071c8f30126250402f886f137a119c124817f052e11a44c882d105823f1c09980e309f9035e201845904d5024e07080d7012626f4001828d01e6212c391830303a629dc4d0868d03d6243c684846d12e6397c03a808109be017450541eb856224a40e981ed10de01940a180930d1a035c4de828d14ee268422187231096029c5be8e9505be07ac4b941d381ae26f407ec28d119d) (q (ReplayFast.packedGroup 6 0x19c4a3812d0db60f6421f82270e1a05243ba87770ef220046d187390e961f0c24f80330c4a3cc427b85bf03f5013e0048539008a02444bc804b00e2005c05b8359008608ec01089cb07b2269c21f800b059a083436284c30502035c02784971e3a29f40fb85f305920884070404f801214e400b8045008608ec34940458a72002c166804f08d602f40058539009e11a4235800900c6084c14a89cb00e224544b08849002e08344c8816700ca0ac42dd84fd082612f4022825a809f002429c801700c60224027823b00f2022c1ac80531e3a1a4a045c071001214e40318213052a272c044804f00f222ec11d801700160b342cf81ad0116251c36d815a811714e4158808a80f3002429c823b00e2005c16682cf02560b1c17883e3053a095c13880d50b71013e044800900c625e429c8213052a272c1ec807100160b3405a8359009e22ec01d82271d7e101429c8009002e002c16685bb2042096c03c87550a9a1d2c3eb404f8012022429c840505e2002c199841300c60b3405a8359052a272c48a8071009e0b044a381950db60b2c06d82688113002429c806304260a544e586c5041a245404489a70562104c1c98e34811314e4004891500161164044841305be096c10e874e81c316e40d9854c816f002c1668df51ad2167a033c5390086012c038801700160a0405b807509be049c02a80f280130024126853900ce105c17840678012093429c80090086005c349801700cd010e00b8405100a137417840098a72002c1668043001211ac05ec1a700a204cc08c815902460572029c2cd04d60782004c0630a720a5405e81310012014c038808703a204b45a98d19088225ba05ec009008614e403182950602014c1ac8071002e002c16682cf058215140d4827105560bc4070829d058e092c05e8dfc81c3014c0318359058206a400580950621018e005803f00c5014e0058539035a0b340298295002e167c0048071060202f408240d5859a0b3c0c381e4817b095412b876f05861f3c2b8822b1a3102d62018459041e04640d68095016a1fda029c00b007e014a021c53900860c94092800901aa02f418080870cba23bc46f88e91142111416a8284817b002c04a82cd059e038405e8187065a0922070c18706210356005853908d201c400b82cd0b3e06b41328255020902d621a80b5020102f6125826b0611010e08e85390112002c0048071020a06b2004c5390016010c004846b02ce01f602881a680131974004406380e214e400581b108de0afc16881150a5e0bb2004c04301c2013c29c800900e2005c16680bd11de035447488a10daa1104098835907b2089c33387f90e9618c42dd86931d7e0784739404f8a720024038801700160b3401f82cf056201941ac82c50a92013c2a283fb04220914138807d00c637f4131829281c314e4021801700160b342cf80d70116092c1358dfd041e075404a81ad0fee093c080408b80e214e400b82cd0d263afc2598dfd04e2044404585b880a70b3415f81dc808714e4004830b002e002c029846908d60c944c88167034e13f426b823704d614bc25e8e8906b2099c02b829b0a96065432e804311be23dc35f8f5e80a70474005845900a6038429c80090262035c00584590806197436088df11c223a4401844b11fd038632e80a30015035e158853881130b342018119029901c629c80d700e239dc04482f080e3035c038853881af14e407b816905d6002c0b780d7052a05dc070830501d205a417583010cba238c46f88a111d22384165844b0509035e29c8169002e26440b78177041a14e4074816905d6002c32e86c111c6237c45088e911c2041c59380d711dd05de46e853882df1c8c29c414d80160b3422c830f041504b60d6800a8233101408c81f50621014609984a309f9012e005803f009500860c682ba8017002c18f8021057a317a010c00b057a0b341d2830d063d002e0058539023e008402f8051010d01de119806480a314e40058723002e0bf40c68f228043002c0288539023e01dc010821280cf092c13584108043002c0288539023e019c096824b04d60082096c00b00a214e408f8067002e0bf4175829511d2228447184b511ed019e2278067002e0bf405e88a101021b5411385730be6199c3fc874b1a9e070c17588e881130624155405180a2258432e88e480a3002c12e8539023e0144453820d012200244bc821300f706644e540518cba002c29c811f00e201ec04481288043008420282f100a2238a044c089064a09ec0d788e88253005c4c8407b801614e408f8071059a113c03d80890b761b04411827b052e089c2b9847d0252199c47087f30ff229443a58c8318e61a3a044c01705fa228203dc00b023e113c3608071002e0bf4175807b114223a44718577029e064a03dc11f0012228447481af11ed01c632e806783120aac3e2825305e1002e065800b12c22594430806700e2197403b406780162584065806712c9002e065807b13a221d4044831700121c8c048812d00f6032c4e88089062e04ac178800b00c904ae0c382aa81230bac11d8405011a0bc2044c21300f701ec1668fff002e01c415a8991049609ac03b805f010e0ac40328dfd0266053414987f702560c6203bc2cd002e264414b8133029a0a4c3fb8051054a04ac04888e302020192038c65d10b2197406a80770daa) (ReplayFast.packedGroup 6 0x12f4391800d0562197400485590daa239441188e911c20f646c087bb0f821d9c3a589070c4e18bc2e585bf045a07a407882a28037002c36a8fff00a619740028fff0016003447480650146002422580170ab21b5442c8b210ffe050c3fd87f9092e1f0c3a586930b7606d2005c005001a14e400d821312f2272c005802700ae013408f400b8012006c002853913960ac42098059002e245402e8875001622ec78e81e7012e075c14882c91e222c7202ec5390036272c02c8005038e00344bc8213009a22ec0f182470c82079c78e401b8cba14e4180805d0036228202ec53900b200140e381e3048e0ba41d981de80af00240fe82810af202ca00ec0090ab61b143c787bd0fca203c00485f909820f646d08c970c5e241c2e585bf045a3adc3458c1502363602005c28b00390016004853900160974006835b000a37d402e8979114e269c67c8e5f0986272c02c82b10e463c7402b85f30e5e034a031c76d0011015e004801701ba071c2bc800d012e247408780e50c8a0ff402b823480bb0024006835b1bea15e432e8009001a2284747801a800b14e4005825d001a001443a821312f201344534005801214e4005800d0d820c1c00288250cce1ff43ac825b00121b040068307001614e400288250cce1fe43a587f31046228400d80910e45006e00b827b11ee019402c80dd03820092002c65d001209fc3608017001a23a42af80050c3e3a3c20182f70cce1fcc52888ed059201b2002c017045e078c13d805901160704002400b801214e4005801b00c6019c48a88bb0562017420940678a72002c32e801a80c719741fa401d8012003411781e3038e016412386490766033a00dc00d0426239441188df11d2006c145801d0e4600241ec85f90abe112c36086670fe61fe452881b90e96130417382e51b4218bc2e585bf041100760048017001a09ec11781e3048e037406782e8801714e4006800b0036007443a8979117601367718064803b14e4005865d0037084c360801c8017002429c800d0096002c00d884912c221d44bc8915089a050c02685f90d8a0f642ad872300c61e6c31789070b9616fc1168c15207d018e00487e30fde286452886f50a6a1a7412f8d2c809b00240068979089a005c1ad822f03c6071c02c824701360374158808b0c92104c20d83fd05be01545388b7d053e02747bd401b8a721974005c009001a084c46f88e902f2230c360855f0cce1fcc528800b00c6006a005c403045e078c15880590116106c005404b80ca14e201ec34f01490036004800d04e60d740c78a9900e100ee4a98a7907210036056803d0112005c01d8579050201340338009001a01344e585f90d8a00ec013855d12c2212401e8089009606b415889a70826130c46c8817102a204c3b587490e960c1411381130c5218bc2df83df02aa0b8c170868b093603d4241403b801a084c05a800901121c8c48a803d007e074c01d819f18ce0e4205ac00d009a272a006c03d0112005c0068579050202d430f80b700cf1c8c0fe8075017602240d8846f1082019c26f40bb82ae07fa033c281002e100c03382f71fc502de05a803d001a0224025865d001217e436a8559050223bc2618c770142205440982c90f261cb434189950a6902d60268300812300242fc8090801b00f4044803f009a003436a80538cba00761588052801b00240d8846f0a5e005c489832f051e007434985f30a56025c0ba800c807b00f4056c0890042005c09083c308d20c8c4c8405d834a096a01ec00901120194391804d007a258443a82131396050c02e89a7088604bc453803b04b62e043a787570eaa0ac4014802f165a1bc420980cd07220f94046c19d0dc1017600b840304723c74046826e807b123c044803d00ca01341808017015a109405a808100ea12f400485f3089e1b542ac80170cce02ec3fc84970e961a4c0e18a0b00ba31245528cbe816b0024056844f0112019402683010daa156433387fd0dea19743d140ad80120224032804d06021b542ac844f0286199c3fd9037080608e422a8d02812306fc113862e80db0c6c3e2403d8012022401e804d00da012c0c186c5012221244d388750426009c261844300ca050c05684f7037e3fb2056c0090bf2030c3dd40918012060c362855913ba199c3f987fb0f86197400486c51046216447788a1037e130c0a884f68097005c201823908aa129c259823d00963e82036c009009a00f4044806d012217e408e89a710ea245445d819f0aba05b406f871301ed02464d28913020e272a036c009009a00f404481830bf201b4048854f122a05c445d40918cba01e2036c2390966129c22a811500da0aca03cc079001101360d8808904c2022a01ec1b10112066c045822f007a013400489dd0ab21b142fc86670fe6294432e8ce311dd01360dd89a710ea229c0268302807b0ab40cd81b10472115425384b300da00f2045c017038e037412481c100950226056853880f322840a288de80e3052c1468da880cf0c6c68b82f303fa210414f40639c520022029c00911be228406388e0809f067c075404b8c96194c10f8410808b07cc2dc4043897a1032010c0170496076a005c8df10062382004c00b00122ddc18f4009801614e40228043034e14e40048045008608ec00b80711092258401380b7134e00ec048897900960d6401089cb009e)))) (q (q (ReplayFast.packedGroup 6 0x21944a6897b12de1c8c158825b08261d3c3ab875511220f9459686f1005200bc696808d072100760078001000a002c684843d18be153c00f82d3001a22f445588b1002e01d404084bd0be600241a7875e801f0004005828314ed002e0008b770012003c005801f000e00041698031000600340c581090e460074430881910ca21ac42d83d9087e00b471d401d924e2414097896e801f002c003800105a6003445588b11146003c5bb8854801f050c029400b80022cf4007400780120004169800d0016019400e81ef022e0024000800b03de00740768161000a0b4c001828303fa06040428db70406001c0db80c104a209da00ec009001603b40008005000600341ad8b3d08ba06141578093050e10e42058055017d002e0008b770012007c013801d02c2002c007806510ee26a41a7881e804f00347ad401d80020b4c63f400b800200c4330800a801f0024000800d01a100160008b770009002e33281ec800b0004018800501c6000400281910012003c00580010062007400285f9003e009c03289270042005c1e2846913220ac4363826b0826228c40682df044a22c417d844700860722013c0090ab60004013892f0e6a28640c8800913d2245a013c00101fa22f200fc10b000100760048001000a0f1436381910e4600c4006835b0cc208fc084400f801200040028003001a0d6c0c8823f0315002e002800b00120004332800d02c617e40c883c5120a1b1c1d3816d1155002e006800100621c8c311400580120004018800d06b60014141800b003e00740078009003a1b142fc800d06b600040028283001603e4018401d8002000c006887300ee007200fc009000200c4006835b000a0a0c0058723003a19840de401d800201bc018400b9a22100c22b8de3041608f42468241055100160048005001a0004001835b1ba2062c018800b001f397c4358951089a1bac00e400b80120034000800306b637444f2803110ca07e44b7400580120034000800306b637440c580310cc21c8c0de40018002003c0058213000a059c00a9014800300340058979042621d400f8001004e249c01b40018012002c1098875009624540068979003e156c0078961109200141ad80e701de269c1a784471bb6068c0d080371d2a04dc09f856b083a1ee414c89d1002e0ac44c884130476020c0f5847d0002169c266802b008e0ce421687a70dd1003e0058213000a003c019906d002e069c810840505ed00ce004800d001625e41098915003e17e42ad803702da0014005800f003e0a644e8861f117600840b3800d08d600cc234803907fe135a01bc72320d9007e002800b0426272c092906c801f003400589790426001443a800f004e0a644e8812500f5003e004800b10ea00344bc8005122a0a644e88017024a272c15885f90ab6104c16f8469132208ec11289a7069e2c2c67f853280170014007816700160a6432e88fb002b11ac03e400f80160a64007865d000a054c47d8017052e2642007c65d0012237c002829911f6005c00688e9002a156404c800b001e0d6c073899111de0a5c1a780a7026610ac3d787ab0eca1cb4585853300370b2415b4015800a0a6405c400f80120d6c073882080170014005800f0532197400480b90d7e17e42b081bb001a0d6c47488fb00f2005c14080150fc6070c4c8401580121afc528801518ee23bc25e888a801f00240058561000a003414c8099039a003c2fc86bf0cce1ff43fc873f0e96006c11386290b7604a4497897a80371c8c80f400f800a02e2005c00f0016196465f85790cba002447d88df0562238416f80a08017003c002801f00160a6432e80090d7e15642fc800d084a2084472882311d223ec00d834f002e0ac43f188e103d6264461885bb0c52189c13c821b07a5002e002800a803700240068425104223a445088591d0a029c46f827f0029003e32e800511de003c00d8ffd0067073c0d3401b91de00147ff801708d2264414b827505f5003e0328ffe8017040c197400580120034002800b0c3e006c424896112f2156c1ec8057009a005c39182b10826003c0dd82270076269c21f802d122a07f41408075010202ec25e84df0be6070403185bb006d00b6004834f0ab6067c75880670722336c01680330e6a0f94054403b8012003c00d804d0e46015c005800d12f2156c1ad80091bea37cc48a809d033e00ea007c01b009a084c0058057001e01b201bc7e30c55003e00482b108261c8c00689790ab60d3c0f5806507b2022402e80090562104c391800d12f2156c1a781eb087e229c03280c507b2258442486f30e9a1e4c6c7815f174e003c16b8049006e051c0864037801200dc37c82dd00e20ef410b821b03b217ec0d1870b0ec10226004834f087e258424d849f07921e0c04f80a480db015c00d806c80e302ac09c406d801222ec006835b134e116405883e280cf002416d85fb1a01015e004800b001a006c4bc83d9042600141ad8875115a013439180650286249c4538053134e100c02b805d8eae096a02bc143002e2cb43e18d2d013a10ec25e820f09e208ec564405394920022026c3c70037002c002800d003607f47ff80170e460a4c04084bd0be601342bc865d0012156436a835b11d2228422583d9044e18bc3f180631bea23ba026c01b000a3ffc005800d060e019408f8143002e02042f981fd0526) (ReplayFast.packedGroup 5 0x14103801708821dd432e873911de100c57482f712da237a00cc65d011e000a009c65d0602003414c801111f60164006829911f6003c25984a70049003e0048003002200642ac8007001e08ac68c865d00e623a2007c65d00063ffc008800700321b54450800f007e23a422580130ffa23745008f2b11c1006632e800300120c047ff81c70022001c36c88a1001e00fc0f188e90abe112c68c8667042a1ff45008c9d05aa0072008c1ad0005003e0578002801b000418f400b80120f6401e400580160022001c00700460a640048011001e003400380030132001402f801702f2004c03589910ffa1fe42ac822b0dae16ec14b8a010e960c54314813300350046007800d000e1b6400c80050022123c00680070006017c1218215044608ac450830104f6078c00ec0590966077a008c019000a001c006800f00220164180848f00be113c00987fd14023d4a00cc6590019003e000800f019600140108169118d003e007800d000e1b640658005002e01040b5817900261ff4500801901d2335c4504019800e005c020800d000605fc09d400f801a03dc32c8005800a21da006c001000e008c18b82128007000400182b9001e0064000825906021afc006822b04850066000800304b20c0400080090572003412c805f02f2004c3f98a511902238446e8ffe801f00040048259001e000c15c83010d7e1564006805f02f2199c3f98a5119020504470400f800203dc7ff825880171584806400380020ae412c8003000a0494360844f001a017c0a780130ffa280400588a11ff6000412c8125089e017c00987fd140203dc0be80688017000415c825900060014092844f001a017c00987fb0f861ff450087f314a2053c360800b001e080426184f7079e0c7410a869b0be60a82007c00105720964227805f00261ff450080e903761bd40a786c1002e0974212840301fe0bdc12180fb043208a416c87c500fe0064066400d8002401412c400b80020ae40018005024a002400082590572001c0e282d5089e018451340078002021a002c00102f5000e000865904b10006000800b03220024000800b03de0b4c0188003001a003c0c5801f01320424391800504b6249c3a78905009e25ba002c0090002001c002800d05a6003c00581ef003e042400b8099115622c44518053026a0f144c8805105f20bea007c0090002002c0f78005001a0d6c22e8185055e10e4326840b00b6093c05f400b80022ddc00e800f0002002c684843d003e001c0188665004e00a4771811e805300240f8887713520f6401a8de10e35009e004800d0002002c684800f003a10f462f854f003e001c018866502c6)) (q (ReplayFast.packedGroup 3 0x4f2007c65d0006025445081870f89002e001800508d204940d38015026605940cb40058002003400282130022251c00786db0026056c001800900020034002894700220524007801304561b6c14c89d1002e258445d803f12f2081c2ad83d90eea1ddc3bc87910e961f0c3178625019217d42e5849709360f240828783003210fc0054019800600344d38e8705ea0992009c003001a0014182400f8002003414c800513a2005c12c89cb00b2071c4348f1d043e079c2dc800f020a0a9c148400f80020034002829913a209644e580591e3a071c00b821f03ce0112002c0030012003c00986d50022006411380071ffe) (q (ReplayFast.packedGroup 1 0x197400180051ffe001c004c1a700421014005400780060024003800f0376004404a87c5046217e403c81ab0592000c12881730442036413e4011800a) (ReplayFast.packedGroup 0 0x580010006001c12c80050011002e0068538800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472809 : (runProg 6 (evenMask 217) (s2472809,get4 s2472809 0) p2472809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h58 h74 h82 h94 h106 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472809 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1151,Z2061,Z2824⟩,⟨⟨(R u1 Z398 1),Z3963,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1426,(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨⟨(R Z646 u69 69),Z4035,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1595,(R Z2482 u128 128),Z3384⟩,⟨⟨(R u65 Z854 65),Z4117,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1863,Z2677,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1191,(R u106 (R u74 Z2161 74) 106),Z2868⟩,⟨⟨Z497,(R Z3981 u90 90),Z497,Z497⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2345,(R Z3236 u59 59)⟩,⟨⟨Z728,Z4054,Z728,Z728⟩,(R u94 Z1634 94),(R u82 Z2574 82),Z3452⟩,⟨⟨Z932,Z4141,Z932,Z932⟩,(R u101 Z1899 101),Z2693,Z3670⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3929,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1221,Z2229,(R Z2907 u128 128)⟩,⟨⟨Z541,(R Z3999 u90 90),Z541,Z541⟩,(R u94 (R Z1547 u90 90) 94),Z2385,Z3270⟩,⟨⟨Z770,Z4073,Z770,Z770⟩,(R Z1737 u42 42),Z2627,Z3524⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z4157,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,(R u37 (R u7 Z1971 7) 37),Z2764,Z3761⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3946,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2257,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u74 Z583 74),(R Z4018 u90 90),(R u74 Z583 74),(R u74 Z583 74)⟩,Z1568,Z2432,Z3319⟩,⟨⟨Z800,Z4097,Z800,Z800⟩,Z1824,Z2656,Z3577⟩,⟨(R Z1070 u69 69),Z2033,Z2792,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1167 71),(R u121 Z2102 121),Z2834⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3968,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1430,(R u101 Z2310 101),(R (R Z3182 u30 30) u61 61)⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4040,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,Z1603,(R Z2486 u128 128),Z3390⟩,⟨⟨(R u82 Z897 82),Z4121,(R u82 Z897 82),(R u82 Z897 82)⟩,Z1868,Z2681,Z3645⟩⟩,⟨⟨⟨Z155,Z3906,Z155,Z155⟩,Z1196,(R (R Z2193 u41 41) u59 59),Z2881⟩,⟨⟨Z509,Z3986,Z509,Z509⟩,(R u94 Z1476 94),(R u106 Z2366 106),Z3253⟩,⟨⟨(R u71 Z742 71),Z4059,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3467⟩,⟨⟨Z947,Z4145,Z947,Z947⟩,(R u37 Z1907 37),Z2700,Z3719⟩⟩,⟨⟨⟨Z267,Z3933,Z267,Z267⟩,Z1227,Z2233,(R Z2911 u128 128)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4004,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1553,Z2394,Z3274⟩,⟨⟨Z774,Z4077,Z774,Z774⟩,(R u106 Z1755 106),(R Z2644 u123 123),Z3534⟩,⟨⟨(R u82 Z997 82),Z4161,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u101 (R u71 Z1997 71) 101),Z2768,Z3776⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3950,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1368,(R u106 Z2261 106),Z3098⟩,⟨⟨(R u74 Z588 74),(R Z4022 u90 90),(R u74 Z588 74),(R u74 Z588 74)⟩,Z1577,Z2437,Z3329⟩,⟨⟨Z804,Z4102,Z804,Z804⟩,Z1836,Z2660,Z3591⟩,⟨Z1080,Z2049,Z2796,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1174 71),(R u106 Z2145 106),Z2843⟩,⟨⟨(R u65 Z430 65),Z3973,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1440,(R u101 Z2320 101),(R u94 Z3204 94)⟩,⟨⟨(R u94 (R u74 Z684 74) 94),Z4045,(R u94 (R u74 Z684 74) 94),(R u94 (R u74 Z684 74) 94)⟩,Z1626,(R u121 Z2523 121),Z3432⟩,⟨⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z4125,(R (R u82 (R Z915 u66 66) 82) u90 90),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,(R u37 (R Z1888 u5 5) 37),Z2685,Z3654⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,Z1200,Z2203,Z2885⟩,⟨⟨Z523,Z3991,Z523,Z523⟩,(R u94 Z1530 94),Z2371,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4063,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2613,Z3503⟩,⟨⟨Z958,Z4149,Z958,Z958⟩,(R u101 Z1932 101),(R u101 Z2729 101),Z3735⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3938,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1276 121),Z2243,(R u121 Z2942 121)⟩,⟨⟨(R Z571 u28 28),Z4010,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1558,Z2409,Z3279⟩,⟨⟨Z778,Z4087,Z778,Z778⟩,Z1787,Z2648,Z3564⟩,⟨⟨(R u82 Z1010 82),Z4165,(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z2022,Z2778,Z3791⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3955,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1373,(R u106 Z2265 106),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z602,(R Z4027 u90 90),Z602,Z602⟩,Z1584,Z2457,Z3335⟩,⟨⟨(R (R (R Z833 u18 18) u25 25) u49 49),Z4107,(R (R (R Z833 u18 18) u25 25) u49 49),(R (R (R Z833 u18 18) u25 25) u49 49)⟩,Z1842,Z2664,Z3614⟩,⟨(R u94 Z1104 94),Z2053,Z2803,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1184,(R u106 (R u74 Z2152 74) 106),Z2856⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z3977,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,(R Z1446 u90 90),Z2332,Z3231⟩,⟨⟨(R u7 Z707 7),Z4049,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1630 u30 30),Z2541,Z3437⟩,⟨⟨Z921,Z4129,Z921,Z921⟩,(R u101 Z1892 101),Z2689,Z3661⟩⟩,⟨⟨⟨Z184,Z3924,Z184,Z184⟩,Z1213,(R Z2221 u123 123),Z2892⟩,⟨⟨Z531,Z3995,Z531,Z531⟩,(R u94 Z1540 94),Z2375,Z3266⟩,⟨⟨Z762,Z4068,Z762,Z762⟩,Z1725,(R (R Z2618 u49 49) u59 59),Z3510⟩,⟨⟨Z969,Z4153,Z969,Z969⟩,(R u101 Z1937 101),Z2748,Z3757⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3942 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1282 u90 90),(R u106 Z2253 106),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u74 Z575 74),Z4014,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1563,Z2420,Z3283⟩,⟨⟨Z791,Z4093,Z791,Z791⟩,Z1813,Z2652,Z3570⟩,⟨Z1025,Z2028,Z2784,Z3806⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3959,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1391 u123 123),Z2269,(R u121 Z3137 121)⟩,⟨⟨Z618,(R Z4031 u90 90),Z618,Z618⟩,Z1589,Z2461,Z3353⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4111,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z1850,Z2670,Z3618⟩,⟨(R u7 Z1135 7),Z2057,Z2811,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1161 71),(R u121 (R u106 Z2093 106) 121),Z2829⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z3964,(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,Z1427,(R (R Z2299 u41 41) u61 61),(R u121 Z3149 121)⟩,⟨⟨(R Z647 u69 69),Z4037,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1597,Z2483,Z3385⟩,⟨⟨(R u65 Z856 65),Z4118,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1865,Z2678,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3903 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1193,(R (R u106 Z2164 106) u122 122),Z2871⟩,⟨⟨Z499,Z3982,Z499,Z499⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R u106 Z2356 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z736 71),Z4055,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1643 94),Z2579,Z3456⟩,⟨⟨Z935,Z4142,Z935,Z935⟩,(R u101 Z1901 101),Z2696,Z3689⟩⟩,⟨⟨⟨Z260,Z3930,Z260,Z260⟩,Z1224,Z2230,Z2908⟩,⟨⟨Z545,Z4000,Z545,Z545⟩,(R u94 (R Z1548 u90 90) 94),Z2388,Z3271⟩,⟨⟨Z771,Z4074,Z771,Z771⟩,(R u106 Z1749 106),Z2639,Z3527⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z4158,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,(R u37 (R u7 Z1973 7) 37),Z2765,Z3762⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3947,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2258,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u74 Z584 74),(R Z4019 u90 90),(R u74 Z584 74),(R u74 Z584 74)⟩,Z1569,Z2433,Z3321⟩,⟨⟨Z801,Z4098,Z801,Z801⟩,Z1825,Z2657,Z3578⟩,⟨(R Z1072 u69 69),Z2034,Z2793,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1169 71),(R u121 Z2106 121),Z2837⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3969,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1437,(R u101 Z2313 101),Z3192⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4042,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,Z1606,(R Z2487 u128 128),Z3401⟩,⟨⟨(R u82 Z903 82),Z4122,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1869,Z2682,Z3651⟩⟩,⟨⟨⟨Z156,Z3908,Z156,Z156⟩,Z1197,(R (R Z2194 u41 41) u59 59),Z2882⟩,⟨⟨Z512,Z3987,Z512,Z512⟩,Z1499,(R u106 Z2367 106),Z3257⟩,⟨⟨(R u71 Z745 71),Z4060,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3472⟩,⟨⟨Z948,Z4146,Z948,Z948⟩,(R u37 Z1908 37),(R u37 Z2703 37),Z3721⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3934,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1228,Z2240,(R u121 Z2939 121)⟩,⟨⟨(R Z568 u10 10),Z4005,(R Z568 u10 10),(R Z568 u10 10)⟩,Z1554,Z2401,Z3275⟩,⟨⟨Z775,Z4078,Z775,Z775⟩,(R Z1761 u66 66),(R Z2645 u123 123),Z3539⟩,⟨⟨(R u82 Z998 82),Z4162,(R u82 Z998 82),(R u82 Z998 82)⟩,(R u101 (R u71 Z1999 71) 101),Z2769,Z3784⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3952,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1369,(R u106 Z2262 106),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z589,(R Z4023 u90 90),Z589,Z589⟩,Z1579,Z2443,Z3331⟩,⟨⟨Z805,Z4103,Z805,Z805⟩,Z1837,Z2661,Z3596⟩,⟨(R (R Z1098 u18 18) u30 30),Z2050,Z2797,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3884,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u71 Z1175 71),(R u106 (R u74 Z2147 74) 106),Z2847⟩,⟨⟨(R u65 Z431 65),Z3974,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1441 u90 90),(R u101 Z2322 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z4046,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,(R (R Z1627 u28 28) u30 30),(R u121 Z2525 121),Z3433⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z4126,(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,(R u101 Z1889 101),Z2686,Z3656⟩⟩,⟨⟨⟨Z160,Z3919,Z160,Z160⟩,Z1201,(R Z2217 u123 123),Z2886⟩,⟨⟨Z525,Z3992,Z525,Z525⟩,(R u94 Z1534 94),(R u106 Z2372 106),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4064,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u49 49) u59 59),Z3506⟩,⟨⟨Z961,Z4150,Z961,Z961⟩,(R u101 Z1933 101),(R u101 Z2732 101),Z3739⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1277 121),(R u106 Z2250 106),(R u121 Z2943 121)⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4011,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,Z1559,Z2411,Z3280⟩,⟨⟨Z779,Z4088,Z779,Z779⟩,Z1788,Z2649,Z3566⟩,⟨⟨(R u82 Z1011 82),Z4166,(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z2023,Z2780,Z3792⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3956,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1378,Z2266,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z605,(R Z4028 u90 90),Z605,Z605⟩,Z1585,Z2458,Z3337⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4108,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z1843,Z2665,Z3615⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2054,Z2806,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1186,(R u106 Z2154 106),Z2857⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z3978,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,Z1447,Z2333,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u7 Z713 7),Z4050,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1631 u28 28),(R (R Z2564 u18 18) u49 49),Z3439⟩,⟨⟨Z922,Z4130,Z922,Z922⟩,(R u101 Z1895 101),Z2690,Z3663⟩⟩,⟨⟨⟨Z185,Z3926,Z185,Z185⟩,Z1215,(R Z2222 u123 123),Z2897⟩,⟨⟨Z535,Z3996,Z535,Z535⟩,(R u94 Z1541 94),Z2379,Z3267⟩,⟨⟨Z765,Z4069,Z765,Z765⟩,Z1728,(R Z2619 u59 59),Z3512⟩,⟨⟨Z970,Z4154,Z970,Z970⟩,(R u101 Z1939 101),Z2753,Z3758⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3943,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R (R (R Z1309 u10 10) u18 18) u25 25) u28 28) u30 30),Z2254,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u74 Z576 74),Z4015,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1564,Z2424,Z3284⟩,⟨⟨Z794,Z4094,Z794,Z794⟩,Z1814,Z2653,Z3572⟩,⟨Z1028,Z2029,Z2788,Z3816⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3960,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1392 u123 123),Z2274,(R u121 Z3138 121)⟩,⟨⟨(R Z621 u5 5),(R Z4032 u90 90),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1590,Z2462,Z3375⟩,⟨⟨(R u65 Z849 65),Z4112,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1854,Z2674,Z3619⟩,⟨(R u7 Z1139 7),Z2058,Z2813,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1163 71),(R u121 (R u106 Z2096 106) 121),Z2830⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3965,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1428,(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨⟨Z652,Z4038,Z652,Z652⟩,Z1598,(R Z2484 u128 128),Z3386⟩,⟨⟨(R u82 Z891 82),Z4119,(R u82 Z891 82),(R u82 Z891 82)⟩,Z1866,Z2679,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3904 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1194,Z2170,Z2873⟩,⟨⟨Z500,Z3983,Z500,Z500⟩,(R u94 Z1474 94),Z2358,Z3251⟩,⟨⟨(R u71 Z739 71),Z4057,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1644 94),(R u82 Z2580 82),Z3458⟩,⟨⟨Z940,Z4143,Z940,Z940⟩,(R u101 (R Z1904 u69 69) 101),Z2697,Z3691⟩⟩,⟨⟨⟨Z261,Z3931,Z261,Z261⟩,Z1225,Z2231,(R Z2909 u128 128)⟩,⟨⟨Z546,Z4001,Z546,Z546⟩,(R u94 (R Z1549 u90 90) 94),Z2389,Z3272⟩,⟨⟨Z772,Z4075,Z772,Z772⟩,Z1750,(R Z2641 u123 123),Z3528⟩,⟨⟨(R Z995 u28 28),Z4159,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 (R u7 Z1974 7) 37),Z2766,Z3763⟩⟩,⟨⟨⟨Z334,Z3948,Z334,Z334⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2259,Z3052⟩,⟨⟨(R u74 Z586 74),(R Z4020 u90 90),(R u74 Z586 74),(R u74 Z586 74)⟩,Z1571,Z2434,Z3322⟩,⟨⟨Z802,Z4099,Z802,Z802⟩,Z1827,Z2658,Z3579⟩,⟨Z1076,Z2035,Z2794,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3881,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1171 71),(R u121 Z2109 121),Z2839⟩,⟨⟨(R u65 Z424 65),Z3970,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1438,(R u101 Z2316 101),(R u94 Z3193 94)⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4043,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,Z1615,(R u121 Z2516 121),Z3410⟩,⟨⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z4123,(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,Z1870,Z2683,Z3652⟩⟩,⟨⟨⟨Z157,Z3910,Z157,Z157⟩,Z1198,(R Z2195 u59 59),Z2883⟩,⟨⟨Z519,Z3988,Z519,Z519⟩,(R u94 Z1528 94),(R u106 Z2368 106),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4061,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2601,Z3477⟩,⟨⟨Z952,Z4147,Z952,Z952⟩,(R u37 Z1910 37),(R u37 Z2716 37),Z3722⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3935,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1231,Z2241,(R u121 Z2940 121)⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4007,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,Z1556,Z2406,Z3277⟩,⟨⟨Z776,Z4079,Z776,Z776⟩,Z1765,(R Z2646 u123 123),Z3540⟩,⟨⟨(R u82 Z1000 82),Z4163,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u101 (R u71 Z2000 71) 101),Z2771,Z3787⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3953,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1370,(R u106 Z2263 106),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z597,(R Z4024 u90 90),Z597,Z597⟩,Z1580,Z2455,Z3333⟩,⟨⟨Z806,Z4104,Z806,Z806⟩,Z1839,Z2662,Z3610⟩,⟨(R Z1100 u30 30),Z2051,Z2799,Z3831⟩⟩⟩,⟨⟨⟨⟨Z88,Z3885,Z88,Z88⟩,Z1182,(R u106 Z2148 106),Z2850⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z3975,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,(R Z1443 u90 90),Z2325,Z3211⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z4047,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,(R (R Z1628 u28 28) u30 30),(R u121 Z2529 121),Z3434⟩,⟨⟨Z917,Z4127,Z917,Z917⟩,(R u101 Z1890 101),Z2687,Z3658⟩⟩,⟨⟨⟨Z161,Z3920,Z161,Z161⟩,Z1202,(R Z2219 u123 123),Z2888⟩,⟨⟨Z526,Z3993,Z526,Z526⟩,(R u94 Z1535 94),(R u106 Z2373 106),(R Z3263 u123 123)⟩,⟨⟨Z758,Z4066,Z758,Z758⟩,Z1712,(R (R Z2616 u49 49) u59 59),Z3508⟩,⟨⟨Z964,Z4151,Z964,Z964⟩,(R u101 Z1934 101),(R u101 Z2738 101),Z3753⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3940,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1279 121),(R u106 Z2251 106),(R u121 Z2944 121)⟩,⟨⟨(R u74 Z573 74),Z4012,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1560,Z2414,Z3281⟩,⟨⟨Z788,Z4090,Z788,Z788⟩,Z1791,Z2650,Z3568⟩,⟨⟨Z1021,Z4167,Z1021,Z1021⟩,Z2025,Z2781,Z3793⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3957,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1389 u123 123),Z2267,(R u121 Z3132 121)⟩,⟨⟨Z609,(R Z4029 u90 90),Z609,Z609⟩,Z1586,Z2459,Z3339⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4109,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z1845,Z2666,Z3616⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2055,Z2807,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1187,(R u106 (R u74 Z2156 74) 106),Z2858⟩,⟨⟨Z493,Z3979,Z493,Z493⟩,(R (R Z1468 u25 25) u30 30),Z2343,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u7 Z716 7),Z4052,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1632 u28 28) u30 30),Z2568,Z3445⟩,⟨⟨Z924,Z4131,Z924,Z924⟩,(R u101 Z1896 101),Z2691,Z3665⟩⟩,⟨⟨⟨Z186,Z3927,Z186,Z186⟩,Z1217,Z2223,Z2898⟩,⟨⟨Z538,Z3997,Z538,Z538⟩,(R u94 Z1542 94),Z2382,Z3268⟩,⟨⟨Z768,Z4071,Z768,Z768⟩,(R Z1733 u42 42),Z2623,Z3514⟩,⟨⟨Z977,Z4155,Z977,Z977⟩,Z1957,Z2754,Z3759⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3944,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1341,Z2255,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z578,Z4016,Z578,Z578⟩,Z1565,Z2427,Z3317⟩,⟨⟨Z797,Z4095,Z797,Z797⟩,Z1817,Z2654,Z3574⟩,⟨Z1032,Z2030,Z2790,Z3823⟩⟩,⟨⟨⟨Z386,Z3961,Z386,Z386⟩,(R Z1393 u123 123),Z2276,(R u121 Z3142 121)⟩,⟨⟨Z638,(R Z4033 u90 90),Z638,Z638⟩,Z1592,Z2463,Z3380⟩,⟨⟨(R u65 Z851 65),Z4113,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1860,Z2675,Z3620⟩,⟨(R u7 Z1141 7),Z2059,Z2815,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1165 71),(R u121 (R u106 Z2100 106) 121),Z2833⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3967,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1429,(R u101 Z2307 101),Z3158⟩,⟨⟨Z654,Z4039,Z654,Z654⟩,Z1600,(R Z2485 u128 128),Z3388⟩,⟨⟨(R u82 Z894 82),Z4120,(R u82 Z894 82),(R u82 Z894 82)⟩,Z1867,Z2680,Z3644⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,Z1195,(R (R Z2191 u41 41) u59 59),Z2880⟩,⟨⟨Z503,Z3984,Z503,Z503⟩,(R u94 Z1475 94),(R u106 Z2361 106),Z3252⟩,⟨⟨(R u71 Z740 71),Z4058,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1657 u128 128),(R u82 Z2583 82),Z3463⟩,⟨⟨Z945,Z4144,Z945,Z945⟩,Z1905,Z2698,Z3716⟩⟩,⟨⟨⟨Z264,Z3932,Z264,Z264⟩,Z1226,Z2232,(R Z2910 u128 128)⟩,⟨⟨Z555,Z4002,Z555,Z555⟩,(R u94 (R Z1552 u90 90) 94),Z2392,Z3273⟩,⟨⟨Z773,Z4076,Z773,Z773⟩,(R u106 Z1752 106),(R Z2642 u123 123),Z3531⟩,⟨⟨(R (R Z996 u18 18) u28 28),Z4160,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,(R u101 (R u71 Z1988 71) 101),Z2767,Z3764⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3949,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2260 106),(R (R Z3077 u28 28) u59 59)⟩,⟨⟨(R u74 Z587 74),(R Z4021 u90 90),(R u74 Z587 74),(R u74 Z587 74)⟩,Z1572,Z2435,Z3328⟩,⟨⟨Z803,Z4100,Z803,Z803⟩,Z1831,Z2659,Z3589⟩,⟨Z1079,Z2048,Z2795,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1172 71),(R u106 Z2144 106),Z2841⟩,⟨⟨(R u65 Z427 65),Z3972,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1439,(R u101 Z2317 101),(R u94 Z3194 94)⟩,⟨⟨(R u94 Z681 94),Z4044,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1616,(R u121 Z2519 121),Z3427⟩,⟨⟨(R (R u82 (R Z914 u66 66) 82) u90 90),Z4124,(R (R u82 (R Z914 u66 66) 82) u90 90),(R (R u82 (R Z914 u66 66) 82) u90 90)⟩,(R u37 Z1875 37),Z2684,Z3653⟩⟩,⟨⟨⟨Z158,Z3914,Z158,Z158⟩,Z1199,Z2201,Z2884⟩,⟨⟨Z522,Z3989,Z522,Z522⟩,(R u94 Z1529 94),Z2369,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4062,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2604,Z3501⟩,⟨⟨Z954,Z4148,Z954,Z954⟩,(R u37 Z1912 37),(R (R Z2722 u49 49) u61 61),Z3724⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3936,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u121 Z1274 121),Z2242,(R u121 Z2941 121)⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4009,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,Z1557,Z2408,Z3278⟩,⟨⟨Z777,Z4080,Z777,Z777⟩,Z1773,Z2647,Z3563⟩,⟨⟨Z1003,Z4164,Z1003,Z1003⟩,Z2011,Z2772,Z3789⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3954,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1372,(R u106 Z2264 106),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z599,(R Z4026 u90 90),Z599,Z599⟩,Z1583,Z2456,Z3334⟩,⟨⟨(R u1 Z823 1),Z4106,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1841,Z2663,Z3613⟩,⟨(R (R Z1102 u18 18) u30 30),Z2052,Z2802,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1183,(R u106 (R u74 Z2150 74) 106),Z2855⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z3976,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,(R Z1444 u90 90),Z2329,Z3221⟩,⟨⟨Z705,Z4048,Z705,Z705⟩,(R (R Z1629 u28 28) u30 30),Z2537,Z3436⟩,⟨⟨Z919,Z4128,Z919,Z919⟩,(R u101 Z1891 101),Z2688,Z3660⟩⟩,⟨⟨⟨Z162,Z3923,Z162,Z162⟩,Z1212,(R Z2220 u123 123),Z2891⟩,⟨⟨Z529,Z3994,Z529,Z529⟩,(R u94 Z1536 94),(R u106 Z2374 106),Z3265⟩,⟨⟨Z759,Z4067,Z759,Z759⟩,Z1724,(R Z2617 u49 49),Z3509⟩,⟨⟨Z966,Z4152,Z966,Z966⟩,(R u101 Z1936 101),(R u101 Z2742 101),Z3756⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3941,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1280 121),(R u106 Z2252 106),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u74 Z574 74),Z4013,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1562,Z2418,Z3282⟩,⟨⟨Z790,Z4092,Z790,Z790⟩,Z1799,Z2651,Z3569⟩,⟨Z1023,Z2026,Z2783,Z3805⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3958,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1390 u123 123),Z2268,(R u121 Z3136 121)⟩,⟨⟨Z612,(R Z4030 u90 90),Z612,Z612⟩,Z1588,Z2460,Z3341⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4110,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z1847,Z2667,Z3617⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2056,Z2808,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1189,(R u106 (R u74 Z2158 74) 106),Z2859⟩,⟨⟨Z496,Z3980,Z496,Z496⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2344,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u7 Z719 7),Z4053,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u94 Z1633 94),Z2570,Z3446⟩,⟨⟨Z926,Z4140,Z926,Z926⟩,(R u101 Z1898 101),Z2692,Z3668⟩⟩,⟨⟨⟨Z187,Z3928,Z187,Z187⟩,Z1219,Z2228,(R Z2906 u128 128)⟩,⟨⟨Z540,Z3998,Z540,Z540⟩,(R u94 Z1546 94),Z2383,Z3269⟩,⟨⟨Z769,Z4072,Z769,Z769⟩,(R Z1734 u42 42),Z2626,Z3515⟩,⟨⟨Z980,Z4156,Z980,Z980⟩,(R u37 (R u7 Z1962 7) 37),Z2757,Z3760⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3945,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1358,Z2256,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z581,(R Z4017 u90 90),Z581,Z581⟩,Z1566,Z2430,Z3318⟩,⟨⟨Z799,Z4096,Z799,Z799⟩,Z1818,Z2655,Z3575⟩,⟨(R Z1046 u5 5),Z2031,Z2791,Z3824⟩⟩,⟨⟨⟨Z387,(R Z3962 u90 90),Z387,Z387⟩,Z1425,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨Z644,Z4034,Z644,Z644⟩,Z1594,Z2472,Z3382⟩,⟨⟨(R u65 Z853 65),Z4116,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1861,Z2676,Z3632⟩,⟨(R u7 Z1148 7),Z2060,Z2817,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472809 ok2472809)
