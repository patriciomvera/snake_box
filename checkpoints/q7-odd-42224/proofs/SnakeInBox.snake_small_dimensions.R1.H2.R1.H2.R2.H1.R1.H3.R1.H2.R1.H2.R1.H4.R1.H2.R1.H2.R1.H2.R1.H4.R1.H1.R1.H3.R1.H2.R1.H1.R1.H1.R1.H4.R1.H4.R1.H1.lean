import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2186721 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4228309015) (lf 53332690001951) (lf 10200743943)) (node (lf 117110136316053) (lf 12819292335) (lf 1941613) (lf 100066832859176)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 140203706269886) (lf 17047175226)) (node (lf 32438613270563) (lf 66526426882121) (lf 3408201) (lf 32438613270563))) (node (node (lf 1122313) (lf 8120508441) (lf 1892515) (lf 14362001415)) (node (lf 963870386419851398) (lf 1548449) (lf 1080994218401956012) (lf 102266124582956)) (node (lf 1335331) (lf 1958095) (lf 3195139) (lf 14227767375)) (node (lf 6936768500368374268044) (lf 136903762043081) (lf 3490135) (lf 6936768500368374268044))) (node (node (lf 112161729937549) (lf 33539064504349) (lf 7584161895) (lf 100065759117336)) (node (lf 119857371906203) (lf 1630279) (lf 16175194289) (lf 12080242740)) (node (lf 99517145063587) (lf 102157552558725185994768402) (lf 3244303) (lf 126458065109076)) (node (lf 62125695672361) (lf 6376087635) (lf 3506533) (lf 62125695672361))) (node (node (lf 5436088337) (lf 12685058221) (lf 62129453998121) (lf 98966515908636)) (node (lf 6936696433977169445004) (lf 8560226109437932765320) (lf 2039929) (lf 117659958689846)) (node (lf 127005875298467) (lf 103367511432038939215151126) (lf 3506485) (lf 131956831289446)) (node (lf 3691421747) (lf 51132995575837) (lf 3408249) (lf 3691421747)))) (node (node (node (lf 4630585349) (lf 12752183446) (lf 140202699579551) (lf 11275395112)) (node (lf 116560313385109) (lf 17114325151) (lf 68726792478765) (lf 11274936360)) (node (lf 53328528777241) (lf 14832738501) (lf 2089209) (lf 16912449603)) (node (lf 102815948431523) (lf 53332287332377) (lf 3195211) (lf 102815948431523))) (node (node (lf 92919001391241) (lf 94902964506261946789871642) (lf 7315431461) (lf 16107044871)) (node (lf 119307280507017) (lf 581699) (lf 9372026984762366017742) (lf 116559775957036)) (node (lf 11476983971) (lf 62128917192777) (lf 3350935) (lf 15034081376)) (node (lf 7449485359) (lf 123709622493337) (lf 3277151) (lf 7449485359))) (node (node (lf 9961593105864873607174) (lf 68723570860061) (lf 66528037642343) (lf 10201194520)) (node (lf 18143888236557) (lf 127008023060679) (lf 974931) (lf 123157382692916)) (node (lf 1368103) (lf 48933972254741) (lf 3227927) (lf 17047388244)) (node (lf 11879702701) (lf 14832853147) (lf 3359083) (lf 11879702701))) (node (node (lf 14026940553) (lf 16980091037) (lf 136904835915977) (lf 10469629980)) (node (lf 1302559) (lf 647245) (lf 16712007896) (lf 136351656640566)) (node (lf 1384489) (lf 122060287959238) (lf 3359035) (lf 136355548954736)) (node (lf 3557187605) (lf 123709890863261) (lf 3506553) (lf 3557187605)))) (node (node (node (lf 73735) (lf 3691421721) (lf 12986944728738600517664) (lf 12080701492)) (node (lf 47832447049751) (lf 140200551866527) (lf 68727060930605) (lf 123156577386536)) (node (lf 10805829785) (lf 15906480269) (lf 16980517089) (lf 116561655005256)) (node (lf 1053944579064430763) (lf 53332287234073) (lf 3342673) (lf 1053944579064430763))) (node (node (lf 900803498022609030) (lf 94905178115550791936065562) (lf 1603340847951675428) (lf 16912449543)) (node (lf 972865490711134344) (lf 5704851525) (lf 62129856946257) (lf 131952938975276)) (node (lf 3557072931) (lf 123709085524113) (lf 3522821) (lf 16643981391)) (node (lf 11745452199) (lf 136904298930377) (lf 3408225) (lf 11745452199))) (node (node (lf 1302663) (lf 11658617006051033448476) (lf 66527500754985) (lf 123155503644696)) (node (lf 121506840682651) (lf 1646665) (lf 679987) (lf 138550545711156)) (node (lf 88859811084653856798556166) (lf 12544200348022960848916) (lf 3522845) (lf 136353804124246)) (node (lf 97318390276241) (lf 68725987057755) (lf 3441009) (lf 97318390276241))) (node (node (lf 46731190509587) (lf 139100905906333) (lf 132506789159081) (lf 123155772080156)) (node (lf 10805829783) (lf 1695949) (lf 2072701) (lf 13893058618)) (node (lf 97318121824393) (lf 1777753) (lf 3547567) (lf 17047683192)) (node (lf 11363464594523139899412) (lf 8265136760400524181660) (lf 3375485) (lf 11363464594523139899412)))) (node (node (node (lf 1122439) (lf 8120623129) (lf 15101321437) (lf 1105999)) (node (lf 118209782161559) (lf 1564861) (lf 68726792233005) (lf 138549740404776)) (node (lf 10805813393) (lf 909391) (lf 2040033) (lf 131954818023496)) (node (lf 26941055131685) (lf 119311441764553) (lf 3424597) (lf 26941055131685))) (node (node (lf 42334217805837) (lf 855787295844155546) (lf 13208400238713586106406) (lf 85772107743256)) (node (lf 32437539397651) (lf 97926090784102505085681668) (lf 13577312605488510992464) (lf 100067638165556)) (node (lf 3557138469) (lf 6107603027) (lf 3227913) (lf 2080847)) (node (lf 16040452263) (lf 9150593986187843240136) (lf 3375461) (lf 16040452263))) (node (node (lf 1187857) (lf 16980091067) (lf 8121032777) (lf 138548666662936)) (node (lf 88521223348365) (lf 99135754527527676485877768) (lf 8121147447) (lf 109963377180726)) (node (lf 100617059377319) (lf 120960776315028) (lf 3178801) (lf 131956428636256)) (node (lf 11879653521) (lf 53332555767837) (lf 3424627) (lf 11879653521))) (node (node (lf 46731190509573) (lf 12819325111) (lf 7449976939) (lf 138548935098396)) (node (lf 14966579355) (lf 1925327) (lf 14020088513050138345532) (lf 126456320278586)) (node (lf 1044931881915957384) (lf 48934106603545) (lf 3162439) (lf 1044931881915957384)) (node (lf 12148048020) (lf 9298167940976408625308) (lf 3473789) (lf 12148048020))))) (node (node (node (node (lf 1335431) (lf 93696104730988573316399126) (lf 12913148743045081579550) (lf 10201653272)) (node (lf 117110136348821) (lf 12819292319) (lf 68727060930667) (lf 102265856147496)) (node (lf 1318945) (lf 100344827939109294114897932) (lf 17114833145) (lf 14362001475)) (node (lf 58827831877675) (lf 48934106505241) (lf 3424585) (lf 58827831877675))) (node (node (lf 40133852209157) (lf 1405152774043533336) (lf 1925283) (lf 14362402902)) (node (lf 1253401) (lf 1450145) (lf 1957999) (lf 11543273516)) (node (lf 11208532131) (lf 1712209) (lf 3227907) (lf 14228774996)) (node (lf 8707709976289488486564) (lf 119311441666201) (lf 3490139) (lf 8707709976289488486564))) (node (node (lf 647185) (lf 68723570860085) (lf 8121032807) (lf 102264782405656)) (node (lf 119859250970779) (lf 56630687899719) (lf 16175177961) (lf 13893009460)) (node (lf 99517413499043) (lf 1744981) (lf 3260687) (lf 131955623329876)) (node (lf 62125695672337) (lf 6107586587) (lf 3539301) (lf 62125695672337))) (node (node (lf 9731940489) (lf 12685058205) (lf 66527500509225) (lf 100066027552796)) (node (lf 8117414157133615939732) (lf 8560262138234951729288) (lf 8121147497) (lf 123157516910646)) (node (lf 127005875364007) (lf 103367511405016791359471638) (lf 3522869) (lf 136354877866086)) (node (lf 3959857203) (lf 68725718556701) (lf 3424633) (lf 3959857203)))) (node (node (node (lf 1409392645) (lf 12282282134) (lf 9371954918371161129118) (lf 11543085063)) (node (lf 116560313417877) (lf 105015911309487) (lf 8389533805) (lf 13892911144)) (node (lf 53328528777233) (lf 13758931085) (lf 2089201) (lf 2080835)) (node (lf 129205167038635) (lf 66526426865737) (lf 3244363) (lf 129205167038635))) (node (node (lf 110511187435657) (lf 94905178124558541550665770) (lf 195720318353476) (lf 16107233392)) (node (lf 720660063086346376) (lf 680003) (lf 8855513644349823500462) (lf 117659287601196)) (node (lf 1368227) (lf 62128917192721) (lf 3416479) (lf 15436734566)) (node (lf 7449468967) (lf 136903762026697) (lf 3293535) (lf 7449468967))) (node (node (lf 1187975) (lf 68723570810925) (lf 62129454243913) (lf 13892780056)) (node (lf 85837127663781805736280084) (lf 963883583378350214) (lf 974899) (lf 126455917625396)) (node (lf 56628540137507) (lf 12544200349672429731908) (lf 3277079) (lf 123159664394326)) (node (lf 11879702697) (lf 14967070875) (lf 3285391) (lf 11879702697))) (node (node (lf 7674638256168252833928) (lf 103915996946589) (lf 136904835915945) (lf 13892812828)) (node (lf 2214846487) (lf 745551) (lf 8389615723) (lf 138550679928886)) (node (lf 26940786647049) (lf 999917878962077846) (lf 3440955) (lf 138554572243056)) (node (lf 4094074917) (lf 121510330736797) (lf 3539321) (lf 4094074917)))) (node (node (node (lf 188423) (lf 8120623157) (lf 12986944728738600452128) (lf 12214919222)) (node (lf 84023517438318590189256710) (lf 140200551833775) (lf 8389501005) (lf 126455112319016)) (node (lf 88521223381137) (lf 663631) (lf 2072817) (lf 117661166649416)) (node (lf 1053944578930204834) (lf 66526963769369) (lf 3342675) (lf 1053944578930204834))) (node (node (lf 1155085) (lf 855787295844155546) (lf 1892455) (lf 16912539772)) (node (lf 972865490711117960) (lf 4899512325) (lf 62129856913489) (lf 136350985551916)) (node (lf 3020234789) (lf 132505178546321) (lf 3547567) (lf 16644694136)) (node (lf 12819226795) (lf 123709622395033) (lf 3440993) (lf 12819226795))) (node (node (lf 1433735) (lf 12685107381) (lf 8121098345) (lf 126454038577176)) (node (lf 121506572230805) (lf 57729796874309) (lf 1666398940255895602) (lf 17047126068)) (node (lf 96218610196643) (lf 12544200349672429617172) (lf 3162407) (lf 138552827412566)) (node (lf 132503030833321) (lf 68725718605909) (lf 3457393) (lf 132503030833321))) (node (node (lf 15944596496389) (lf 1564735) (lf 136904835670185) (lf 126454307012636)) (node (lf 12819112095) (lf 1794253) (lf 1711436586065690716) (lf 116560715481146)) (node (lf 792726454291169416) (lf 53332287348821) (lf 3178821) (lf 17047715964)) (node (lf 103366241058964) (lf 9298167940976811344028) (lf 3391869) (lf 103366241058964)))) (node (node (node (lf 1237127) (lf 3557105689) (lf 15101305049) (lf 1695879)) (node (lf 118209782210711) (lf 1564849) (lf 139104127639725) (lf 17047027752)) (node (lf 15100813469) (lf 1712335) (lf 1974497) (lf 136352864600136)) (node (lf 33538393350181) (lf 136903762043093) (lf 3473749) (lf 33538393350181))) (node (node (lf 9887797112474236461060) (lf 103366643761306) (lf 128108608413863) (lf 92369177608216)) (node (lf 50031738724379) (lf 117111747322053) (lf 13577312605488510992432) (lf 102266661453876)) (node (lf 3020201989) (lf 5704933395) (lf 3178765) (lf 2080975)) (node (lf 16040583343) (lf 6376104027) (lf 3391845) (lf 16040583343))) (node (node (lf 3288473613) (lf 103916399665325) (lf 8121032745) (lf 17046896664)) (node (lf 121506840682645) (lf 110514274869385) (lf 7986798679) (lf 12214460470)) (node (lf 127005338443943) (lf 118761551593620) (lf 3326257) (lf 136354475212896)) (node (lf 16174686377) (lf 68725987057741) (lf 3539315) (lf 16174686377))) (node (node (lf 46732801187861) (lf 12819325103) (lf 13355992209000642732074) (lf 17046929436)) (node (lf 12819095703) (lf 1925339) (lf 1711436585126035516) (lf 131953878499386)) (node (lf 1044931881915941000) (lf 53332287348809) (lf 3211591) (lf 1044931881915941000)) (node (lf 103366241058964) (lf 1826911) (lf 3506557) (lf 103366241058964))))) (node (node (node (node (lf 1327238) (lf 104465886920854) (lf 123710025195735) (lf 10470088732)) (node (lf 98966516727957) (lf 17114325175) (lf 8389501035) (lf 11274838056)) (node (lf 18144022470681) (lf 14027432133) (lf 2089213) (lf 16107044931)) (node (lf 96218878664867) (lf 53332287332425) (lf 3490121) (lf 96218878664867))) (node (node (lf 79790579942186610048679940) (lf 1531963) (lf 7315726405) (lf 15033491552)) (node (lf 1677893641) (lf 104466222547104) (lf 62129856929895) (lf 109962706092076)) (node (lf 11476967587) (lf 53331750395977) (lf 3252619) (lf 14362001487)) (node (lf 8707709976289488486540) (lf 136903762043033) (lf 3211615) (lf 8707709976289488486540))) (node (node (lf 647199) (lf 33539064438813) (lf 7047274569) (lf 10201096216)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 16175177937) (lf 116560312827956)) (node (lf 99517413531813) (lf 48933972369477) (lf 3293455) (lf 136353669906516)) (node (lf 11215841098488869093392) (lf 104576584825608357357961242) (lf 3359079) (lf 11215841098488869093392))) (node (node (lf 10805715081) (lf 16980091061) (lf 132506789404873) (lf 102265050841116)) (node (lf 8117414157133615939724) (lf 8560262142083443769480) (lf 8121032793) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 103367511432038939215052822) (lf 3359031) (lf 138553901154406)) (node (lf 3959873587) (lf 123709890977949) (lf 3449251) (lf 3959873587)))) (node (node (node (lf 4630814725) (lf 104465886920854) (lf 1843297) (lf 11543830572)) (node (lf 1237015) (lf 140200551866551) (lf 7584194637) (lf 116559507521576)) (node (lf 88521357631641) (lf 15906611405) (lf 2089185) (lf 13422420040)) (node (lf 129205167055019) (lf 66526426865689) (lf 3342667) (lf 129205167055019))) (node (node (lf 110512261177481) (lf 94905178124558541550665754) (lf 195720318353444) (lf 16643981319)) (node (lf 972865490711134356) (lf 1613893) (lf 9372026984762365821102) (lf 123156845821996)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 3449251) (lf 16107044943)) (node (lf 11879702699) (lf 119311307448473) (lf 3318163) (lf 11879702699))) (node (node (lf 1302673) (lf 68723570810909) (lf 62129454243881) (lf 116558433779736)) (node (lf 85837127663780156267462668) (lf 1035941177416278150) (lf 1007699) (lf 131953475846196)) (node (lf 56628540203047) (lf 12544200349672429731860) (lf 3408153) (lf 126458199326806)) (node (lf 132503030849705) (lf 1810525) (lf 3375473) (lf 132503030849705))) (node (node (lf 1220629) (lf 139100905971885) (lf 128108608430249) (lf 116558702215196)) (node (lf 6375596055) (lf 876623) (lf 8389615707) (lf 17047142454)) (node (lf 92919941079177) (lf 122060287959190) (lf 3326269) (lf 17047617648)) (node (lf 3557072917) (lf 139103053717661) (lf 3187075) (lf 3557072917)))) (node (node (node (lf 319495) (lf 3691323417) (lf 12986944728738332016672) (lf 12483354682)) (node (lf 100615985504407) (lf 140200551833759) (lf 8389500973) (lf 131952670539816)) (node (lf 10805813401) (lf 647239) (lf 2072801) (lf 123158724870216)) (node (lf 1053944579064422562) (lf 66526426767385) (lf 3375445) (lf 1053944579064422562))) (node (node (lf 24740957921293) (lf 104466222637226) (lf 13208400242012188368966) (lf 2080775)) (node (lf 1269787) (lf 5704884293) (lf 62129856913457) (lf 138550008840236)) (node (lf 3557105701) (lf 8855446076609906966728) (lf 3178761) (lf 16912449615)) (node (lf 16040452267) (lf 136904298930329) (lf 3490145) (lf 16040452267))) (node (node (lf 1433759) (lf 12685107373) (lf 7584161865) (lf 131951596797976)) (node (lf 121506572230797) (lf 99135754527527676485877828) (lf 8121147495) (lf 102266795671606)) (node (lf 100616656707747) (lf 120960776315076) (lf 3309863) (lf 17047404630)) (node (lf 11879686289) (lf 53332555767885) (lf 3482023) (lf 11879686289))) (node (node (lf 46731190542357) (lf 34638576148527) (lf 1117024664621465800) (lf 131951865233436)) (node (lf 10671579287) (lf 1925325) (lf 1711436586065690684) (lf 117660227125306)) (node (lf 1044931881915957412) (lf 48934106603593) (lf 3195205) (lf 1044931881915957412)) (node (lf 12617949348) (lf 9298167940976811278492) (lf 3416479) (lf 12617949348)))) (node (node (node (lf 1368199) (lf 8120606761) (lf 15101305041) (lf 14227767303)) (node (lf 819742003801809030) (lf 1564833) (lf 139104127393965) (lf 98967589650476)) (node (lf 10805780625) (lf 1695943) (lf 1144052860462170336) (lf 138551887888456)) (node (lf 90673421238059478307651596) (lf 119311441764505) (lf 3490133) (lf 90673421238059478307651596))) (node (node (lf 95118293082253) (lf 1548349) (lf 1071984270166769830) (lf 94568200896536)) (node (lf 102815008792731) (lf 13691846853) (lf 13577312605488242360368) (lf 12080144436)) (node (lf 3557072901) (lf 6107619411) (lf 3162383) (lf 117661971955796)) (node (lf 8781505959783715651750) (lf 6241869907) (lf 3424613) (lf 8781505959783715651750))) (node (node (lf 3288473609) (lf 103916399665309) (lf 66528037642313) (lf 92369446043676)) (node (lf 121506572181645) (lf 8560262142083443769540) (lf 7986798647) (lf 13893025846)) (node (lf 127005875314855) (lf 120960574849172) (lf 3424565) (lf 138553498501216)) (node (lf 132503030800529) (lf 53332555702301) (lf 3252619) (lf 132503030800529))) (node (node (lf 99516339658901) (lf 12819325087) (lf 1941739) (lf 94569274638376)) (node (lf 14966579351) (lf 128657491869900) (lf 139104060407996) (lf 136351925076026)) (node (lf 1400875) (lf 66526963769431) (lf 3260743) (lf 1400875)) (node (lf 1499191) (lf 53332690034775) (lf 3539325) (lf 1499191))))) (node (node (node (node (lf 2483101701) (lf 12752183462) (lf 140202699612375) (lf 11274616839)) (node (lf 116558702772373) (lf 17114325167) (lf 7315742765) (lf 109962437656616)) (node (lf 53328528793629) (lf 14832771277) (lf 17114800353) (lf 16643981379)) (node (lf 102816082665643) (lf 66526963769429) (lf 3162443) (lf 102816082665643))) (node (node (lf 79791760605864921497911300) (lf 34638576050203) (lf 7046996005) (lf 15436144742)) (node (lf 84628054144109948558278664) (lf 565315) (lf 62129856897071) (lf 13892943916)) (node (lf 1351843) (lf 62128917192781) (lf 3326211) (lf 14362992726)) (node (lf 8707709976289488437388) (lf 123709622493385) (lf 3244383) (lf 8707709976289488437388))) (node (node (lf 647215) (lf 68723570860077) (lf 7047274537) (lf 109961363914776)) (node (lf 18143888236565) (lf 98531217785703672605851654) (lf 1007735) (lf 117659824472116)) (node (lf 94569275629730) (lf 46734814781461) (lf 3326223) (lf 138552693194836)) (node (lf 97318524526761) (lf 14967087323) (lf 3408231) (lf 97318524526761))) (node (node (lf 11879456905) (lf 12684992669) (lf 132506789404841) (lf 109961632350236)) (node (lf 8117414157133615890572) (lf 8560262142083443753096) (lf 1693419988264484952) (lf 131953610063926)) (node (lf 8486322024707295297670) (lf 119311441649815) (lf 3277113) (lf 17047535718)) (node (lf 1482805) (lf 139103053766869) (lf 3473785) (lf 1482805)))) (node (node (node (lf 78582687194285503361908741) (lf 3691421737) (lf 12986944728738600517712) (lf 12080021511)) (node (lf 47830433718291) (lf 140200551866543) (lf 7584194605) (lf 117659019165736)) (node (lf 10805829789) (lf 14832738445) (lf 2072825) (lf 13893173320)) (node (lf 1053937981860438178) (lf 66526963769417) (lf 3457357) (lf 1053937981860438178))) (node (node (lf 110512261243017) (lf 94905178124558541550600218) (lf 195720049623076) (lf 16644104312)) (node (lf 972861642219094152) (lf 5167980613) (lf 1974385) (lf 126455380754476)) (node (lf 3020202019) (lf 132506252353737) (lf 3514795) (lf 16107823216)) (node (lf 16040468655) (lf 136903762026649) (lf 3375457) (lf 16040468655))) (node (node (lf 1433745) (lf 68723570745373) (lf 66527500755017) (lf 117657945423896)) (node (lf 85837127663781805736230924) (lf 1035945575865442438) (lf 1007667) (lf 136351522422836)) (node (lf 88858040197222780681601030) (lf 12544182333624451366932) (lf 3522841) (lf 131955757547606)) (node (lf 11879686313) (lf 53332555817045) (lf 3408241) (lf 11879686313))) (node (node (lf 15944596496403) (lf 139100905971869) (lf 136905372803241) (lf 117658213859356)) (node (lf 6375858207) (lf 12175328519692063703106) (lf 8389615675) (lf 109963645616186)) (node (lf 128104447402149) (lf 118761685827734) (lf 3350935) (lf 138555109113976)) (node (lf 33538661720085) (lf 9298167940976811344076) (lf 3219847) (lf 33538661720085)))) (node (node (node (lf 581639) (lf 8120623145) (lf 12986944727638820388896) (lf 13422878792)) (node (lf 118208171548823) (lf 9371806279240076607646) (lf 7315497005) (lf 136350717116456)) (node (lf 123705863938201) (lf 778319) (lf 2040049) (lf 126457259802696)) (node (lf 1417261) (lf 123709622509781) (lf 3391829) (lf 1417261))) (node (node (lf 24740957888517) (lf 104466222637210) (lf 13208400242012188368934) (lf 2080903)) (node (lf 32437673631771) (lf 5704818693) (lf 62129722695761) (lf 17047060524)) (node (lf 2751766533) (lf 5839167571) (lf 3211529) (lf 16913129596)) (node (lf 12819226791) (lf 136903761928345) (lf 3514795) (lf 12819226791))) (node (node (lf 927837191354318982) (lf 12685107357) (lf 7584161833) (lf 136349643374616)) (node (lf 121508719730843) (lf 99135754527523827993837576) (lf 8121147479) (lf 12214362166)) (node (lf 127004935774371) (lf 990910679573102740) (lf 3522861) (lf 126458870415456)) (node (lf 16174686381) (lf 68725987057749) (lf 3359091) (lf 16174686381))) (node (node (lf 46732801155093) (lf 34638576148511) (lf 1117024664621465768) (lf 136349911810076)) (node (lf 12819095707) (lf 1794255) (lf 1711436586065559612) (lf 123157785346106)) (node (lf 1044928033423917192) (lf 66526426882133) (lf 3227973) (lf 1044928033423917192)) (node (lf 12617949332) (lf 9298154428528259072156) (lf 3441021) (lf 12617949332)))) (node (node (node (lf 1630343) (lf 8120606745) (lf 1925351) (lf 14228185172)) (node (lf 963857191877664902) (lf 12685025441) (lf 1135039063399416012) (lf 100067101294636)) (node (lf 15100813465) (lf 1827023) (lf 3162371) (lf 17047289928)) (node (lf 90673421238059478307602444) (lf 123709622509721) (lf 3359063) (lf 90673421238059478307602444))) (node (node (lf 112711552966797) (lf 33539064504365) (lf 1908841) (lf 98966247473176)) (node (lf 120409073885339) (lf 14228750533) (lf 13577312604388730732592) (lf 109963242962996)) (node (lf 95119098552483) (lf 5839151123) (lf 3211535) (lf 123159530176596)) (node (lf 1450033) (lf 6241869851) (lf 3457381) (lf 1450033))) (node (node (lf 5435957257) (lf 103916399599773) (lf 66528037642281) (lf 94568469331996)) (node (lf 121508719730837) (lf 7969930299079227113608) (lf 7986667575) (lf 116560447045686)) (node (lf 100617059360931) (lf 103367511432038939215151174) (lf 3473717) (lf 17047486560)) (node (lf 8855234388183685070992) (lf 68725987057693) (lf 3375481) (lf 8855234388183685070992))) (node (node (lf 117108525703317) (lf 17114325179) (lf 16040943787) (lf 98967321215016)) (node (lf 14966841503) (lf 5436448837) (lf 17114718399) (lf 138550948364346)) (node (lf 32438747504683) (lf 53332287348761) (lf 3342663) (lf 32438747504683)) (node (lf 4228309031) (lf 53332690034719) (lf 3383707) (lf 4228309031))))))
set_option maxRecDepth 524288 in
private def p2186721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14341a448af8426184a456c02900d50d26285834889c7138c21648a9816a03821a4c3cd043e092c1a486550b7b124427d85f70bca16f409c87fd88a610b21a4c139069110261c383f90812139a3bac59d0ffa13ea1fcc5f70bca16642f985f50bc2139c0f684c906990d261e68349070e087412583430eea0a1424a84fb0be617d42f083f90eee114c29d8694914f0cdc1b143f98eea0f34125821d09c2224427384cb098e135427b85fd0bee15c42f285630b7a07c403683f9114e1a523bac3cd0496084c3738775092213ec2fb85e50b7a22a2455c01b00091cae2f984d510310fe614284f107e6045406b81710132229c3a741718ff20834055801d02ba00a4395805681af0a1408a8095041a0fe4055817101ae0a92454c6e7114f124421648a5865212fa204c4c709ed0d2610f83490ca10fe608080ad0156102401783b887e70fe417983f29147081c0ac88a180ae10c604a820886930f342858213043a1b8c34882850692135c26a874b0eae02640ae820c8693092c3ac849109f617dc2f285bd0bfa15c42b185f30bea178409c845309ce10c443e834903e1227e04c889d82ba082a44dc61500ad226601e8005027e06240d0489783ba225601681789127078c12181f09123135c273451f8bda147c00045778bba15da447c4d7111b114c273488b805e05e2444c5e30bca174229cc5dd0a7107be27d81ef0859221e3b384dd0dd922163aa84df0dd91fa63f485f288df11bc274458d89de0f7c27b42ef8b1a0bba079c20b041206dc07948158c6e2052441c159040d2206121881090ff098c0f9487d899e13e443dc5bf085921e61db847305c700bc171484b87ae0d32202c2c9080a212a43bc4cd069921d6158842a90e720fc1a6487188de122c3b6486f89ea21b62e784be846702f4119486b858610e2434c1d50392015a2acc1c50ab20122433c5bf085521960848416901b13cc2dfc80d0b7d21761c8885c8a9f122c27a45338a66153a29fc53f0091218e04081f68abf157c0f84861810607da0d6c1ad032114ee0ae82068a57123c295853a90bf139c3c6c78d08591f4e3e9834c90bb0ca420b485b89b21bb22c5c58b05dd215e03d83d910ad2166247842c90af0e14158835290ab13543b34853813208222ddc155040d161e04c820a8a7716ec216403b864e0cac177803b0b0e17b429d459f8bfe167a428c279046d213e12981f4909b114c24584e70f1e13d2425c41f05f9101620283689093025402b47ab8f5615a20e6c1cd00ad211e21080048f8300bc3e04845800a076c0178822908702644094841865612fa3cfc1e3048607c43cf84f488f311e42154361866e0d820dcc2d700be0b520d7c1b9035e05e241fc5f7107b17942cc482f839e20ba41dc01b012a001402b8155027e071c0b94839831208d2418c187106120de04381f6906b08cc087818700ad16262c482ee906708f40fb4831817a015a417c13f02e520b60c4823a903f01fc40f427d84f609f2415c2130da920a603e81f6851f0a3c11a4827831208e21d8c473076213a2412c2870512015a411c179024605ea2e6c3d7082d17162e685c4904309e410441a38312068a40fc3ed06b1108e21182fc903b0ecc08b80b08fa3050c3e841d3828a074c0bd481b828a1f422bec5cb0af9206629588178bc2139a40ac78903f1204e164836e902313bc27b480f850a08223e0c1790f8205ea406c5d50bf1202e2398809875613a2403c155000920160a287d490070a94142851c84fb09f402b459b8b7e17542cd47f982b21fe2400c0050fff055410247fd8b6e17ea079c0f300ad1fee0aa820a8ff30a0410247f7811602aa3fac1cb02b205e22a8c5330aa11e363c685ba8fe7072c02b47f18bea16ea3f7c14103e91fb612782450dfd1fae13281f48fd314ac2d88416860b0edc172c47309d10afe17282e3060a0afa3f3c3b709d11f961ec838706a51f8e31580048fc318bc00247df839e076c35847dd8c2200123edc1cf028a05ca3ecc60d00091f5e040835a8fab09840fa47d38f2617823e8c26d03e91f3e1db83ad0e891c8e30f872300ad1f362f285bc8f97185400247c987661f1e08f80b081f303e406047c586120af23e1c12703e91f0609180048b9b17fc2e647bf894e12943dec04905de14fc2f7858887eb0bec1fa47bb840e082c07d809e8b6b16dc2da47b9875e13a23dbc4110be617d42d845cf8f3a173a3dac23d03e91ece13281f68f6317942f147af8f36177a1f4c3ed09f90f961f483e505f91eb629985628baf134c27b85d70f5717fc2f847a987c613da3d3c12d02f51e962eb84d283f7020c0fd454784ba07ea0d3c03d034d14a602485290a8d1e8e1ef841082cf04a40b347a1892a10b23cfc52d0bed14be297859c832b069c0d2812503291e762fa85f28f3717fc2e245658bfe15923ccc0cf019600dc05c80b70a4b000402485210bde14fa291c0010a4a148a3cbc42d0abf157c3cac5d50b7d1e4e2fa85968abb000417785230bba162a296c52d0ab91e4627784f48a4f000429485268f1f17cc3c6c5f50bc1156629e85ed0ab11e2e0a281f48f130504002478788ce05740bc4785824a00123c1c14d094e10da3c0c32707ba105a3bfc77f06fa0e3c389477f8e960e0438a477d86fa0e4c327477b8e7a0df439f477988921b9a3bbc45308861d823bac4530dcd) (ReplayFast.packedGroup 6 0x1a9c306818b03b2072c02b80951001035e1fb80d701bf143435b40d7879a0344278834311960a9412b86a1110217cc2fa85e101be1a9c30684e10d5a08741c3867d08321ac428e83e5116a035c35781710166057404c817908da0ee220cc50b0d6d0fde10f863c8317087433e40d1850a1ada035c08b01a201ac0e7818b116d0c1e04d82088317079c1a184f100d6073c0e488cb03aa1c3c1fb8307114101ae03584f106860fcc06ec50d07dd01ae278834307ee0fcc1e688cb00d60a9412a850d0836172c199851b0a1a0a9412a823d03ce0d0c0c580dd005e20ec3e4406b83ce0d0c27888cb060e0fdc03588bc8667087434d4307803600643fb406b84f2036c14284f106860fcc1e681e700d6146c06e85ca82370e2c18340dd8bfa15c42b1876d0e0219ec38f81e300f60e2c22e83f903e1034e43984f681a3022c06880dd039e07240ea870f083a22dc08d841b08320ccc06980568203006c00e820481a7025408080d301591c3e19988bd083b08743454333843a18220bec6f111350376133811b054a099c08d83cd04e6087c10e851b083a106c1a481e309de090c44085f10be617fc2fa85690bc208b411580b502fa1cac01e80dd066602cc05680191032026445e802f0e4e1cbc38784d706ee0c1a395c4ef01c206940d0806d090204b43cf434984f21bc430a86430d060d2445e43338c96180c45e4309805e02ca0ebc78f09e50346045834309e2233406881cf0392075410f821d0c1218ec02b88bd0861034606884af04ce022c270834309e2087c0eb86031196200a0ebc21d043e099c2788343119a022c18482a51196046408788450c75034610e80d103ae073c34a40d184ce13c41a188cd011603441c38625104903462788343043e034410e83cd0666006400e86150c5618243c381791102189c21f872a866713c41a1821f04ce0c2415288cb0caa142c1f7430989e20d0c10f80d1119a0a1445e803d0cb613c41a188cd117a046427082850a3a087434d8701115a090c19983090e3d03461338279054a232c30180d091830a143af482586e220c43e0830d0132045415280b1005622f21f7c21f0cb50f9626a844909cd022e16e808b0809036e12682430cc9035606082368117231406d808b079a084c06a86d5110217cc2fa85e10db20e2c286851b10b61b9c183c45d09cd035636e861309e20d0c46581e704aa035445d81cf054a09f420d818b8052232206ac2550dba184c1f2818b01aa0c1c45d82a504fa1074456430f84fe08d2183c1d50392095402b827d061d035612f80d481b70b74183840481a3046406d80d0860f13c41a183f304ce233404583ef09b2216c30988bb118a073c46582a50a16209401e88ad060e0cd21f7c08b061a13c41a188cd07e60f3410988bb118a1b6430988cb07de1b5444085f30bea1784273845d0dce142c37643ef84ce073c152889904f90dae31183fb06d50c361c583870e29022e16e830d118a101427883430766232c0f388bb118200bc059808b005e073c13380dd054a00141f788af836e20ba41ac02f1191209e3c784f68b970f34440870087ef0bc417b83f680d70ecc4658331005601ac01e88c8861b231416e8405106a0c32187c0bd061d0c3618684f10686209c1f9826711960a922a1c5cb0a8520d60e788ba904f209c45784f10686233427088250a39209e278834307e6099c025804f03aa00ac01e800511760fbe09f8823105e06842368166861b0fbc46240d187e6099c466830d01a220d23e0c387071a19421f7c3ef005e22ea1f7c7c111750c3e4138004861b233c187830d07dd20c61c383770e950c3e46683f3119e0fbc18780e110620692467c3c9046d233617882f707dd1f060ed84710f812316109821f0c811016109869e81ab035411d4347868e10ba1a4c03d11590b7610f834905ba1012454c4590d0d227e19b834c90331a2c1398279117a0a643418063115208b2268c5f30bea178446241e989a207a41a644658c4e001216ec2dd0496196c38f82130dda087434d8309871613c41a188cb079a076c23288190f0e1d9c22784e70bc617842f285f50bee165c27b8881099a1c041a6827900f60c2415248198c6e1cec01488bd1145167640c85f288cb135c42a889f0ea90c2612b867a85bb13c41a182dd119a167216ec4d710aa1cec32d875508ca0c2416e48cd84960f342f185e50bee125427d459d8a36167432586030ca20e1c109821d09ce190431d88cd0886194a466c1db0f0e0574463c02d117a081a422c88300ad16761a1821d0b3a231c27383870a36189434884711089231e27888cb087e231c01781db0f8305e400e87c0918f0874304868b0d1e22ec1d188be8b3b08741bb84e70b3a00bc34d459d86ee0cdc10984f10686232c1e688c70f9202ac1f9806d01be034c1a6859d0b6e17ec440870110a21bb2465c115023e0fca463c21d118e1a6a464c08b0165231e21f81db104622aa202c349080a1db2462c45909cd230e224845d0e2d22362f0888c880b0f3420242dd87460b2416e83ef0b7b0f1c1b44405849616f2184c3b30592101416ec309060e0b72460c01b00321f2245fc099016200ac10488bd85060a0402b48bb8426087434048b9803a007c21e48b7843e087431d47f383b21fca45ac029116a201c10348b585260a5402b48b3805e22c604c80b08693)) (q (ReplayFast.packedGroup 6 0x233603680b291970cdc03b884a8f6f1edc27b443d88d610f2464c06d03f122fe1d082e4916b112c16182d891670bcc1e3883a83af075c27348af885a16fe2df84fa914302040fc42df85be227e156842a88f71424380442988f6022c3d685950be207c41a8842909f1226e1948414813b0dbc1b480fd01390f9e1f383588b8b171421a459b8856166c1a5447d88fa12823e2c7c506b122663cd8438912f109c2fb487380ea0f8c43987a891230e6c1b441dd836204a40c741cd83ba0732424c14504b607d2422c2ad05bd20ee15e835482c722f4103820902c62122332c4870b6d14de19e833f0ab9148601385210a6d173e13186648977173c25d4835906212543cac7950bf213d2419c4f50b9e12e2076c07507c603b43d44831892a16da412c1f50286160a40ec6ad04ce19c240cc66104ce1a723dfc379113d041605b810501950c9e25f84bb06560c9c3df480183ea050c3f1440b84ee09d420540ed8bee20f41a940eb81d603b420847a989de09243d447f7825a10ba0d3c1a7054904de15b8137085d1f2613182610cbd1e9e1898317081d1e962528434834f069c45e479f844219623ccc285040d1e0e26c86b88ef704d4216472b8216105a394c123040d12f628285150ebd0c06189831909790bfe18082ff06a51c9e28287388e1f145428987588c4b1414369461f8556022a2eac6b504c21752230c4611149186e10d86ce879f0ce41e7834c8c3310843f0436786ce082a138c27109f9026e04d836e8c0b1fc42c045ff8b8610ba2fac207041603ec04f45f38dba0bf204dc09b03d20da22f7c38900ea0f641a645ed80da20ca2f2c26901cd178e1d0846909d11776158842e8bb7098c0fb45d988ae10b22eac5790ba7050c0fa45cb8fa21f8a2e4c0c301c916de099842c8b5b070425f41df809a077a2d5c45b0d21149634486850a49168e07a80a0851704fc0aa820b040e02541458057005207440b945a184f20954152843110d116660e782a48b2f1ca41be87268b27196c1ca871e8b1f163c32883950e29163e1c9838f0c8d09f6185835c846721540b08562839309540e481d504fa08cc02b4589816602ac1ce80a08b0b13bc3cf45838c4a00122bcc633000915d630180048ae3184c002456f8c3e00122b6c623000915a630280048ac718dc002455b8c1200122abc6170009154e30c80048a93007c0024167803a059a167c31d059d0b2e18e82ca859b0c7416642c58c360012154c3150551024e18a809285530aa416240938552024a2a2c56f0ad9150e2b7855a809316b402445418b5a16aa29ec5dd0a9114c62f78588800317bc00045218bde15d220dc5ed083514762f6855289a717b42bc400f8ae2003a262c5710aad109e2f28426895b17942c143c58b6e0f12255c5b70b4112a62db858486071754181449f8baa174a20ec5ff083911ee2ed84d2884f1764269441d8b9211ea1e2c5a307890cb62c9832c8607163c18140498a8a012220dc53d0091102e2a08048801f14c40074409848a1e6201dc3130075100e1be889087e713743c1434988e2225a1a0c4430859053e00a814e82a300540a8432d85560d02163c31306590ae618b8402804f0a9c15c40118022009a012c01100490b1600b82c68127005c16240138026024a19ac28d0a0100c600c803086370c6c19a409f8036027a050c01b0141027600d809c82cf06c40b34165803a0592171c32109550b76418877a83d30c7c2054195864212a206ec321095901ae03581e9032a0b7406e87c085bb0ddc1c58371043a0b74171868b0d1e22fc34342e386ee0e2c1b882e30a1a1d54459871e85c70dc441888b306190b76109834303ce22ec41a86d8832b087c06d82dd07c601ec1fc83f309ce065432183491101065606d83f305c6142c0ca43f3898e1324069419587f20874273819508a61a520cac3f909ce10fc1f98409110217f42fb85710bca158c2cc8893032a04b4017817502ba230c39788b48813114c37d43f98bc617842f285f50bee165c1fbc87709ed0b8e171870087e7084c36a82e3910217f42fb85710bca158c2cc889306a6109c1fc42dd843a084c33286630cba0b7444085f30bea1784171867a869317dc2f285990bfa15c42b18893084e0d4a171c2850a1619d41f2853b0ce50b761eb82978ce2143433d41e984aa084c152827904fe1bb20cac4e703d210fc3d381f081af0b2417140898a860122035c06b0686079c13380d7043e2314152864b011105c614285008113099c04488bc8003148400040d784ce01ac10982a501ae1b74142873a81af099c152821d09e20b740b888bd05020a0c01e80e501860bcc17d8195052e00f414282730146099c27084f10a3a13141a488ad01ae1a420b8c4f105ba099c1528273042622ec36a824301ae1b8c286851b02e200f41f9838b0db200bc40e80fb00ae22bc00243f38a361b9c286885b09de213206bc24309de078c1eb8387110217c42f985fd0bee17fc2fa85710bca15a42f085630b3208b405a80d700da038a16ec267054a09e413e889911750a5e28d849e836700a441741a587f614020b8c0e502e203dc061818b85e60bec24f417181ca069407b81b3052d037e2ff8568811300f404440d787ae090c4498353084e1022044c08901cd022e2ff87a480d70b74045806b01ae13c41a180df07e5035e1fb80d701a2) (ReplayFast.packedGroup 6 0xc7c19084d902e21b72162c31d0e5e24d439982c505e21cea162c4ef109a0b1411e82430c9d0c7639d89350e66143418e406b839e01aa1f8c02f096d0d7e245845303ad0b16162868a866b0cdc06942f985860d7a162c3f1126a1ccc10e86c3042e1b7419a872f08be0b140fa87d5047a20d435342f7856a10aa178c2f905ee0bc4378831f064209fc28044fd892213d2250c5050e750fc639b89350e660fc4132893e87e324d439982f705f20bc449d864b07e219ac414893e87e324ec32589350e661cdc39784af05ee0be417880c5127a087436181f503ee24b404083f1094213f249fc21d0d8524f628a8736927724d41108732927304541524937818a030249ac5090e750b1609382c492670ac4245834b107e13ca2cbc07d10fd0c7618e831f0b2d24c60a281f2925f0e741b445db8106176a496c143058920de1328836925701f42ed433585ee0be418f82f1064213bc37883350e751cbe397850b0e7520261c084e68c9f193c361459786e20da42cb42cb91be202416549298d2a116c3b4492780da240a211c161040d072645d820f0dd102fe12f8189017e108c00181890391249610e869892471da4245876e8847049c0d040bf817e00fc211482d85760fac1aa43f585ea0fd205fc25f017e20b2485c9030bc106160c281a083af0f5c1c381d6920f116443a418d84f6063411a49038f261e7443b48f98f8615c23bac08306b90b5625482d4864f00a4055428b80060a2a180c301064d0d3e26d834e854f0a9c3ba43fd862e0ff229bc44d0ef5147e153851e85570aac29b45258c0e1492079c3b101e51636124858c9033111443a42338466216a3fac51911f1186e30d87f48f931f2440c46f18de20bf221dc01d08750b3e00f82ce859b007c16646fd88f61bf20b2c3390676149c481412982520592481c57f05de024c3d245b984c624521a7c37505860cdc22282b1085e16e42e0859f095214bc1b182d7069e0234010806d015d028647380a091e3050c2b148d581460b920d3c267034d232e2dd87e091930764478415982b207640e58880918f05543f048b3827e1f820acc15d08da056230dc2210c351fd634b821f0cfd0b2e00f82ca8063013c01887f4910322f4183805690d709e410348078272123c47f409b91be0e6c23582cd112222cc04d47e98fd2084410f86e88fd31b3c10c86b88f8b111443547b58b7615d23bac2af0566157207dc20b01f6081a327c7ef058912ae25585c08af31fbc2bc455f891e04e42af88fe87430e4419483a08b9b092c09c81f08b8b171425c459586b60d6415683cd11a912de3e2835a8763006c00e820a874304241ef87e886ff122c3ca890085cb143c172850907621d7a172c47309d2193c40582e506fe0dc41d085090e921d543b988cb107a16cc2fb85950f360cdc1eb86370e7623ec440847b01ea09e4103867b035e052412681090eea1d9c2e684db096212dc21b42e585ca2422327c37f05ca14244834503803a201a04fc0f1013d056648188c681eb09e412b8209040e056448581d900ae03d4428437f8a12196a172c37f0cb60dfc47d880b05ca1934283850306e2194432c83d71242193c41e85f70f6a13ec27b849109de18f4424847a8c9f22fc32783371192212a490c1410ae90dfe23984e910160dc4287850906fe1dca48fc50f0ee524760f285d686ff22fc28487550e920cdc489837e9237098c0fa456d828215b248cc1f5122f05043ec477580ea0f8c3ba834c922b07d4489c1410ac524460fa890f82821f8a439c873040d24360a085829217095c02f82a4918f231c0bc49098a121b4a483c6d304221bb2482c50f0e8d240e00c801d02f1240624588ff888210b247ec5170ca923ee28485170ed923e628b875891ef1b8c0aa858290e705542bc437f83ea098c129867b10e611ea135c26b03e50de647b83790e7e0dfc39e437987120de43a548f78c9a19441b9864e91eb11cc479c02f02f523c6016817a91bb01fc1d6835689ff13fc34b88b711761a6c45cc099101d1efe0b0820a8f771a5c27fc5090d35130603f88dc887710ec166436787c61efa0ddc4910b0906be0ae81af040e11ac27483670376057423584ff11e213040bc436782ba11ac21e88b905960edc3dd41af88d613a41b3815d11e205e40d784c102ba13fe20f820709fe03721b3c15d06ce10f2478c019108d19ae33582fc91df1c04124867a91db0914116487790ee13ca475c4eb090a13d2106c1d9039622f402b8095041920ae04c839d06dd1e1e01784748c2b185437f85050e01185623d86fd11de1bdc10f86430f0e0f7c12688ed11e21bec24584fb0bee1ec410986d50c2a135437c87010ddf0a1429d461588f61bf437886150806139c37a8371071e0264377802f11d602c408e88bc8f0f11ec37e88ed08b2110c22986ef0df21bec3c3821f0c851e1e0ed847b0dfa00bc3c3882a91e3142c38048ef8a1a1c02476c68308f6087437e451f8a3e15cc01348eb81321ffc3e548e9812a02c2473c0b301e202ba02fc11900bd23960ed817480bf043c02b405d80ba017c25f48e38bc223863f888308fd31fa427d48df873613a246ec39b06b1236e24a86a091b31fc421548d780de148a302c42b0c0a0b5246ac86709f5234e23584e891a3045403f80ac87fb10041fe87bc919f04b40fc477b89161dea436c86d09f5))) (q (q (ReplayFast.packedGroup 6 0x7ee0a081fa8aef1e3c27d42bb87d60aec46e4177805e11b40bb433d87be2572155c33f067a0aac15387c4801b00342bb40db92ca036c34549658da20924330496380ee135c3634961843a1dc244bc89709f1219e43384f292bf02042ca495d8922093c27d448589d6121427943f78f261e741fb458b89f60f6c2c5494386fe1e5c4a1495b87be07424acc155038d028605080ae910b006c44248db89ce1e3c27b84fb09de236a4abc4ef06fd2556277883492a702041d480b2904f209c1f2489f913e0d724a8c94f0d7d00ce01980ce929f122c1d04407880e0db24a2c8cb06dd0d9e03a836687ab0f544a2494d851a081a23fc26f12290b8e2248436836b11fc0da82e28e070ce41a6462187b2032a1e9c72507a503e61e580f887a71c0c31087bc878b13b41e983c49297122c229842a83a711c40e9480988b220220e9c02f03a52506093846480b7016c067449984de08ea244c49909120bba498c3d30672034a15ec2bd06b923e62dd858284bb097443041cd88e20734411484382be081218fc31f0ec1005e24584f50bee1f342ec4015802e005421c47c5892610aa2f9c48b0be50f1619c83c484131a5c10486ce82cb1abc21087d880e70cdc0b2400f80e6003a06bc46d01ad05962648164885301dc214400f8566003a2ebc1690bad071e00181c681af0e8c06b425b89b61f120d1c25b03451fbe1cc88428fbb098c47c4327823a0c9a361c07d0fb912362068940839305a40e443e184ca1fba185c26112610af618582bc85ef123417b40cd87c200e4066410182021b0a496c7f703f117ce15884550855127624e85f28bff24b432f4023828607d2007c0370276008c00785fe9293025c05845d7825a050c487848f068109ae0a2826a85f7077406ac2fb01a916de19c85d6888f111c2db4917866e0ddc1a641438286051448b41438cfa050c2ad494784121a5a2bbc577004d251615a83529287133c0f8494187261f04326493f90e21ee23f3c4ef03ca109a135c07d04d505c60b886b68a4f1c7c3f3876688f3116423c432d8a4e0cb240fc3af103d24f63f7856884771fbc2b74233846607ca060c235018208ea2e5c12d11fd03de2e586b0818303dc060492d83ea050c2b447e788d21f9a0d1c143034520e634f88390ae11f463e8800491e30ac435247898f12221e01788688f13020405781f900361e221b9c37d06e61d1221dc0990ff610ea442c019015d1ebe3d784e690d3020425b4831817e11923e9c3370fa6139a056c4471061019604c80af015a0194079427187da09c2406c1491019215624786b683a3167427b41c7827e05cc0e381d100ad20b63b688070d6d203609681768ef71d441d7873c836308d41038129836204a21b2c40106c91bbe0d882348cd70064496461988b6139a2a4c23d03e51466277808a898323c435b423382821f82104c7ef0fc101de10484e1046620b426a84d90dca01dc3298099101e2152250c0990ff61192119c20909b2128433586ef098208cc3358077117218ea260c2330cd6082426b86ef0d1d10ee2a4882a84670874104420b813208cc105420980ee082432b843b105a1d8c26e877111721ba222fc15d041a05e2190c6fd0d660c8433b443b84121862195c11d0222015a104c0770a1210ec32d8869110e0e9404c836f003e0b34104832b0dba00ac058443b80ee142428785170a3210ec1b8865b076e0ebc22f443b91f62214284850f0a3213a42f1843f08d61dcc3bd843b0ebe1dec260820f0d3510ee04c836f0876161a3bdc0770cb5130626384c10d02122c406877a926b0264410488591f61424442850f126a1dca49dc02b016524d626384e911a610fc34d877b09161e52442c5090a1e1dcc03b865b110a090c23d886b003a058c08e85a1079122ce45986b292670e7440f48c7918e082a46ac02b11a924b6015805691ab044c05944bb897613d2260c3cd07ae0f7c36f84c10cc5232e2358473059901de03b821f03ce1fa430d888191021dc245ec8550ee1228e2dd84648deb1d4c12186f481eb03d400e886a91030a14465482d905a135426b874c905b1d4426d87628e67114c22c871885fb0aec17e46a7873220b2345c2410cf117d60b085f48c971a4c210855a88bf1dcc3a4876d0ebe1a9c38f409b8e3e11cc34d407780ee117c04d87f288bf1424443409b91f601dc325873308d613a41b8809b0a121324263874911aa1a2c38f409b8a12117a03bc5090c961ccc27080a30992131c31b85190fe6026c3a4807707120f5c06982430dfa093407a867a813718dc405809a90d31cdc3b3464b8a12247a22fc6ed09ba137c3b3845f0ea9026e04d875509b61d9c469815d0c951fce28c873b8a121d7a39bc4db0ea91cce284821b0d3505c62b180bf82e202fa0acc17102b11cbe0b887f2834f05c40d3420d82e2083207ac17101e91cae0b8888080bf05c402f416382e2058a0e6c17103991bc60b88868851705c414542fd82e20bf22d0c1710b411b760b888bc8d8705c445140f382e203ca02bc17100ad1a9e26484c70d170f5c499466b8842158a1e4c6b704961dca070c0e101ce0f24061464f82e219ec05f85628c970e6c2fa44a1884215c222fc46b11bd0cae14e8208864305c405f87e0863f10843f1431d8716139a178c46b0f7105c60b884a10e6d0b16195872a82e30b1439d89350e66) (ReplayFast.packedGroup 6 0x107c026404b88660b3a00fc43308ed00762198474803710cc166401985620e141eb859a800718dc00185090c5d000e04282db010a000c00c801d0096014c028801b0e460fd408f89528037021400e801f0c46000c1fa801900360e7c3e3401f83ce0214001806b0bc21e4c00f856909a20fd2035c28b010a13640be84e6803f0da4301801d023e006400d80ab00da257428a8632803b0a2c04284d909c2007c00e80190006006c2c181b306d612842b7850707b201ac1568213042e05f4308860909ce1f6c2f085e90c1a1e4c3ce85b50762035431183b9122e01b405581f3020604b420b852b064618ac23882e081ab000c2b783a30562185a035c06b0bee03543198003094215bc2c185070516021426c82130c2209940be84e70bc21e4c3f887e500da1fdc0f9417d810a085c304801d003210fc0bc81db037501ae00184a10ade160c28383d906d606cc145808509b2007400c883d0f620d2c2738337042e10fc311860900d611940bc40d5800612842b785070f52158c028804b00a605f413f8507018a000c2c18085003a006410982170c2218241d8830f0fb603540c74507800615a41b580850426134608a80190006006c36180aa8943021416d836b03660eb430b80030b060a2c04284d9094213441d844a190c60dae001836a88cb076c31543f5843215d21d8c00304a6099413187cb0c6616342b441b3800606cc1b5c57506d3086404241b3800606cc2b785830516021426c801f003a006400d80b1110a040c08a806d0ad20f641b484e7042e10fc304817903b60afc39943698516007c00d85e10bd21e4c2da891706d610420d9c1b3010a0b6e109861085170dc404280190006006c10982190c22180c05881b3023e15bc1c385828377114c31541b38102221208dc3e303a102161d8861280d7000c1ce83a30ade046c30b404d810a1d5c28a87c5009a25bc3b0404d8eca0b6c365804d0516084c10e86e50d2601ac0368465114605541fa82db0d96189c13c86dd0df200a40d981730d5e04b40dd406b810a1d5c1fa811f05b61b2c10986e5043a1a4c03586270d1602ca026c3f5009a0b6c3658627043a1a4c28386e50dba02543ff846485170b6c36586270e5e22c2035c28b05b61b2c042875707ea0ed43b1821d0d260ea43a08627023e25943b2806b02721aba145c2db0d9602143ab83f5076a1d8c10e869307521d04313811f12ca1d9403586af051617843f887a1010a1d5c1fa83b50ec60ecc22c8716851702143ab83f5076a1d8c16d86cb073e1d341d9871700ee202207cc0f9046d07ae277836883bb0774103408585b61b2c14582db0d96021437282130f89021616d86cb0f561d8c10e869312ca1d94250874d06fa25bc3b08085079a0b6c36587770916223c2f087f10f3a10b40f584fa8ca700bc04c88310ff20caa2ecc5c10bb1021604287c489030f5c4084085810a12041c9837d070e194c3a684df0e81120616d86cb00ee25bc3bb84e70bc21fc43b3867309c2103424084f1043e087410986530d261b9408a88030d5e04e43d0480384ce073c40144818eca24c43a082db0d9601dc4b7877709ce17843f88085113e1d9c339896f0ec2120424782710d5d24c616d86cb12de1ddc3b081ef12cd242e08a802f074602ca0f7c07709ce17843ce87f10f260f5c24581ef10ef0f5c24588768ecf25bc3bb896712de1d8416d86cb09160f7c10f824d09f6194c2fb87b1043a100c349821312161d32345c0290dba228a042c7ab0ec625bc3b0868b0f561d8c16d86cb11621d9c16d86cb00ee02143d587630e820e1c27385e10f2601b4498874d066e212c282876492631eac3b182db0d96087c10986531217128437248c387b225aa458c21d0d2520c61d188b08f0f13b449840858f8a0b6c36580850df2078c4b788310ca601fc33984650482087410986930dca12840aa874d06fa0b6c36584e100da1d8444785eb0f5a07c409681390d5e073c417878702e920c616d821f0d95021616d86cb010a0a2e329821f0f890216232807f010a01b414586e5025621aa145c2db0d96078410987630d5e0b6c365867312de1d842878765067a17f43d685cc810b0b6c4188465010a0a2c3e2c7ab0ec5162613c823485170b6c365821d04260a2a283c2db04261b2a27ec25704f224e226fc39d06b1101e245890a87a313b41e884f286d3091c27e42db92821b943e2823d04a6099437c876509de25bc3b082db07ea1d9c1b48507023e1d8c26f838106ee1c5c3a0840712a5137e26f884c86d31d5c1b4876705b6250437284df12de1d843e282530df209943b284ef047a14242c443698ece0b6c1be83688b1321343b14407805e25c21fac6530ece2504372850912d90b6e3b382db06d314243b142db8ece0b6c286875685b71f14132876512de1d8412986f909de08f44a086e509b221343e2823d04c619cc132876504a61be4277896f0ec2250437284d9118610343a6876706e20e1c1c987410ca602041ac835b07ea0bf41e3840706d20a8404b82db0b11230e38b88c3071e256a4b8c2170d2525be285876692db08643b1452b8a5617824b5c107082125a63c2884e92cf1d944b2c5050ecd25761f18916928311943b382850256081a46ec08100c91f164a081f48f5714243b3478f845a1eac27a428b8d260a2c37245e580fe1792345c4af0eed)) (q (ReplayFast.packedGroup 6 0x139c2f485b5081e0f341ef87750cd10f1e1a8873886ab0f1c1aa43b5888610aa1d9c48b0bb10ec6277878e85f3136c17c431b822a1792060c11d0181013e027832a81b7089406d41e9881a0c6a08fc40d03d1007e08f801e872f0e5c00f43a98766007a198c331003d0cbe197801e822f045c00f43a78a36007a1c1c3a9003d0de61da801e86eb144400f43518a1a007a18cc3a7003d0c360d7818f831e154a0d7c1af036b1cc40d9c5090e7106be0d7872d0a161ce20d7c07708860c6418a83130b8a122c3938734834f0c5418c84348313063c45581b2830b23ac2c54145870622d206cc87d0add007e39d80d90d221d6c10e86c90a2a007a06cc01f08d613c40c28671031219440d7873b0eb6087c10c86c90dc6051443f8583039e05d406c88030986069a0d7c59b0312194410c88f683130614338801f04d61b240c484750dc506260c28671003e06240cb881d022a12841524189839e007a0c2c59b036a0ec42358351035e007c0c2830d0eb2139c2f0879d0ebe0a141ba854f09de062437b4375803e11ac11e824d0f161b220c4c421031225321a8c1b5035e007c23586e30e761d6c10983b10d92073c185814500da020439f83e306a21c540e988f301aa1d6420383e486a3116415883530f26178418e41b58b36194400f821f100a1b220d7c169003e06bc16d86c8835f0dc40d7873f0fe61d6c10f82130ca21b8c21d877f005e06d408888e8836b00bc23b801e835f11ac126834307c601ec1fa875b08da1d2c1bc83750e2a1fd40d7848b036906be3a58337003e17f42fb87ad107a0d441568879009606bc37181e103e2073c09688f488db11ac1f1824d08d61fd424584fb0bee1f342f9852a87eb0d0c10987c108da1b8a16dc19704c2008a0c2c43f0886116416d871481b3099c02f80d903090ec626a84d709b21d2c371809907610d1623888f2861f1fc440b430d8a161d7a00fc01f0ebd0bee0a0815702fa239200fc50b003d0b760b0879883eb05040fc40f9898e217a00fc5830b421b2439d875b0eb203e400f858f061a1a4448681f505f619c20fac5a10d920c34348890d0e761d6c23586ad092203e4328824f03ea094c37b84ef09ea17dc3d883e50432055c16e86e2803f1684364873b0eb603e4328801f121a0884348430d81f2194439d82210eb50bee2d0891b0d91007e07c86510e761d6c00f82210d22086437181551192107c103401f8e760bec00f818e85f71cec3ad80f90ca20864371815505bb230410340f98b421b242c1873b0eb60b74371830d042e1a4448680f902ae013207cc75f08d6168436482fb00fa19c4040873f0e761d6c1fa86ad092a0f8c268875909f617dc16e86e30f62136422984e70f9a10ac1a280f90fce1bda07cc25304fe03e418781770a011346186858305ba1b8c39d875b0a0e00bc23881db10450c3623586ad092a168436482fb01021cfc03e867107c601b41fa873b0eb61c5418682b106a620fc30142fb8d5a11ac24a82fb0b421b241fa85e285f71684364873b0eb61d7c17d861105ba1b8c26c85f70f62139c2fb87cd0e761d6c1b884d10166239c195843d0c1a184a28cc1e50a31184e0ad873b0eb6134448681728c23114c28587588c1b233c1a0460389f611aa2f1c46b09ea13bc37b85ab84a607da1fac75f0b421b24356846b047a091c12786f70ce2165c1fa830e85f71cec3ad82dd0a0e1b8a16ec5a10d9211ac2f180950c060b7427786f70ebe09e4129894d05f6162216ec6ad08d6180c338824f0b421b2439d875b05ba07e448685aa8c1304740b142dd8d5a11ac3018671049e178c04c874b0b421b2439d82dd0eb5180e2d0892b0d9117d647186188bc7203c3af42dd80da020439f82dd0bc516862d0875e8bc70f8c19a45ab8d2216ac41a42db805e0b6a2d0c4750dc61fcc3ad821d0d220a1447c40ab815613a22cdc73b0eb50d260ae8349083e0bc223ac73b08e906d612681b48a77090c3c842c98a760b222b7c79703e114ee2df88188a5722fc38a451584c22092283c2170d2101961ce806489a30dc4443802f061a1cfa266c443073d077613c81dd0b110a0614282f080d305542dd820d0502107c411832b00c601a445644a1883e0a0c014847792b2160a23ac2130eb511b616e8003061911ae25e875c88d30e6c4a288de83b3243c427418985421bbc19540c183b222b205fc189017e0302233c8fb0ed1000e001865288cb000c4b4445f80061f420e6c00303990e7e001839e8657000c19542db80060b6a0acc00302b110f6001872e834f000c0d3420d80060832219c0030e55017e001805e82c7000c0b1442380061bc2210c0030b41107e00186dc80af000c02b43f580061e121dcc2130dcd06d61f184fa800b000c002401987ae1154158848b003213344334177886606d2026c17700990ec644e804c836310cc0d8439f908e01321c2c7ef00990dae3df804c86d317d402642f18a760132170c4331179035e06b804c85b7117c02642cf85e20132094c43302510b36211804c8593234c026415982b201320d7c1af00990a2e2f1804c837710f4026416382c601320d9c8130099056e0ad804c82af055c026416182c201320cac2c90099063e210804c82bb0574026417d88ce01320b3c46b00990356236804c815711a402640858866059a035c4330329014e219877680a3) (ReplayFast.packedGroup 6 0x9cc229884d0ffa223c265812f0eaa23b4115842b02b202ec05c8183054e1c7a08bc1690242045c16d86b682431db447d84ef01e602fc32d87710726048438f81a302ba05f448988e483470b84227895a824302fc32d8771072603cc1a482e10886256a08bc0f3017e196c19e84910bee0e8441e87b10e3e045c3b8839307ca05644478754822f02fc32d880b117e1d241b3875481e702fc32d80f30e9204842dc89150cf608f413086b7022e1fcc47d880b09220e8438f41178dda045c32d40f3817e196c079838d0712062e3f9877081e703cc158871f017e196c3768117017e0b92079c0bf0cb61bb407987730a1e045a079c0f3107a17dc37685b90cf6062c05f865b01da1c0410c877111f6212419e86b6831702fc32d86ed0fe6045a079c0bf01e6196a08bc2190ee103ce2dc867b00ea0d4c1f183d901e503e63f8894a81e712f43b940d7864612c416f40bf824209bc38f826b07ea1d24137871f005e035c1b882c90ee20e1c08b867b07c613c407987a909f61c0411e824f0d6e074c0e78563017e062c0d140f385921dc41fa874901ae0ddc3aa826f0e3e0dc418e8387005e0ce42f885f70f361f342b18913003e02c404b843d11e605cc06a814902a610e402b842b05820cc442240d784de1c7c06b87930bc20ce41648771063a139a06bc26f0e3e00bc1fa874901e603e408b867b01ae0f8c090c3470ee5045e03e811681af09bc38f802f04da0ab407980f905ce1db418e83f50e920adc15a833905921dc4385863509ce177c3cd82fb00da158c48b834d02421d5403980d685f709bc38f80f3005e03e400f80b285cf11c419782e681f309bc38f831d07ea1d2413682b7056a0ce4164877101f219ec1ec83470ee6139c2f087f10f3a121417d8195092a0c2c35b42fb8e1618d403685630e06076e1a6812106760bf2027c8310132013a079c26f0e3e0b243b883f50e920ea41d1875503b603e433d83d9060a245a027c04f01e509ae24a848b0d6e074c3b64195832a10b207cc33905921dc41fa874900fa09ac23f877303ae13bc07c8701025a151a0edc26f0e3e09b4164877108a610943b681db061e19ea0edc1d30d6e0fd43a483a907b20d1c3b9824f09f617dc3e681db05f509b6137871f04da0c76164877108860c740ab8562863b0b243b8844312260132187c07d122621fa136c26d08560ce4164830f0ee109b61fa874904d619ec1368353060b01b440a426b84d61adc24a847f0ee509b61fa874907c60f643b9891504da2154387426f85921dc41fa87490e1618d4158845907160c742f087f106961dcc48a826d04de1adc33d8907091e125c243876d060a0f641ba434b8bc21fc43c982c90ee20fd43a4838b08b20ac41a586b7092a21d21a5c3f50e9209ac185867b00da0f8c1a9431d85921dc41fa874908b20ce418e434784ca245219cc2c90ee2135426b885b02ba161c3aa43058f261fc41a5835306720cec03c8347025e0bf2164c913122a08f41fa83050e3e1d242cb826504c2145c33d87730d6e1db41f1849500320de416443f59226228217dc913068a1c7c40c82fb0ac50dce1b9895a822f045c05943d3848e1e4217cc2ab07fa0be2074c0e908790dae05c80bb05f90c5e3a3826504750c56110865b062a082c30c4315878e0c54110865b06e20c5c1b5874906ee1d541c0c099003e02c4015c02b083e214a1b5c2210cb6116c10e86d310c60984129823d0d6e25543804317878e088432d871f07020e2c3aa8749013220ac00d836b0ac50c56110865b062a18641b8838706fa1d243aa8317078f085c3764317843a237436943158442196c105c4d70eaa082c42d40cb817201bc06543138a4200420c2c49b0939010e02181848557010c155430d8086122217ec0430ab901ce021807285df010c2ac42a780860a9a176c04308150bae02187bc85d3010c29842d580860bba0efc0430a5102260218088836b010c29f4049808601220d7c0430835069e021840880ab01540ef40fb8a1606bc0d3828501f506be07d828504fe1f7433182490da9069e26a8779034d03ee07d81af0367141437541af835e142c3bc41af8fba198c26a838709ce17843ce87a90daa094c0d3824f1071069e3ee8663070e139c2f0879d07b2063c27d806d092a0c2c34f418f870e0f5c1fc84e681f7142c07d820702aa13541c3850509ce1784439818f0fc5065627d812d0a91063e3ce87f10f260f5c1c385d710ee122c036854909f506261c383d711b503ee224820702aa142c3f140478866107c4414045828205542dd80fb083e10f40168172808706cc39880430e4201141c383c6808b06cc39882fd0e4e1cd40218721098e132403b86c1078e0f5c3d385b10f261e7427b85ed1095010e0da82ed05d60ba402380450086062426a84d709b21ce41e986db11720a1432482f104421a220c4c3c7062a0c4c0c4870d061a0e3c22c86c109ce0fd42f482ad05a906260c4879b034e063a0c4c30d0d820f1c0c4872506fa0c5c18985af081a103a0c4c189061a1b0420384cd07e906261cc81950d8206bc0c44195878e0654324839305fb0e7c22187af034d0656156839901021e241ac868908b606540d385c70fe224b20cac19500a216f417e440d878e1c9c39a83df0bb619a20d3c443034d101e1e3837107261f5c32443f58e4e1cd41e383170626)))) (q (q (q (ReplayFast.packedGroup 6 0xef4207405d8776105202ac6990d1e18ec32e89330d19010e182863e808309a4020805d0086015406885db0d7d034610f8213043a191c36c80690d0d015602a805d0a260342071c1c31081034623e83e88187084c366409f84261b4a02ac04100ba0aec353805480bf03443f4863e80ab218417a80ff01c6144c28282f307da0fa41888055053a0a0c2e4405585ea0bcc002809f06d201ac02f80e5054a030c2dd805480bf017c151815f0379027e0d6819103260a9404f884281ff09740ee80e389c20344312404180ba010428786cf04d22182020c04101c605a428780dc81c7143c0b680d08083017440f805d00fe0fb4021871b06361f3c15d88d50081010e021805d89e2017434680e3120a1d12071c269043a088436288290c990176134805d0e8a038c326821f04761b12071c06909321b7c10986c480bb13c448240438086143c282805d066614143b840dd83ce186c45b865680bb14140b4805d01a20fbc0b640d183ce1fa4462865680bb09a41f689330636045403f806901c6168c193827d0081010e134850500860374369404384d2143c430861b0c7e0b4403f83ed057a0c6a011c16d0dd1001e07f8007047a034434f82170426008c34e400781fe034434f800706d9007e0ad888a800f001c35480430d6a007c11f4043824e1faa003c0d10d3e03fc1ba869d000e1ad41328164800f001c02186a506120dd434e80ff01a21a7c26c81ab0d4213bc15f863d00ba020432f895b08c619f40fa87d8835703fc1ba869d01a21a7c129816482d70f7c432400780861a9418483750d3a03fc068869f09b20e9c358845d097a1ad400383cd03a213bc35082530355001e02180070d490596431835880870dd434e80ff01a21a7c15f863d10c60a84048834a801b122c48084fb07a210ac1ed800d00850536085810705dd007e07f8387003d03e62248300818b1e9417e409181020b8202ec0d10d3e03fc10980c5040a1a72003c0d10d3e03fc0038358804b0ca425c81a905b201740b580250a6a06bc0488364800f001c28286b6800f03fc068869f04261a7404080ff08b21ad407c86ab0612034434f84d90d46182c16d84030bbe17842f4859f0f361fc4254816504b60b0c0a6814b086a0d74156842f08560b5c0dc84790926001c17c42db81020b6a07cc0ff01a21a7c07c84de861303fc1ca863d06e20b44068869f01fe084c434869c81f302041b6401f81fe034434f836d01fe034434f834b02d2007c03680f90cbe050c43f40f9803e01b42d5801f00ea18f41f180ff01a21a7c26c86a1049203e446d401f81fe034434f84d9068e0d3c00f83d7120617842738219042618f434e80f982d203fc22984590d621f7c35281430689007e1a380ff01a21a7c26c83a70d62007c1f189031119007e07f80d10d3e197c1ac834f06f2007c07f83a70d62034434f84d900fa0c2422988f109ce03e42f043798d3a0dd607f80d108090db6109869c803f034434f80ff003e0d6610c863c869f03fc068869f0697085c33e43478916106435842bf81a21a7c10c80fe845f19ac41840d181a208ba11fc3510d6d06ae07f8863123218f4110867c8203057406a8100829f10d421c81ab029d049e09387d8845f081c09587d88453213c37e420d875602aa102c7c910c106de27584a5097503fe35985090d6d026604c839d1056006c1b688530b0e013c0db80ff0cd505be0b7822d077e0f0c44b416f8ad6037c21385f1077a13e20b6c8810d2d05060ae80d505e20406141841f087a225206dc77311c60c52054c229099e08ba034c005024e0832025c82d0da500a60f1823e80072204001802902d2155c2dd8069050a026a001c39f005e000c239880b076e012c15f4029815202643fc80290ff60cac1a580b081530b441cf816d012a10f406d80a902021f84411801d0a161dc2080c16d01b60e7c2848737075e0dc4046820d025a04043a482c3114e12ac22285dc8203036c0b68095087a0de4106812d073e1dec2b682b1088a1b1c21785c10f9a14bc2fb88570cde13f428786fd0ea61bd424040db868e036c08e810081b705b404a843d05a20e7c10280db0fc2007441140db841a02cc0b68095087a04b41cf850906b205bc43580db00fe1d541a7874881b7142410681410dfa0834096839f0a1e036c47d89570ee50d664118562840b142c237877082db0d644634029841a05b4014841f04090d6628487fb0ac50d2e1d287e0841b140c1068173068f00a4080c41f02010ce61f183f6847f08fc2af43318c7e090c32c432f843218e2191c65d063b0f842b4430987520c22187c08103ea15a2185c8630cd90c16326864304ba18e217dc6830cba097434642e784a6173a030c06108210b7e04082de85c300bc1d680b285bf07e40a0c141000907ee1f0800481bb07ec002405180a20372030c061081d0b6e1c183588593201432e426f89aa0a0433d426d8d721f7433141f1871e139a0bdc06d0b9905e60bc817b02b604b419588cd03e109ae0ae886a83a713c4121824d0792193c38041a389aa1134099848f0f1a1862090c21b0cb5045e1c7845903a102fe2dc83470ee602fc079825308ca162205fc7010cf623bc08b818b0cf61c044778117017e0e9c3b640bf81e602fc0908593008a158a090c4ef100a1adc0f585f70f621f342f880df092203cc31a83e505e2) (ReplayFast.packedGroup 6 0x19e403380ff092a046c1e9815d02fa0d242fb88e50cce1f343d8812d08b2138c273411b89aa1254221859d07a503fe07086610f9217fa07dc42d085604ec097851e812302441cf409584a2151416a409181f603cc33b867b06a20e1c04a867907ae0384330850b012211241f285e10f3a122c04c40fb81e619dc33d8351012a19e4070866101fe03ec110865c81ff03cc10c867681c303cc33b821d01fe197204ac5050cf5019e173893c8007122c274843f0006242443d800480c7182408d40058fe6138429d86fd10d620840b18161012a0474059811b000a0cf42b44005822a058c033806309fa038400282990599000e2708003000e07dc0fc82990e5203da026c4c10099055628b877102aa1b4c05f82210d35055628b81aa82a70874369414780821a52038c33b00e20d32093c2b7024d05060408574800f0614003404b832e012a09fc45f000d04de2cc8006824b108c003411b8842001a088c82f000d00f601e80068203073c00340f7832e051a01fc03f000d03b609f80068187075400340af84ce001a035c25f000d01561308006808f1d0c0208695008e195402a8091015e0dc41c583770e321d3c1c0806a815f195406185e10ed6010434a845b11c202ba061c0410d2a085c373861909ae082c45c874e81231dac32a80910bc21e741c3865500821a5422d809107ae178404c8495015f001c130880081331fc449381948123010434a845b0806085c3a786e711721db202ac31f09aa010434a8451008e19543a184bd070e139c2f087930fe204dc02a406b842e1b9a02ac0410d2a1c14314892b0f6619d407b806d0fc60f6433283cf07aa076a026c7d5000d011e02082210d29010647d8769008e195403581d90081011e47d87690082087c0ec86cc808323ec3b480410d9a015404c86e680830444061804d0df6010433a88fb0ed2244402382610ed6001c27783df0b1a17dc3e680af0caa01a404086e703f213640968495022e0d0438c809101aa0cac14f801e815f1bec0208675018623ec3b480470ed616342fb87b10726086437380af09ce1354140876c815f23ec057876881870d443b6409980d2087c32a4055809a23ec3b480550d9a0264040811a8133015404c404d91f61da407680c311f61da4076811b0222049447d876901da13643a186fb008e1dac277890f0fc6055c02687330e320e2c080411182221bea092c76d11f61da407684d90e861bec020867506a20e1c08885050ed613bc029895a8237086432a40ed91f61da407684d511f61da402086750df61d0c37380690caa02bc08880750eda14143b5818f06a1040647d87690082046c33a40ed91f61da402086fb0e861b9c0348655043e1b3417881010e320ac441b88fb0ed20e34020867501da1daa08dc11b0ed504460208675048a090412480070d9a206c3b540af8e66014c0a04041815e195447d87690082087c366406b80d61b32057c0690dce02bc02a86cc815f243c2cb40998d9a243c0fc406b80d20ee202ac8fb04261da2023c3e10fc501061318910805b061c003401d82e605d4017801c80530684003400d873e01dc1b88387071e0df410e802d0426011c37086df0db222ec0f88663005e01042728029012e15c40e686e70dda003440387cd0bee0cf40d9400d808e1b6401781cd0dce1b5c36f8007038e05240a9832b00ae0b8402c807f0cc6141437583df091616fc245800d0be217e43cd849f086e10e425382c10126035c2bf84bf0a860712014c02f11a202bc058866300da0cac08885710396054c0e681c702e61b9c0038125100e00a43e686d50bee09ec19e81bd0dd6141412c818d00d5011e034868d0d1e1a1c04c8384805b084c1c984e10c820374016864304f21ed2016c3930efa0e3c3238041042619040d8865909de138406e8159005a001c24a81390f2a0d02016c5750b7605540238283005a071a020c37d07260e1c1b881d1008206c432c4041843a084c0eb824100aa01a407f80410dd5075e109821d03ae1bac28286ec83af01a434789350d050746109837d071e090c12681d103ae087410981dd00d203fc37086d903e301fc48541dd89fe1a3a0ebc24d0486084c1c984e10c82190c06e80f50c7107461be83870de6123439e89350dbd056e0ad863e838702242d381b9857201820d8c5050cb506be24785ac835b09e40d841ab843e1dc20d4c84f0c85064e25f81a90971064617381f6831300641728646830b09842e9800482cb11740af88891149057e22e81f082b72424367839306a21b4a07ec48b1149022e12a800680831b7c03f804104e20f9c0c240158882122c27786d30fe601dc0f182430a76056c2f885f7026204f43cd861f01161f3400a842b055a049c3a4880b00361c7c1948833094a0aac3aa846911220e6c07e8355023d056e277837f04861b4a072c0e501e619da093c2b1056a01ca079c5090cf50396072867902b603cc07f866081e713bc0b480f30cc60b240938247000d03ce197830b09b213bc245845303ae07f4079415b81ca19e42778453044a08f407f866104c2049c33184d9043218e40ad866d031203ce1a880f282b703fc1878660824f03fc330806904de18e442683950cce01142b440ff843e084c31c80690cc503960b480e50cc6084c191866081cb039418e866081cb01a410f863880bb017420b40d18782)) (q (ReplayFast.packedGroup 6 0x13b40b7409b890606da04bc38703dd024626a82e28113115407e408388ae06ba004c00906250106020892880ff0694001407991fa195a035c079000500ee03580648017002c01d4079805a0a3a03ac07709de078c30f405380a60e7a033c0e700c901860b480dc80ab085c35c405192121b3a01ac0770f050086041806480231eec1328699006e051c02a82530d0607ac2fb87b10f9a0084008868d00a201841f280350c760e4c02640618ab60b74001405184ca1a6401b814700aa094c34181eb0bee1f3401080110d1a1a0410c863b0c9600d6040835b055a12541da402184ca1a64129868300aa0044346837100420e5c18c868f0d0e135c0278035028d013e0f5845d0b3900d61d38021847a0044346801304ca1a641298683004218ec1ef810900ce17ec2da803507321a1c42e8049828e00de2858002806b099434c801304a61a0c1ef80670bee1ec434784030006114c03c402189de0e0c1d6839d07be1a1c34784d7022d004e131806480231eec11e826500aa098c129869900ca1a0c1f184ef00260e3403a833500060d4401082d1000601d41c684ef07c6042424083f70f0e1edc2fe854d0aa2086408280cf0d020ae401a8037101e169c04685390022029a010c075071a13bc343804d0212120441f80208027099434c82530d06098c03280550f7608f402683870236013c001868f070e0f8c24085f7107a01c42fd85b50bfa13142f880df0aca18ec27786070d0a22e434084d903ca256c009804904ea09dc0288231017601fc3d1840f00c2031c06481df0fca0bfc2c8830d05a60bac0ce82c7096a107203fc2b90b52022416280798a16051a028c3e3090217dc41e80710bfa15442fd84ef0c0e1a140c08227030601e42db82b90b4e1694291805105d101e62da83e30c0e1a141e280610a4a0bac028c079019901260f2822b045a080c0c0817f017602dc0a885550a8206e4024401383ca08040758013045608b42a5853d02fe02ec0e1404f870e0f8c24085f10b3e13bc270834309ae0cdc1b9869b11520b44027891d0d01013e0f381fd101e088c046856706c615f4154404d86a2000a018c509000500ae1eb84fa804b04b442c814280430f6419c80d30b621784264841709ce0b4c1a940158056013a001c635009a1b4c03b8003002a1dc428b876d041e084434d865b00621d2440587b900420b3c1d7871f087e232c3f9877303a624fc012875506de224404b811f05e616f441d402586520dec1618605055a0acc02884fb10da17c42fb85f90b3e12b43e6849f004a23fa028c3cd07be0d5c025c07f00c900c600a8771123e00c41eb80150ee2145c02686d303a6000c108865b041e1a6c3b681e10032122c38f809b09f60edc01785fd0bee1eb43e6804b054604040bd80b2809700bc47985cb02f100c600a818a804300540484017815e019200ac003009a027a001c0ab0ee6012c001869b0dda01a432d8155028e038438f83910652005c00a85610a5a16d42fb80d8802f012c00186ed0d3601a432d8155028e038438f80ab0ee600643a4401581c2005c37680030d3601a432d8155002a05740b38031059601440dd401581ca012c00186ed0d3601a432d8155028e038438f8329002e02ac3b9804d0da6074c03b844b002a237c3aa82c3028a0084052894f00ca03d406d87010be2224c406889881cb012c00186ed0d3601a432d8155028e038438f8329072202ac3b98581095a1e742d980d981b605ac032401581c21c7c00b80ab0ee6012c00186ed0d3601a432d8155028e013436981d310e20e8400a80d881c3005c00186ed0d3601a417240db81561dcc00186ed0d3601a432d8155028e013436981d301ea1c04277854e81b31c0405fc0f500c902ae27886ed000602ac48f816c8157138400bc04d002e1b4a025c04d0da61fcc00bc77107de000c34d80690dd90016220848b1285000e02686d312c2000c376804d0da60484032850f0ee600140b8847b09de013436981d30a2e1db409a8016800b143c3b985170eda124402686d303a605a43f9804b09f614ec1eb847b0e92095c0d6807f075e0012025c5170eda01342fb85f90f9a127c043871f076e012c0554087838212442304003810e1bb43b885170eda013436980910ee6093422b81350916086c32d80bf0e920ebc3f983df09f603642fb806d0f9a14dc00140bf849a0f8c03d80d88123143c3b8408782a6013607080bf0d36116c02680db01c202fc34d8265010e088432d4087810e218c3a44087817e1a6c07083c7068603fc032804d01c202fc34d845b01221fac3d984bd00da0f641c380f7010e048c2c3875509ae1f4a070c77101c2039432d40e1831604743b880bf0d36001c09985170eda143c3b9824f067a253c1d985f70e3e14bc3e680e1015a08343a4411d80ca03fe13187c30ac503963f980e501e724ac03240e5923e001c28b876d067a17dc2fc87cd093e001c05f869b0a2e1db40e08457015a03f429340e1800e093c28b876d092202fc34d83670eaa1fcc1d0871f015a0a2a048c773062a116c471804c80cf09244084065812219b4079867701c2198407f829700ce197411082170c72198c04087b300ca19e433784d706fa116c2fa406781c21984048866d00ce0c3c31c406781c21984033811d01ca19d208ec0f30cee0864331829707260384330893d04ca) (ReplayFast.packedGroup 6 0xdf410b87110e2620ac36c400b8e361dbc05687cd0ba2021c005401181560094001804d002a110c26a80470d0e1a64008838f092a03f408c812d0219011e00a84d50886138405580250006013401b8147091e013c1c7815f065204642ef85e10bce04b43cd87f1093e206425f81bf003a052412d806501fa1d1c023875280cb004c086404f809a005401b8147091e01a426a844301560094001871d009e019407e871106e2020402383f10141013e026801300fa04340968119070e034c3884047873a21a200ac04d000600940558037028e1104247801509ba011c19480310c5a1dbc00c874510c6020407b823d04a602242ca85f10bee17e42fd86fd073a1e6c28c87cd093e16d43a8825b085612e4068833f02960332023c0310e350096001804d008e110c26a80ab00e2123c08e86bf0da20e3c0b2804f01fa06fc35d80dd004901c6024813300e21afc368838f011f125408c4071843a0122023c003009a014402380ab004e201c0e087cd0ba200c4002404780a2013402488070f9a17dc03880468113034c3a24047900e1f342e885f7091e000c02680dd015600c438d876f011214ec0df86fd004b031c06d40158062008a002c71b01121dba001c04d000a011c247808f0006111c0d187cd06fa085c2fb80ab01e60cf43a980150dd5000e0268047011e1354220848f000a000c0558699004a093c07e8371070e257c3464025800602ac34c800500220134023808f0882123c086812d004a04643e683870bee0f4c17d408f808e123c00280310006013434b813301561dbc48087cd0bee0cf41e9807d0321011e002804d008e012405580370ed6020e24a824f07be16fc0564047806200dc009876910c6011a002c003009a0014041808f023a19fc0d1837d00aa1b1c05d8852811f01340028049011e00dc366408f843a020e0288027100e1f342fb8071867a01be018806e801700dc3b440058006013406e8071000a047433f81a306fa015406486c6800b110424780510272201c2e187cd098a17dc2e8808f03fa00c401180ab0e0e1dbc0e0824b000a026c1e880830016067a047c0510f76083c01886e880e3009c01b8147043a1b32013c03708cd000e168804d02d201a40138037028e110404784d5012207ec0328071025a000c07e88a10e8d000e026802702d200dc0a3808f012207ec038812d1142023c026837d06e2009c0b48037028e02440fd8071025a0b44034806509aa11042478031005e0c5c30e86df0e7a0f7c19e85f10bee17e42fd85650f361f3424f85b507e6038c00180690dbe09cc063829d05361bcc058801d03ca023408a407185a201a4032848f11fe1f342fb833d05be1d1a032c4d50882123c1ec838707ca046407e85df0bc217a4097813b0c621c24375859f0f361e4c46c85b507e601c415a82c5000215ec0da88c300ca0ffc04980c4812301340b48037028e023c08e84d50882123c01380690c1e1af435c80ab0da2093c1ef833d01fa17c42fb85f90bf60dc41c3837d0f361f3424f85b50d8e0fcc47f80e3025a04bc09d80a7000705a40a38031005e01340018149003a10f415189488007135422082d1012210e425182c10126000c052857f07f6077c0838412814f09cc063811303ca146404f83b101720cb2047c169006e051c220848f009a009c01880690dd21c1c31684dd011e014407a876f067a17c42fb879b0f9a23fc215812d025e22843a281270a3208a2047c031004e201c3e685f7067a01be055876e804f00bc0b480dd006e051c24780ab004e035c037801300fa0434059812d06e20462037c11d0da21b1408e86bd0c1e1354247838707ae0d7c1f28119023602f427685e70d7608f40cd849f018e03e407482a4804f02ac0b480dd006e051c018876f004e014400980ea804f123c09c880704961f3400285f700da009c1708744804f092c015400989aa114c247839302120f9408c85df0bd617842f485e7025e04ec3cd85330f261fc42da849f08561e04071811f01f6009c004806f0ae6029c269851d0432023a08fc1270bdd04762478139001a046207ec495049e0f7c07e4099870e026208cc44309aa217a08ac149040503ae03e8232819b1294153408f829e023c049406581d610041b0403b80960eb4032893b0075032642980c9019a08ba089c6150d75043e218812481c302ec02a40d984a608d205ec453091603f201dc03b01790326064830681af012c17040958f3a025427d40bd80d602f402b40958f3a1fc421584f3090a0ad427684ef01290196070806500ae00ec035406781ca039c0358056807f036401f8066817b035c01d80bd046d043603e81f280730c9401c410584ea0bb446b81a680831ccc02084550e35007e00f832a81b7036c15240d386e212da067c0d3019e015a07fc6eb04261b4207ec57709cd026604c881680ab22ec02a867e8073125c1ee8039055e0c0a07ac05104ca0822057c0af01ea05dc11a40f783d60cf4010819081eb02bc0014065821a0192073c10f00c900f601e806481cb046403240e18226019206ec11500c9036e12b806480fb01f4032403f807e019206cc3eb00c902f605e80648007140400140d78522000a069c2890005033e1438002819b0a4c00140c9852a000a063c27f000502ee1428002815f0a3400140ab8a0a000a04cc79d0131029625980d6813f))) (q (q (ReplayFast.packedGroup 5 0x1341ef84f10002004c37e80c7011600c401b8697124604dc27d8103065617f40168551047202d431040138006013400087bb006e051c245824d005617dc3e685f100ea1e6c03d8585026204f4096801903c613bc1ef810100621c6c479843f05ee00c4005862d00e610a2008c00309e200040268011002600dc0a3801b0c7e18ec03b8101002a190c27783310049005600b80c7002a0a9200dc1470916008403b801b09de090c012c00d1099006e06e8147002e009400d8683018e00ec1528687037e059200dc0dd002e006a012c68d0de6031c09b402181ba005c33f86c5003704dc02580d7019e00fc0f4803d0181005600b80668027005c01880370d2e195c3a2810101ba012c06b82a5007e07a4067803d115900460018001009a0f5c0088387099a00dc0a3809709161af431f867f012a01a42f0803509cd00460008003009a00c401b86970cae051c00c871b005e1f8409581108007000400185d5000204fa007c1ad00c5002e06a88f2801304dc035832a800701bc05586d1002a01bc05586d1124a01a407f4001873e0134001800b01560004004800f01061e7a007c13303ce00dc00780ad011e1f341c983870bee19540f58042801f19643b583930345002600084d5088602ac0058003009a00dc0a3848f0022002407e833d049e0f7c1b88393071e12343be85f10bfa17dc2fc863b0c8a180432380df0f3615443e6849f0b2a2404071806d028204b40978045013a06a432082c109de07941f98439034e07fc083809f0456066407c4009891e110c31886590e120e4c084800907ca0464194800f0bbe17a42f3812d025e037c2da849f0072213c44d805d01c612e425f81930fda1bfc252819906d60bac07780a8802301340008003001602ac01b8147091e13542218011004a0e4c047811b025a011c009801b05f5004e00981e703e6006c1368021017e1bca023c443009a135410c8025802618ec00d864d004224840f9401b87ae0262008c0130af21a62000c0ab0016000c0268037000205a401886570ede1da405687cd0bee07ac37e80c701b204a410a82070dd100060a380110062195c3b7824f00021bf4129894680030424220848f0e0e18b43b78023067a0f7c27781e50be217f42fc837f0f36154424f812f02760fcc06580e3020a00041d880b7036900460098031128d002e001804d0016138422184d5015600440ad86d1011e03f408d81330d7619fc05f805e8023004400ac21f0cb1004609c800d011d002e0018051001600c4030400b800600c40b6805e8007013400180ab002204cc018800b002a0e3c0d1808f006e1daa00ac13300361c7424a8119070e) (ReplayFast.packedGroup 4 0x154070810f05490026002800b00a204d4001804d00120f7c126802708ae122c45740098006000400b803101ba00dc3b48321026a13bc12181c906fe02ec15280c302c50016001804d00220f7c0028009001a18fa004c00300020134009867f002a002408940158006013400080130cfe00dc0a3848b00a601a401a86b90202183c27083df049213bc2c680bd06be045c2f885f70bf60dc41be86c50d7e1e6c3e685b50d8e00bc1cf837f07e604b400e8149087210dc16080a5125e21b41fd814d0825004e1ef800d849a012403b800d017900160088051000a002e0188656800b004c02487bb0002001437e8009818e022c004400580020134001824d07be122c27d85fb0b6a17e424f85f101be13c427781e3006218b400a800b0e36001419481930972006c251814d00fe104a005c74503c6040412683df091613ec2fb87cd0bfa154403b802f0f9e002c08182a1003201a4080824d120204b40b98085005207b4019400b805e008c31684ef02020f7c24584fb0bee1f342fe85510be21e6c2b282e1016201b43f0808d01da04440058149087210dc10183f30582029413b886f05de042c02d401b84e6033c1168059016e0bba00cc0d5003d00560008101095e110402088b30015004e001804d002618ec32b818900f1004e03d8003049a)) (q (ReplayFast.packedGroup 2 0xf2c49b400d849213bc05e882702b2258a005c00900a200141108001000a002400b89090cfe1fa405d813701ce039444180568013001410f800504360014018816d0fd100160018001009a00140b4800908b6087431f800b00aa02ec00686bb0116003a006c58d0bee1ec420188530d8d002e0b4801701ba) (q (ReplayFast.packedGroup 1 0x1441108003009a002c1ef800900a20014051815b1212000433f80370d9a1fa40078113049200344a8400f81760404045882104d6214415280f1015e) (ReplayFast.packedGroup 0 0x400380050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2186721 : (runProg 6 (evenMask 217) (s2186721,get4 s2186721 0) p2186721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h50 h58 h63 h64 h66 h73 h96 h113 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2186721 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 Z1347 28),Z2389,Z3895⟩,⟨Z482,(R u96 Z1584 96),Z2753,Z3982⟩,⟨Z754,(R u37 Z1907 37),(R (R Z3263 u123 123) u125 125),(R Z4064 u63 63)⟩,⟨Z1028,Z2231,Z3653,Z1028⟩⟩,⟨⟨Z141,(R u28 Z1414 28),(R u121 (R u113 Z2529 113) 121),Z3923⟩,⟨(R Z545 u73 73),(R u128 (R u96 Z1648 96) 128),(R Z2802 u114 114),Z4001⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),Z3319,Z4114⟩,⟨Z1123,Z2257,Z3722,Z1123⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1506,(R u50 Z2648 50),Z3943⟩,⟨(R (R Z647 u69 69) u73 73),Z1765,(R u128 Z2894 128),Z4023⟩,⟨Z892,Z2086,Z3385,Z4135⟩,⟨Z1195,(R u37 Z2287 37),Z3782,Z1195⟩⟩,⟨⟨(R u7 Z343 7),(R u96 Z1537 96),Z2666,Z3962⟩,⟨Z699,Z1867,Z3052,Z4042⟩,⟨Z958,Z2193,Z3569,Z4158⟩,⟨(R u57 Z1239 57),Z2347,Z3859,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2427,Z3900⟩,⟨(R (R Z490 u66 66) u73 73),(R u96 Z1589 96),Z2762,Z3988⟩,⟨Z771,(R u101 Z1936 101),(R u128 (R u96 Z3297 96) 128),Z4099⟩,⟨Z1054,Z2236,Z3663,Z1054⟩⟩,⟨⟨Z184,Z1468,(R u50 Z2560 50),Z3931⟩,⟨Z581,(R u37 (R u1 Z1672 1) 37),Z2853,Z4008⟩,⟨(R u65 Z849 65),Z2028,Z3328,Z4119⟩,⟨(R u7 Z1139 7),Z2262,Z3754,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1510,Z2652,Z3949⟩,⟨Z654,Z1799,(R u57 Z2921 57),Z4027⟩,⟨Z917,Z2132,Z3425,(R Z4139 u63 63)⟩,⟨(R u96 Z1210 96),(R u101 Z2311 101),Z3801,(R u96 Z1210 96)⟩⟩,⟨⟨(R u71 Z367 71),(R u96 Z1542 96),Z2681,Z3969⟩,⟨Z705,(R u37 Z1873 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4047⟩,⟨Z970,(R (R Z2217 u105 105) u123 123),Z3589,Z4162⟩,⟨(R u28 Z1291 28),Z2370,Z3863,(R u28 Z1291 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u28 Z1397 28),(R Z2458 u64 64),Z3904⟩,⟨Z512,Z1595,Z2768,Z3992⟩,⟨(R u96 Z790 96),(R u101 Z1941 101),(R u128 Z3304 128),Z4105⟩,⟨(R Z1073 u69 69),Z2241,Z3696,(R Z1073 u69 69)⟩⟩,⟨⟨(R Z189 u66 66),Z1472,(R (R u50 Z2567 50) u58 58),Z3935⟩,⟨(R Z597 u92 92),(R u50 Z1726 50),Z2862,Z4013⟩,⟨(R u50 Z873 50),Z2055,Z3338,Z4126⟩,⟨(R u71 Z1167 71),Z2266,Z3759,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1521 u32 32),Z2656,Z3953⟩,⟨Z682,Z1818,(R u57 Z2928 57),Z4032⟩,⟨Z940,(R Z2142 u58 58),Z3458,Z4144⟩,⟨Z1220,Z2332,Z3828,Z1220⟩⟩,⟨⟨Z447,Z1546,Z2692,Z3973⟩,⟨(R u71 Z736 71),(R u101 Z1889 101),Z3158,Z4055⟩,⟨Z1002,Z2223,Z3620,(R Z4166 u63 63)⟩,⟨(R Z1313 u58 58),Z2377,Z3873,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u28 Z1404 28),(R u128 Z2464 128),Z3919⟩,⟨Z529,(R u128 (R u96 Z1636 96) 128),Z2773,Z3997⟩,⟨(R u96 Z798 96),(R u37 (R u7 Z1974 7) 37),(R u128 (R u96 Z3309 96) 128),Z4110⟩,⟨Z1077,Z2251,Z3710,Z1077⟩⟩,⟨⟨Z267,(R Z1497 u125 125),(R Z2618 u49 49),Z3939⟩,⟨Z605,Z1734,(R Z2880 u64 64),Z4017⟩,⟨(R u50 Z882 50),(R u57 Z2070 57),Z3353,(R Z4130 u63 63)⟩,⟨(R u71 Z1174 71),Z2270,Z3775,(R u71 Z1174 71)⟩⟩,⟨⟨Z334,(R u96 Z1530 96),(R u50 Z2661 50),Z3958⟩,⟨Z689,Z1843,(R u57 Z3003 57),Z4038⟩,⟨Z948,(R (R Z2166 u105 105) u122 122),Z3545,Z4149⟩,⟨(R u96 Z1225 96),Z2342,Z3837,(R u96 Z1225 96)⟩⟩,⟨⟨Z458,(R u96 Z1580 96),(R u37 Z2703 37),Z3978⟩,⟨(R u71 Z746 71),(R u101 Z1896 101),(R Z3183 u58 58),Z4060⟩,⟨(R Z1021 u92 92),Z2227,Z3642,(R Z1021 u92 92)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2381,Z3877,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1367,(R Z2408 u63 63),Z3896⟩,⟨Z485,(R u96 Z1585 96),Z2755,Z3983⟩,⟨Z758,Z1931,(R u128 Z3291 128),Z4087⟩,⟨Z1032,Z2232,Z3654,Z1032⟩⟩,⟨⟨Z156,(R (R u28 Z1415 28) u32 32),(R u121 (R u113 Z2532 113) 121),Z3924⟩,⟨Z546,(R u128 (R u96 Z1652 96) 128),Z2806,Z4003⟩,⟨(R u65 Z840 65),Z2011,Z3321,Z4115⟩,⟨Z1124,Z2258,Z3739,Z1124⟩⟩,⟨⟨(R u7 Z306 7),Z1507,(R u50 Z2649 50),Z3944⟩,⟨(R (R Z651 u69 69) u73 73),Z1773,(R u128 Z2896 128),Z4024⟩,⟨Z895,Z2117,Z3386,Z4136⟩,⟨Z1198,(R u37 Z2294 37),Z3783,Z1198⟩⟩,⟨⟨(R u71 Z361 71),(R u96 Z1538 96),Z2667,Z3963⟩,⟨Z701,Z1868,(R u28 Z3061 28),Z4043⟩,⟨Z961,Z2194,Z3570,Z4159⟩,⟨(R u57 Z1242 57),Z2348,Z3860,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2432,Z3901⟩,⟨(R (R Z491 u66 66) u73 73),Z1590,(R u50 Z2764 50),Z3989⟩,⟨Z773,(R u101 Z1938 101),(R u128 (R u96 Z3299 96) 128),(R Z4101 u63 63)⟩,⟨Z1058,Z2237,Z3665,Z1058⟩⟩,⟨⟨Z185,Z1469,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3932⟩,⟨(R Z593 u92 92),(R u37 (R u1 Z1677 1) 37),Z2855,Z4009⟩,⟨(R u113 (R u65 Z853 65) 113),Z2031,Z3331,Z4123⟩,⟨(R u7 Z1148 7),Z2263,Z3755,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z319 71),Z1518,Z2653,Z3950⟩,⟨Z675,(R Z1813 u97 97),(R u57 Z2922 57),Z4029⟩,⟨Z932,(R Z2138 u58 58),Z3427,Z4140⟩,⟨(R u96 Z1213 96),(R u101 Z2317 101),Z3823,(R u96 Z1213 96)⟩⟩,⟨⟨Z386,Z1543,Z2682,Z3970⟩,⟨(R u7 Z710 7),(R u37 Z1879 37),(R u57 Z3110 57),Z4048⟩,⟨Z982,(R Z2218 u105 105),Z3593,Z4163⟩,⟨(R u28 Z1299 28),Z2373,Z3864,(R u28 Z1299 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u28 Z1398 28),(R Z2459 u64 64),Z3906⟩,⟨Z515,Z1597,(R u50 Z2770 50),Z3994⟩,⟨Z795,(R u37 (R u7 Z1962 7) 37),(R u128 (R u96 Z3305 96) 128),Z4106⟩,⟨(R Z1074 u69 69),Z2242,Z3706,(R Z1074 u69 69)⟩⟩,⟨⟨Z247,(R Z1494 u89 89),Z2594,Z3936⟩,⟨(R Z598 u92 92),(R u50 Z1728 50),Z2865,Z4014⟩,⟨(R u50 Z877 50),Z2056,Z3339,Z4127⟩,⟨(R u71 Z1169 71),Z2267,Z3760,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z328 71),(R u96 Z1527 96),(R u50 Z2658 50),Z3955⟩,⟨Z685,Z1830,(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z4033 u63 63)⟩,⟨Z944,(R Z2143 u58 58),Z3498,Z4145⟩,⟨Z1221,Z2335,Z3829,Z1221⟩⟩,⟨⟨Z451,Z1553,Z2693,Z3975⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),Z4056⟩,⟨(R Z1017 u92 92),Z2224,Z3632,(R Z4167 u63 63)⟩,⟨(R (R Z1335 u89 89) u92 92),Z2378,Z3874,(R (R Z1335 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u28 Z1408 28),(R u128 Z2473 128),Z3920⟩,⟨Z538,(R u128 (R u96 Z1641 96) 128),Z2788,(R Z3998 u63 63)⟩,⟨(R u96 Z800 96),(R u101 (R u71 Z1988 71) 101),(R u128 (R u96 Z3310 96) 128),Z4111⟩,⟨Z1087,Z2252,Z3712,Z1087⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1498 u89 89) u125 125),Z2630,Z3940⟩,⟨Z609,Z1749,(R Z2881 u64 64),Z4018⟩,⟨(R u50 Z883 50),(R u57 Z2074 57),Z3372,(R Z4131 u63 63)⟩,⟨(R u71 Z1175 71),(R u37 Z2278 37),Z3776,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z337 7),Z1531,(R u50 Z2662 50),(R Z3959 u63 63)⟩,⟨Z691,Z1848,(R u57 Z3013 57),Z4039⟩,⟨Z950,(R (R Z2167 u105 105) u122 122),Z3551,Z4150⟩,⟨(R u96 Z1226 96),Z2343,Z3841,(R u96 Z1226 96)⟩⟩,⟨⟨Z459,(R u96 Z1581 96),(R Z2722 u49 49),(R Z3979 u63 63)⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64),Z4061⟩,⟨(R Z1022 u92 92),Z2228,Z3644,(R Z1022 u92 92)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2382,Z3878,(R (R Z1339 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R Z1388 u89 89) u92 92),Z2409,Z3898⟩,⟨(R (R Z487 u66 66) u73 73),(R u96 Z1586 96),(R u50 Z2758 50),Z3985⟩,⟨Z759,(R u101 Z1932 101),(R u128 (R u96 Z3294 96) 128),Z4095⟩,⟨Z1050,Z2234,Z3658,Z1050⟩⟩,⟨⟨Z162,Z1447,(R u50 Z2553 50),Z3926⟩,⟨(R u28 Z560 28),(R u96 (R Z1653 u92 92) 96),Z2807,Z4005⟩,⟨(R u65 Z843 65),Z2022,Z3322,Z4116⟩,⟨Z1126,Z2259,Z3752,Z1126⟩⟩,⟨⟨(R u7 Z315 7),Z1508,(R u50 Z2650 50),Z3946⟩,⟨Z652,Z1787,(R u128 Z2899 128),Z4025⟩,⟨Z901,Z2119,Z3388,Z4137⟩,⟨(R Z1203 u32 32),Z2299,Z3784,(R Z1203 u32 32)⟩⟩,⟨⟨(R u71 Z365 71),(R u96 Z1539 96),Z2679,Z3964⟩,⟨Z702,Z1869,(R u28 Z3072 28),Z4045⟩,⟨Z966,Z2195,Z3572,Z4160⟩,⟨(R u57 Z1248 57),Z2359,Z3861,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1392 u92 92) u123 123),Z2435,Z3902⟩,⟨Z493,Z1592,(R u50 Z2765 50),Z3990⟩,⟨Z785,(R u101 Z1939 101),(R u128 (R u96 Z3300 96) 128),Z4103⟩,⟨Z1064,Z2239,Z3670,Z1064⟩⟩,⟨⟨Z186,Z1470,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3933⟩,⟨(R Z595 u92 92),Z1712,Z2856,Z4010⟩,⟨Z864,Z2034,Z3333,Z4124⟩,⟨(R u71 Z1158 71),Z2264,Z3756,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1519,Z2654,Z3951⟩,⟨Z677,(R Z1814 u97 97),(R u57 Z2924 57),Z4030⟩,⟨Z935,(R Z2140 u58 58),Z3433,Z4142⟩,⟨Z1215,Z2329,Z3826,Z1215⟩⟩,⟨⟨Z440,Z1544,Z2683,Z3971⟩,⟨(R u7 Z723 7),(R u37 Z1880 37),(R u57 Z3111 57),(R Z4049 u63 63)⟩,⟨Z999,(R (R Z2219 u105 105) u123 123),Z3604,(R Z4164 u63 63)⟩,⟨(R u28 Z1302 28),Z2374,Z3866,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u28 Z1402 28),(R Z2460 u64 64),Z3908⟩,⟨Z525,Z1598,(R u50 Z2771 50),Z3995⟩,⟨(R u96 Z796 96),(R u37 (R u7 Z1971 7) 37),(R u128 (R u96 Z3306 96) 128),Z4107⟩,⟨(R Z1075 u69 69),Z2243,Z3707,(R Z1075 u69 69)⟩⟩,⟨⟨Z261,(R (R Z1495 u89 89) u125 125),(R Z2615 u49 49),(R Z3937 u63 63)⟩,⟨Z599,(R u50 Z1729 50),Z2866,Z4015⟩,⟨(R u50 Z879 50),Z2058,Z3351,Z4128⟩,⟨(R u71 Z1171 71),Z2268,Z3762,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 Z1528 96),(R u50 Z2659 50),Z3956⟩,⟨Z687,Z1839,(R u57 Z3001 57),Z4034⟩,⟨Z945,(R (R Z2164 u105 105) u122 122),Z3505,(R Z4146 u63 63)⟩,⟨(R u96 Z1222 96),Z2340,Z3830,(R u96 Z1222 96)⟩⟩,⟨⟨Z453,Z1564,(R Z2694 u114 114),Z3976⟩,⟨(R u71 Z742 71),(R u101 Z1892 101),(R (R Z3180 u58 58) u64 64),Z4057⟩,⟨(R Z1018 u92 92),Z2225,Z3633,(R Z1018 u92 92)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2379,Z3875,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u28 Z1409 28),(R u128 Z2475 128),Z3921⟩,⟨(R Z540 u73 73),(R u128 (R u96 Z1642 96) 128),Z2799,Z3999⟩,⟨(R u96 Z801 96),(R u101 (R u71 Z1997 71) 101),(R u128 Z3311 128),Z4112⟩,⟨Z1100,Z2253,Z3713,Z1100⟩⟩,⟨⟨Z287,Z1500,(R Z2645 u123 123),Z3941⟩,⟨Z628,(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2884 u64 64),Z4020⟩,⟨(R u50 Z884 50),(R u57 Z2076 57),Z3382,Z4132⟩,⟨Z1177,(R u37 Z2281 37),Z3778,Z1177⟩⟩,⟨⟨(R u7 Z340 7),Z1532,Z2664,Z3960⟩,⟨Z696,Z1865,(R u57 Z3014 57),Z4040⟩,⟨Z952,(R (R Z2168 u105 105) u122 122),Z3566,Z4151⟩,⟨Z1227,Z2344,Z3854,Z1227⟩⟩,⟨⟨Z478,(R u96 Z1582 96),(R u113 (R u101 Z2732 101) 113),Z3980⟩,⟨(R u71 Z749 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z3209 u122 122) u125 125),Z4062⟩,⟨Z1023,Z2229,Z3647,Z1023⟩,⟨Z1341,Z2383,Z3879,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2420,Z3899⟩,⟨(R (R Z488 u66 66) u73 73),(R u96 Z1588 96),(R u50 Z2760 50),Z3987⟩,⟨Z762,(R u101 Z1933 101),(R u128 Z3296 128),Z4097⟩,⟨Z1051,Z2235,Z3661,Z1051⟩⟩,⟨⟨Z164,Z1461,(R u50 Z2557 50),Z3930⟩,⟨Z568,(R u37 (R u1 Z1666 1) 37),Z2813,Z4007⟩,⟨(R u113 (R u65 Z847 65) 113),Z2025,Z3327,Z4117⟩,⟨Z1128,Z2260,Z3753,Z1128⟩⟩,⟨⟨(R u7 Z316 7),Z1509,(R u50 Z2651 50),Z3948⟩,⟨Z653,Z1788,(R u57 Z2919 57),Z4026⟩,⟨(R (R Z913 u66 66) u114 114),Z2126,Z3390,Z4138⟩,⟨Z1209,(R u101 Z2304 101),Z3786,Z1209⟩⟩,⟨⟨(R u71 Z366 71),(R u96 Z1540 96),Z2680,Z3968⟩,⟨Z704,Z1870,(R (R Z3073 u58 58) u64 64),Z4046⟩,⟨Z969,Z2205,Z3585,(R Z4161 u63 63)⟩,⟨Z1288,Z2361,Z3862,Z1288⟩⟩⟩,⟨⟨⟨Z61,(R u28 Z1396 28),(R Z2456 u64 64),Z3903⟩,⟨Z497,Z1594,(R u50 Z2766 50),Z3991⟩,⟨(R u96 Z787 96),(R u101 Z1940 101),(R u128 (R u96 Z3303 96) 128),Z4104⟩,⟨(R Z1072 u69 69),Z2240,Z3675,(R Z1072 u69 69)⟩⟩,⟨⟨Z187,Z1471,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3934⟩,⟨(R Z596 u92 92),(R u50 Z1724 50),Z2859,Z4012⟩,⟨(R u50 Z871 50),Z2054,Z3337,Z4125⟩,⟨(R u71 Z1165 71),Z2265,Z3758,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1520,Z2655,Z3952⟩,⟨Z678,(R Z1817 u97 97),(R u57 Z2925 57),Z4031⟩,⟨Z938,(R Z2141 u58 58),Z3439,Z4143⟩,⟨(R u96 Z1219 96),Z2330,Z3827,(R u96 Z1219 96)⟩⟩,⟨⟨Z441,Z1545,Z2691,Z3972⟩,⟨(R u7 Z725 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),Z4053⟩,⟨Z1000,(R (R Z2220 u105 105) u123 123),Z3613,Z4165⟩,⟨Z1305,Z2376,Z3868,Z1305⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u28 Z1403 28),(R Z2461 u64 64),Z3916⟩,⟨Z526,Z1605,(R u50 Z2772 50),Z3996⟩,⟨Z797,(R u37 (R u7 Z1973 7) 37),(R u128 (R u96 Z3308 96) 128),Z4109⟩,⟨Z1076,Z2250,Z3708,Z1076⟩⟩,⟨⟨Z264,(R (R Z1496 u89 89) u125 125),(R Z2616 u49 49),(R Z3938 u63 63)⟩,⟨Z602,(R u50 Z1732 50),Z2871,(R Z4016 u63 63)⟩,⟨(R u50 Z880 50),(R u57 Z2067 57),Z3352,Z4129⟩,⟨(R u71 Z1172 71),Z2269,Z3763,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1529 96),(R u50 Z2660 50),Z3957⟩,⟨Z688,Z1842,(R u57 Z3002 57),Z4036⟩,⟨Z947,(R Z2165 u105 105),Z3534,Z4148⟩,⟨(R u96 Z1223 96),Z2341,Z3833,(R u96 Z1223 96)⟩⟩,⟨⟨Z456,Z1565,(R Z2695 u114 114),Z3977⟩,⟨(R u71 Z745 71),(R u101 Z1895 101),(R (R Z3181 u58 58) u64 64),Z4058⟩,⟨(R Z1020 u92 92),Z2226,Z3635,(R Z1020 u92 92)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2380,Z3876,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u28 Z1410 28),(R u121 (R u113 Z2525 113) 121),Z3922⟩,⟨(R Z541 u73 73),(R u96 Z1646 96),(R Z2800 u114 114),Z4000⟩,⟨(R u96 Z803 96),(R u101 (R u71 Z1999 71) 101),Z3317,(R Z4113 u63 63)⟩,⟨Z1102,Z2256,Z3716,Z1102⟩⟩,⟨⟨Z293,Z1505,Z2647,Z3942⟩,⟨Z635,(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2885 u64 64),Z4022⟩,⟨Z891,(R u57 Z2080 57),Z3384,Z4133⟩,⟨Z1182,(R u37 Z2285 37),Z3780,Z1182⟩⟩,⟨⟨(R u7 Z341 7),Z1534,Z2665,Z3961⟩,⟨Z697,Z1866,(R u57 Z3015 57),Z4041⟩,⟨Z954,Z2191,Z3568,(R Z4152 u63 63)⟩,⟨Z1231,Z2345,Z3858,Z1231⟩⟩,⟨⟨Z479,(R u96 Z1583 96),(R u101 Z2742 101),Z3981⟩,⟨(R u71 Z751 71),(R u37 Z1906 37),(R u128 Z3246 128),Z4063⟩,⟨Z1025,Z2230,Z3651,Z1025⟩,⟨(R u28 Z1346 28),Z2386,Z3881,(R u28 Z1346 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2186721 ok2186721)
