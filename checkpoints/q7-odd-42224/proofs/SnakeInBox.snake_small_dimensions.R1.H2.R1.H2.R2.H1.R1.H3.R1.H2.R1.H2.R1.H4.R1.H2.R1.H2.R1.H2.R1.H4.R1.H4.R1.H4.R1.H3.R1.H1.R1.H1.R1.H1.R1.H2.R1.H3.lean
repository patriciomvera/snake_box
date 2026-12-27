import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2461122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 136351656640566) (lf 15235113123) (lf 15235113123)) (lf 55531042021381) (lf 59930430971973)) (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064422562) (lf 139651399532616) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6241755205) (lf 16040960235)) (node (node (lf 117108525670547) (lf 10200743943) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 990909030104334484) (lf 13577312605488510992464)) (node (node (lf 121506572230805) (lf 102265050841116) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472885) (lf 123709890978005) (lf 141304359002361))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 138550948364346) (lf 125906229436579) (lf 125906229436579)) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 1433745) (lf 3277151) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 16913129596) (lf 130303739076749) (lf 130303739076749)) (lf 1695823) (lf 68727060930605)) (node (node (lf 30238650343447) (lf 1105987) (lf 30238650343447) (lf 30238650343447)) (lf 99517816152213) (lf 136903762043093) (lf 1859795)) (node (node (lf 6375858207) (lf 98967589650476) (lf 6375858207) (lf 6375858207)) (lf 35738356211759) (lf 9298167940976811344076) (lf 141303419248833))) (node (node (node (lf 11074183301) (lf 3440955) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 13422362691) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12101532530700077023240) (lf 57731273498697)) (node (node (lf 14027071633) (lf 3457387) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 101553901283135817486237712) (lf 139104396091565)) (node (node (lf 10330320810210796666888) (lf 15436144742) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499289) (lf 9150593986187843240088) (lf 25233924200)) (node (node (lf 53328528777241) (lf 138550008840236) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866527) (lf 140202699612319) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 3342661) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 16107724912) (lf 1400875) (lf 1400875)) (lf 745551) (lf 16175145191)) (node (node (lf 29138736029715) (lf 3424633) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702701) (lf 139653412798566) (lf 11879702701) (lf 11879702701)) (lf 14430134419) (lf 132507192090855)) (node (node (lf 120409073885339) (lf 13087473688) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 53332555817045) (lf 140754468831420)) (node (node (lf 123705863905425) (lf 136351522422836) (lf 123705863905425) (lf 123705863905425)) (lf 17248559295) (lf 123709890961617) (lf 3293455)))) (node (node (node (node (lf 286739) (lf 3522845) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 12482797626) (lf 55528357404707) (lf 55528357404707)) (lf 125907840344261) (lf 1603340847951945764)) (node (node (lf 918820095555379332) (lf 3391829) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055082509) (lf 14362992726) (lf 26941055082509) (lf 26941055082509)) (lf 100344827939109294114897932) (lf 16040943787)) (node (node (lf 117108257235077) (lf 11543085063) (lf 117108257235077) (lf 117108257235077)) (lf 12550824099) (lf 1540282755446259734) (lf 13577312604388730732592)) (node (node (lf 8117414157133615939732) (lf 109961632350236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103915996946589) (lf 121510733455517) (lf 141304358969585))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 109964048269376) (lf 12148056197) (lf 12148056197)) (lf 7896134315035445444742) (lf 131407143526599)) (node (node (lf 927837191354318982) (lf 3440993) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486540) (lf 123159530176596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 909391) (lf 68726792233005)) (node (node (lf 118207768879251) (lf 1695751) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 123709622509721) (lf 1040505)) (node (node (lf 10671579287) (lf 11543273516) (lf 10671579287) (lf 10671579287)) (lf 69823350956063) (lf 53332690034775) (lf 9482761497348356702400))) (node (node (node (lf 1105927) (lf 3326271) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 1695939) (lf 15503646887) (lf 15503646887)) (lf 110514274869385) (lf 66528037642341)) (node (node (lf 1812111379) (lf 3309935) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (lf 132505178579089) (lf 130307497500845)) (node (node (lf 1261025489527685128) (lf 16644104312) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 2039989) (lf 1794139) (lf 140754200363224)) (node (node (lf 53328528744465) (lf 105565196386356) (lf 53328528744465) (lf 53328528744465)) (lf 9371810785588751483038) (lf 1843297) (lf 3547567))) (node (node (node (lf 13490004101) (lf 3342663) (lf 13490004101) (lf 13490004101)) (node (lf 58827831877675) (lf 16913031292) (lf 58827831877675) (lf 58827831877675)) (lf 1679555) (lf 136905372803301)) (node (node (lf 15944596496389) (lf 3539321) (lf 15944596496389) (lf 15944596496389)) (node (lf 132504104607919) (lf 138555109113976) (lf 132504104607919) (lf 132504104607919)) (lf 51132995510293) (lf 132507192058031)) (node (node (lf 837756402579759250) (lf 116558433779736) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 51133398294557) (lf 2089087)) (node (node (lf 8265006124671624741008) (lf 105565330604086) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 581699) (lf 9445746397716005191840) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 55528357404677) (lf 13893058618) (lf 55528357404677) (lf 55528357404677)) (lf 125907571875973) (lf 130307497681093)) (node (node (lf 647185) (lf 3539285) (lf 647185) (lf 647185)) (node (lf 11068532859376786292748) (lf 15302516836) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14027432077) (lf 62129722712165)) (node (node (lf 117110136348821) (lf 12214255623) (lf 117110136348821) (lf 117110136348821)) (lf 20669964324) (lf 122609976533143) (lf 141303419363505)) (node (node (lf 1302559) (lf 117658213859356) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 123709890928797) (lf 141304358904001))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (lf 57729796874311) (lf 1071984270166999238)) (node (node (lf 3288473609) (lf 3539297) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 136353669906516) (lf 3288719403) (lf 3288719403)) (lf 1958095) (lf 132507057873069)) (node (node (lf 118209782210711) (lf 14228185172) (lf 118209782210711) (lf 118209782210711)) (lf 12819292311) (lf 123709622493385) (lf 1040487)) (node (node (lf 14966579351) (lf 13892943916) (lf 14966579351) (lf 14966579351)) (lf 140200686117051) (lf 105785658228184424664121374) (lf 3227907))) (node (node (node (lf 581639) (lf 3440961) (lf 581639) (lf 581639)) (node (lf 1450151) (lf 14362894422) (lf 1450151) (lf 1450151)) (lf 8560262142083443769540) (lf 13282160193960349040712)) (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 132506252353681) (lf 9298240007368015970476)) (node (node (lf 32437673631771) (lf 17046757502) (lf 32437673631771) (lf 32437673631771)) (lf 2039961) (lf 1558297154291458074) (lf 25502392412)) (node (node (lf 123705863954589) (lf 12080242740) (lf 123705863954589) (lf 123705863954589)) (lf 1441187619047604256) (lf 1585320401457348640) (lf 3326217))) (node (node (node (lf 7379382255801213173892) (lf 3490121) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 116561655005256) (lf 129204361732267) (lf 129204361732267)) (lf 1925327) (lf 15638241481)) (node (node (lf 46730922074117) (lf 3391869) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833297) (lf 1531274456545656852) (lf 8855513644349823500462)) (node (node (lf 51129237069845) (lf 126454038577176) (lf 51129237069845) (lf 51129237069845)) (lf 106115557187741) (lf 68725987057741) (lf 141304358887615)) (node (node (lf 2885984291) (lf 12214460470) (lf 2885984291) (lf 2885984291)) (lf 1859779) (lf 15504023779) (lf 3277079)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 125356808634426) (lf 12148056227) (lf 12148056227)) (lf 8412670172896167502018) (lf 8707908163813707907236)) (node (node (lf 647215) (lf 3244381) (lf 647215) (lf 647215)) (node (lf 103915460059301) (lf 16107823216) (lf 103915460059301) (lf 103915460059301)) (lf 15906611405) (lf 68726792478765)) (node (node (lf 7822230218758660702340) (lf 12885426183) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 169328347742228) (lf 999917878962077846) (lf 8892402629997261095088)) (node (node (lf 2080595991) (lf 131951865233436) (lf 2080595991) (lf 2080595991)) (lf 35738356244535) (lf 139103053717709) (lf 141304224686305))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 131954281152576) (lf 1368103) (lf 1368103)) (lf 57729796874249) (lf 1071983720075411622)) (node (node (lf 10805715085) (lf 3539301) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 125358687682646) (lf 4228243499) (lf 4228243499)) (lf 62128917192777) (lf 139104396091621)) (node (node (lf 1253401) (lf 15033491552) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 119311307448473) (lf 843831)) (node (node (lf 35736342749213) (lf 125355869110316) (lf 35736342749213) (lf 35736342749213)) (lf 105015911309487) (lf 140202833862875) (lf 3293443))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 1450121) (lf 15302418532) (lf 1450121) (lf 1450121)) (lf 8560262142083443753096) (lf 128108608659657)) (node (node (lf 12013756563) (lf 3277175) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 139653278580836) (lf 62126769446957) (lf 62126769446957)) (lf 14430150867) (lf 62129856929839)) (node (node (lf 102815008792731) (lf 100065759117336) (lf 102815008792731) (lf 102815008792731)) (lf 172627486793770) (lf 14967070875) (lf 141304224653501)) (node (node (lf 123705863938201) (lf 123157382692916) (lf 123705863938201) (lf 123705863938201)) (lf 1441187619047604256) (lf 123710025212121) (lf 3162383))) (node (node (node (lf 9887797112474236461060) (lf 3260747) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 102816082649251) (lf 126457259802696) (lf 102816082649251) (lf 102816082649251)) (lf 1053962173398220994) (lf 16712016073)) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607889) (lf 121510599237829) (lf 62129856716849)) (node (node (lf 10478164982626875768844) (lf 139648178307096) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 139100906021045) (lf 51132995575837) (lf 140754603065534)) (node (node (lf 12013838499) (lf 123157516910646) (lf 12013838499) (lf 12013838499)) (lf 46734143692805) (lf 15504007331) (lf 3490073))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 138550679928886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97926090784102505085681668) (lf 59930430971941)) (node (node (lf 112710479126669) (lf 3211601) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 14227767375) (lf 1417261) (lf 1417261)) (lf 7315497029) (lf 15906726115)) (node (node (lf 117110136283283) (lf 10201653272) (lf 117110136283283) (lf 117110136283283)) (lf 12550856883) (lf 990910679573102740) (lf 13577312605488510992432)) (node (node (lf 103914654638229) (lf 105563585773596) (lf 103914654638229) (lf 103914654638229)) (lf 106115557073053) (lf 139103322218715) (lf 141304359002353))) (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 139650460008506) (lf 12148121765) (lf 12148121765)) (lf 1630279) (lf 7449944167)) (node (node (lf 1695889) (lf 3318163) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 17046683727) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 663631) (lf 68726792429645)) (node (node (lf 47830836387863) (lf 1597575) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 119311441764505) (lf 1859763)) (node (node (lf 10805829787) (lf 100067101294636) (lf 10805829787) (lf 10805829787)) (lf 35738356211743) (lf 8265136760400524181660) (lf 9482770506747171569856))) (node (node (node (lf 13221666949) (lf 3211583) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 13423370312) (lf 12282290339) (lf 12282290339)) (lf 12101532530700077006856) (lf 66528037642343)) (node (node (lf 14027202705) (lf 3309933) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 123709085556937) (lf 132507057627309)) (node (node (lf 10330320810210796666888) (lf 16107044871) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 2039991) (lf 9150562459341049888920) (lf 17249018089)) (node (node (lf 35736342732817) (lf 139649520484396) (lf 35736342732817) (lf 35736342732817)) (lf 140200551833775) (lf 140202699579551) (lf 3482023))) (node (node (node (lf 9740205138888510980100) (lf 3211591) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 16643981379) (lf 32438747504683) (lf 32438747504683)) (lf 876623) (lf 136904835915977)) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030849709) (lf 136355548954736) (lf 132503030849709) (lf 132503030849709)) (lf 14698569875) (lf 140203907735787)) (node (node (lf 120407194820755) (lf 109961363914776) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 68725987057755) (lf 140754468700348)) (node (node (lf 123708011454609) (lf 138550545711156) (lf 123708011454609) (lf 123708011454609)) (lf 9445602264933595480224) (lf 123709622460577) (lf 3326223)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359011) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 13087752250) (lf 55528894275619) (lf 55528894275619)) (lf 112713432342661) (lf 1603338648727093284)) (node (node (lf 918828891648401540) (lf 3424597) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926672416805) (lf 15033172047) (lf 59926672416805) (lf 59926672416805)) (lf 14027432133) (lf 15772442795)) (node (node (lf 117110136316053) (lf 11543830572) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 122610110881991) (lf 132507192107241)) (node (node (lf 8117414157133615939724) (lf 10469629980) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971885) (lf 139103053766813) (lf 141304358969569))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 12885549120) (lf 15369412773) (lf 15369412773)) (lf 8486430125394151096454) (lf 131407143526567)) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 125358553464916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1712335) (lf 110016382146554406048989228)) (node (node (lf 118208171548823) (lf 1105999) (lf 118208171548823) (lf 118208171548823)) (lf 4228309015) (lf 136903762043081) (lf 991335)) (node (node (lf 12819095707) (lf 13087637548) (lf 12819095707) (lf 12819095707)) (lf 96114251522628260181950494) (lf 69825498701911) (lf 3162371))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 14227767363) (lf 127005875298467) (lf 127005875298467)) (lf 119311039013063) (lf 62129454227529)) (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (lf 132506252353737) (lf 139104127393965)) (node (node (lf 1261025489527668744) (lf 16912449543) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711590041) (lf 6376104027) (lf 2072701)) (node (node (lf 53330676293657) (lf 12080144436) (lf 53330676293657) (lf 53330676293657)) (lf 9371810785588483047582) (lf 53332555735073) (lf 3178761))) (node (node (node (lf 110511187435657) (lf 3408201) (lf 110511187435657) (lf 110511187435657)) (node (lf 58827831894059) (lf 17046683715) (lf 58827831894059) (lf 58827831894059)) (lf 1794253) (lf 132506789388489)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 139654620758136) (lf 11879686289) (lf 11879686289)) (lf 186923151433796) (lf 140203907735727)) (node (node (lf 981871590655615122) (lf 117657945423896) (lf 981871590655615122) (lf 981871590655615122)) (lf 846779546229620890) (lf 53332555767885) (lf 8523604031)) (node (node (lf 8265006124671490523280) (lf 12214362166) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1614019) (lf 9445746397716005126304) (lf 3162391)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 116560715481146) (lf 55528894275589) (lf 55528894275589)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 253959) (lf 3359063) (lf 253959) (lf 253959)) (node (lf 11068532857727317475340) (lf 15435874383) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14832738501) (lf 68727060930667)) (node (node (lf 117110136283269) (lf 12214919222) (lf 117110136283269) (lf 117110136283269)) (lf 20669964308) (lf 999917878962176198) (lf 141303419347121)) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (lf 9298023808194401697948) (lf 139103322218701) (lf 141304358772929))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (lf 57729796874309) (lf 1071984270166999206)) (node (node (lf 5435957257) (lf 3391845) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 1712209) (lf 139104127639781)) (node (node (lf 6715326495144419672198) (lf 14362001415) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282290327) (lf 136904298930389) (lf 1040471)) (node (node (lf 14966841503) (lf 116559775957036) (lf 14966841503) (lf 14966841503)) (lf 140200686117047) (lf 105785658228184424395685918) (lf 3252619))) (node (node (node (lf 1122439) (lf 3473729) (lf 1122439) (lf 1122439)) (node (lf 1908903) (lf 15033172035) (lf 1908903) (lf 1908903)) (lf 8560226109437932765320) (lf 13282196226605860044872)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622125) (lf 131956697071716) (lf 35737416622125) (lf 35737416622125)) (lf 8265082710607389065360) (lf 9298226494919463764140)) (node (node (lf 32437539397651) (lf 85772107743256) (lf 32437539397651) (lf 32437539397651)) (lf 1116998272919437464) (lf 14967087323) (lf 208915598770268)) (node (node (lf 123705863954585) (lf 13893009460) (lf 123705863954585) (lf 123705863954585)) (lf 175926223028272) (lf 12986944728738600452128) (lf 3178765))) (node (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 117661166649416) (lf 102815948431523) (lf 102815948431523)) (lf 1794243) (lf 136905372803273)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 12953460881) (lf 1531274456545656852) (lf 9372026984762365821102)) (node (node (lf 10477894764999764770828) (lf 131951596797976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139101174472891) (lf 53332555702301) (lf 141304358756543)) (node (node (lf 2886000675) (lf 13893025846) (lf 2886000675) (lf 2886000675)) (lf 1613893) (lf 15772459235) (lf 3375385)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 126456320278586) (lf 15369281699) (lf 15369281699)) (lf 7822338331541218279556) (lf 1044961022799544484)) (node (node (lf 9961593105864873607174) (lf 3162463) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 130304812884139) (lf 16643981391) (lf 130304812884139) (lf 130304812884139)) (lf 14832738445) (lf 68727060930661)) (node (node (lf 1237015) (lf 12886007872) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 999917328870719638) (lf 9445818464107209818288)) (node (node (lf 4228112411) (lf 136349911810076) (lf 4228112411) (lf 4228112411)) (lf 35738356244527) (lf 121510330736797) (lf 141304224686273))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199971) (lf 136352327729216) (lf 30239724199971) (lf 30239724199971)) (lf 12101532530700077023300) (lf 1908841)) (node (node (lf 14026940557) (lf 3228009) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (lf 53331750363153) (lf 132507057823949)) (node (node (lf 18143619768341) (lf 15301640199) (lf 18143619768341) (lf 18143619768341)) (lf 1499317) (lf 136904298930377) (lf 712759)) (node (node (lf 35736342749209) (lf 126455380754476) (lf 35736342749209) (lf 35736342749209)) (lf 105015911309471) (lf 140202833862871) (lf 3326211))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 1908913) (lf 15435874371) (lf 1908913) (lf 1908913)) (lf 647245) (lf 15638257893)) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446929) (lf 131956831289446) (lf 62126769446929) (lf 62126769446929)) (lf 14698586323) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 102264782405656) (lf 120407194837147) (lf 120407194837147)) (lf 172627486793754) (lf 14698569883) (lf 141304224522429)) (node (node (lf 106113677893777) (lf 125356405981236) (lf 106113677893777) (lf 106113677893777)) (lf 175926222913568) (lf 123710025212113) (lf 3211535))) (node (node (node (lf 9887797121270329483268) (lf 3293515) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 129205167022243) (lf 131954818023496) (lf 129205167022243) (lf 129205167022243)) (lf 1679437) (lf 1925227)) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (lf 12282405043) (lf 990910679573217476) (lf 62129722695729)) (node (node (lf 88521223397525) (lf 94568469331996) (lf 88521223397525) (lf 88521223397525)) (lf 103916399599773) (lf 68725718556701) (lf 140754602934462)) (node (node (lf 11476983971) (lf 125356540198966) (lf 11476983971) (lf 11476983971)) (lf 55530236715013) (lf 15772442787) (lf 3522841))))) (node (node (node (node (node (lf 155655) (lf 3440925) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 95118293049477) (lf 3342673) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 14228774996) (lf 26941055131661) (lf 26941055131661)) (lf 5167947789) (lf 15906726059)) (node (node (lf 86321931657349) (lf 10469212167) (lf 86321931657349) (lf 86321931657349)) (lf 12282388643) (lf 1761367) (lf 13577312605488510795824)) (node (node (lf 121506840682637) (lf 10469531676) (lf 121506840682637) (lf 121506840682637)) (lf 139101174472877) (lf 123709890977949) (lf 141304359002337))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 12885450816) (lf 11611185285) (lf 11611185285)) (lf 98531217821735768159698950) (lf 7449927751)) (node (node (lf 1433759) (lf 3342687) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 17047347326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 647239) (lf 68726792429613)) (node (node (lf 47832447000599) (lf 13422362631) (lf 47832447000599) (lf 47832447000599)) (lf 12148056213) (lf 123709622509769) (lf 1728691)) (node (node (lf 10805829783) (lf 102266124582956) (lf 10805829783) (lf 10805829783)) (lf 69823350956087) (lf 9298167940976811278492) (lf 9482770506746634698944))) (node (node (node (lf 13221798021) (lf 3244351) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 1695811) (lf 15503515811) (lf 15503515811)) (lf 114912455614661) (lf 62129454243913)) (node (node (lf 7674638256168252833928) (lf 3211631) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 125359358771296) (lf 12819226795) (lf 12819226795)) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 1261025489527685140) (lf 16107233392) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1581237) (lf 9150593986187843141784) (lf 17249018073)) (node (node (lf 53330676293661) (lf 100067638165556) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833759) (lf 8265145767599913156766) (lf 3514795))) (node (node (node (lf 9731907717) (lf 3227975) (lf 9731907717) (lf 9731907717)) (node (lf 32438613270563) (lf 16644595832) (lf 32438613270563) (lf 32438613270563)) (lf 12175328519692063703106) (lf 16712016103)) (node (node (lf 29139004465171) (lf 3473785) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 138554572243056) (lf 12953460911) (lf 12953460911)) (lf 8043744303020015894674) (lf 132507192090799)) (node (node (lf 120409073901723) (lf 10201194520) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221098) (lf 53332555816989) (lf 139104060407996)) (node (node (lf 7084274890716363292816) (lf 139650057355316) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1597507) (lf 9445746397716005191888) (lf 3358995)))) (node (node (node (node (lf 1106053) (lf 3424547) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 109963645616186) (lf 29140078338053) (lf 29140078338053)) (lf 125908377215173) (lf 1603340847750348836)) (node (node (lf 253969) (lf 3473749) (lf 253969) (lf 253969)) (node (lf 59926672416781) (lf 15034081376) (lf 59926672416781) (lf 59926672416781)) (lf 14832771277) (lf 1071986469458690218)) (node (node (lf 99516339626117) (lf 12080021511) (lf 99516339626117) (lf 99516339626117)) (lf 6863008549520194945170) (lf 119311441649815) (lf 141303419363565)) (node (node (lf 8117414155484147122316) (lf 13892812828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971869) (lf 123709890928845) (lf 141304358969537))) (node (node (node (lf 4630618117) (lf 3326257) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 13893107776) (lf 15369281669) (lf 15369281669)) (lf 8486466157489704943750) (lf 127008828350631)) (node (node (lf 1140957193) (lf 3490145) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 126458065109076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1695943) (lf 132507057873125)) (node (node (lf 118209782161559) (lf 1695879) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 119311441666201) (lf 991319)) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (lf 106115691405487) (lf 53332690001951) (lf 3187075))) (node (node (node (lf 188423) (lf 3375425) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 14228676692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128107668906183) (lf 66527500738633)) (node (node (lf 1234000593027235859) (lf 3408241) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040583343) (lf 138553498501216) (lf 16040583343) (lf 16040583343)) (lf 123709085524113) (lf 9298240007368016167116)) (node (node (lf 88520954929301) (lf 16912539772) (lf 88520954929301) (lf 88520954929301)) (lf 1581209) (lf 6241869851) (lf 208915598770268)) (node (node (lf 53330676293649) (lf 13087703092) (lf 53330676293649) (lf 53330676293649)) (lf 1581121) (lf 1585320401457348688) (lf 3211529))) (node (node (node (lf 13490069641) (lf 3424585) (lf 13490069641) (lf 13490069641)) (node (lf 10994736874783114616866) (lf 17047249022) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1925325) (lf 16175145189)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686381) (lf 139654889193596) (lf 16174686381) (lf 16174686381)) (lf 186923151433748) (lf 140203773485287)) (node (node (lf 981886983952621714) (lf 123155503644696) (lf 981886983952621714) (lf 981886983952621714)) (lf 855786745484361882) (lf 68725987057749) (lf 1720444884026638398)) (node (node (lf 1335331) (lf 13087719478) (lf 1335331) (lf 1335331)) (lf 1630403) (lf 9445746397715736690848) (lf 3211543)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 117660227125306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 117111747289221) (lf 1062977070778040516)) (node (node (lf 385031) (lf 3490139) (lf 385031) (lf 385031)) (node (lf 11068532859376786243596) (lf 15436734566) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 15906480325) (lf 68726792478821)) (node (node (lf 6641530511650192507012) (lf 12482723847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328347742228) (lf 999917878962176150) (lf 9445818464107210014928)) (node (node (lf 2214846487) (lf 125354795368476) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401632412) (lf 123709890863261) (lf 141304224751857))) (node (node (node (lf 78582687194285503361908741) (lf 3473717) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125906229436549) (lf 125357211287616) (lf 125906229436549) (lf 125906229436549)) (lf 44535120437257) (lf 1044962122311188646)) (node (node (lf 5436219409) (lf 3424613) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 7895918115861830975622) (lf 14362402902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642841255) (lf 123709622493337) (lf 1040439)) (node (node (lf 1318945) (lf 117659287601196) (lf 1318945) (lf 1318945)) (lf 140200686117039) (lf 105785658223678075989245982) (lf 3260675))) (node (node (node (lf 1237127) (lf 3506497) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 15033983072) (lf 11879620745) (lf 11879620745)) (lf 8560262138234951729288) (lf 132506789404901)) (node (node (lf 10403111059) (lf 3228023) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 136354743648356) (lf 62126769446959) (lf 62126769446959)) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 50031738724379) (lf 94568200896536) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 14832853203) (lf 208915598770268)) (node (node (lf 123708011454623) (lf 116560312827956) (lf 123708011454623) (lf 123708011454623)) (lf 175926223028256) (lf 1585320401457250336) (lf 3195149))) (node (node (node (lf 24740957888517) (lf 3195211) (lf 24740957888517) (lf 24740957888517)) (node (lf 129204227498147) (lf 123158724870216) (lf 129204227498147) (lf 129204227498147)) (lf 1925315) (lf 16712081641)) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (lf 16174817457) (lf 119311307530437) (lf 9372022478413690945710)) (node (node (lf 10478164982626875818004) (lf 136349643374616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 103916399665325) (lf 68725987057693) (lf 140203773386943)) (node (node (lf 1306066984232058915) (lf 116560447045686) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 55530505183301) (lf 15369789603) (lf 3408153)))) (node (node (node (node (lf 1597603) (lf 3326251) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 131953878499386) (lf 99517413499043) (lf 99517413499043)) (lf 8412634141899923931268) (lf 1062975421309026468)) (node (node (lf 1187975) (lf 3211615) (lf 1187975) (lf 1187975)) (node (lf 130304812916909) (lf 16644694136) (lf 130304812916909) (lf 130304812916909)) (lf 15906480269) (lf 62129722662957)) (node (node (lf 30238247673875) (lf 548871) (lf 30238247673875) (lf 30238247673875)) (lf 12148170917) (lf 123709622509781) (lf 9445818464106941382832)) (node (node (lf 4228112407) (lf 138548935098396) (lf 4228112407) (lf 4228112407)) (lf 35738356244511) (lf 139103053717661) (lf 141303956250849))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 56628540137507) (lf 138551351017536) (lf 56628540137507) (lf 56628540137507)) (lf 12101424440460528091144) (lf 62129454243941)) (node (node (lf 14026940553) (lf 3309929) (lf 14026940553) (lf 14026940553)) (node (lf 91277957943850287122169894) (lf 131955757547606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 62128917192721) (lf 132507057823917)) (node (node (lf 13745439023113) (lf 15301927012) (lf 13745439023113) (lf 13745439023113)) (lf 16711606453) (lf 123709622395033) (lf 13798732086665336766518)) (node (node (lf 53330676293663) (lf 131952938975276) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866551) (lf 140202833862815) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 40133852209157) (lf 40133852209157)) (node (lf 1908873) (lf 15436636262) (lf 1908873) (lf 1908873)) (lf 745549) (lf 136905372803303)) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 136354877866086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14295916691) (lf 110621361578709332299202606)) (node (node (lf 102814874558611) (lf 105563317338136) (lf 102814874558611) (lf 102814874558611)) (lf 172627285327898) (lf 999920078253867162) (lf 139104127525053)) (node (node (lf 123705863938193) (lf 126455917625396) (lf 123705863938193) (lf 123705863938193)) (lf 12953575601) (lf 141302345490653) (lf 3244303))) (node (node (node (lf 86321394720901) (lf 3342667) (lf 86321394720901) (lf 86321394720901)) (node (lf 837765199746654370) (lf 136352864600136) (lf 837765199746654370) (lf 837765199746654370)) (lf 6241787981) (lf 7315742763)) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 990910679573217428) (lf 62129722499121)) (node (node (lf 103914654638235) (lf 98966515908636) (lf 103914654638235) (lf 103914654638235)) (lf 139100906021037) (lf 105181121531399715726917660) (lf 1153061708313116862)) (node (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (lf 55531042086981) (lf 8634112179769926238370) (lf 3195163))))) (node (node (node (node (node (lf 286727) (lf 3490077) (lf 286727) (lf 286727)) (node (lf 29140078338083) (lf 105565599039546) (lf 29140078338083) (lf 29140078338083)) (lf 117111747322053) (lf 1603340847951945796)) (node (node (lf 112711552966797) (lf 3375445) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403964965) (lf 14362001487) (lf 59926403964965) (lf 59926403964965)) (lf 7315628109) (lf 16040943843)) (node (node (lf 117108525703317) (lf 10470088732) (lf 117108525703317) (lf 117108525703317)) (lf 12282388627) (lf 6376054807) (lf 13577312605488242360368)) (node (node (lf 8117288054694580748428) (lf 13087506460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472861) (lf 139103053766869) (lf 141304359002305))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 13087801408) (lf 15369347237) (lf 15369347237)) (lf 127008023060679) (lf 131407277777123)) (node (node (lf 1695903) (lf 3408225) (lf 1695903) (lf 1695903)) (node (lf 8707655931444491223180) (lf 117661971955796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 778319) (lf 59930162339885)) (node (node (lf 84023517546408279781031942) (lf 13422878792) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846776247694688404) (lf 136904298930391) (lf 15168323762)) (node (node (lf 12819112095) (lf 105564659515436) (lf 12819112095) (lf 12819112095)) (lf 69823350956079) (lf 1826911) (lf 9482770504547611443392))) (node (node (node (lf 7231862348606289805445) (lf 3277119) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 1597519) (lf 15503581351) (lf 15503581351)) (lf 119310502125765) (lf 66527500755017)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 126458870415456) (lf 16040452267) (lf 16040452267)) (lf 123709085556881) (lf 139104127590573)) (node (node (lf 1261021641035644936) (lf 16643981319) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1482905) (lf 9150593986187708924056) (lf 16712016089)) (node (node (lf 35736342700049) (lf 102266661453876) (lf 35736342700049) (lf 35736342700049)) (lf 7084410014100092207262) (lf 9371954918371161129118) (lf 3522821))) (node (node (node (lf 10268778629) (lf 3260743) (lf 10268778629) (lf 10268778629)) (node (lf 58826892337187) (lf 16912449603) (lf 58826892337187) (lf 58826892337187)) (lf 1695949) (lf 15638257865)) (node (node (lf 46732801122323) (lf 3506553) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686383) (lf 139654083887216) (lf 16174686383) (lf 16174686383)) (lf 1744981) (lf 140203907735783)) (node (node (lf 120409073868947) (lf 13892780056) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221082) (lf 68725718605909) (lf 1153060608667254972)) (node (node (lf 8265006124671624773784) (lf 102266795671606) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 565315) (lf 8302034753247350751392) (lf 3391763)))) (node (node (node (node (lf 1204357) (lf 3457315) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 12482895930) (lf 55528894341157) (lf 55528894341157)) (lf 117111478853765) (lf 13134568226422339960868)) (node (node (lf 385041) (lf 3490133) (lf 385041) (lf 385041)) (node (lf 11068532859376786292772) (lf 15301640271) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 15906513101) (lf 1941613)) (node (node (lf 117108525670533) (lf 12080701492) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 122609976631495) (lf 132507192107217)) (node (node (lf 8117414157133615890572) (lf 116558702215196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905906333) (lf 139103322218709) (lf 141304358904033))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 116561118134336) (lf 99517413499013) (lf 99517413499013)) (lf 1646665) (lf 131407143297191)) (node (node (lf 2214731785) (lf 3514795) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (lf 1827023) (lf 139104396091627)) (node (node (lf 118209782145171) (lf 14227767303) (lf 118209782145171) (lf 118209782145171)) (lf 12819292339) (lf 136903762043033) (lf 991287)) (node (node (lf 12819095703) (lf 11543371820) (lf 12819095703) (lf 12819095703)) (lf 106115691405471) (lf 69825498701855) (lf 3195139))) (node (node (node (lf 319495) (lf 3408193) (lf 319495) (lf 319495)) (node (lf 1368229) (lf 14362001475) (lf 1368229) (lf 1368229)) (lf 119310502125705) (lf 66528037642313)) (node (node (lf 10134659219) (lf 3441009) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 139653010145376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 132505178546321) (lf 8855504637150434525356)) (node (node (lf 1269787) (lf 17046683655) (lf 1269787) (lf 1269787)) (lf 2040001) (lf 6376087579) (lf 25502392428)) (node (node (lf 106113677910173) (lf 109963242962996) (lf 106113677910173) (lf 106113677910173)) (lf 35738356162593) (lf 12986944728738600452128) (lf 3227913))) (node (node (node (lf 13490135177) (lf 3457353) (lf 13490135177) (lf 13490135177)) (node (lf 102816082665643) (lf 13422420040) (lf 102816082665643) (lf 102816082665643)) (lf 1794255) (lf 16712016101)) (node (node (lf 29138736029701) (lf 3375485) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607917) (lf 186922681532436) (lf 140203773452463)) (node (node (lf 1286173) (lf 125354526933016) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 53332555767837) (lf 141304358887647)) (node (node (lf 2617548835) (lf 109963377180726) (lf 2617548835) (lf 2617548835)) (lf 1728707) (lf 9445746396616225063072) (lf 3227927)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 123157785346106) (lf 11611185315) (lf 11611185315)) (lf 125908377182341) (lf 1062977070778040484)) (node (node (lf 647199) (lf 3178845) (lf 647199) (lf 647199)) (node (lf 103915728511147) (lf 16107044943) (lf 103915728511147) (lf 103915728511147)) (lf 13758931085) (lf 59930565189677)) (node (node (lf 7822122132367603810436) (lf 12483354682) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 169328347742228) (lf 972895731106496662) (lf 9445818464107210014896)) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 139103322218653) (lf 141304224751841))) (node (node (node (lf 9463472261) (lf 3506485) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 126456722931776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729259970569) (lf 1071984270166769830)) (node (node (lf 9731940489) (lf 3457381) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 123159664394326) (lf 3154468903) (lf 3154468903)) (lf 62128917192781) (lf 139104127639725)) (node (node (lf 7896026205551489900678) (lf 15033171975) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642841239) (lf 136903762026697) (lf 843863)) (node (node (lf 18144022470681) (lf 123156845821996) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117023) (lf 123710025195735) (lf 3285391))) (node (node (node (lf 1368199) (lf 3522881) (lf 1368199) (lf 1368199)) (node (lf 1351817) (lf 15301640259) (lf 1351817) (lf 1351817)) (lf 8560262142083443769480) (lf 136904835916005)) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 138553766936676) (lf 35737416605713) (lf 35737416605713)) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 10404368998033204142098) (lf 98966247473176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371814563866) (lf 14832853147) (lf 141304224653533)) (node (node (lf 88521223381137) (lf 117659824472116) (lf 88521223381137) (lf 88521223381137)) (lf 1441187619047604256) (lf 1585320401323032608) (lf 3326221))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 125357748158536) (lf 129205167038635) (lf 129205167038635)) (lf 1925339) (lf 16175145161)) (node (node (lf 46732801122309) (lf 3473789) (lf 46732801122309) (lf 46732801122309)) (lf 16174686353) (lf 121510330785941) (lf 1974385)) (node (node (lf 10478164982626875817996) (lf 138548666662936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 103916399665309) (lf 68725718556749) (lf 140754603065566)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (lf 55531042054213) (lf 15772475619) (lf 3424537)))) (node (node (node (node (lf 873787397950718084) (lf 3391789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 136351925076026) (lf 125905692565667) (lf 125905692565667)) (lf 8412670170696942895236) (lf 1062977070777794724)) (node (node (lf 1302673) (lf 3244383) (lf 1302673) (lf 1302673)) (node (lf 130304812884133) (lf 16912449615) (lf 130304812884133) (lf 130304812884133)) (lf 8707854109071898083468) (lf 68727060930637)) (node (node (lf 47830433718291) (lf 1597447) (lf 47830433718291) (lf 47830433718291)) (lf 12148170901) (lf 119311441764553) (lf 9445818463007429755056)) (node (node (lf 6375596055) (lf 139648446742556) (lf 6375596055) (lf 6375596055)) (lf 69823350956091) (lf 139103053652125) (lf 141303956250817))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 139650862661696) (lf 56628540203047) (lf 56628540203047)) (lf 12101532526851584983048) (lf 66527500755045)) (node (node (lf 11879587985) (lf 3359083) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 101553310987325458780586000) (lf 139104396091597)) (node (node (lf 18143619751945) (lf 15435874311) (lf 18143619751945) (lf 18143619751945)) (lf 1581239) (lf 8265118743802991411352) (lf 2039929)) (node (node (lf 35736342732825) (lf 136350985551916) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866543) (lf 140202699612375) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044931881714614408) (lf 16107044931) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 876621) (lf 132506789404873)) (node (node (lf 15944596496403) (lf 3408249) (lf 15944596496403) (lf 15944596496403)) (node (lf 11216124826914795126800) (lf 138553901154406) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14698602707) (lf 110621361574202983892762670)) (node (node (lf 120407060603027) (lf 10201096216) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 1810525) (lf 140754468831452)) (node (node (lf 123708011454621) (lf 131953475846196) (lf 123708011454621) (lf 123708011454621)) (lf 12953575585) (lf 123710025179297) (lf 3260687))) (node (node (node (lf 112709673787525) (lf 3457357) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053937981860438178) (lf 138551887888456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436448781) (lf 1630363545496281130)) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (lf 12148170915) (lf 972894631594852500) (lf 62129454063665)) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021021) (lf 105181121517887267174711324) (lf 140203706269886)) (node (node (lf 12013887651) (lf 131953610063926) (lf 12013887651) (lf 12013887651)) (lf 46734412128261) (lf 1876069) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p2461122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ef631d874096d32ef4650488996d22222655c63b0c1132a60798ca783960512652c69d0c11328e1fb84ee99430fdc2794c9f844e185a64ec649191f083c6474c9b829e06d40c54c998e562b8264bc2050629325632d86169927021c0c74c9181e613ba647c311106320c43dfc7bf191b237c3a047c3841e1f0c3034c8b8682281243ccb290e811ede23287b710f132261f984ee990f021c1564c858e8205144738c83915e1fe2597cb2f0fed1f0641987c111ea1d4a297c52f174932061be8277055531562f8865b18a92d7e0e98b5e98ff17c421386590c6931f633181ea98f70b643508c7987321d3c63bcb3b07a531d60e58c73972a1d3a636c58718d9224e47f889298e303442ab816a98df026c1d587df118e211a3f4cb0b0e9d03e600580f90f5623ac3f44c6d89b61402635c3810ec531a62f8840d0cb2186a633c22d082e186a632c6e70c621ddc2dd842898c717c437686b30c661de43468617048a091c1d8822704f931862db8c5f89be144a62ec1b507a9316e1d283d298b3136c27d4c558436185a173c2e70151191e62a8647133131563a0863b0c92190c3278995132e26242f8872d0e5e26444bf8427049218d2323c7410c8e31544c44c57821213fa62ac63b0e521cac396872f133e265c4c8897f0dce109c12486368c8f1d0431d864d0c8e26544cb85f10e521cbc4cf897f18a71b9c124863298a30be417480a890e7133c05447ad8f5a21cc2324c4f85b612f43844c4d862e312e5a5874e9893238c47a4c47835605a20f5c42717e21c8431a41e783ce027c0f54c45835a15642e34c43887e02cc21d407181e60c4a01bc25f068200dc05b807098831d04326872915b130fe3e1860a987b1bac173871c987723d4445c8e311150eee1dc80a902b20eec1b343b984de0ee261cc40d0c2930de3c38760986b109c28d4c338bea185a618c33b12b121d643a8464900f0dd41b343b987720d923e2c7c5100d30be1ed884f0f7e22242774c2d877e0f040544c2b8f0a30a62dd877a984f085c1014c2586822712611c27306d530860838c1f8b3a0ebe26c84fc875b0eb41d74c1d85c202a260dc6730e91306639084fc982f167460ac3870ec5304e1da83b7015130462b685d6981f2f1c4184c0d96ca13ba605c7810e9130265db83d8980f09cc1524c058be21852601c6c70c2d2cfe59f8178900723cc4014c018be2186a5ffc6b90c2d2ff617686c10e3d2fee24a84930ebd2fe6360875e97ef1b9c3bc4bf586322e265c4883097e70df43b14867918e219a5f8c4270a2d2fbe47087c110a20f6a5c4c7bf17112fb6352874e97d70d1c1a0872f13892fa619f8be78e5e25625f2c8d311ed2f8e5d78be186822f7e39789e897bb103430d4bdb87661de25ecc01f17af0fac1f6845497ab0c54596860a97a70a8c152849d01110ebe1d780a897a322dc469888c979f22bc47c4bcd857e069c05448098f922022410c8d310410b9617280a897972334459c8f311652f26130836a978f1efc45385d6978b136c27e4bc388ae115424584209783175c3e088a897571c842fa8bab09fd2efe2dd85148ffb109c31a47ed8fda23b43fe481f91e6207a5dec5d717172e2c4444bbb8d8e1d825dcc2270ce2097a5dbcb09109d20664768818976b2c6446f4b3f967e200a5d9c34912ad2936526801e9763255c1a48974975f0d441a68a3a975b24c454280a8975703f400f4ba989ba036a45ac8e31169282e5058917003d2e9e1a3834d13912e9632b87488fd723ac3f54ba3835a05aa36dc6db0dae2e8604d84650fb623b443a4b9f88ee16925cec3f309fd13d639084f50c352e6e2c884fc973316743b14b978b1e13f25cacb3b07b52e4e2e88b9190aa22b645788ac971f17445c6c8f1171723cc4534b89909e0f6a5c3c4d90a2d2e1659c88cc970719bc30b4b818ade07142e84b7f829e0d6a47ec8ff11f92df647188e096f713743934b798be2196c3194b77835203540994b75837e0f6a5b9c4d90a292dc618988398f9220e25b7c4d90a252db60a38b6b90622da647987f496cf1a3c3a74b65969220da5b1c0fd09ba13f25b0c57b0ea12d7e0f080a896bb016c0a44b5b8136018c3ec88eb0f952d6608883268fc7020415647bd81361ef43f14b578aea17425aac08101892d4e107831096a307540f180a8969f1ce453c4b1b963613b25a6c1cb07a92d2e58788f496931f144474b478cea1c7a5a2c2ad055207dc1404b4383962cf25a0cb3b07a92cfe479884e967b0f543a88b3b909e2ce647988f0966f13442f54b3589c61c9a599c33b13dd20ee47f883a96630f544708b2f91c621423d9c00b01361ebc47687da8f63002c3d987b0965b20d4595c8d3116d2ca646f8b278f7e20c41894b25841e2c8e30487c3916e1f0c41a83109643137c28d4b1f80b60b4412f48578f92215a58ec3b3077a0e4258dc84f163323cc4444b17813e02841e34b15801611943d888d710ed2c4e2c7875e962321441888b0f8f8220ca586c4d105ee1c723ddc00b0f7a1eea585c8f111e6237a584c8f310612c1e1768716960b026c16f87d911d6209a581c37b06c60aa2580c1dd03a202a257fc3f709d511d623a801e95fb12dc2b985d695f727f432189fe95f3103427d4af795ee2b443218ad295ef192431f8ada95eb27ec32489fe95e7287c4df8ae315e30e64577c2d907a5) (ReplayFast.packedGroup 6 0x207240bc84b102d200642588008faf212c3eb47d190961f42232c8a308c9026e451809a8017228c00547b5918e1ed239ec8d70e7921c646b88ba8fdf235c3f7486591ae2192437c8ed10e91ebe47687ae90bb23b442e47d591da1f523e3c8eb0f8d2166475889a806b216401a482390b2208a3f0c8e30fc121b6471886c8fb323cc3ec483f91e620fa2a8c8af0aa1209645788708fcb234c3f2448991a6122215ec8d305791f7646987dc901f234c468480d91a621ba33fc8ff0cfd07d647f81f4819b23fc066473d91aa1cf2405c8db0e791f9e46c873c8cff22fc33f47e5918219fa2a8c8950aa1122643f848888cb21ec23242bd904a0af20fac80b03e91f8640681f48fbb203c0fa40cd8fca03323ecc7e70199026e3f0809a8f8f1f6404d47b98fba026a01ac7c70069002e3dc800a8f6b1ed4005436f86de351a66fcc491a652f5e0268cde87770c0c1dd4bc18c9e2f025d5c3f117552f0e5eb8bc296b7012c5ad436f85de0dba30cc65b0c31320626d8cf298fb14ac63e46df8d6e320236ec63f0c110ee618183b8848312a436e404f809e0902260c4a3098110161f384048b6b12a436f45b1894e16d2212c4a70b61100e1f3840280c7012c031406180960182028c051084912fe25184be8b67129c2d94127809a049a6a8c4ab1aa134761de877e88370fac20d44d589561352269c4ab09a5135e25584d6826b015409a413380aa04ca09bc055026d1bc625886f0849b015c12645c7895e171a272c3ef09c910661f58418883b0fac20e441f87d6107a379c4b10de517f61f885fc8b8b12bc2e2442d87da10b2214c3ed08511bd625886f488570fb42154c71858e34720c0c18118e131162578c4496ef01545bb4d87899a02a26c0c9ef0c9e27fa600c793106716ec2f4411990660cfc08c8c009aeb109c3184ce3884e338a3efc7df013530063978d5712fd0dbe3c8836e8233046419f88328233046439789f2907b196c60041199aea20cc1c18be91b020464397895913ce03cc3948313140a20bc3c988ff07c620f41cb8c1306b602040a7818a9b0b17c430b4d83824a28523d7c7af001504666c08d7510660e0c5f484e7061e04641f187931a9d36066ba872f12b235fe4fc8d7d81e635ee2b68d0a82330e0c08c83ac9af31a3c1524d778b4e1dfa6bac34d106530761ad8311105e2f8647f883c979b02fc5e6488f85d63072419cbe112ba03cc1898879106620dc31d872b11c622bc51b88f5111e1d3c648868f07e6180430c8a3486c715ec691411981020d8c0c7818b0082057408c4d578af6355a178c5bb099614942f242e385e20b8c0544b5584e60d92035c06b16a935ce13a82029ae331fc514436386f6062c1b182a29adf154c3bd4d6d80aa015c19c4d6b8b761dfa6b4c6eb0e35359e181827706c935963c787789ac733b451a4d61891a126438d4d5f8d7a187a6aec6810ef1351e1b88d5d1a8d330647f8261198135761d8837105d21e44628815906d20d9c1848d1d0ef1356e3c886e70e2d356637687789aaf03d46914d55895e12ac2f6481391da204a6a9c4270a311f7e46387de9aa3123426b4d4f8e5232b26a6c55706cd352e3968d398e5e27da5aac4cf16a934ce6998d3888430fac2104d498e5e268a1b7c36f1a8f0ec41f14d458cbe350e373871c9a83016c22b4d3f884e144a69ec1290a2934ee1138c008c33089c2f886189a731c7438f84990d0211e269bc6430c9e29e22aac5550aa6144a64cc729193134d6249848d08a1319637387930caa17c43198d1500ae0fb42568c649a670fac1f6845085e70cfc4ae42e585e60b92698c3c3078a02a2697c0dd062534863568d098be6185a5f4cd0917d22f844ae4be9869a2fa2624c4b109561c72478c20f1a41238662488e08f7f1efc4784d2d8d4a1a845694d2b848e1bbc3194d219a420c42694c5f10c61349e33586149a4b17c468a4d0981e60c4c2af80f31a11348e1898d219066312662487509a3f046c2d385149a3b1a2413f4d1b845a185a68cc21704e60a8a68bc27304051eae47587ab0015217e46b885e919f238447188ce8f9f235c3e74d158dce18c2689c5f90e4d34460758142978f2f1c4784d0f8a4e1452686c0f51a170c4c684cb6509d9341e2ce8d058a02140c26c85449a0715d43a8487d90fa1192680c0eb19f133fe17e8375064d2cbe0a48b2f07b533f6347876499f703cc67cc7f90295050e0a187f98ff222bc67bc837062533d626c851f09f933ce2c3855c99e31644298850299df12ec2204ced8c921a6c3f4874099d7138406d4ce999ae3382673c7210c7133961cb8338978312e43a08bc111c12f465e8860699c701bc22a46d78dae2c52670c56d09d9337e090811d0f6533761fb860699b712e42214cd989da335e44788af11f21d4266ac11b0b4e146a669c753187730ec2764cd18e9e333e5c28708999b19bc30d48b7916e181a5f2c74d116f2f9445b4bcf979e1fe2665c69b0e9d1fde47187f69063192441883148ff719943a447c98f921fea664c2d917dd1f6e3ed809a998f2dac0a54cc585b232fa645c9790e5e322a0b6c1ad02d9330e04382aa998320f41ac4cbf838a2fbe5f78740997b0e646574cbb84620c9a65cc6550c2d32de5c885d6996b0d245754cb38f2e2b3a658c4b90bad32be19d8a04995b1cbc502487790ee1192650c1bf07a9)) (q (ReplayFast.packedGroup 6 0x39de1d181bd07a933ee0e58cfa87af0f5c3848e75901e214a61dc0ed0af630ec5b04e7396761d3a738c52116dd39ae1618e6a9cdf03bc736814b0fea2c2458c831500663242736c0270052398a5aac30916a939ae0fd827e85cf0bdc1734e458f3a1d2432e867308552da62908b6f0b4e051472285d4929b04e44a68b690cf2199456f842b0e861cdc5608e690e622bb2734c5270b76144c28c84e118520d0c0d781329ccf213c732cb0900e1398e60683149cc304940a24e5f82ea05e40cd807b0faa1f6a72ecc83115a051468f85d096d303b456681c10ade19d433c866f15ca29fc5b48ad69cb706940994e598996116272bc4fb09fa3956021841c9b0f17a42f785bd1b0d394e2c085b90bd139460968b869c9f0c1418383ea9c9b048c08f87b290bb100c42e87cc9c971034723861a9c9316ec5b74e478e4213fa5cacb950ea939163fb88a89c870bbc1c183e29c832cac47b874e9c7734943738e3a970b1d3c5c287009c7f1d3c5a583109c7b149c3a44d5f8462357a71dc50b0ef938e61ad80cb10030d641ad867d02ae200443e4e2b8ace38ac3a848338f16149c4194e27932e04347134e3792fe04344634e35825e13845f84e33871203fc1934e3186020bfc4684c11897a072460841b782a206dc0ba4dfb8f2637ea36dc7090e0612f425b86da9c5f15b45a14e2d89c60c043934e2b91ea222c2754e1995163862714ca75084e2ada713c99701fe228a712c04108e906560ca819f0ba1064e1ce83d503260d6a711ca7b157a31fc56d4e218dc61dda70fc0ff021a212a703c5bb1c0d3876042818e9c3717e412586329187049c0a446ab8d5611944614e19926e294c5d04e17838e0f6a70acad3158a1e3c56c4e1383320d6a708c99301fe043446b474d8aee1a7c3a64e0f8602231a706c5f10cb2185a705c9af121226a45d04e09838e36c2703c5250bd1381626f87269c0706fc6644e0182ae0d6a6ffc1c70f7137f62fa83f09bf716ec2f54df9810a011a6fbc1bb07a92a16550801d0026006c46a48ed950a23b26fac6b90ebd362e6f68d8a9be7351c35f8a389be313142f54def8d821b2c6f54ded8d721b146f5ca99003a004c00d801e9b172b4c54886bf003a004c6c54de9838a0f526f3c21d190e00726f2c04d009605226f1cde115ce1e645674de18f0a1e0c5644707894612a43834ddf90be10126eec8ad0ba9376e2d885d49bb30fbc1f887269baf128c25385d4890313b424084ee9bab0f9c2774dd383760e741ea4dd193ca1e1c4e44dcf8d8e1d926e6c1bb033e05126e5c0f31b6d2da625c8b689b93203c41a4dc78d2218226e2c11b0289370e2b084ec9a4f10246934dc180e603126dfc4090cb21852379c2cd0de536f6359876491db004c4764dbb873e32826dcc38d0ec5351e5168d469b6f0c4c1cf8daa94b3004c52c4db5871e1b044cc4147809a012c0a34db3871e1d8a6d8cb89062536be1cf8dad8626072c6d5cbb707a936766ce85169b5322cc4354da79172182a6d2c6c50d6636264e98d889b47072c0df89929b4327cc00e80130036231a6cfcbcb0e05367609885c70a25366e076856f09d936662f886570c2d0b2e318863505961bca6cbc7bb1b2b15842b5887c9b2712cc2f54d918be2203440787090e0e1a3c36a86150c620fcc6c7c4230875363608d832c94bb004c52e4767870a1b043b34a4980262922673cce70a35033608e80cc9b17006c44a4d89803a006c00988be9a8f007400d8013118134ce08680ff11a1318e28c85170ede318a331c66319e714ac3a44c638e4218c25b9c10d031d29b625b8ba09037002c40d826c94d31cec4eb4a65884e18c4530c7210a2520fe41f884e94bb007400d8a0a94b3007400d889a91db00744764a55872e29462d3877a949b15842d84a49803a006c4684a4785b21c22521c6570be2289e30d8617092a106a4f6c795139b19743a449ab8dda18c24c3c575038a05d24b0cb731a9525165298a8b126e1eca4a0c2d50d262e823f1c37b0fc524f63de88a4926b1bb42fb868c87cb0f9442587b292630c2c0ae8366924f17cc393492386160c24239492189321254280491f8e523264125887e92370c0c1de8364921701940624907875a02a40ac836891ff0c241b548f38e4a14020b3c16708e523b600d88ba91d71c9418488e387d6140246dc26f04e60fa405448118f561ec440888770d4608521b7c79106dd236632d8c6287770dec1dd401f928a007a46bc93911b123564a688d691a7240c46a48d19292234a463c91311a1230648d88c6917f243c46048bb92622932457c935117d228e4a088ba9137241c4574895927a228a43fc951113521ee485889490eb249c43f4479925a11e2425c92b10e91296024884a87db01641f643e592420f92216c4ad085910a62568428885712b421543e9925a21ea028c4a507d2014223cc92308f1007600e84788027004c23c401b803611e200fca61003d236652a801e91af29a400f48d592c2007a469ca65003d23464f6801e918f289c00f48c1939a007a45fca51003d22ee52e801e915f261c00f48a394b2007a44dca6d003d22564d5801e90ff290c00f487b9492007a43aca47003d212e48f801e88e711cc00f43ed87da007a1f2c3e5003d0fbe1f7801e88d311a400f43eb87d6007a1f8c3f1003d21264258848905b212c416481d9096) (ReplayFast.packedGroup 6 0xf52413c143004a3a040e583af01620d0c4f389151412283c4c088fb11f2215c41c88ad1cee0f541d087c716b6209c74a85d709720b7c1a489c706223c261038ee69d2b03741a189e7134a28842af856d14263a5476bc4d90a4213f24c0c0dd134a28841a189e71302284c39d8a1509b214847694ec587420e8c3de87c7104e1d442b185711dc621f416f8a5d8d321d3a4c0ce8101e63a421d7c9a514423c244278b391d8a285c1d78ef114250ebe1a189e7075e3b1450b8ed7134a2884784884f16123a0450887490f120d2450e89c706220c4c10280dd01d6260463a868f0d36286430f8617082617cc60c858914b93b5e4d28a210c7619d476b8679143a334425c8a0c9e133a047638ec5142d3b1e0e583da9d8b3a0409c834313ce245c505ce8b1d29050e5058a1502863a0409c89171d8e3a2e293878b1cd22db43328e8a96db1e2c3a44a0b8286282c50985331d8a288c3c587490cca1cdc50d4a0b8686279c7408b6d1d21050e1a78a0702863a041a189e7142e072c1ed88510fee282c4d28a211d02050c1a78a07142e3a8c509852109b2072c1ed884f16722c241a48f03138d3a8e0e583db109e360e59c8ef09417360c0a441438686279c7518a151e12285c2938143143219bc3a4878b1415050e7518a151e12285c0a18e810692271c0388b0f11ea20d45958f0d1c7a2694510879d19962872786c63b1dae19e466e8a0c9e13050c7408349138e26946be8a209d272c646704b6d824a03cc5b6807082870d0c4f38a130286285c2998ec70f161d243328e9282870d0c4f38143075f148474a41438686279c74a81430686279c26c8f09023614542d383af143a19d43a4878914171cd451143af934a28841a78a07122a282450782db05aa282c3a78eef075d282e47d88f9107222b41a189e70692271c1a78a071d02072c5048a0f06220c4c0178bd703da282a784ce81069e281c1a489c703963c243fa81489e1720e410583109e1326945108d1196122ce4781494185b60ebe34f894082873a041a189e7134a28847518a150286285c1a78349140e271c73b8cfb109e284c5848b3909b2148478141439d462854740814303763c1a0a1c34313ce3a0409085271d020d244e381431a2203740798981142616441d74f07869e281a782c1b102653c0e1898ee90ea13c06102861a9dff16ec289851909c204cc0d7877a98c7109c6314efd83963bee2b685d0970f13642908e71170e3b240d884fd0aa6171a77cc79d1c793bde06e814a9deb038c07887ae9de71e243a44da98c0e36a421d4ed7934a288433a866f1dae2872778c56d0ea13bbe2b187509ddb1d443a784870ac621da775c3d307b639dc1d081cd174116a62d685a91741331e2ba8cce863303ac0df8cc706313ba606e855f09f9306e29b8c1a9dcf1f6c3d780e10625333e66787549cc71a843aa4e0d8be2383430a820507e6398a349c6930e9d3b8e4a0874e9417269451085d11d76283429b855f0aea2604771850309fa103c26e8a0a99d315b46744b8f971e1d425c6cb8d0ea13b961128085055a0a8c34282809dc704040878a0a96af07045ab4ee18cca18da76fc771059a0f2276ec84f1db72ce43aa4e9b9d36229a76cc69b0c96334276bc69b14313b5618980dd09f93b4e27e8e898abe1d422d5c5ab0b5a31ba339c6731d113b463a783a516813b3e1f986069d9b106c36284930ec93b2e2fa861b0c2e1b1420d4ec98a2e144c0d880cf026526964d287811d8f288c762c3430e6a279a761c4d90a2e39c40d885c70266161c06784fc9d832e442ea4ebf885a14ac2154b698be211b43598d9916d2185275ec7c70fa601e275dc4b90ba93ae616d83da9d671b1c7594eb787b23ad673a870497172e2c2754eb3844e3662758c3a705aa0f62406c80d08753abe26c84fa9d5b016c2204ea58bee1c9a745c67908553a0e2078c5694db12f453649a58692271c4d28a1d0cea0d444ad8ea3142a33cc3a48a0d0a42284c0798071106e2d24741875f0abe13b2741c6b9143239f61fb8c909b6719cc6794b69808a106a4d2ce8b142e3a9450684b9069e281c74182d9134a0d441a4895b138e072c5b48a1300e220dc45685d70abe15bc6d9898096d30d3c5038e8305b226941a8895b0692271c1a189e71d16285c7528a0d0e7628540e584b9122e148473e8749071e19944c0842b01d62e1c08d8b688ff303ac3fc81449d073a447408e8b142e3a9450684b9069e281c0e583db10aa22b42eb855f1d063aae347875e9d073a2c50b834f140e3a9450684b903963a0c38287090daa18ec7568eaa9d070d3c7418a069d5b3a8c50a834f140e3a2c50b81cb0e9214841a18a1313ce03cc1d28bb707b13aae1a78a071d16285c5118ea98eee1de42d383970baa3a9e5c883d89d4b19e46798a151d470d0c39d89e69d43399c1ed4e9f838a03d46d84bb7976e0c4a74ec69d0e053a6e58c84ec9d331b543bb4e978a421d22747c5330e913a2e7458e8f0f2e38f474ac73b14293a4e39c8a1a9d230d244e34e8f9d1e0d0c39c89e69d1f199450d4e8d837e13b4444c88902893a2e1a189e69cfb1d843b186b71cf93a2629d87489d0f1e5c71e4e7d9422161c73e4e8583820512455c7810ef1203640688aa9d0739d41ed4e8186a2256a73fc5f10c6939f62cc8a5c9cf7147c27f4bff8cda2ffa73cc53909fd))) (q (q (ReplayFast.packedGroup 6 0x1e6c35f86af1b423f662c587629faf162c7eac6af1b413f4e35787609a7b16ec2708d3c9fa31ca45004fcf8fbe1fc409346a38d2a1d3c3a886a31f9b158c5d04fcb8d761ab45424fc98fa221a27e3c5bb0a5217a27e2c3970ef5345e18485f9042e345a7b9c4fd1ee63dba7e1c4d916de3b240d88f6f001e04ca7e0c2770d621b843464d0d8ade34327dfc6750e913ef60b0855c9f771c8430a4fb98b0e1d7a791c68f0d82182410789c2817f1e3c05f4e8d81da3a32761c5211d85033607180cc972f13645cb4ee380ae016431b4ecd895a12c431b4e0d85b63b8a383c6591c191b6e38386da817f016405f4e6d9bae3c8a2d5c4a70b55107e766841e94db128c53645a9894e16a2726c04d1c99361e07b8e6c9aab35546c34de78712379a1f2c4a507c93e4e3908f929dcb195435e4ecb80223b2a71dc0111dc9241e32a8e3a86e30dc44834f2f8cb63cba748c6c31d21391602c8e449cd31e2c73448eb861623aa46cc78711b13ede3208cdc9e971e447a54cb98be232e2339c79d0ce53bce32e8ef29c670c047194dbf8be236fa693c6bb1a4d247e48f8d4e9e0f197c7834f138d723c4a6f7c6b71bdd37b63598dec8ecf1e6c3b349ab8bee26aa524ca9d14913afe02c8ebe885b0164216442b80b210aa50fc143143d3d9e55280131ecd3a362bd8e8c87f30fe43dd4fb584ee0daa7d9c1cb05b22e527d8c6b70ec13a160928e849f5f15d43aa4fad897210ea7d5c5810b1a0072305c3fb0426182a7d4c63d1ee13b6e3508eda9ecf2a9400e801b10fd146628985190e421c94270813316ee35d416581af1ecd02fe37384d1085617b42f280bf19bd3e9e55884d9157d3e9632086089f470c1c4684fa1849239fa7cfc10f11a13e7628d844d0a293e6e1828307117d3e660878101117d39fe32d8e7e885301642144f97821e22fa7cac8ad1d753e4e27d84fd0086033c1f84f47841e1a747a34f918d3627ec34786a11b32089c4d14f8f8bf209143194f8d85a638027c5c4e1025e146a25dc4bb039a175a7c4c4bb0ba93e1e1bd815d03193e1634a8eec9f0712ec2214f818e2e1c7424780c109a53dfe4ca810d1ebd3df627287269ef70b6434e83d7839612e41eb438392fe0e0c4d14d159a2a1b9c2148f798a161dda7bbc5850ab9245e2ba81c5122d3dd659c87509ed7319c20b8f6b0be63dce2cd858900253dc627f84fd07e6157c5f286069edf13fc27e849308393d2625c81c10aea245a720c69b1c823d227b6c227134d3dae633810f0e4214027b4c2eb0fc53d9e344836c9ecb1a3c30a41358d421d3a06ac0d502693d8e347870489af123c26b4e9b838a15bc74d4f6181da15ec6694f5f912a03fc4ca4f5d85fa0de41b34f5b95ca1e045734421892a10827acca3105b226d27abca2f05b226ca7aaca3705b226ea7a9ca3505b226e27a2cf45147e1e2451c4f51884e11527a7c4fd09f6040c1f54f4d91ea2fb27a5c3b50dd61de27a4c69b1e8f18f43044e9b9d3617427a2c78d0f3e2b9a7a1c4b1095e1dda7a0c56d09d53cfe59c8b609e7b07341e7835903e20ac43d94e018fbe1ffc7004135835204d279dc633089a18e279cc0ef00ba052a135c87704d61ee25cbc51d172d3cde2dc877a9e6b0c141f64f3381ea03ac4b44f31838a15d45c74f2f8be208b410d83ed0c69201e17e880694b32c24188498d931a2962796cdf50abe342a5c5cb8b0b993cae26c851d0b1e395a794ca9d0d661b145244f27953a1afc3578a489e3b199c21386369b570b141648202978f11e400d801d07de0fb445785bb0a36144c29481329437007450d44e389c603442ae4b298036004c08a4a1b8036004c23c830d1bb1281e1c48b588d2b1a543a743198632281c0a18a1f0e5e0cfc4f34a178c9221e2507c575141b03ac69143198286287c18c89158e56286a18cc3191426283433380f50286287c396872f0e52342c50a89e7144615bc2138249142e18d429285bb14c10c665068b2914360c645e3895a86330c645948a1b141a199c10280eb037e2edc1ed82d10286287c3978cf913ce016c124825e86330c446d58311161e214441b8c83141a050c50f8915141e3c74793895b037e0f541ed8729028a0c64159872f033a02c46374f278286287c31f8a1b178f14e40a18a1f0e5a1cbc50a8bc713cd120e30586090906100a6d5cb0911be36aa792c4fd17ab13ec06e83f317a93c8e15985d70ba202d40d087b89653050c3958a1e941b050c50f8a0d0c9a2ca478ec0eb1e393c8639789e696532ca46d54f1f87aa046c6724f1d92b6050c50f872f0682279a78dc6611a293c663c18bf681cb082c10987af01ca0c4a78bc20b0f613c5610782de9e2719546024f118b221402787c59f0d7e1d92786c2ad05461ac41404e8183b63a02783c6e10bee35d274ac6e10bee18ca2a0c4270a813a461768c869d03073c0544c9f89961c7235ec5f10d7a327a439cd45141221ca728c0b101661c22692c6551a4936ae0a18741143d2f1e2138e50941716ec3c7877694131b9c3bb81b30ef102be05980af0ba9269633b871c922f2f1c3aa482789722d6a0a1c34313ce1cd40a143af9b560c4a0a1ca231e0e3a0409c834313ce245c0a18a0b142d050e5078a09122a2694510834313ce0ebc0a180b1104e3a5476288fb10723a4274ace8103960f544278b091d230c4c74849819d8a) (ReplayFast.packedGroup 6 0x1d92051c92d08de029c051847108ce0f4c1ea82d1038a0a94156898d010a236a7f7c1f7064d3ede3948a9c98b72a7454c866120052fa61128be898931ca47fb4be597ca3eda3cfca990f3e316c54e82ed0cea31243c48aa51da31cd47fc4c5b95323fbc3d1c72b0e5e3b423cfca990f3e2a7462d8ff50f462a843c18ffe8f4711c4233874b0f461b4a7fdc2d717411e8e54e87a3151a1e3c7ff47a38e962a7425685c90f4634948014ff58f223ffa768ca95049227ca62dcc5b1532094c768479f98b62a6433a879f15421e54768c25118911e7e33a868f08e212ac23384b10e961b4c3cf8a2d06860d4412889f312ce1c743ce87891da11e7e3cf8ffc9a5312b42588d2898b726c454c8ff518b53fae1cb877e98b72a8423884670da63fec516868f1fde2a747f5866d18b53fbe7f790038e562a527fdcfef1ff62a52800c86f05a60b5c3ed4ff595323fbc54a846f08e2362c7fa8fef152a1a3c800833b13a60d0c1888a9d0923124441a5001841e0cec4e94fff8e522a927f9cb390e9d39ce3c48ff298b728b462482d1068627cc7fb8e7318b53fee7fd8ffd8cda0bd46244ffb8f223fca7fcc34313e53fde7a18aa49feb1ce44f94ff38e622a927f8c7210a353fbe3308ecc9fdb1cac54e4feb86860d443ce878913e6259c768ca8d154a072c7684fe98b3e162c00e44d7869e28b2210c42108a22f0c05e84d6970717d45c14fe58f2e0b3a7f1c9a30e7626d27edc4b1095e2a943c087769b3f1a746cf4fd191722b5a7c0c739140522e67a387c11171367e7a3863d1b3d2e0e10d8b829e9b1cec5604eed8a76149c2144e4389721c026d5c3d316762fb247fcaab01e625ba447caaf13be25cc6be8ac885430dec13982a1111e23fa5b5cb6b0289350e2fc820285430dec1508b549a2f091468b488f82b2005c4478d1887c72b54571869b15d10f2e2c885e6875b1ad46a142a184e6005c00883e306f60c240438081003a0eb461685fb11fe06ac1dd83cb1b560b34150868c9af31b2c35b801c9a871b2400e4cab8d362ae2626c4070b3613ea5fac0eb037e2fd2611c781183b1d8424c8762973f253c3c58936961728fc3c58a32960728143c589f891d72bac565878f15c5210656c878915a51e6e3b1875f0d8e0e423b3c46d173d1bd62c385991b411b7626e81011fae14021f1c37b02c2248c61143e18a6e2be21eec0f309d90be607184ec85df36f43b286c51b410b3e2cb8762839f037476b408b811627cc4898e81069e28043948f4b140906b620b88f283171ec477641858e3a123c38b411996162fb2045c185079a022c1778767140606b40c58e430f3e383c5008913023227d40e78087010a0b3c0c488eb07c10b3e042810102fe231c1398368839f063c08781011a32231a0c5c1ad01160bbc0c2891313e60eb4040818b1606058436186b11b4106b60c281ad0312022c0c7808113ce1d9c5018345138a0bbc48989f3039e0b3c72141cf829e0e5c0d5835b015221045f082c5161e23bc188874f040a35e20d6c9e7030a022c3b38a03068a2714177891313e6037418981ad01023e020d6cb0f11ea20bc5f082ef0316053c1ae826116ce0aa205dc2c50545022e1a78a0107ba28143c8808b030a06b40c780bb031227cc489836f13ce0be41f18397029e383c4d18791183a083c4fd81cf093b1cac4fe449196561b721f0c1611fca36820d6c345138a06b43cd43dd869e3f421b8c4d90e4d076e5878f4c835b3f6c50189a301ba022c17c8185122627cc3c8836f07c6279c1cb8313105e20d45878be1165623d41ad814f0316020c05d81db13f6083c0d641db86e236843a7868f0e361dd40ed875086e31ab4371871a83b715742f584db13f215b44fa41cf8caa350a0d6ca03134617fc35281ad0da61a04655871c835b32ac38f408b9c1e076c4f389f312263f8c60983dd072e06b416780dd030a0c4c4178be106b6053c0c5803d011611b424e84910e361c7c1f086f50cba073a0edc1ad1346061448989f306de0eb47ed8a03189a27ec0ed8c5105d205641b8818b007a022c2368497093a09fc2fa81f70c39313606e8e0f0d4a083c62641db83b60f8a0d6c185031e06b4248849d03123fa40d58fe3859e3f8a7f4c91313e6314405483e1059e0f8a1f0c3e1059a1c6a0d6c91313e606b46288f81859e0f8c609879a835b06140c481ad02b606ac6d08f8103b63f8a7f3c2650f613f8e17a83e29f031e44371877c830b0614707c34513892fa604282ac8b430bfc70743df8452231a0c2c185059e16841ef82e907c60ed43cdc34f039d16861e68be887bf3f8c3cd8fd70abe244c4f983df0152168434786b10d5a1d544d189fb11f61f0641c8b5287bf0bd4167818507c60edc1ef45a1859e1e6c7eb855f05f20f7c37187170ea218ec3df43df8e5228120c2c185059f1e440edc79f039f3f4450241858f36244c4f98e81039e31440ef818503b61d2c2af87c108da11dc2d0875111f620e41ef86e508da0c4416786851fcd0b3e10286e5059e0a8c4d1820f04a627ec7c085f317b91e6e3cd8a029fcf1c6c38b867709a53f96498836504f6231a3e0c3cd1fc90c5e352820f062d1e6e3cd87c10ec13f967eb8be997d227d27ebc59b0b1236823e0c4991fad0c5e3e0831697d32fa47f1c34f14013f8613782a29fbf05841b34fdd8d0a0d927edc79b0ec2)) (q (ReplayFast.packedGroup 6 0x4e418187270be236bc57186611b5a0374075899b13620dfc7878d070eca1d8c20e804500761c4c12f4dad8e52108439a8a01067e28ec0e5873115ba09246d68313072e20dc19c8c831b8936be39484210e6a280419f8acb0ed21cc4399874b152a1bdc3d38daf01d6266c6e5c37f173136be39484210e6a280419f8a3b039636b4189876b1f2a20da68fc1451a3e3aea67bc4fb008613f2622c33f1b5e28ea5f9c0dd01d6307c4cd4bd18b0e29162cc8a48904f13ec27e8bfb1ca9108639a83430842209c50144218e6a0d0c210873313ee14844fa80f30a4e33a44fc48278e6a0d0c210873313ee14844fa80f30a5627bc3a2882713fe3cb4506c9fb13db2d9473e48278e521cd41a184210e6627dc29089f5069e27a429389f90396372c50f874513e2209c28c855f17e6268a210c7330e6a1cc4506834313fa27dc4fa866508423a1c5018071161e23d43a78f911df227fa210c735141a0d0c4fa80f313f210846748a0288431cd4506834313ea27e439889fd0cca1ccc4fb89f10e521da409c89ed069e27fc4f481cb104e372c2af856f143e25fc1bf87650d1e10844f7851913463acc4fd864b1489146616c8ea088430dfc2138519188a2f44210806908aa010c01f818c97a317c46de82ca948b39f41fb8bd0915317c4624482787ba222c45488910f92215c07981cb1d62329c5228e6f0296175c0ca82db104d2f5667e8606941b1ccc39a87310e521da409c8ed109b228341a189f113d624444fe89ff0cca3be44f689f9170e0d3c501842713d227bc0e58a8d0abe15d42b885631dae13ec4bf80dd008604046db8cf91b5a0c4c4638a1f00be0e9c1d48b0f1a2e2e8447a8a5d1345283639a8bd50abe0d0c67b858f0b22280c506897e99ef0d0c39a87310e663b444fe8665069e27a43a48bd50abe1bdc26c84e70ed227e43d281cb0e962a240758c4b9cba33da5eac7310e6a1ccc76884d902723b5c27d80dd1e020d0c4fe86650e922f543cb8a031f22312a5eac7350e6227f41a789e9085e3b5c02180dd0dee1364394876913f21e940e58db7143e3d0c39385f113f61074325849517aa1d94107837d13453d0e0698309118d312e62583129e0313641a189fd13de109c7644ed1868627da766cf070cbe109c5b78d350aa62922552c4fd09f6010c7278d1311a12a5657484e71f4e280455f8add14fa147c54a858f154a13ea5eac52109b22f5476b4eb98a3e2be26d5c2050d1e36626a9c5851a03137c7de4b6596ca01c262ec41118091fb606581570fda049a62dc1bf1a0131260798071106e2c3c5a488f509de1d3c1f98f649797102c26184508f3f0374079879e954b2e5c0218e3511a20c146894aa188220faa54ecae9159a149c560433398fe0ccc6a94a9595ba2afc5008fa7156229f45f884270cae01545b78d9d0aa61c9c27d8a9189fa010c7274a4583960f74448888b10ae22a45224a8d971e1d443b58b4092cf072c39987291b6e0e7c33480dd01c22134428885512ce2f843fb88ad06b637942e8854f0f6a16bc3ff81569513280c4fa859d12fd29162e8876b07b128b658883da94232b7455f8a7d18fe2b524f9c9b31b9e2aaa4e9cab90d8e26d24d8cab113361674574498d95822b7c5598a7f084e39c223ec5d108fa17524b3ca63149e26145258a670a42307a494cab3133a166c2c48a848f4716742c3859913191e7e5608ed7156519a61cf83d48caf17e439084270a3e2fc45b78d9d00aa154c7c9431591be2c64474883901e6324418a84af87e63c02238c6650cc21e9a051c0a3153a3b4425740a381462a8462487291fea11c4552863b12ce1e1c3348785145a0e5c54681cb16621d0226bcbcb0e0112c60798dac895f028c7ed8aa0895b00a45ad44ab83963322250c20b1dcd119e0e68eb8874b011420e40a388ce2a941d28a9d014628b425784b10e5e316c4f944718f461cac396872f152a2a244f9812d0f3d119e7db83a589ae028e1d2834901450e9623383a513e5119e3978a9c874b0cec051c3a508e22a542558a91014627cc2338ced1539028e4e983a5014628442558a910d361d3c47d883910ae23bc5f08a45125212841cc8c7906260c440c9835b05b60b54017820b01921eca255c471152a12ac32d8ffc88e33fb439c8ff888df0e5c62e43e98ac62502051c0a307d1119e12486651d990fa61f489f3154a12b42588731152a09247708fb687d31cd455240a3895a12bc2588d1d13e6195c0518fff07aa1cbc39d8f43153a2a243c584e1151a146c0e5812912cd028e1d284b1095e347432b8dab05b226c43a584b1095e34744f983a50dee11bc23884670e5e1ce47ff8f43153a2a541ea878b0956345c54686cd07d20714112898d06f6028a32bc9f3074a213c59c872f0e721d3c54e8a950d36195a6d5cfff07a534a608680850319339e136835c98b70ecc3bf4a99872e2d523cfc4ad095e12c46734669895e12c43bf4657952212ae32b8d28874b400c3cf8a99095612c462d87430e320b443c48aa50f2a2a848028a2d0cd22a441a182ed13e626c41d28daaa007316c3cf8a99095612c48015005869e316a801c6750e2939ce0e08d008cd32a6462d84b109561e7c33487151a5239cc54a4c5b98b63ff27ffc4af09623faa7fecff515393fde2af81889feb1cac3d18ecd152924b61118cfe91b70e646f440a78abe) (q (ReplayFast.packedGroup 6 0x81463a8ec70d1e213c30b8b390e423c0a1f0c40d1f760f820e7c157039e1e745678343140a1ce439d8ae115861e963328e3c8f3b073c0ab879d15da0d0c50287390e7635f45708ac3156a199474b479d839e055c3d289c31546253c39f8343069e281451f87390e76072c5708ac30cca198c3a48a810a422ad407980711a1633ec4178837161e157c2b7856100be2f8464188510ec6267c654879786fe0cac090811d143e3e341e841cf82ae1e944e18aa314d6253c1a1834f140a28fc0e78aed0f2e1e7457386a105b21d3c47d885710720f6c5778311038e06ec1d08b87841a3c223cbc157039e2bb41a18a050e762b0c39c8ae1069e28fc3a287a513862a8c535894f02722b3c0e58d7d156a2e1c26c84271502379c18883131e06083410380dd01c223ec47c8ed70f62215c456855f1caa0f6a0e7c1570686281439d8ac30e722b841a78a3f0e861e944e187970f2a2b3c57381cb05b2146451683db156a0814107884f15b22c242f8861706261d5c0e747a582ae0d0c50287390e762b8456186650f4a198c3a48e3d150214845678ab51afa01c457688371d662d2473e8ad88f4b1d140ab8343140a1cec5618daf15da1e943ce8ae71a1e2b6434d874f11f620e40388313156a037407584d91736267a687c157140a1cec561873915c204e41138d990d1e1b2435a874f1ece23ec26f85b71072343c0388b77156a16042ae47a582ae2bb43a28343140a1ce457086650e762b0c1a78a3f154629ac4a78139159e1e940e58d7d156a2e1c26c842715021af456c8de71d030c4c1888f0301ba03bc070820b11f623e476b87b110ae22b42af8ec71cab39b41ea4def8bee3f0418687269bcf072c41b8b0f1906214447a8ec707aa0cac7628dc580be05226d7c157069e28fc1a18a050f2e2b3c0e58daf156a36de0798db700e136be0ab834f147e1e5c56781cb0686281439c8ae11d661d1439d8ac302723b0c26c84271b5e267c07583131b6f20dc5878c8310a2051419583d49b5f0e3c2ce876519ee13ec365841c9b5b16446bcc4d91d71028e0518fe88543028c1504d3181463dca172c0a305c931460518d78875b028c1d64c4581463eaa594c0a316512f1e0518bc69437028c50d4c2d81463daa439c0a310e5309e0518e8085cf028c1734c138146379a009c0a30025006e051801a803b028c00e4bcd81462f325e5c0a31a612d7e0518c2c96a3028c609436f81460dba171c0a305c52c060518c50952b028c5af4a8d81462d421ddc0a3077502a605180a892cf028c58048fd85aa0f4a45bc06908163d42454c9e90e7228da44bc97f0e72265a44ac9e9111b1cec518476d81461d8435b868f0ec6157c5dd82a11fca2e642c588ed0026006c6f78da108f20fb41f8889511ae1ce439d88a3115e0f7433286630c62223443a86d5101e192c721476b8612344a399c97f0e631cec4c846a39e9a280a334c10f082a140a210c0a31a9a006c00984791bb10ea634a820b10210e9e01c850282af1084394873115ba1ccc55f873514020e9c2d78a7d02ae2ba41d48071106e2d2473e8ad50cb622a21d4c7290842055c574873514020cfc51d873115ba1ccc55f83a70b5e251c5318a9b15623e9c28e857f062620bc58783a917c2214447a8a1f0cd2374c3a8874f073e071c243835906b60f4c33e854d05622e822bfc0dd01d62e6c4cd43a98e6a1ca4500830315d21cc456e82490e662afc4178b0f11fa23d43a8874f0abe1a3c27d8cf70afe2b5420e83e317da122c33089bf1a2e0bb44688719025e1b5428a83390b4e0e5c3b643a78e5210840ab8ae915961cd4500894714c62a6c19f8a3b03962a342b183a7143e31141cf866901de0384426884f17c22c2459c835906221d3c0f8867d050e20421d3c4210e52055c574873514020cfc51d81cb151a15d44cd855f0e6635f47d38ab10e622b741248abf128e298c54d83031b5a037427e85010a3e0fcc53e857f15aa225c5718661074e2d4c18889bf040a0dec176825f1d2200ec20e43a7839620dc58788ad10a223d45a683a707521dac7c486a2912f1ca456a8ae90dee0f8c389c64b116e1d3a2bfc5f10e4d055e0ab84210e521cc456e8733157e1cd4500857f0b5e29f4079833f14761c4c50f8071073e20bc41b8d0b17c22d242af835b192239f40a783f315aa196c6028f290b6e1ffe26f855c8e271ca421087351402055c3988add0e662afc2bf85af14fa0c0c03888371692324473e83f315aa196c2f88c050e4e137c79445af8492199c2928e35084e318431a85f70bf229245e588d08aff055c2108729159603cc39a8a01188a287c1818dac82af1ca42108733157e2ac40ab851d0b1e1da439887350e962a542178fa70afe2b8c3cc8df5104d15fe39484210e6a280419f8a3b15621ccc7d38abf02ae14742c78cf717e62e5c3b487310e962a5456e82490afe287c1cf83131b6e20bc58781bf17c221444cd835915de040413089bf11a20c142fc8c268aff14742c784fb085e0c0c39385f11e562b5424a864b1e4a1d94107837d137d055e39487350e9610845658a01128e298c19f8a3b03961c4c50f8c45073e19a407780eb01c22134427885517c22c24456835906b60c440f889670f561ed42a688970ffe15fc0ab85af08f91c4e39484210e6a28043b487310e661d2c5588a95159610bc7d38add0492) (ReplayFast.packedGroup 6 0x2dc63a78f7111f603745b84e8193de1cec539492593f61cec55c41f18076073c0f8834314821d1c2908cab1c4636bc5fb86e714120e5c771877705ce169c38e84b3124a38a60e58ec107a9388e39c893a9b5f27f439d8aba995727fc585c73b157929063a48fbf0cca27fc39c8ada83e300ec0e7813903e20d0c4c6c9250e92199433c842b128a260639c873b0f1925164fc89fd1dfe24ee39b89f6924b14842998841956e1cec4fc41f1879a00ec0e7873f02ae04e40e581f106521ce439d878d0e8e148429b84290d4624cc5438abb14e626ac25c8ea1062603ac39987a317321b343af837f1eb21a3c50f8ea907321b5475b478d8e9219bc332867908562aec1d6c4d91f86145a0f8c03b03e20eb4189831101d60d0c50189fb12fe1b3410789a28d9b0e3c5cc43ad839600ec0e78837161e22b442883d5072e1b343a483430cf20eb23a1c5a71d751b3629b8343075b27bc5288eba83e3072c273803b039e07c418980eb068619bc501897f15121d245cc875f0a6e0e3c34789ef134612e416c8ea907b61b5475a41f183962c3c42883db05b20d0c3378a0313461d2436382270ebe13e430f403b839e04e418787810f1a1d143a187890f160d0c0f88e91075a223c01d8aa913f201c439c8b0f158e23d43a7869b0d9a2b1201dc13903e2073c3c4878b061e1e043c68e910e8a1d0c1a183ad111e35f44fa8a83125e292c4208b0f06260c440778205007623fc105869b18ea1d3c16d82d511f63b9c42b8e7680771cec5538739155a072c39f85f11b32186c347849518ea1d3c1688f5711f61ad442b88ed07aa16fc26f8e05072e0e64289877f143e016431789230076097a420c1cb10a223d423389811d8d0eb60ab8a0312962a7c3518ae5159a2acc39c873b039601c456f88371d42320c53f8ca90236318a0f8c3430e861d140e7878d0f02055c0f889e91e8a28f439c873b146e28c426c83ad146a1a6c3a788fb10720c4c06e80eb1dae3dc44c185890b36192c6a38a29101b109c4d543ad839e1e340f8834313d21cec51884d90e7228dc3c08a3d02ae2c2c7a287430e8a0eb43a788fb11ea23e441c886d115a0c4c18880dd01d6081476b84ff1306392c2af85890b360fcc5148d47097226ac2eb8423027e10f21d6c68f0d423db46cc41f18686073c3c587890e861d143c08139075a2b3456489f90e721cec5638ab709b207c4562869b0e9e23ec41c831301ba03ac76b8f71132616242cd864b14ea38a46318513135606c43cfc01b026507c61d681cf0f160d0c4fc873b156e136439c8ac70f122b243c08acd0e861cfc2f88c670d9a1d3c47788fb17c2215c41c8313062203bc070879f07320d640c98c7903e20ac416d89448f3f287c3b587270616235a366c68f0d42366411389b6875b0d0c0e787890e8a055c0e5879f075a1b3452f894313fe210439d8abd09b23a044ff873b157a136439c8adb1286297c54b8139161e379c47a8a7b0ea2109c2af8ec91dad1b361d6879f03960d0c0e787890e861d143c687810e7e1e743fb8b0f06260374334873b0d9a203447d88f9115a215c49284a3094e2a1c2e9855f1dad249616a82d905b61cec39c81cb02ae0f5473b83970732287c49284b91bca3a5a492c31301d604e44c6893f12662424482893b1249263618980e101d603bc18881390fb6263453b8a41094126364c6820b0f5e26144d48a4f1276296a4c6c9951ea62b4455c893b86f6109c63184d9126223567828512901b3c0c3a784d919551b3663a8ec70d36213c55c8b3909b23c0a334c79d161e0c44102831301c203ac07781cb13e227ac488897f13f61a6c5a9820b18ea1d3c4d187af05a20b6c16a88ef11f61f6c5f0885703260f5450f839705420dec49888c7010a0a8c15682770d9a3f5c334479d90a223d4763874f0ea21a6c34f856313f62a3c49d8a571cee38321d6c79f03960d0c0e787890e861d141d68a9714be250c4ff87390e762af44068de706260c443ce8daf01ba03bc47d88f91dae215c456855f07aa39dc25d82b301363b9c415820705bd203656d8a7b1c46093c63443ad8f3e072c1a187430e8a055c1f0831306221e746d780dd040a0b6c16c82d511f623e472588570f9222b41ea880d097237946eb8ebb0bae06842a5855f0f7a13f476b85031832229426d84dd1fc6105c30b85b1075a1cec463480d83960f541cb831301d603bc39f89ef14de249452089ad131239dc1cc8c2d1dce287c0f6837b126221d21f0c1cb106e2c3c64188ad10a223d42338ec707aa1d3c3a8869305aa1a3c34f855f0ac60f844068de51bae3aec0d087bd174222944f5873b0b6120364f78a6f124a2904762479f83960d0c0e787890e861d143c081570272280c4a58a67153e1a8c57287390e76136446a8ad7131a29fc25c864b1d420c4c18880dd01de03843cf820b09fe1eec2af83f310d2175c028880c9d4312e441b8b0f115a214473b846707b60b5474bc7bd114a3aec542c5d70a9616c24c6cadf09b2139c2178427131a3b244d585bf09fa34d454248d5839e1e041a18a030e722b7c35184d90e761e2457281cb0e861d1439f85f118ce235450f839907aa213c42a8b09115a0c4c18880dd0f3e0814725855f196229fa46ac76b0e4e0c2c46a4e9182ae2c2c72aca3d1afa28ba6d7c311040a3c0c3a787211a1f1a3c30b479d8622))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac601d83871ce739cc4cd4c378f0e1d8c61b85871e513aae3b18c1d0b0e292274bc6e714153a463c281829c03132c70041838b76136428e858f172e145467b87630bd2033c0c181149d031e143c78ae49c7f2ac456e842b0e6e38a655f8fa70b7614742894e2595622afc7d3851d0afd388e2c9858314913806373865f0e2937ce553898f084e167c2c589ab11d9379e43c88df01de03846e2cb3914b23c5c7c24db5881e140a6d7c01d10e936ae1828fa29b2f139c2068d2715ba1cdc55f8fa70a3e351675c8d2389fe157c06e8d229a4f19642f88c69187208143478e3e9a1f28e43578df299c30e3c67e4cb38f0637d2625c1cb0a3e13642068eb909fe157c06e8c4a96e3136428f8059081a3ae45b884ff0b32161c56e8a491e521ce42f989271402187418283071c49329e26d8a4896e319642f88c391e52136c2c38af896cb3c1c4a88f130be2349c2088f671c9e381202cc05500b2145a5a7cbcb0ef61de42e18a9d8dd602a2537c6e71dc6345252ac6911b2d290656b8ab313da29fa4c6caa70e7627d24c0caa916ca2aa473e8ac4928b2aa42cb898e924b1d8c35b858b11d922a65388a6f0f3a29ea44bc1cb106e2c3c45688511d7629541ea47978abe3aaa3b6c313106e320c45681450a0e3aea3a3c19d02911cce34d8b708d473b9c2d5c1a11d7514fe25c81cb106e2c3c456885111ea175c75d8ec708ce1a4c2b882d50b51073e1028d0e828f0e5c6bb405780ae32cc57640578f021e2c566403b8272073c01d83430eda03cc03888371692015c670853f0b5600ec1a1876d01e601c441b8b4900ae338429f8b0f11ea32441f986a31c7a27e453a87391cfa2b1c56285f116ce185202bc76d00e220dc5a483430076073c09c81470a7e015c2d5c7470cde19942d5842b1cfa2d3c4a2405780760d0c0a3853f0eda01c441b8b4901e6015c39f87491a1632442af83f30d46141471e8a9d13f229d43af87391cfa2b1c56285f116d2186c1278f2f1cfe138428587328d4710a47408e231cfa36bc49285f11cfe093c30d453f8cf2329c3a441478eda01c45878851106e2d24079834f068600ec0e78d9b1a16157c35181470e8e19bc3328a410b5639f45148a6f0f39051e09c803b00ae0d0c2e481cf069e1db40388b0f10a220dc5a48d9b01e6342c2af86a30a7e1cfc3a487971d7e26343af8763115201c441b8b491b36225c1c7837f01e6370c6418147161e21444178be1061e32a40e5811b130239f42d586b30d8a286c2df8b208f2f04e401d8057068617240e7834f0eda01c45878851106e2d246cd80f31a16157c351853f19220fcc3cb8a3d130628a43af8e7d146a17c45b486c50c36351c1278f2f153f16fc26f889582be15723cbc62100761d2409c815700ae0d0c2e481cf069e1db40388b0f10a220dc5a48d9b01e6342c2af86a30a7e141464883f31b86320c0a388ad0e7e32a40e58cfb112a241c3cb8ad71cfa29fa3cbc071161e214441b8b49105e2f843af87631b6a260473e805f151e27ec4dc8797132926064f78a6f131226b4090832b023a0dfc1e88a1f05a60b5c700490783963b1c2338dd707aa0b54195819d0e7a1ee244ac505068617c430d8615049e3cbc73f863309c2142c37386ed0e662a7c5018a7f1d422b92399c6c50e4e006c06c855c8a7f14fc71187490cca36ba351c67919e61d2471186a30e6636bc3b1838f06fe3f8c44a8bbb19561b9c78c8a091dc60b9c1e38d450592112c770476d869e0d0c02b803b039e27d45178a83125e292c4c0873b0cca2a9c3a48e3d19e62aa453881cb0eda2acc6f38313062203bc0708205120e2aac10587b11f0a23ec42b87c91d8e39dc1ea82b30656371477349078e762a9c6cc868f0e9e23ec47c8857115a0f541cb8fc5120e169c75d8aae8edb015c1a78a2f06862604332803b13ea1cec5538e3d1552072c6798a710e9224bc54181cf02ae1db47508aaf0dce2824771877705ce34542df81850bee23b23b6c057039e00ec1a78a2f06862604332874913ea1cec5538cf31c7a2aa46d58aab061e0c4c18880eb041e263c4d9838f18461d843b1876d0d6e162c50d4dab94e219942f88eb3136636ac5578d2500b234526d5c1cb09720b647548ec7145a1b544298205101e3d8c6cc4ca78a5614ec4204bbb85b23b1a4c6cf8115bd26064fa873915591e760388b0f10a220dc64180f3039633ec6538e6f07aa119c1ed878d833a0acc5ad4743871e2eea02bc03b0272015c1a1834f13d21ce439d8a310cd314843c645ab95a21ce44fd44f98b32351a27ace231b5d07c62c7882680af00ec0e7813900ae07c43a385210a6e10a41a1898d1956388c6d78bf70dce0e5c770877704a2169c1f0c71d096638a20f8c05700760d0c520405783e200ec0e7873f02ae04e41a1898d039619a429085371c463a0425c80570f3a24943fb8b0f116a1a6c3258ed91bca3ce418983110c0e1d3c5c282db05aa038410583e711f623e42548ee70f76215c4568e771ba6202c1ea85ab1d75015e33485370a4210a40e787470686388c6d789ab1d0204e40ab803b131a072c0f885f11cfe0f846d58c6700ae0914127831305b213d46cc861b01d63f8c34786c909f20fac399874f003623e40af88ad0e861572334c139039e00ec1a1898d03e21bdc3a5873f0e9219bc4c086689b57072c63a8dab1459) (ReplayFast.packedGroup 6 0x2b8c2e38a7d085212e43b6853f1cfe03bc070831115aa082c76c8ccb0f620b5416d88f90f7222b42d68eba8b8f00ec571873715ba1cec50082490e96072c5318a9b1b2e199c56a83e3199631d447d82d105aa0b6c41c87c906260c4407782050416097c7268b5c89af00ec4a48a3b09ce0c5409c8ae90b8e2b7439c873714022afc7d384d715c61e0c5a7862514fa10ac3438ad50c821ecc06e80eb133626c468386cd0ebe0fcc4df868f0f851ece01d8acb15d20c542e38add0e6e2afc2738a3b1f4e135c571878312921ce45008b4f0c4a10ac17b81cb02720c4c67c883700b6320c3e288ad028a046c28d85a70b7e3c9c3af855f136216742e7817903ce12cc6e0468792921e0c5a782f70d7229143368ec11f721c5c30a86871491189617b803b16e2147c33b806d099e2b545f9871f08b22ff4189868f07e626fc41a820f1656183226bc03b062a139c5748add0e6e2afc7d3873914022b2c0e581390f6629f421584b90c8a1f9c06e80eb133626c468383f3148a2b545bd89bf186a0e3c31287650d1e135c3034a459292105c2098e4f0e4e249c2fa8a4907d616fc7c547e7862620dc64188ad028a335475d47b389ce00ec39b8fa7157e1ce457481cb128e298c54d815702720c3c5b8851f15aa2fcc31e8b7b062626fc4178837106a2c3c5f087c5115a2cac42883db08ce0f5416a87e709f613f467b8f2507e6082c10986070d1e1d941c7837d022a287c06381930f651f9e574894714c62a6c273855f136216642c381751492066c33d8c6f0f7a055445285b114da174a2e3c31500762ba44a485c715c619843c186e71e3228243bb82e70e2e3c9c2df8abf0e76280412483c30c6e21cc21445c7807628ec09c830f0b8e1f9c1a9490789b2147c213866710cf144c76489ab0b7e291427e47e789b21414310803b15d20c540ab83290fce219c0288aa5176a2b5401d8a7d0c962b2c25c81cb128e055c5bd89bf186a0c4c41b8b0f190622b44288907028930d601d8a7d15d2139c09c80dd01d6266c4d8838f1a0e1d941f98bff8d1e36a25dac65b0be2319c6d58726954b13644a4851f084e199c71a8513135616fc5228aa48b8f00ec5658a3b15d20c540e584e702722afc39d8a010492171c53e84290a8a1db473f80dd01d62b544cd89b116f6306427e89bf0c721c94366838f0ee22ed22e3c315007628ec55f873b1402092456581cb1292199c2388ad516f626fc2e3839717960f5403682eb109e097c58482050621171e09c803b14762ba455f873b14022b2c4a484e70b8e0374075899b13620e3c3b286cb0d6e2924636840f1c9e2ed619c80d50ff92dee10782d914591ff60c4818d034a02e40f4471186fe0d9a2e3c1cb00760c4c67c8837161e016c6418851028a0f6c5dd811b05a226fc19c825f044a36aa238c667049217c46348c671e5e36ac5bd43158076055c5758d4f067e0c521e4c64f10f10c560ab803b15d62b3c18a8ad908e22ad41e48a8118822ed473e43c982ae00ec5758c99147e2b3c18a8ad908e22ad46be8aed0ffa2b9c33080f30e5a2b0c6a7824912a2109c78e86350dd21c8439185f90e222ffc61a83390b4e06cc74d83c90b8e267c1bf8fd897ff04c41738a168e23055c01d8aeb193228fc567831515b211c455a8d7d15da1ff457386611a9e09243968ac3084e18d42fc87230e423c7407989510e221c3450b8c350672169c0d98e9b1dbe171c4cf837f0b161d9250bc0f3023604bc6548dd90fea01a45848c9704bd1ff607981570076285c57546578cce097a238c157159e00ec575831515b21cb45618c991a9e09242388ced15ce19845ff8a810cae1ff25ffc157062a2b6401d8aeb154629ac4a78c410c9a379a3d3c4d90a3e3132238c15715da055c567803b15d60c5456c8a3f03961cb45618c991a9e36745408c410c9a23a446f88e7107222cc4568bff08e21d8c3b0855f1e4632c4573447182ae00ec5758c990e5a2b0c6a78d9d1502193412487a708e23c8c74a87650b32161c7b34bff82ae00ec5758879062203ac107899f071e270a18ac15700762bac3968ac31932353c12489510cb617c463f8a811e2e2ad46be8aed062a1d043278ae70d723c4c5ff8d1b1c9e3cbc795c4e10e4d3c5e0ab803b15d632642f88d4f0492196c73f872d158613646338f098e4e3c161838f349e07014421d47ff8b1a1474622801300360fb45b743b78b7637ec26387ff14910ece28e85bb0a2a01643c98c2907660edc1d883b502662a3406b8c011ca6249c2c68a1a9a47055c01d8aeb0e5a2b0c64c85f11a9e136428e8727060e0c1443f84171a4633da780c5250bd92f6e2138efe923f1e4c397872b123e31745ed85bb18521ddc1d983b7076227f42f886ed1b42160c26f8e050aba3ad606c816897b71e4c396872b1a962aec1d98bdb1e6e1bb45b24c5d8b263ad25b2c01300360074457491f8b2e3052165cc990be21cb45618d4f0a4a2d9432c8c7f084e38d4165891f0d663172548c58f09b214743938a911d5d235e00d8013003a235a773cadf158e283c4cb4ed1882e104c23c8ec3803600741f54ec18b323ad6362875e982f1e1c60b4d9d89b2195c28f84270e4e38d46ce83050b0e33dc43f4d7b9af62ba21c3c7871a16157c2b78763070e266a758c5f50e4d39ce20986c90c3d2e660ab803b15d61e1c7588b991ce5)) (q (ReplayFast.packedGroup 6 0x1cac51b872f13d21cb451884d9147a0f8451a8a331232289432488790e82037407780eb01c223a44738983107220942ce8c1f0622140428f820b07e628a43dd84b910d23c0a1f0c65b0be2319c29f8726846f0b7c397872d0e560c54224823715be27f45638abb0f060f8453c84391bea1d7c56886c10c9a323c4dd443983961cac2af859d132e03ac62d8879062610e460743e189b21e0c28f8677189601645688b4f05ee01b42678bfd08b21c7c4dd83f30d1e083c1888b2d0c1908de18a872f0cc21b9c771823713f2280c3c18f190eee28241cb85a705ce0f8211bc3150f46136433086e71dc60c3c1248e1b1d2a3c7431986370e4617c405e8acd15ae29fc0e5864d0e8216b447480dd01d6215c26b83d509fa0e5c285877e817b1e0c5a7877705ee16fc38e8717030a02f43608013046e097a3d1c6610dce3b8c3968d4b158209243c18f190c6e28241e1842905ce21ca351c7830ec5112616f872b0076055c09c844909b21a8c56f8ac715b6072c3f7842b14f234dc3f3874117822fbc06e80ef01d60384474855f1eaa265c42b87a31a091fbe395851f18962bdc43c80dd01d6307c4cb46a389b21cbc18a803b02721a8c4fc8acd159209243f78a750c9e1d0443c88e911be037407588391166264c188859d1a0e0fcc3f88ac5041e181c67089b68fe3092432d85f11cfe30b478447ef89b2147c213866700b22fc42898635135616fc2fc8f930b32235a351c72f062a00ec0ab813903961a8c50189ff0eda27bc3278bc10e8221e45f78cc90abe23a406e80ef01d603844d18d0510ae25fc3d1c38f1b9e0fcc3e183d48edb136428f84270cce3b2427e89ab0de91a8e0e583150eda1e8c312887917de1d0406e80ef01d6038447488e710ae20e43e488ad07aa0c446f287ef0566072c6eb8a6715ca2b5c53f82db04161a8a3f7c6250e82239c45681cb0fde157c2ce85d7133212e44c447ef8c4a1d0446f88b30076055c09c8d0507e61f0c5698999041e181c67089bc8f870acc0e5874111ce22b46eb88e90f92379446f88b30e5e1cb416d87c303421f7c45087f10b62049c2a5814919622d6a3e1cebb0baa29dc37e86068c4b1894569864d14f51e8e12484d90a3e109c333805917e218d44d587230bf23e4c2d680eb09ad1db61248315007604e432d85f118fe319c319853f0dda16b470280dd01d63b4426b8d048daf0ef418183388c4b193c3248a768a7f09247828e7e89af139c3d1892888930b7c396872b007604e46a58ab715762b0455e8249039611242148a731cfe193c5e08ab90e8221e45f7855f11be03740758f591a0a22cc4c8838f07e62f52224c1cb0e5a1cac55d86670892037407589910b3a135c55c864916f61d044da88df071e22cc3b2868f0d961adc3038b6507e631b226bc5f1081a30e463686b30d8a2d92224c1cb0e5a1cac55d8d4b049221e45db8cf90c922eec763805b157226d41688bb885bf0c5401d8a9b14c6251c51d8acb0396135c22485050a7e2b7439c8a010c4a1bdc36b8a7d08561ecc06e80ef01d603844cd87c306221db456a8b530416002c3da87b110561fc47c288fb10ae1f2476383d505660b7a3b6c1390cda1db23e1c03b1536298c4a38acb062a11242828a7d0f66038406e8a01039620dc5878c8310a223d476383d50e9e1d4415984870abe158c3e18ad51f0a1a5435287ef10fa20b416fc2df011a017c46147b38396055c1898cf9105e20dc587805f17c2320c42888f5028a3b1c1ea874f0ea2340c0ce82b3090e158c6378ba10fda19f41ae46d78dee00ec22485050396251c5318a9b1b2e2b5400480dd01de03ac070899b0d0e2c3c1888b530416002c3d8882b1f0a23ec47c8857115a3b1c1ea839705660b7c05a851f09b21e9c27e855f0b12174c52485a70dc61dfa343c51f09b223d476940098396055c189882f106e2c3c5f08c8310a223d476383d50e9e1d446818f850d2a0acc24386a50ac61fbc43e881d105a212416f808d01620eac0a081270fda00246734625807614fc56e873914020c5451d8acb09ae11243a581cb128e298c54d8ae30c4a037407780e10d0e29f421584b90c8a1ecc2af85710ac61f0c56a83e31c82082c36b8b848f87136409c8a451a091ece5c68cb08edb30b46d584d90e4e291449385f51a0a23442cd858900351a1e01d8ae3089213643a5851f1b2e2b541f18fa88c4b00ec57184d90e960c4c58788f50e9e0f8c6cb8a7d08561f9a29fc315007628ec56584d7089204e4187853f0cc21b9c31283528ca7147c6ba8ecd183118963108505039600ec4a38a631536055c19482490e7a202c31987230be216b456a80ef01c23e143dd8f0b11f514fe18a803b14762b2c26b874b02720c3c3d4835300761124571848314fa1884282874b128e298c0ab8329101614fc07780e10f76171c56a83e30c96082c59145c789b22ed229fc8970625120e26c851f1b2e109c333851315aa26ac2df8ccb149223ec2038d35107234bc2814449839600ec4a38a631536139c55f87370e762b7450082490a7e1bdc33086e70c6e18cc21487230be210bc56a85ad01ba03bc070848306222d4c10289bf05da097c22784491c8d120e41a8b0f165623d47c2885f10e21ec4329820b090516b61898837161e320c4288f1f028914fe01d8abf0e6e2b7439d8a010492072c4a38a631536) (ReplayFast.packedGroup 6 0x1ce45008d7d00e220dc5a48c9107e6320c654811b15d204f409c843d14fa10ac2a38e7d0a2e2b5439284df06723ca41298fba887b00ec6be8ae912922a6c217879d15c61e0c5a782f7099e19dc3bd85cf0e3d0dbe36587e2811700ec18a8009156203cc565836f01150e1e1cb8d8c811700ec18a8acb00122ac451d81cb011636dc50043858b16167c524408b807635f4574808b15aa252454d8071106e2d2473e8a7d0f3a2b8c3c18f1914120b9c1e18872811700ec079808b14760dbe1c38d7a8117196c01d81cb1afa2ba40388837169232441f98f131a762b8c28c89be80130024045836f0e561cbc1c1c33f13f9076e0ed8b5286e71acc30e436f8076022c004823795ba1ce411b42dd862603747b8413d827a1cac3968aba827b2afc39b8adc8117002409e872f01160ad619f89f8811704f439785ab00120c5409c82dd141e0cfc4bf82b513f633b44ff86610dce022c286838313de193464742b58e5e244c187865b0be20ad469589ef184e073c3a0864f13fe1e4417a86e71ab606141b786ad070a1dda0e7c8e911be20e459c8311039e1d3a16ec13d0e5e16ac004831502720b741b98a0313f6305c3b6897f13de03ac3268878870b16fc50d4373867e002216ec4d90cb617c4633833f1406244c3c38c1711b23b043938da10b7e32044918602856b1fbc1c2413d8b56002418a803b159604f401d8373067e0f3409c830f056a198437382dd0cc21b9c17a8791030a252426c87790eee0ec42df8a490bee3a543938d15048a0c3400780d31edd0b7626c851f084e3b2432942b580762b54574894714c614143108ae307c61d3c47d88f5107221b41898b530622037407780eb01c2082c4cd87bb0f5e21a44148051087a29f425c864b1db211045c2805f056a0b7221ec4d90a3e109c33387a709fa26ac2c48a48827b00ec09c833f070a29f432d837315d2280409e8ae30f220bd43738d5b030a1ddc35681478b7e292209ec5f10cb600ec25c86870e9e23bc47d88f511ee23e441d883910da203c45683130622081430d83f3027a39fc31984230daa10f458f8704827b0fcc26c85f10e4e196c6338239048a234406b813d0dda18bc76885bf0a3504f625c8631084610f409f813d1d76051c19646878d1e1a8430b8227137d0e1626c851f084e103476484fe86e700ec09c8787182e266c07581c1067e28044838a7d1732017402f837315aa0c4c4178837106a2f8464188ad16560514090811d06560e1457182f50cc21b9c6ad87770b9f16fc7934385982e266c3c3894714c62a6c25c864b0b9e1bb47558385137e083c65245cf8f0e1de43bb83b10b4e287c2e783590abe15cc2b2875f04d61a3c3d8820b0c110dce60b878709b223642f88ec1186e1c9c52483730b7e3204301c77b03563ad22d5c00905be0ea619f8d4a85bf00ec143cabf0e7608de19f8a0080130c5416f872b0e5a1cbc11b80091456289448c8a33146e28c44f484d90fde28a41f08a350c9a1d0464788e911be20e44598b390c1621e4188874f0ea21a54070820b0ac62042005cced1471002611b874b05be1cbc396872b062a0a1c4fe893f158e296c5498ee71576072c26c85ab15b600242158a790f66037407780e10dba2b443368c2d0016228c1828eb0801713641838f8b0b4e16fc5c7855f0a02249c7684009839616ac396872b15762a4c52d893f0e5e055c1d48ad10012037407780e10d0e2c3c5be83110e82082c301800b0f6a1ec43a78c751056228447d88f910ae22b41ea82b31cda3c542b1808d016a376a2d5c72d0e562aec5498a5b127e33b456883a914f234dc2d543a989b2147c2068d44850f08dc16f872f0e5a0c5409c87e707521984373828713f224444f589f1141e25fc28689ef0f66037407780e10dba1aac4fd46dd8c9a1d046e288de8d571b9c33084d90be2349435e8c2d1a5618cc12288c70c0a3f5c36e84fd1da2142c44a4605924e1ab449a830b04f9143626c851f1e0e109c6ba8ec91fae3062143c31507521b9c33086f70fce08dc16f82490fde18cc74a86370e4617c4211828714ea2b143268741191e23a446f88e7136e20e459c882505da0c443a782050c0a097c02d843e850f13640e58a0f0b5a037414386ab0e8223a446f88571a220f542868ce48d57283c0e584d90c9a2624698850d06720e5c1ea884f16722964301874e850f13645478a57132a34c428686d7067228641cb83d5109a213c5f08b0916720d6c1ac83110e9e1d442a682870cfa121c35543a9846e0b7c39783a913f224444f589f113fe072c67689fb1a4e27bc32785ab8e822f045f788e911be239c2b8856310ae2ce44568e0d0b560f521d4c2df062a1f9c26c823707522b2467683e115890ea63f784d902ae072c3f8862510f21d045f780dd01de038447488df11ce215c41c87c9167222b41ea83111bca1d3c3a88dd70516157c2b1850107e61f0c5698a5f07511fc626c83e08fdf092426c851f1c6a109c33380590a2618d44d585bf0e4617e46ec88b700251f9e11b82df0e5e1cb418a8d4b150e293c55b8249141e264421c8ab919da2af400486610dce037474a86370c6610a439084490b12166c5b2444989fa111c28044399a4e10a473f423785be1cbc396872b062a0c3c11b8a37146227a451e84d904920f8421c8a390cc21b9c74a8ee31c3602f221cc23705be))) (q (q (ReplayFast.packedGroup 6 0x1e14589868f0b1e1d8c51883970a62199c05e86d50eea17a42f281b50966133475b81e5071e3d6205ec58f0f0a1ddc31985b90e4217dc27d8bfb16c901fe39680090f0a3c6461487791e6e2af436a86ed16ca317455c864900fe2c4c55380f310f101fe34786cb136a3d6410787031b920c42036c009013a1e143a583290c42172401d815702720c3c54d8a63128e252403685051d2230a439e8ab1072e0ef45e5889901e601c450f80ab105e20dc6858be116920d641ad84810a9a09ac0a8857c80db00ec51d8009013a09241878abf017a2ac407980711a1620bc41b855f17c2224c5a48481192201fc1cb83bd143e0d641ad854d00da047e01d8a7d085239f473f8ad480db1e143b1875f12922f2c05583bd143e0fcc124866700da133422984590846047c3ba85eb03ba2f3458e829f04bd047e131894714c62a6c3c28f3b0eee17c42d385b915aa142452484010246047c365826b1fce26fa131c6ed0bee3cea03fc03b157e027451d80bd156201c441b8b4919220fcc0798481106a208441788931a16157c4a48947153600243c28249061e1dec3bc8f370b4e16f437686ef149202a462e84c701562b541fb840114fa199c036845308b2108c2ef85090236048c19c86d71b56287c3af876300fe1a3c36580c5137e0e44168820f02de0a5414782631d7902f601d894900121e14124830f0b1e2c4c3b180bd07860ad42148e7f05960dbc37387750882266c58e8c5b0d960a7414f805b1492097c26d832f0c4e1c9a220c38f12ce1b3c24785ea86df0b2c2c787850ec62c4c31c87770e4217e42dc8a490d96248458e81011f3d0c5631d864b0c6e1b9c57142cb8dda17dc31c42b592922f2c1e1858f0f0a1d8c58985310cce01b42668d550bca11640ee85b917f62c74077c6b7149102f63c28b130d1e252478c877b0ef23cdc57185bd0dda1bbc5248f290152123c5fd86cb15aa26fc1078311106a2cac304863b0c9629f4298806d08b102760ab803b15d61cb45618249001202740778ab501e601c468580bd106e157c5a48c9107e61d7c15a8a811cfa2b6432d85f11bea1acc379863281df055c01d8aeb0e5a2b0c4a88009172e163c28e84d901ba2a447578cf707c217e41f58e35017a209a04ec15700762bac3968ac3147e25441248009061e03bc04e8ab501e601c468580bd106e157c5a48c9107e61d7c15a8a811cfa2b6432d85f10d8a1acc30d8f671e5e16dc26f855d02be1e6a15ac5250cce109c78e845118c21a042618f66813b2a44391809d067103be0ab803b15d61cb456189510492002418183390236027455a80f300e2342c41b855f190605140df899f06fe1d8c05ec5c91bc621e4324864f15b20b2c540409d8b1e147426c87270bf23e4a045cc9915d5014e6a78aea8013014c045872f056a014c045872f00120c5404e89f501e6342c2af856d0ade280c4bf87871829027619f805381161cbc396872b00120c540298ac7156e27e4554824901e6027433086e71e3a18cc53a85f11301027656488790c92193c5628c7f14e9014e045872b0012014c5568441146d014e250808b0e5e1cb400483150492014c72a81cb08822acc5538a83149624bc04e8a710f6603bc07086dd1556196c2f88e7f0c66108c3738aaf0b5a16ac25c89b30e822fbc11388e705a22094756825e813b31fc78e8aab0dce33b4557405389420924045872d062a014c04e8071088220dc41a8a311692203c1b78a290cce109c78e80bd0c6a1dd402a8ff086df32441f98e7d146a196c2f88f13180a18cc51c868f0daa193c72140bd8942014c18a8bcb011602740388837169232441f9872d088228c41248667084e31fc78e806d0c6a114c37387750e421c8c2fc80c306de146a04ec3150942014c1e183c5072e0924045872d00120c3c5178aa7175a072c04e83d510a22df43a0863b0b561b9c74a8e1b0c6617c405e44a181161cbc00489e9088227d2029c3151e32022c396824900a603cc2208a31147221e4324864f1ae228d2220c071106e2d246488b0f10a222b464180f3039633ec654887907b639bc6eb83d5086e02c43c6405384920c5478c808b001228bc55781cb0882284c2d689b30b5621e43a08bef01d623a4168898f10720e3c18884a10a32081445480530cad16ae557872d154e19242d545ad8396022c0048aaf0e5a2a9c6648b7b0b57193c5558c7f115114660048a130396022c557872d154e092418a84a11152199c21385190c6a263c39180eb0b5912860e5808b001224bc5258a831782193c2af88790e8233245f789f301de237447482db05aa2f8442b883903261284188451982de1cb455382490cce109c63f8f1d1be618d43b18aab0dde17e43b7864916f63e2c5f789b307e20b4471d44418396022c00483151e322abc4978a8304921cbc396815706aa0c0c2d680eb131e0dfc388891b02c21104454864f0e822fbc47488e705b60b5442b88ad07aa3aec286c1a118dd110655382490cce109c78e8df30c6a26ac37787650bf223b4365827e887b162c2cf8da086df03cc12f8a17040a28e44188a3484a70bac1b7408b8076022c56e87391402094c19f8a3a84a700ec0458add0e72280409e8505062a002455880f3159601c4685882f106e15bc2b08be1190632a41298397077a287c1ad81990fd9094e01d8acb00122ac418a808b15ba) (ReplayFast.packedGroup 6 0x29f457188eb0a4a19dc26585e50abe1d4c34786a50e3e0bb44df40bf823e04fc05e803b00162b7439c8a01129200240ab808b027a16ec273851d09b238fc5b7851502a204c43c786eb0cee132c05480bf0b02179208fc03b027e2ba405e8ad500162b7439c8a01129200240ab808b027a16ec2e48193156201c441b8b0f169223d473e8ccb14fa2b8c4758677023d064e09f80bd0076002c56e8739140225240048157011604f42dd84e70a3a136471f8515026205443c782e70cee327a0a8c03b15d22b540048ae307c618f466588fb11ea20e445a83130c0e037407583f319e2266a09fc03b017a2b540058add0e72280451d8949128e298c54d800902ae022c09e85bb02720c3c3c28e9118522ac41cb83bd07862f2c0798071143e02ac4178837161e2f843e28b4910a20d6c1ac8e7d14fa149426685ed0bca06d44b3855f0b26160c1e8899b09e2292415881b702aa0ff433d8ba0817b00ec0058add0e7228044a4800902ae022c09e85bb0b9202f45748193027e2ac40798071106e2d240a88ae311d61b8c37583dd06c6157c4cd8967166e17ac5e584c51e6e2922101c66d0a4a132c2f2855f09e21d4c1f9868f0c3e396412a871e82a300ec004800b02ae022c51d80bd15d204fc5588071161e23d4428882f17c203cc56e8739140225244a38a6315361d346ab874f0ea2266c34786a10ace26fc0a88227143e07ae7b483ba832700ec05e8ae900162b7439c8a01147625244a38a63153600240ab808b027a16ec2e48d1d143e04fc55880f300e220bc41b8b0f17c22d2442888f507ba12042b3815115c623ac336811e82a3064c3a78693128236c41e981c707362e8209fc4e71b2e38fa08fc77d161a2f2a05ec03b00162b7439c8a010012055c045813d0b7604e418787851d22317404e8c2915620f0c0388837169202f4359875f0abe0f7205ec6f11492160c6fa409d8f0a1dda005c03b00160c3c09c835280db1364633806d118d01fe2738fa7157e16ec28e851518ce2344036c0d70e4d002e004824900da01fc04e872d001602f45178a3101e601c42dd883704c62d245148e7d146a2de437383c9147102f61248009017a16ec131811f0dce07ac09f862502a104fe124865b0be239fc211813f18922aba09fc65b0406193c3a0887911d2237c473885710722ce441283110e9e0814347861f07e610fc21d813f0dfa0f6a101ca7100e220dc5878b4911ea32443a783f30d1e1a8430c89ac83d729fc5598ae501e60f2208fc009017a16ec1318b791416290408f815182a221e467680f3155d054609c88ff10f1047e5058624817b1cb45608aa701e601c443c8837161e2d2447a8c910e9e0fcc347860115722de430c86e7136a1a8455e400b813a1cb403f806d001202f45188a3d0b76147426c851500161b9c51c87f11ac5002e3968a3104922de408f8a350cc2002a05ec249001202f42dd851d0fde136428a81511a22237c0f586e70fe20a720f5c0090a3a136468888df04922ef408f4151801216ec28e8b6f0846136428a811b14fe05441898837190620940a281b5037e26742c883cb09f617a425983f31d02193c21d415189b2147406e80eb1736267208fc51d09b201643198e1b0bee3e4c2c087fe817b1cb45608439157202f42148ced157a19843738636817b1cb421c8ab90a6202f437686e7157a332c08f88fb09b620e45b283130b1a101c06e8502817b199c298872d08722ae477186330e42047c55e878f0179047e3248732813b01fc036803b15d202745588071106e2d2412480090076047c2d78a7d1cfa324456a83f30569047e0388b0f11ea20dc5a480f3001200ec0ab811f03d62b54665815083d72d9c383409d80762ba404e850509ce002401d8e2506262c3c47a85c715aa332c74b8ae2813b00ec1248ae9013a29f42148e7f15aa0c541658949001207ac3308ae307c6332c47d88f5107222d4189831116a6181c06e80eb040a26fc1f9899b0b221404479872109b6137431c8a490daa1bbc043825d170a259c0c7804709660fbc24f829b040507ae01d8e7f15aa2ba400486350c6e1c843738ae307c6332c47d88f5107222d4189860701ba03ac1f98f1113350276004803b02ae02741898b0f11ea05442388ccb15a9027633382490139054633389490b922b8c47586e7017b132c5048b0d187a02a204ec53101ba03ac2bf899b0e42136c6788633080e1bb4524407f80da00ec0ab8aeb15da01fc55a80f300e221e441b8b0f0c762d2447a8c910e9e0fcc3478601180a2b6203fc15700762bac3968ac30492002428e807f1502348c3968ac309b2310468888de80ff14744a88667084e07ac31a8c610bee17e47b3858d1f2501b61248009013a1e14036807f072e0f141de83c3017a05442dd87770dce098c1358071106e2d2464883f31612237c00482490b76098c3c287770dce0a7415ac2490cb617c430d822d1e5e14fc795429d8c4a1d02135c0090b922eb45098a2f155e29c4327874110f2237447480dd01d62f8442b8945131e0d6c57781dd029e26cc1c7818884c71494333842714c218d20a8c07f072e1cb43a58a310f462a9c55e80f310f22edc324864f15de2ae453989d30e0d02f603f83970e5a00243c2874b02720c3c748858f14621e8c3b18abd017a29cc327874110f223a4075885713222bbc1c789b4817b)) (q (ReplayFast.packedGroup 6 0xc4410286170c363b2c7948759046e107c702800f0619093e2f8865b030626fc3c18ae312922bcc577837f072e24c411b8c55180a346c1f542378eae3ca42df8d0082a3015409f878315c628ec05f8a010e722b742f8865b030626fc16c878515961cec55f800912ea1364610899b038a05441ed8205109e185c58487571da9060e1138c0281f3196c296842700de31fc6318455048a04a455040d78d921ad452440c78732287a02ac0bf001201541a889590e7225c202ac00900aa2ebc4ae4055817e04fc06b8351018e01541c186650c4200244b7896301f225dc0c18969040638f44b641838a0a19a207cc00912c61414332862118163a1c290896d12d20fdc07c8f3301ce03dc4a9818312e61b9c5048ee30eee345417385bf0bee17e40c28254836f006c4694183801224044af84b90c9630fc107820b12aa1ebc1c788630ec201445ff40d7827e02fc06383830cca00242f88ba50a5e38f4290896d12d2035c4bb81579de215b40c140d7827e02fc06383830a5e2e942f880550cca00240db813f017e031c1c1852f00123acc4aa8ba50a42199402a8b6912d2258c71e896d12b224044b285f10a0a0c3c16c8e9f12a6035c18882051b323b2c52186c5001e004c2df84df1c0a162c0a1cfbd0619035e25c82d90ed220dc41a8b0f1d4222b4407885115de0e5c7e288ab0b4e1b540ab85cc818f01541c187890f161e04063835101ad03e6606831281af00244bb896d12de258c4b9820319961a6c325896911f6148411b40c780aa0e0c33283510be21e043c58789001225944af890112b225dc4b6896312e60c5425c82051b32186c34783f30e9e23ec47a883911160c4c0638f4112d1031e01780dd040a3664347874f11f6215c4778be11202257c4b285f109ce148426c84171dae157c06b88d3018e1c9a06bc1ed0ed6050c1cc8de901f20d6a063c74f11f222b44778be1018e035c18585150286169c63c81930ba501561c186630cca0e0c21389ab0a563bcc60580090f16318c02a835112ca257c480895912ee25b44b78973062a332c109820b11f6215c41c84671cee0c4c06e824f12d2039c3d787db07530e8447e424f8a56136473884ff080e16fc2e1879e80ab19942958c6300aa109c2f88c7f1aea0914127876f0c36144c20884e107dd0e0e004835112b21cec4b5436f8f121e2c564431586220c54587885111ea39dc3a783e90ea103e606480f886c709dc49a4315862228b458781bd039a214447a83d30e9e1d4434983a10d3e3f3216fc37d0ec10b760098bc6856b26dc35b88d683af12140168ebc80d7075c035429d8e2a0a6e0618716850f14142b68ab11f4e148c045426b8b1a292212ec6930e9a21da125c24b0c69095600d801311a508de41c84d905b908b63cb8606840715b466b8afe83bf25ac39b8970836f29bc4b94193837a3cf20c1c8fb11ea20e44458311095e13aa0abc55f0b963d8c3af413f817e04fc5758735140104fe0048351027d00ee4fd89f5140627bc01d89fe82a30714516413f92f21cd44ac40bf80120d0c1a0897480771a6c01d40bd8cca19e4215408b8abe15d427e8107133500ee1fb8712801716fc3bd4009801600ec395872f0706002c00480bf0f2600ec397813907520cfc08f89ef011627d4038883716122d2446f8e7d13f631944ff864f0e81022e01d872f001602fc004879302720ea419f813f1406047c4f7830f09b202f41d9897f13f603ac3268ced062627fc04582f50cc21a3c6ad413f82720024005803b0e5e02fc1d48793067e047c4f7830f1d22247c50689f4817f002c01d833f1a9d00ee005803b046e002c004815700762bac3c98139017e2ac4143833f023e29f409f89ed15a904fe01d80bf156200240ab8aeb00161e4c14385bb1292196c2f88d2b151a01c4417883717c22d241ee8c910abe0fcc6fd813f0dda05441cb83b116a2287c5bf83b682a33cdc524848f0c2904fe3c98776823f14945ed40bf801600240ab803b15d61e4c4a48139061e0b7c0c185bb0a3a13645b7842714fa0ecc19f80bd133603ac18980bf0cc21b9c5868b510ef902fe56a8ae915c60f8c325808a817b14740ef85911801022e2dd851d09b2145441a8b0f165623d4303875307e6157c2818c01019e0754099400b801200ec0ab800b027a022c05e872b146e02fc568811f155a03cc0388d0b106e2c3c2af8b4910a223d473e8c9114f204fc56f88790c021d3a09fc785185211bc703411f801602f4395872f13fa00240ab803b011604f42dd851d09b22dbc02c8515085604c408f878f0cee132c17385e50b02337a08fc00b0012055c01d808b027a16ec28e8b6f085602f4395830f02723a4456f80bf15a22b6c57b8ccb0d3623ec47a8839116a0c4c30380dd01d60fcc6788996817f002c05e872b0e5e27f400481570076022c09e85bb02720c3c05f8adf023e2ab4079807110f220dc587863b169223d4648874f07e61a3c30f822d044e086c4dd88a30d423e2c56d842b0f1e080a08fc51d09b22dbc28a842b025e10346d686711d7213fc2c68581022a2ca42f98c66817f002c05e872b0e5e27f400481570076022c09e85bb02720c3c3c28e91013a30a455683c301e6342c796855f0de21acc3af40bd8012055c01d800b011604f42dd85c9017a2b5409f8ae9017e2ac40388837161e2d2447a8e7d1996) (q (ReplayFast.packedGroup 6 0x5444df408b8ea23bc45588fa7011505463308b06828f04fc02a80bf14021cec55f80670e722b7437380a70d1e1d3c47d883916a626fc36186b11491035e09f8055017e280439d8abf00ce1ce456e86e7014e00244ba82870ea223ec41c8311040a32e435d86ad1491029e2df8776805f015451d89471536298c03f8ae9017e280418a86f70e762afc39c8add027e00bc56a83e31996084c10588fb11ea215c41c88b508ce0ea473b83130fb603743d780a701ce29f42418ab0805f015451d89471536298c03f8ae9017e280418a820500ce1cec55f873915ba00244ba813f0be20a1c3a888fb10ae20e423383a91cee0c4c3ed802f01ae3252017c02f0be208144a38a63137e2bbc10383971f8a1ebc3bc85bf0cb6039c376861b1da22ac206bc055147601fc57480bf140200244ba873b157e0a1c3a888fb10ae0ea44a38a9b1cee119c3ed881314c60c5441c8313005e23bc41d85ff00ce04fc14180d70b7e137c7e28515023608540f7832c80ff04fc2e4806700aa02fc500873b157e1ce456e807f15c61b9c78c87770b7e3c9c3af855f01862b540a38ab1028626fc1078311106e2d2457f8a7d084e3c1c32f8d351491050e50486e71292050c1718d611491051e3b0875f09b22f442fb893502861c9c16281ff06be09f2061c5f10caa3c4c6ba87150e2e2fec06184d280ff019c02a80bf14021cec55f873915ba28ec4a38a9b027e01fc56a81bd137e050c0a38ab102a208dc3af83851335051e26c8bd1104e13ec2138bfb028e2dba0a1c6ed0d6e24d41b187790eee09c4094c1b3078d01fe02a8a3b00ce02fc500873b157e1ce456e800912ea04fc2f8807f156202bc4df82d91d3e266c094865b1a56050c794875f180a346c2cf841a828716fc26f858b0aba1dec7de851503520f1a094c949084e31fc32c89ab048a01bc671838517f610445248a9f17b102be02a8a3b00ce251c54d82830e8608dc4cd407f80aa02fc500873915ba17c451d813f00ce1cec55f800912ea30845b8899b14fa071425c865b030626fc16c8a2d07b608144298617101e1a3c79487050b7e3a62033c055017e280439d8abf14761ce40048975128e298c54d813f0ed201fc56a80670a4614b42948ab114fa2b2c1fb820315d21e0c571864b097201ac5848b1911660c4418984eb0c0e182c10580e714a901ae004886b114e10ec22180511b0e21a443287d1113e018404684bb149a02ba033c05500fe2b5405f8a010e7604fc3b48067159623ac3c2878f15d20f8c66588fb11ea20e445a831301ba01ac0538a7c80d7015405f8a010e722b74333806a814f192c30383f307ee2ac47d384fe80d7015409f806715961e14574876911d601fc05f8a010e762afc39c8add001225d4213806f0906338c63089ab1786102c524406780aa01fc56a80bf14021cec55f873915ba28ec0048975128e2a6c09f806b0f06050c0338ae3037a26fc11b822502a2085c4cd88d1071e029c094406b80aa01fc56a8ae900d6076c4df406b80aa02fc500873915ba17243d48661027e1b9c574807f15aa1cec55f800912ea2524176824f1aae080c4cd8a7d18c601ac78e812b048e02a2127c055017e280439c8add0b921ea4330813f0dce2ba439d8abf00fe28ec0048975061e2ac47d3808b1a221d4442788fb10720c4c06e86531ede003c0088def09fe13f42498d311492266c2df81c50efe075e1cb83d480cf04fc02a80bf14021ce456e873b157e01fc56a8a3b001225d44a38a9b0f062b8c0a184e7037a26fc11b8151049e266c333838f0eca157c2cf812900cd06f6107869d16f60b6418881bd039a071441a8b0f10422cac42882950c1a0ea40eb424f8286139c02a813f0f062b8c05f8a010e722b7439d8abf00fe2b5451d800912ea251c54d828302a208dc4cd838f0eca157c1c2859f0dda17dc0948d7500cf10640334129825213845f8851514fa169c25c83f7171508de0e28e9f01ea15bc16d82d5062620dc58787c5169221440bc84f107aa12140168e5e80cf25241c78765070a24d413a847500ce04146fc41518d1e1b2c35b8a490b7e137c2898423084e29f432584b907ee36a20a1c055027e1e0c57180bf14021ce456e873b157e01fc56a8a3b001225d45588fa71842266c0e28b7b137e050c0a88237143e0e641ea884d109e2f8458483590626098406e893517a213f211bc37d06c62f443b241518eae1b2c35b8cf7149210742df8d3e828713fc27d810901fa1d5c5e888d104ea24d203fc05502a22ba405f8a010e722b7432d85f10e762afc004897500fe148c2948ab102ae2b2a03fc05514760544574813f129200244ba80bf14021ce456e873b157e03e432d85f10ed20c3c11b8acb11d616ec69e86870e9e23ec42b883906220c4c10280dd0c2e186c24a807f1562106c6ab80111336050c06b8a49137e1bb47f58aee828716ec26f85850286381203fc65b0be22afc26c807f09fa091462286ed0c6508de02a815115d204fc0048975017e280439c8add0e762afc2e482870f521d4437388ef11f62de441d883904720c441028cb90d761ab452485bf09be1dfc1c3851482a3015405f8a010e762afc0048975046e148c0a8423780aa04fc3c18ae3147602fc500873915ba17c432d8183137e0b643c28acb129200244ba873b157e03e41878ab11d3e266c127884f1612) (ReplayFast.packedGroup 6 0x44c6ec4009805e1cac005800912e21cbc1a089fc801700bc39780bf001600dc6a58e9713fe00bc3978037017e352c0048959011627bc00585bb12261bdc327805100c227d401d8785013a21e437780f5152a25fc2cb8fc680c300dc017872f00a227ec05f8d4b00122564045800b0a5213640308ced140501863c281f080a300bc3978037017e352c0048959011627bc327800b122617c432d8d2b152a014450181cf0e8101462dd8785013a31747e386ed037900de1a080bf0016014419f8e97001225cc017800912ba09240058051017e16ec13189630c9e00dc4b7806119da25da030c02f001209240058051017e16ec1318963061e1e147488c2912d20e5c1de83f712b61d0461f88dd11d2237c43c820f17c2215c58c80dd1e6625541ad83d509d6254c1c7814f036a3fda01bc02f001209240058051017e16ec13189630c9e257c4b28e7f084600dc4bb87f112d221e43a080f711be239c59c88250ea213a42b3843f188609743e78060806f09245bc86ed0be216ec3c2877b18ba04fc1978e04801700bc397803713f202fc6a5800912b2022c4f7800b140603244fd85f10cb6073c3a0864f13fe01ac061406d82ba036a035c6e716f2091432d85f11a961cbc291806d00d616fc4b040c9805e1cbc01b800b13f202fc6a5800912b2022c4f78a030c9a080c3a089f511be148c26c8d108187055c4fa406b8dce2de412285f10cb634ac29184d9015e231c35e80fd0c0a01aa01bc3410492014400580bf005e00244bb80c312de33b44b986e70cc23a5478e86371dc6386c31989630e4619343a08c8f11d2237c0648bcb12aa20e459c83bd07860bdc188874f050208143478037054d03263bf85110671030e017800b001225dc4b680bf18fe2de44b186e712e6193c3a088df028e2ce4778896880a300bc3968009068225aa005c02f0e5e0324004895900160d344f4400b819200bc39780bf1a96035c4ff800912b2022c4f789f9001601441cb80c313f5035e48986e70cc21e0c50482e7030a029c7ea871680a300bc326874111be22cc30588e7104a23a442b80090e5e25646a5872d0e5612e402840c393f217c432d81831346035c4ff86e70f06030a06bc64f09720b645778d9110a5002e017872f017e352c0048959011627bc396872b1e32002c4ff89fb15ea12e43a088e911be239c42b88b3104a182c028c0d713ea0fdc233805081af148c26c8c2112fe071443c8ee91781022e296842700de199c67189ab08ae122c6d085bf18bd002e78c89ff0be2196c0c189a305b2002c4f7864f097207ba005c65b122614b4213806f01f2022c4d5800b1b4103261a0800905e60024124896d005e1cb44b5890112be259405f8131072e0ef44ad80c912d2035c4b780e70c9a19244b189730dce3c72073c02f0e8221e446e88e901ee039c5f0885710720f4c1ea81930621035e5bc821301ad032600480bf02620ef44ad8397005e25b4396896b1202257c4b284d90fde0f844b1896f0c9a1d0443c88dd11d2237c5f08857107222cc1ad83d307aa0c4430580c9032504c60178009049225b4396896b1202257c05f8f1912e6076c4b4821312de19243a0887911d2239c07b80e710ae20e4412846706220814107820b12aa1eac3e580610262258c1fb8cda826309242138f1d0cce1bbc31a87230bf235b419c812f0262234c054806905d6097a109c5f10cb631fc0c1896312aa193c25c82d903df1d046c888e483b7002401780bf1e3225cc124896d0e5a25ac39584d90fde0f844b1862512de1d0443c84b911d2237c47380dd10ae22cc41284670c16076c02883f30a0231b42cc813e80a310ec22180511f9201820edc4d90dda0b2c3bf84230a162e7421d41bd8b0636820dbc8e10e81051e2f88009005e1cbc4ac872d12d613643938307060a1d0443c88d311be037420b8b391d1214020a1c083031d04fe009801d036d035e373897281871ae406140bf805e1ca40048c8a815f105c62b408b8cb2109c204845480d73b4427f40558b7e1dfa017c055005e00244ba83cd175d019e20b82330c3901561a7802f80aa00244ba80bf14021cec55f802f0a522b2c2968a7d0a462ac4033873915ba04fc0358ae30dce029c0458ad504062ba4793875f0abe050c57f89bf0f822242045c05500d62b8c0048975017e280439d8abf005e14b4033873915ba252409f85f10caa3452035c055001225d405f8a010e762afc0178529159614b453e85231562019c51d8739027e1da425c808b15aa192c1fb820300d62ba458c88b3045a2bfa045c055001225d405f8a010e762afc0178529159628ec2918ab10e722b744a38a63153617c40458ae90ada3bc418a88f5040a222c27583f30cb6186a045c0551476019c05f8a010e722b742f8800912ea1cec55f802f0a5a29f42948acb09721bdc2918ab1027e02bc4df865b05b23a7c4cd807f0daa1bb41c2875f0ec61a3c1bf87051cea2bca03fc7770a1618c2017c055027e00244ba80bf14021ce456e873b157e019c0178acb00fe2ba42dd894901161bb43778a950bda3f1c2468a490b0a394c4cd8d571561022e02a813f017e280439d8abf00ce00bc56585bb0eed01fe2dd8949013a1bb43778a951c463f1a017c13f00aa02fc500873915ba00bc57186e700fe2ba4033873b001225d406b8ad5028e022c47d883916a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fe74988a71df50f9e52783e58f1630a2003c5670aa100163d984811741000641787e7072e11b4000819d028a32143fa87f7190618ec58c8b391d262144473872d07b6191c3a784ef0df60fcc300886310ca0a8421f8d5f1efd00064178355072e11b439783ab108a211c424887110d20f9c3ef8001000a001c484890501fe043415083e487cf1edc1ed8c2f17de1cac427885107ce1ecc66c8b390fee15dc3a7814b10fa180402f86930ca11ede3f382fd05a202c40a587f519062c6459c8f7511ce375428585770c8e1edc3a78fdf01fe19ec415868f18260cec71b482f905e21e2444c947129e24dc5cf8c29126521e61a4866890d31f9c17e881d1055219617e886319762ae456c8e1518522b12431c9c3136e26f44da88318f1e30a2417c0dd0e5e24b4415482d867625fa415c33b134520a619d89e6903b088c193421984320c9a409cc611b41204648e886e901700244ed466b93ba109c4eb45f3942a0ddc4c842f385e62f420dec3790ec903d62168531099619ac07a8c39037a1ab4135442d8a621c842f9826b15f106f66bc8af9085a13740de8c688fff1034338822b0c36392c2fa800a8fe30ac41ac47ef896637723cac7951b6517e639085f90f35039616d80e48fdb1f9c4be837b13411f9e1bb837512f514b62968ae28eeb083c3ba47e382221e8c0c4815d00c11f3e00489d48f970b641078bf48f87146c5bb855c8f83044450383891c3a38c23d1c2fd0f451eee089810311a11ed6354869910f91ece2b38cd88f570cec4f047a786761e1a3d1c37716b11e7e00485ce8f3b00244ec47978f2e13f21d7c1bf01d60eba3cdccf71e9d1e5e27d8cf702020faa3c9c52107591e361a489d48edb194c3b6878780122782135c58104d5041607e8104862b10343388bdd062a392a084c1091b69011602283ea8eeb2c44577476d86a210e23acc00912ad194e1a486528e8731443b241db8b12076a39ec1130206234a2e3c5c704391cd6124833884a7094c11288be8333066406584ae8e67227c3e780628cd319a44df46df802600746ec446d80121cd4394846d0e521cd435ec33b0c870d24500446d87be278221cc00917610ffe1ff84f281131b7c01e80888837106c4d041838cb6060a20dc63b0c86192435e403581d200d2129c33b04a507360e684388097012c20d403587f600d2129c38f04a502ce0e480b2811311b4044441b815a106a061c3050185171e1bd85c68a5b1e642964383871e0e0a389c5391d05073e1ba81ce83b70dec0ed47118f1e3802383c65b1a751bce1c48d288dbb1ae47e546c39dda39120abc49702ad168617d85a08d7b276c4ee81838be2060a07cc37901f1070e16d81c307b51ac60df80ed02891aae19d89fe8d3f196c6c246698446128467f42119b420214108466385b231dc09a465793c2194e1a38974846708cc4ac46358b2a324a30cc55f1b25185604288d08c171b2435a8d888c0b06fc07688891945180e34185fc8bdb0d445d945df8676255a2e7c34913c513c60dd84f08b5b006c0098dae8b5708bc67f432592fe0ddc4d182a10b5608bc19288c70b5a3e1c04381da8b9b06ec6ff45cb87ce181a2e3c15d0b5a06222dbc4bf0e0916be47d883900e116b62c2859503b516ae4bf8e331c6e33fa2bfcbcf028915f659d8b608ad7004c108c595031d00d603a821100ba00d46d3454d9262018229fcf27149214be2c9875e8a5b1d8c2c18f270ec114ae16c8e9c843b08bc10e88d08a3315dc437450b8ace1d4227cc0d106d90ede16983b689e3071c3ed4221844230ca129c30306ce359c48781610776094c6c444e99a66266a261c2fd064e0cec4d1897f054238cc71b44a1937e12844cd44af809a3f3a256c99513720a847af44a1854234ca241c66d15a911c640187f488df0cec5014451915a3bf2073c0e70e35110e19e89f88793167c1e44441867627e221fc0ff021a007a059c85110aa1fdc45680b3029510e616d84bd196e0f6220fc33d1221106e0118ebc883332c4256441189d210045ad814a80db0bf4036840b80c20c9a1fec0dd1c620c9a1fbc5f307090fa65c883d487bf0d0c4e243dd8b1634021e5c67919e50f263628764876f29747fd43b38af62cf2045cdf501163c4a1d8cd4d0b450e1e2b584b70bad0e0e2cf83738d961d921b1ce7720023baa197c47b09810c560848baa85e717cc1b940898d6e0df413b86df054a0bac04442e393362cc432342878bea2f72072c7db01ca0c42131c64b0d3a12e4523425d816a175a12ac2d91d4e32c2127cb911701092e112825e846f0b847f04233868e2712116c21907bd05ae1b2816b06d508560e285751679084e2c38ed082d706ac0b5420b86162cd2101c69b13b507c61c6838f134107be3ca8f0f0ec61d842c586af1b11076e185815d1f6a006a0e7c21d180d06f6110823511a1064e1178326816702cc2eb4157807e1072036c4e100d9051e0428e3080df01bc206867108a904c61bf87630ec23f741c241058212234207dc5f30d1903e61be89a081ef161c27c40f5881a19ac22840e78966175a06dc2eb0151035e1f788e281931afc6c440c3867207ec1b2408b8926022a035c10700d502fe1f6851a81173c4c35c841b008a32e2035c0fb020a22ea030c21904522342028ce131c7100ee2c4859b1b1100de2fc824a805f044460f400b8206) (ReplayFast.packedGroup 6 0x80400e80a908f6165404184c7031e179c06e852501361d0447488df10462c6459c8dd50a16297443e87d7009e1a84355409b8c76289c31240938e5e000a03cca4f12662e82015c57707f1000e00081bf000621e2013cacf1386267c5aa82771fbe24c47b3887f0b2a021c5b940258aee0a2a003cfdf12621de41b284e518e208043934003850600041e781cb038e06ec0df8355072e11b409c800302c21a84003809318de1d3c15c82bb0d4223bc47d88f511ee224c411888b101e0a4414787050e0600ac23f80790fa61f5442c8883004a009c71584ef0862109409d85088127107c4a3400782720e5c14181610d420bf41aa888902f607d46378367029e001c3a7404f85220a3c0158078800f0ae415d86a111de23ec47b88f91046203c148828f0e0a00ac23f80790fa621642d980070cfe1eb2001c39700020f3c1d0873b08da06fc0e581c7037622242e684f111121ef43ef88a10b66013c35082fd02f607d41b38365029e098404980030a1629743a6886e8007000c350809b119223ec47b8823101e0a4475e845f0aee11fc66787050c4616d2027c88905060bf41db804f196a0d9c1b280c5029e09840f680930f6a142c00388f88127024c2858a5d0a321d52049c8ef11f6033441187b1052200ac147408f8d1239aa013c08f057616da012c08f05761c143818433097d00060128551004a0d5423682b300021cbc746819d0959000600080250af6009c049819d1d19009e2bd80ed11f620240bc828d1ec10096000802707b6213c59c8135004907d65318a5307ce29aa0cdcacb1ad62afa0bdc35506ee17cc4cf899307ca266a04aca0103ea27da012c001004e0f6c4278b39004a0a0c04a8ef10a0a0e5c23681390e7605ea04ac02707b6213c012800105060e5c2368139012a360c0b0c161088605ec0fa88eb1851025601383db109e360c1d183a108da0094000802707b6213c59c88530ea20bf41cb83b706ca0a0c65a80c504f2005c1b3855f012a02ac05481590346264c4c888331335031617e83b706ca31c40cd82930481009e012800105060d541cb846d02720b6416b82b3004e0314282811702f70edc17e836706ca03540b0832b08ba07ec36b864282c3281419e8aea818b009c00082b305ae0b64168802505060d5423683ff018a045e77888fb11f21f244568de50a1a3bea062c3b705fa0d541cb84e70272222465a844306ce0d94637832b0322067406e80d108ba004400b827904f6045c054816102fe05ec00e84c7018a016c0a08f750fe91176638829309d10ffe1db82b305060d541cb855f0ada222465a8c6f0322067419583ff08860bf41b380d101ba0d9414184e7027205143fa8b190e9e1a3c4188c71058e1a2400880170152045c7ef817f003a131c644849e8887110c56543ff850632d419580dd0afd0cae17e83b706ca3fbc17e83b706ca31c40cd8241067a2c0c3bc42418a9a266a013c00105660b5c16c802508da0e8c12080930e760cac01340938a16024c1fcc6a90ea90cae47d88f90f9222b46f28efb0bae1ef445288850b62117471584c1086a0cac0a443b786ee0eae1a4899a804f23e417e839711121ecc41787bd06ce22940a785b3000e1ed4013429386de1de2013ccb505fa0e5c3d98365105e222447a888b11f6009c14980f107fd0a4e47782fd072e1ecc1b3814f019a0d9413088890fb620bc47a888b11f6208c14187af03da31c40cd820505260a2e24284ea804f098441187c9004e03740788ebd0c0109061d1800105660b5c16c802508da159c2bb809311ee1cec04ac56d072e22243de88cb0aee159c2b682fd072e1ecc417836510fa1ed4130809483eb0dbc614402784c20a0c0a2814b00960a4c102802717ae07b46388cb503370c9c70884e90f161de204ac7e50e720902049c04f076e0d244a3404f8692298a012c001072e11b4012809505660e841ed8bef109e21443968b1916721fdc3a787511de21a8435486a514ba142c421882f029613bc43b8029086e377a012c00108da00941ed872f109e21443968b390fee1d3c3a88ef10d4237942858355072e20bc3da8849075606744218144804b00041aa839708da0b6416b872f012623bc47d88f511f21f24411888b16fa22b46f2864718de0ddc395872d033606740d080070292051477e802501ba038c417804f0aee1aa427584850df5013e17e836504c207d434c828b0f6a2c543f08817009d07d617e836504c2204433f8241118a1f543db40938ea229742858355072e15dc2be80930336067439685770ada297428582fd0f6620bc1b2846510fa098440a88bd1086051464287f30fea2c64395874f0fb213bc02786a5051607d41fc8650908715dc2b6850b01c603c452e828305fa1ecc1b2882f10ee1ec40f68c71195e20c63558d65088120be5298a6b149e20c452f48118f5a1f4c3dbc0790df51ece1aa83770be6267c4cc883113251bee17e836504c218061498205064d15f61d58c6f1022210a000c0011e7e213c2be82b307b515f6000804d8aa23a34026857b01da2d8447d88f50f922024445814b02f213cc0588023090a397a2a8c57d07b512b62bd80ed0756211c7ba87f51bca052c05887de8003000415983a110f20f6c4288b7d109e2ce45f786470e561d3c31d868f10d203740868c2f07e618042568c050442389a000c00110f1)) (q (ReplayFast.packedGroup 6 0x30742df86e3087a168a04ac09502771cbc4f0409580020e5c27382fd012a1cbc574878306f21d8c09883b0812b1cbc04a8ae8822f16fc37184210147028c2d140f38e5e2ba204ac78306f2307203ece8118522b044eb8abd142a0de460e87610d461abc026c58316c90006236804d000201e600489e4809b002403c804d00020e5c4e889d9039615b403e839b073a33a45c7875101e2169c47d88f90ef61f2445680950f12277c6588c1116b6141c0a44095872e000402689d90ada072c5c785a70ef61d2c1e689e101e61ea203cc009012a000402689d900f21d2c1cb84e7079a04e44f080f3111e1ea4049877b11ce169c22840f3800201344ec856d03960e5c5c7872b0b4e2774373877e80fb000402689d9121a274403c832900f90136004804c81331cb4049404d81321cb400080f313be02644e5890d13a201e44eb85bb009a024c47488df10ae2ce41ed850b0d261d3443784f10002024c474885707b606fc4be839b138e024c46f8b39121e33b43a789db0d1e1a844d0822703d5024e3a0872b0c92193c4ee89db139e19ac7d0404d8002277c4e8890f072e0b441e782b305b22684026897d01260e744e383030fda0eec6b382a11fbe24c40ee80811b1222fc263890a812700044e5890d13a2024c3a0872b0c92193c4ee89db139e149419940f3813200041cb878f1852031639689d6813300044f08095868601e600080910e5e00041cb807907360e741cc89c500e22c3c47a80f3022e24444f589f10ea2142c2bb80950d2638347048ba0812b02544ff4079800201e408b83a3074202640628d7d00e22a2c5298937161e214447a86930e9a142c7068e171c31031604c800100f2045c1d080c5143e0e5c4e889d9039615b45c787510b4e23ec47c8fc50efe215c4568ec71776175c65882d11342013425989cf12fa1fb433c82a1126222fc0428069044a0a8c12f826f0e8a093431784568133000403c8099022f35fc4e24099800201e41cb8098818b27846be8aca813304e4273888f013204e4273888f1afa01c45658939161e0dbc47a877b0ef21cec3a786e30dd62adc34785bf0b86235c05480c38992035204cc9e113b21e240e5856d14a22e3a03cc0c3000201e4048c009138901e6000839707420e8c03c878b14c6251c54d89e100e22c3c42888f5012101e62e48c2901321a4c3a6850b0e9e1cec236888903ea275c5438079128201c40e38b88812b1e3c3bc86e70b92031404a4079950e01e2086c12516d503561738b46818b1cdc4fe40c3872e030c3c78c290ef21b9c27a40c3872e2b8c4ff83e51615026647d88390e7601c44eb40978a4e3bfa003c9670b2a2cda000c00108da001c65e8a2280fb072c2368ea3056601f4046811680fb15b40e5846d18de3dd442788a704ba3b1a003c33b000d00963c7877b0ef216f454e4007804a1cfc3a58397079a001c03e839913f2072c2b6872b171e27f42d3877b0efe1b9c3d4407d80fa0092003c0251a9600941cb8c290b761e3c3bf807d07360e741cc89f113d624444ff8ced13f6001c4d18093011e1d02049c8e911be215c59c80918a161a4c3a68ba11c1a385a047c9ff15f6193c376870713de102429284271025001e16c86a10e9e23ec42b83db037e001a03ec0011e4100960008a1f07321af2003c74f11ea222c47d8823038e13c43ea800505220094027400584d2099477a800480030e5c00084a700fa2a6c0038a8b0396023c4c580ed087d023e54d8007151624ac231846108b6026404b809105fa0ddc4988365011e382c5aa80031bb1023e0e58dd7114e2ce42b6892b094e10fc3aa80dd0d4a0c9c54781f7046a3762003c46d1546139c1f2878b000e30ec4c540078ef20bf41bb808f000d01f6000839700fa2a2c0e58dd71b06229a03ec46d15461cb4543846308c2116c04c8097012212a425185bb18521dfc3c78a9700fa382c04788071316053c0df80ed0af605d43e288f916c1023e49582fd06ee3f7c498836706ca056416386890152259c5aa80811c3e15ac425407d85b21a843828ff3119901262ac8ba2804f0bf41bb836702b20d947ef816f15962524062827904f600744b380a90b2a050a001c10d0325000617e839708da00040da81bf0396000c3f38365004e0bf41cb846d000206d40df81cb00061f9c1b381c703760d5409c8093009231bc157813b0a0a035441682fd0fce0d947ef893100fa2d5413b833b13f238dc10888c680fb0bf41b3815912620d944db89a31ada1b5c06180a9011e01f443d413b836a06fc0e5882d10560bf43f38fdf12620d9c0ac8b5506ca09dc19d89f905ba38dc31a404985fa1f9c1b2804912122414488893716aa09dc1dd8fdf12621294040810d0ad5000e001872d000600041e781cb038e06ec0df8355072e11b4049813b06ee1ecc4c289050c8e1a8463788e911be0ae44118b390a16297401581608277024c2368caf05fa0e5c1b282610126000c00083cf0396071c0dd81bf036a11b409d8da3130a26443238c2911d2237c3c78823167226642858a5d00561a840b0c87d0fae013a09dc2fd072e0d941b3828306aa04e44988159027627dc4998ab701aa35b463780c3055e31c445780a900fb34743bc810d00fa17740c7413b872e110404dc2fd06ce05647ef836504c20a0c27385bb18521dfc3c782c70d1231c4008801703ee) (ReplayFast.packedGroup 6 0x2cdc2c280070dc60b72001c003005725fc397899a800700040018a0313ee2804717802b122627c417e836702b224c47ef836513f216ec3c7877f13fe0b1c34480a912ce368405580830b2a063c71b827313460b6404d402b800230a43bd89f90b4e072c1f48efa80070bf41b3815912620d940158b5500061cbc468402b800211b412e802b07aa0f4c0e5872f009d066e3a6850b1c19013e4df82d911d500ae236884f103e2ce43978ae91536298c4df802b0a16297443e87d71de22524130819b11d60b1c16c86a1015202ac027425d800209740e582790e5e2afa13ccc29030109761ea8855115a1cbc5748abf18521dec56585a71df5014e5748e9315950006000846d00f20d2419d800108da014a129c1bf01da05d2127c0ed0f92052c07681bf0f922024358817502f202b40cc424d8b261b2c3af422d97f61b1460241f79a16157c351404b9d76017c025400180120002026c397143e0e640268a00833b14b4565404d8f020674455404b927a16c2000c04d0002012c0fb872d13c1084635f859f0ebd07de026800100960f7c39d804c816302c45ad404b8e5a012a0dec689058e1bc2098cc1d1faa1d82025c33b009503c660e87610d022922049c38d1b721d843408384809703c41cb809302621e043c28a0115960e641d083a3143e0bf47ae837906ca053c13081f7133624c47ef804b04f613a4205404b9336072c54d8385149206f423d83830d1e26fc5dd82d9109e2cbc40f804b052107de0e580ed0d6211c40c94131872e1dec3bc83490261028e23c80a282630e5c5008399143e0bf47ae81310ab23d741bc836500923074344801a833b0e346dc87610d0210f2078c33b072e1414078417b871a1e0c35187610b160d2479340f189ea3c6465540d5871a0b3a049c1250c850006026872d000101b60fe80191ef9000600089e306922ba2026c04d073201b44eb833b13ed01f63c282ce80db11b4036804d07320e741cd8397185601f44e8890d139627644e281cb01aa05ec4f0809311d2237c47388570f922c6445988ad08ce2eec3de89a1083622940ce897d03e203c42af85611b2a373c2d889db1d761a44208860681e32f042e882f90b6212bc0788dc282f701b4026807d07320f7a06ac3970732271448789df0f063c645a7877b0ef227742df86e31b12035439589e081ab132435f809f0f06243c06a407d87320e6c35e807d072e0cec0bd40f1829203c45ad417b8dee30ac27389f913e2072c0a1897f01da05ec4d1819d15f6060c57a419d81da072c65f8741190a0b6c47481991012064a0bdc6f705b233246178afb15ea0fcc115883c828730ac4fc81cb0dee0e340ce87230e4a168418e831f0286157c21e8bc113de07dc6648bef13460b4435b8be8828727e40e586f70e7e04e43b2817b028636842df855d16ee145428d8547089a113c223861b008e0214367419d871a30ac4fc81cb12261bdc0ce855f087a2f044f781f719922fbc4d182d100061adc11182a51c6609d423a41f78c76203457d419d871a05bc61589f903961bdc39f81390eca05ec0a18da10b7e015426f8e050aba057c5bb822d0a2a146c19385470c5211342278e370de207f4160825e82871bdc6de86b7028505ee37b83c90d96050e57a8cc9134501f61cb83990d7a0cec03e40a380361b7a03ec9ff1e321272036c00113c601341cc80a2809b01f4000839708da01344f189d1121a275c4e38c2b13b201b44f08143138a024c47488570f92119c5dd8ec701f226841598b5518de0674358897d1262094a0a1c04d13ae01f44e3806d027503ce2df83dc80db0e5c00089e3185627643c0877b0b4e16fc036837f01f225f41278bba80db1e0461187611aba3622026c04d028620a2026c33b05fa00041cb804d15820de41b28d4b157e1e044558c230ec61a246a68b64809b013417e839701e60de40bd878100da072c0fac9f903031cbc565406d80fa03cc1cb82fd06f205ec3c08f5d029e0134036818101da045c0c988051116366a0c0c39705fa0de47ae86f70e5e25fc4988fdf02b208b419384c3030233241778af4822f1cbc4fc406d82720e5c7ae8b77029e2b2c5008a9b07420e8c03680ed0ade064c40288030fee222c42788a7029613cc233841880db2a6c17e837906ca09847ae899b10f23f7c036815917760b6406e84e90302213c428827b003a33f440f87f708f60a44025814a81e700045018095869203ca026c001072e013419d8094809b0bf4560878506f230743b0876306ca1a140264095872e0004614878514060f94079407d872e000403e8095022e0cec4ef41938ade05d20bdc3650ef61de460e87630b7e1a240c9411780020e5c0bd81f50686045a0faca21143e3c6448a4117872e000408b89e313c23c640f5c72b13b9045e181839709ce045c19480a3800211ba04ac397000201f423684e7012a2b944ef8abd143a0de417e836501863d6c4558c231f8a1d8c34484210b7e028a061c9ff0e5e2b8a04ac397000205ec04a87890ef61de42df85c30dd61b8c1a4878913c6243c6c480a90d7e030a0c9c01d084102561cb8001012a05ea08bc78306f21dec3bc8763183a045a0bdcac113ae28543c1837905fa1a8c60e87611a9a1abc5b24095872e000403e809502c3279c0a1c72f143d0256000839709ce025450189c50f060de43bd87790d46))) (q (q (ReplayFast.packedGroup 6 0x45e00289c502760a2c4e24093891e135201fc2110d5e36242dc809d0dd61c3c4b385ea800b001401f8da300020d24171403f800a00fc19d80030002139c0498131022e072c1ea885116fa1cac3a0872f1a9627f431d864f0c9227ec0a185f113de1dc46ba41318f0603ce39789fe81270e340008db90ec230742c5809301e619243a088e910ae0f4c1ea82d903960ad2079c72f026227fa049c093019b1cbc4fd40938d661cbc21e40699bda362c3578ad2807f0cec00080050126000c3c08acb03960f5442a88ad10a21fdc42788b3109a2f840bd8ae314020e3401f8ad5019a29f4079876500d2057c33489bf143e0e0c35b8a490e760aa455f84df16fe15720afc4e702720a0c39c8add0cce057c36786830e761a046ba8abe82bf123c24a84590a82114a034c05b00d2095c1fe814a81e70e14079873915ba26ac213829281e7199c08f40cd839632c4325855f19fa337201fc001000605ec3c08ae303960f5442a88ad070e214c407884d1402251c5318a9b12920e34115803f14fa19c414887571e521b1c4df82a9010e2afc2a48be10272137c079855d143e053c5bb815f019a0d5c28d851504d209942238b150c3600846fe42a98b7e0a4e39d8abe85231d941fb8616807f08ac0e5838d0002139c1e6842f196212e475d855f0b4e1d946e7868f137e0b641eb87050c76191436a8ecb15ba13a42f8883d064e1dfc5138d2b007e0bf40c780d5834e0f1a049c003069236e42af80011596024c0e583d510aa22b42e885a70eed0016001878501aa0eac19d80030f0a03540714003800600140c041eb959a000425841818012278a002c0030322000c0c0834303d600244e8890d139627844ef8099000200120f5c1eb001227843968e9713ad0a363c782f084bb1e3c26585bb1e01001647488df10ae2ce400241eb801207aa012c949179600920f5c1eb13c10606001818104ba066c0c841bb8f12273432e86e71ef218da0cdc001079a09ec14689c513d624444f889ff1cca213c1ea83d3037616bc0cd428d80120a2e09c890f1d1629a213dc78b0d8619d43738ee317ee3b845868279848e2d7c50483c684bb09740c8826d8a7619e45b6425d8322071e21581390f16025c0e3893b13f9071e00481c683eb025c27a41c78e7227720c8c04f0f39060607d878681ff01c44f040fb8e5e0242028c00912f900ae4288b7d0e5e03fa001c34900060cec04d802b00a2038e397897e80a31cb41bb80fb0712038c0288d3881f7013c08b40518f1e0142071c0010e5e268c33189fe811f2d043a74051985216ec1e68a0b0e5e1b8c3758913078e259c0d5825d00a23682015c99b14020ddc1c489bf0e76000450f8e2f159611b45008c7b11d62b8c4cd83cd157e00ac2dd894901c500ae0008e2f159611b4475802a80070cec001872d0006021e39d8a00800b0f541e981bb0335000e04d80050006000471780870e5e27dc4f5891113e227e42dd878f13fe33b433189fb134603ec3a0863b011e193c57d89ef0a4a299207dc00111d2237c42b8b390301021e00080031c5e00142368a9b14c6251c4cd8a01157e2b2c47585bb0f1e31ec4df808703222f841ad8359029e09840e3877100a2292433d81f5109e2ce43a7868f01f60f8a0fac261137e251c54d83d507a60ea416884f11032088c1368e33054607b430a41c78006280400080051536298c4a3846d1c5e23ac0c88be106b6053c4cd8acb0f1e31ec4df8087157e16ec3bf805102c30584524419180022134477818187a6374c0cd41618dda047e39c8adc810f1654043811f0e9e1a3c1f18231190e330c168826107a620fc1ac400581360004717800503e9047e47788fb17c2215c1ad8c9b07a90016001835500020f3409c802b000a27dc50089eb122227c4489897f0b761ddc16683c712ce06440d780ff11d2237c42b8b3907a61d440cd855f13fe381c74b86e304ba10ac5908da081ff1d0439589fd1d2e047c6c040e394161b8c16683c712ce06ac12e8a4900a3137c7bb40058e5e0d541e68abf0b761ddc16683c7032206ac0d7899b1292259c2dd8777128e298c54d83550002038c0e3805105a203fc34786810e9e23bc47a8be111160d6413082b10fb600144df81610de2088c71d8e331c6223441228d4282c3251c54d86f7160901461e98c79109a213c41d8be116720d6428587510cfa15dc5d08051056e0cb207fc5bb0eee266c4a38a631536000407f87510336157c5718e071d2e1b8c12e842b1642292207fc2d11336251c5318a9b11de23d45f0888b06b2098415887db000a26fc15482a5010a087471880ff19d5038e00083d5109a213c4288be116721fdc285874f0ea2121c400805101c60512015cc291a962afa001c00302c1001e24c85ea8007000c003802b01372ba4041c72f140500ae015809b0002020a04dc181009f0004717402b80561e3c3b98001009e27dc4ff8d530cc60c92027c72f0b920efc000846d129223ac4b38663009d001e1df83c10002026c501891316be001c041ce2f13f1001e4fb897f1226259c2dd87771aa6001c36a89ff01060c9204dc72f013509762ca8df081370efc1e08ae912922d7c000809b1c5e2b2a04dcabf133625242dd89670eee1b540038ae3009e020e16c86a107a6213c4298b39101e1d5430c8704809f266c17e89bf0942171c193400792ce) (ReplayFast.packedGroup 6 0x16c4016873280571e0c3c78052804b000c0df8001004a00ac00483d5011a0276397844113b1024e19d89d8811b213c038cb191b3500ae00180ed037e0004015806d87aa213c59387aa8057000c0128acb0ade03b40df800108da00fc282802b15c607341ea884f10a2215440187f7115a064c0bc86b1029632c42e881950046153c39985b08057000c012802b007e25240b784e7079a016c03686e71412029c2d182e71ac101b608f8a0080b71d8c3af8f27014e137c2df86eb0aba1dec1b08c4702c60f1a015cacb01da0004029884f1bd1009600180ed037e00040158329004a016c1ea884f10a21cb44018b190fee2df427784810d62052c3a080290c9e1924202885b10c21fac3e88063011a02b409380cb02e5016e001802b01da03c4000800302de06fc015806d013a0f343b1875f01261dec1de805b07a2213c4288b090fee01c435889e102360e2c0af405b81da06fc0b783cd05a20cec4f0839119f20a7c0c1824900b62b5412f89ed0cce29f2049c00300560094036875f000206fc076809d14c62a6c4a485b90b7a3ca405f8ad50156050c524867b0d6e024c4df85690af20b6443783d10f9a213c4288b190fee13bc651814b0802018a0a1c003005600940368763000205bc0df809d079a09344df82d907a221443fb819d0d61027604e813c81e30cec2af8d0b13c1027654d8949000600ac012806d0dee0ca407681bf000214142dd8c2b0eee0f0c5e586f1015611dc34080f10ebe157c04e89e10716024a04ec0ed037e00040388b27106e213c3fa87c507a21ac412982d50331024e4df82d9028501b604380090676278a012c02b004a024c036809d0e5a2af20cec11b02bf03fc12487350dae0bec1c840bf81522f2c3778778813b000c0b785bb18561ddc1e283bd013a1bb405f8deb0b06137c2ae8169060e3e2c3148e04817f30ac60e824d01fd02763958ada80db024c015800301da05bc27383cd02be02740ce8f190dce0f0c1de87770b7202fc35785f7035e1d843af87110bb610a438d8639052e0cd4036827c833b000c0b7802b0126027409e40bf81460bec1818d8903ee342c1c8855f17f102760af85bb1856388404e80a3003600740098725066e02fa04ecc2b077a0f1404e4093800600940438ae5012605ee3968ac0825f11bc4f140938006021c74b872b15bd009601585c9000605bc5718093033a04bc001802b01da06fc0008f270a7e00943af86e309a2157c38d82d102872c6c1e8412f8b063cdc3af86c101ff0cec58e409d8b0603fa049c001000606fc574857b01da2b8c276889110ae0f4416889490056024c37387791796134438d868f19a5024e571813d129200ac5a784d118520ef474b85bb1c42000c0498a4909be2ba450f85050af62a6c19481bf000202741e8812f0d1e1d4c47788fb17c21fc4127412f85a21c7c198816081ff137c74b85bb051a15742158f8b02d1024e574802b18520ef450f8949169e13441e18e970b763884001857b01da06fc0b78001079a024c24c849b013a0f44168871f02860e541c9812f09c203fc276412f85f61c9c0b0812f043a0a9c100828082c3146c7ce842a82870b4438f833b168a27844df8317090502762bd80ed1635024e5748c29077a287c4a48b4f09a23a5c56e83c30b763884282857b065203b40b78001079a0a3459b8a7d08562f3405c8f8b013a127c04983f3072a0e4c27980ff843a221c66082a6813b1a3c35d8be515a9024e54d80ed037e000424f8b4507e626fc279889110ae093c16983d0805700ac6a5803e8057000c0df80010272024c01583d48127000c0498117185616ec04e81bf079a280407f80050b26160c0b040ff800205ec078837d06f226fc07f82d91811045e0df8001022e06fc00083b315d1024e04981431a9506be35789348287024c0d78142800b00143af41af879a03cc61585bb013a0b347108e9702be07bc06a83c704ba06bc215851b0e4a137c05141ef82be16ec7108c2b0a0a0f0416e817b8b06137c2ae83610ec5057e35f852e8287024c00181bf0002045e39783b31405024e09c8ae3012600fc2dd8e971c4214fc2c1828d013310ac03e409395d2000c043c1bf00020eca003c4c50dce19840c2877d0e2a2f3400340038012000a002cc2b0b7600140d3809d059a0f1a01fc087157d001661585bb1c0e2c5c04e85eb0e1e024a001c0030002001401f87810f0a1e0c4f089d913be072c1ea872f10a227145be8098807f001401f89d9022e050c00081cb07aa21445be8343013302644f04143822e001401f89d9039625f4001800113be08441a189e107aa21445be872d0e821cac4eb863b13ba1b9c0538d8904923a5208bc005007e27640e589cb121a25f40018001138a1cbc4f0811707aa213442988551076203c45683870286157c2cf858b039a32c42e88d89139e169c33d83cb0eee275c37681250b52277411f832c828727140e587630ebe07c434782d90e76275c1e589cf097204c638286d51d51045e001800512fa277c108803f079a07bc1bf81170b161d7450d86e31c421de40d98b17078e171415f879509a61c6a08bc9c513be04e43af86af1b12045c373870b18163afc03e8a68822f029c534407d89be16fc3e1403f800a25f4001800100fa07c408b803f13be0b641a189e107a621445be8098807f165c3af890f007d)) (q (ReplayFast.packedGroup 6 0x2ac4571866d00ae15d43aa88fb11f2215c4568de9072e0e6450f85d10b4e3f1417e8d211292011c3bf8c710e1a0db430f841702ce3b4202bcae31596000455880f50196015c56e40cb9a4a3a5c21440578002280455886210856032c149404785fe08842fa86bb194e1c9a013c0470686009a026cbbb1cea098a023c7a7004f011c1a480ed0002009c023878106921d2c0b783cd009a27d454489c51b961d7c347805713f6045c1078311106a2c3c595885102462eec4ff8c1b13de10a47d289fd1e321b9c50483c705923b82091c9f513f202342998f470ff627f202bc7810ebe1a3c00089f5196619bc4ff8c0b1d1e0b6429b89f91d8e27bc0e588530972203c098404d804e011c02680090f020d242ce805714d2045e29084d90796209a02bc0090cde302c2908a68809b000402383490f9d011e01389bf0f0e015c5658001156205bc3a589b1140236e4088838d0f061d94571868f17760b644278853103e203c023804d0e762afc7d3802f0a02147c53e83d704c618ec56a8c2d1e5218447188e0480af0004558816f0e9626c450083cd0f0a372c002c0050525009e02b8027021b0d2404840e58d42045a013c02700ae02ce1a480ec80b33b1c2338ec4804f009c02b83490302072c05983d501720164004884f16722fb44ed405983960f544278b3901c2148426c80590e9e1d44347855f17061e5a070c00914d102ce07280b301c21484078810d1a5a045e16c8c7481e31e247df40b38732287c33780b301c31cec5438a4f13ae24cc07040b38272148426c874900b21e24059855f01e2043476d884e816735e4059410d93be297c54b894301c103c65dd8ec713be297c54b8943017503960008a83125e292c4ea80e1817602fa02bc027137e280457480570f0d02fe763884f16122ce4188831314ba081c10680e1031502ee1d183a105ae3b145a580e48167136427e87971d921dac215405780022ac40e585c90272015c50f839907aa213c59c80b317da2b52059c39903960f5439d80011f4e213c59c8ab1016604d457140b38cda30b471887270be2047a02bc11102de0f341bb82fd0f460184115824102ba2ea456a83970ffa1a941ea855f1db9009e01380bf0ed200041a480bb1566270456680570166278a05dc001036a1da405d89f51606268c4fc808d0b2214cc74786a105b217bc31d84b319a102ee1a480bb01db00244d040bb869202ec3ce40e5970e0c4205dc1b50f16039407685911d1e20cc33a866f0e76275c05d8abc81db1e2c00081390e762a9c7348527017a1d22072c78b00020e5c1e783e50ef21b544c685331d1e1fec31d86750cde34b4072873713ba2c9456840e593ae2af455c8d9f157502fe5008acb15d226fc05f8a1f18f62b8c39d8739157e3a5c56e40bf80022b2c5588591004e06d41e68139017e0d4a065c51d1c9102fe1bb87e2816714cc74787fb0cea19bc56f8fd115c901fe330811e804f009c50f808701661e7405c800102721e2c299826d1d1e1fec33780bd075a01fc05f8a03134627144fe89fb041e390205fc3990e76275c4da80bb8eea2ae203fc675137a01fc02740b980021f3a059c349010f00045588a011596164400489e102221cec55f8fa70a3a13f2013c027010e02ae1a480ab0f3a04e43c58e8f0a6609b4332866f017a0eb427a40ab80020f344d98ab31eae1a846394087804e0d24043408d93ea27e44ff86751d1d021e0008009009d01fe31d86750cde2b945698d2d1649014e553810d0625013e4ea89d913be14cc33a8b6c804f00044df8ae91562009c16c86a107b6213c40f8787008f0ddc17e87a3040a0184147815d1791009e0008ab1079a04e4013835280572ac408d8125157e3e9c28e8bbe804f2b2c2c8894906ee04443d1802700c22d7c0ae802a805b011c0168778808f021405d8e3a805b021471d82c7054500ae0c680b90311000e1118e31063e0214001804704b20ab471d8757014a07a40c7402589be16fc28a400380ca08940234001800211b403c833b000211b46568003000211b403c4003800211b465a400180a600b400180ed037e0004012802b10820f544278851164e1fdc4eb8e8513890096043802d004a000c07681bf000200ac0c8804f0f020f2c03f808d0ade024c1ea884f10aa2c9c4568cb1139d024e00489de811b0004046407f8f0219744e681bb0dce0944053807f030a1c8c2fb80a2811b0ebc4ec406d97260f52027c02d00da013a043c009004a0d244ee8739138901b601681ea809f276402789e280a70d0c012402d804a0d0c012878b0006014c016802b04da01b43d2808701da06fc000873b13d624444f889c513de27fc04689fb0c0a328c091889110ae20e41e882d501c902360008eb313460b6473383d0810f00041d789d680db04e4012826d0f1610ac0fa4053804a1e2c001802b00a625345018e3d1e99014e012826d0336071a016c139079a00943c5827b0d8607d2015c349004b000c07681bf00020094015808700120f54395872d0e5e213c428808d16321fdc5be84ef0d62052c3a0811b0c7610dc01680930f0a2b7c5608a7f0a4a318a016ca030f0a27e2015c025000600ac07681bf000201b2015c0ed037e00042368a0107aa213c428885510062c643fb88ad00562b8c08b878515961ac40a58b810ade3a140598193033e05e465884f30a9e) (q (ReplayFast.packedGroup 6 0xa0c334807f029e261a015c00115620f5442887f7109e2ce44268be11076088c50087690b9200ac475802d052628044a482830272141426c85bb0a3a14545bb807f143e01741ad814102e21d4203fc37505fa33fc393836b0402002a02ec32d0472298c4a38ccb06b60d640a981f3056e1ce43498a1100ba206a02cca0100022ac400283cd02720d4c1118048800f1e9c002800714020004558805306fa287c1cc86cd13360e2c1d789e080a73ec47554049872e0e6450f837519fe2d543dd402d810e266a003c03f000a0f3409c835315d228040008ab1129204e4111800715c601241f1802d037e014c5658575009e1d5450f88fb06ea0bf467f885700162a646f440538b763f14047402d850619a40168a1f05a231e2024c0011562088c4a48049037e014c565805914fa147c3ff86710e462f7202cc575037e000455889491e921a3c65888b110ae3b1c6f482d10732287c17e8cff039e002a029c50500022ac405f85bb1f8a014c215865b0be21a1c04740538ce210b45ee404984462ac44cd802d140e38c412d8c2c800f088c55884d9140225241768007159600b40b7804f143e0dd417e8cff0e4e044c081800b03fa08045e98d171a320dac05b8b770092058412f404f87320852016c2230506266c3348389140e00b4718404b8d363d22002c04b06860012025c7a70009001e2828ab1017e03b4003842a808f1e041e5804a800b011c0028349012203843c08139079602e4025c521181619bc05e8792804f0d240284005808e009c3b48001128e2a6c5318ab1137e28044cd805305b200145658bbb10a21fdc02789e101d62fd43e58e85040a2b5455f804b013229f2025cbbb10a21fdc7428855115a214c0df8cb115fa1594025404f94020a4c50080051596013c5dd8853101e213c4598001156204e426c805915aa1a741318a7d0a3e02c456e863d011a02ac03f40b18a3e1364213886680ff2eec42887f700fd02ae0008ab11776214c407826314fa147c26c811b17e2047a02cc001156208ac02c80999af21034179405980022ac426c850515962eec42a88ad10a21fdc42981bf1402298c54d89470ed204e453e8cb115fa157c2b2804b01ba341420984171c621c9c49385f101322922025cebb05b2052c0a28dcd0096017408e85b10742227c44e87b110de08ec13386d90579013e149863b177621544568853101e21443fb884f11660b640df80011562298c4a384d9009e2b5434e826314fa199c28f8add00b201fc046c0dd1d9e13fa03fc1bf0289016626c863b023604840b086db0b4e15942e8404f8cb6047a002c1bf00022ac450087850056163c3b1804f00022ac42c7878514020f34002405380022ac45718a01079a014c02c829280b73f4c75540598f06252402d858717a23c9c3718e210e2e170c173405380fe2802027c3790ff22782023c0270002011c02786f700a617240e5808d00b22acc4e08a0305b22eec42888550fee22b41a489e30f9603ac5fa8ad71d0a08143378ac10a42136468f8a7f1af210343b3861f014f126436840598aea025c4d18575012e26bc4d489090692268407583af06262c9c587884f11ea016204bc6a11f6502364ce80e512f5014e0008053037e02aa029c98f12f6264c299878b1d1e1fec1a4866f132e25f445c8994809f011c3cf80470166009c023804f00a6043404b8349017203c4290873b0119025e4a18a5f152e0d2405d89de811b275c4998a87149e02ea029c0270002263c4bf89990f1219d43a485210e61013e000836f014e06fc046805301ea0d240278097155e3a3c564409781d60c4c41b8c83037e000409c8e61079a025c13d80b101e1025e04b8c1b0ce62aa204bc42b012e2aa43c98ab6812f3a3c04b8aa681eb0dbc04681390cea19e405e8aaf0f260d2455e804f024a1fe2053c9990cea029a029c36f000219bc3a48349009e029c0df80eb062620dc6418145024a02c42998053155d02c65548521156d014e2998ef900a5029e4c78e8f1325011e0138001128e2a6c53189bf1402266c57481bf008e2b5405880a713c203ac5a980bb106e2b2c641802b028902c635281bf00ad029e574804715aa26fc352802713362b8c05385750eaa23ec47c8857115a37a41cb80b115ba1b9c3bf80cb8b4e2d5a058ca01004e26fc574804715aa029c4cd86a50aea1d5447d88571bd20e6450f81bf172a0b4c16b8947153639dc3e38881072e1ee447c88ad11ea22d440487c905a22b8c53180010272188406580f5022e0494742814901d202c208bca7d05fa2b8c5588abf1f4e147c393811702461dfc28a86e316ee17f4100836c8247169c3b785d30966130438c847b0d061b4a08bcae30ef61de42d385bf0dc6174c1978a4881eb1a942ba875511ea22d447d87c9037e2e5416982d70c823e9401a89170c0e082421a8bd70291032e53189470c7619dc303860914fa0fec10482890f62037c0bc40a795c628044a48769079a2b2c47580cb0e722b743738b0d000e029c21484cb187a282405440a78dce2fdc13c8636800f1b9c4a485bb014e38840038a4881db16ec1468e2104d5032e03f8ae2817f38a45584047804e0f3409c804706a502ee0758313161e214405f80bb1bd1011e4df899b15d2280411580470d1e1a845718cb9023d011e4df81bf008e015e16c8c72808f08ac0df8a010002) (ReplayFast.packedGroup 6 0x3820f5c70701c100de01b80e083cf3c7407041db9cfe03820e7cf2f01c1073677280e0838f21cc07041bb9aea03820d7cf0701c1067e78c80e0833b3c4c070419b941203820ccce3501c1065e6df80e0832b24d40704193935603820c8cd9101c1062e68980e082e73154070417198d203820b6cbf101c105ae12380e082c709140704161884e03820afc6e901c1056637780e082a71bb4070414d8dc203820a3c24901c1050e33080e08283196c07041358cce0382099c65901c104c632f80e0824f18e407041258c6e0382091c63301c1048631880e0823f188457b411d8dce038208bc62701c1045631580e081eb17dc07040f18be2038205dc6210855005e32a80e0802b11b4001887e801b03d405d8949002e003400a80f11182000c1a8890281e302ec078410d96a6083c24840bb8e5e02ec19d891281eb11b44a8406580ca092a078c34f129103be26c852309f90386070800913b903861a28a3701de11b45708add06960382077c33b0e5e27f2076c7830ebd03ae2808921083901b62d3839700d9010e021821481cb1ab435d801281c31cfc0018970815702ac51d40db8ab205b2068c5751cc5033e0a680cf1cb5031620784071d8501be18a867100de319c10d83ec817f002406240bd85b21d0446787088177002448740b991be22cc30340b788f20074009801b07d60fbc27d40b5800204e40018ab5158600ac57540b3858a1a32058c73913d102ae1a48058814b15ec66b8d9a813f133c38e409989b21c9c17f879a811b0b643278cbe80570d0c0154089838a0f6a043c35f058a09f203fc46b08ee1b3a02cc009139101560818cfe8097198462940438aea2384025828300863b1c159857503961d046818f3111f623e425381a10f9222b46f285d7016a1bfc582404b80863b1c15985750e52072c02582d70e5a1cbc6818f3111de23ec25381a117c21f244048de50fbe31bc45085b10a9e0d741428176807b00f446f404b941e2684397882a809328d451e8bed134d011e05082808077065c3a340398e5e11ba017c3a31bed00b61d082d307a5001e09a8092800b00043e7833b0006000439789f48007000c0038005001200b41a183490272011c01c402d868600043c0802d005e287c1a489d5131e27d41cc83ae805f00043c0802d131e0df41a482df18461d8c4ea86b711da35bc1cb83ae805b0e3c1c189250ec1009635a8d08800f00240018343000e000c01680dd004a287c01d813900563b5c3c5855f069227144f189d907322d0a012c003000e00141a480390692278c09c8049004900b60018007000a173c016802f0006001409c8349138a29a4024c349121e0f041cb852109b200ac745877313b2145409980cf1dae13fc24981db042a25f2021c84f007b2ce4681402d8006001c002802d005f287c017803b869200e653489c4805f04e4290802b01e21e2c0178349138a2764027897c805f1364290802f1dae157c1a489c513b20e640e583d51cba2152017c4d90a4204e4088810f1d9204044e289df13b202f41f683990396085c1ea884f10a2215459c87f7115a332c68f89db050e273a016c003000e00141a489c514d200961e683490a4203c44ef8139121e3a2c4ec84d9004a3b5c27f8493005a25f43b385a50b7e01542ab8e71017a00bc391892318ce103c4ed804b139d00be393836d0c5209bc378402d921e0a841bd8931007611d413b8225010a0da4151823702b2036a012c3490a4203c44ef8139121e3a2c4ec84d91d9202f4016897d03ce00bc08a8cf70072010c3b38025014a027c2e18d510efe116437889cf0e0e080c7a44025822a00f426c8cf7009204cc054802505d6242c24685a4805f00b44be84d90a42006418580cf01a200bc393802506ce0a6413b80a31ce6276c2fe869b0c5a31f47a489ce80931364170826f005e0454099822519ee00f401285a509320a9a017c30b09f100b6150837b12623e5a015c52107961fec3a4842b0cde1e4a003c003001200043c640038f0e001c015878315c61e14565800115621d2c00283cd02720cec111838b1402012400180dd125a20743928e31005a37a4428886d00b21cec0178abe80b3287c3c28acb1bd221345f0800115622f443ab805904c20d6202cc935023d00be6e7876509fa140456a805d0a3e0fcc03e8a7d0846192c7d6402d9562266c4d8802d0de6068c0f480a105d638ea001c00500022ac4015833b1402088c024838b000e1e1456581cb079a04e41ea884d109e21445f088030fee21b402c8a1f0e762afc001835b06b2053c130802f00ba1d94155855f00e605e202ec6cb01dd00be2df8c8080070e2c111833b0f062b8c3c28acb15621d2c4cd89b1005e0e0c5038dcf0eca147c0018ad50d6e29f41f98a490c9612e421d842300f9016619d8a010716088c1418139125a1e8c33482fd0226040c0448e8511a22f4455f8d1704e60dac0b58b77004a01f428f842a80571e9c002802b00022ac40da81bf0396266c56585910f0e00b611187c08057001c00283cd027201641a98a0115d2000455883cd04460f54426884f10a22f844018b390fee00ac56587a905da01740168e61157d00b626c802c80bb000455880dd19fe287c1ac826100ba340c4cd402d844600b450f835904c201744cd857502f21d54039868f054d01761c48a07028e0a8a016c2231292))))) (q (q (q (ReplayFast.packedGroup 6 0x8c400841998012177a0c9c4d909ba0e4421481cf03fd05d6236897881cf157c3ad80e6815b0d24025c0090005008e0e08c830f8a22b40a5817902ea17442eb80ad004611fc2a783c4806f000c4f0872f006e27144ea800104c900de186863b0006278439489e50e561cb439780bf138a012c4e780d70cd6147c2df8193006e06646c480c5117e34d41d383928097000c4f0864d0c9e276c4ef80f100950c36001874113c1084e2cc80ec833b034c186408b833a37d4109808a87bf1d8c57443dd85c60aa4524421f843e00421ebc00112dd0f4653687008277000c09d43cb859e0a1c1e543cf93b619344e7428d851a1d221e5c9d5069f00044ab424d849a1dea064c6af0191000e1a789c908da000c4f243c99f3225f21e2c7d706850d2e2ba834a80071cfc00185ec869707145ca42c398e209f4161812284cf1a5c353834a84cb0d044ab423b8bae152c2ea419b8336047438b824704c907760cd811d0286099c11d871683a307440ee43bb875a0b9a14dc29b05e50ede00483af864a27221d2c72d14610d7e1d28a2f00120d7a1d2c059069e01640048c17068a279439489e086bb2ddc28d43598e5e0cfc048432b8f4e280202cc32b00b10c8e207811309fd0c7620781131cf50c5626c82df09f90a96153831c853b0a1c15241ed83da0cc2018c403006200a40a540f9801203e212fc50112420e94193422d8bea0c2439341958d1e184c30883590e0100460ca80111a91081e0a1871c83f70a7418a40eb8f2208b40ea809c802300240fd400b85f61c9c14b828f06260e54008800b040e18442804011802217d419180ea83ff17d412f41fb867626820f9c58718b107c614b8826832b26fc1a78351134e2554236835c80331d7423b81f302a606543bb81b3010e07fc00c818b03f607c428783af052e13920d4c1a90ab90ed616f800c87670cb42ae43b1856a0b8c04e43af8aa60bc21d6c1e103a602a21c8c4dd04a5092e141839081ab1ddc3bd824d04960b3406a42bf857e0b9a1d5c09d05de0af42a143a985320a5c5b1424f8206044c12743a186023caa11bc725060208da03cc3a100f1097e3388bdc801f003c00c810304be1404143841c87430cec6a78cb486fb050c1be4395852e1d7a1c9c457091611521c3c25d0e350e161b487ce83bb0774054438387360d521bec0f5029a051c091437b85c60aa4476436f87161d820f1c72b04dd07560ea81e301510da61a48ab10e5e0cec4fa43158cee0c521b1c25d0e390d7e1a289d4854b136c1708af884eb0bec39340d789b2035a031c85d00c5085613a86b70549003610a800c8047008c23f807a86bb000c4e143598daa0482142c28506c50d5e1428ec486ab0a145d0434b850a21ba1a1c28510f90cf614287bc866f0a143ed4335850a1f1a199c2850f710cc61428bd6865f0a145ad41f5828e07d2196c55b0e4d0cae1a48a3b064b0cec5ef41af8a3e08540b081af0aaa0312175c2af05560baa18fc2c1049104ce09980f11871035e0b080d681830bbc06082ea863b0ac471043178e1e1dda18ac2bd0e3d0a1600489d1050a2a6c397833b13e10c4e14b8762845b1e4411641098a7204220f4c5c903d10c462e485a485f317242a242f58b921ea2179c5c909a50bc62e485c4813b17ac04e42ef8bd20272175c5e501390b9e2f7809c83c3078404e41e383c602720e8c1d10139074e0e9809c83ab075404e42e58b0a0272171c58301390b862c0809c85bf147404e42dd8a52027216dc52501390b3e29e809c8597178404e42c78bc60272160c4d101390afe266809c857b132c04e42b98bb6027215bc5bd01390ad62dc809c856316ec04e42af898a0272155c58d01390aa62c9809c854f1e3c04e42a18b2202720ecc1d9013907760ee809c853f176404e429d8f42027214cc53501390a5e2c7809c85231e6404e428f8f0a0272146c52701390a2e3c5809c850f14c404e41978d8a065a113c22704410a161a889650e7e0d3c515846d00062a8a140c4b50ae2175a122c40d0a72091213dc1130b5509e617582e1015109de0b08ec8838f0bd43c88f4b038d09ce0788726813b00244ec809d06922b2a137c11d0eed09b616a83a107b10276004809c84d710340ce406f8a7201ba134c6f71bc2099a0dcc39d03720f52133c11d028609963bc87770e2e0a740d9824b057e09341e342638e7e0d3c1a88a3912e611b40018ae68133017c677401f86120c2c00f400d801a0262062c00d01890116006804480df00340374215801a085212fc00d0f35002e006800a838f00340e3425d801a0b9a0b3c00d02cd096e00683ea84b300341f84257801a11ca129c00d07dd093e0068468849b00345e5424b801a2d7a124c00d16a1091e0068b00848b00345d540a9801a02a211dc00d05c9035e28f851280d7003427384751136135c03580d6802b0034234847308ea005411c8a48802b1cfc00a4239801a08e411d8dd88483215c46d423f86f21d8a11dc72f0b4108e600488be846f235428b422d8dd60ed43be41bd8c4206f2070cf1b01c1088634f80e08097012c070421d845a038210ac5f901c1084639a80e0841b3e3c07042078c42180a101cfa101c1060e0c180e083fb20f4070408b811603820fbcea501c104f6310813c83eb2de407041df8c42077a0a8c15101c107ce6ac80e083e30b2c07041ef87c2) (ReplayFast.packedGroup 6 0xf3c13141e1815a3c9a0efc24f124107761c580ff062e3622037c1df00dd07560568a7c83a302b44a3406780020e1409c81ab00cd072636a8d7700f1071e15a807883570dbc1c483f8834f02b453141a58b320dca0cfc385000205f44ba418f851e01e20bec009070a00045f5895682db0ddc013400588da001403c4031866a216c01880b882630a9c03c40d78a3e136409880d702c205b42d3811b0baa05242598d4082bf0ac403c413f85361c5209ec18f004d04de0af82c9024901a603486dd15c904362c5802681db162401340eb872a1b14359805081c327dc4f788c709b20c8a06ac2e11789033e05686f708da23aa059c00904c502c60d280cf062a04da04ec6e50165002e00581c880fb1a5c3044051852e0a6405b400b852202b437b838700160144176807d18d6027415a8f271b1603240588c8e813b01f4005829101d60c7c04e40b18d7e1bdc6c5864d0c7e071c2d6407d80a21afc1c380ad05c63c9c171801d0026006c11c405180160d340058051052202c403e81d501c203ac06a82b7048e07ea070c0b10522002c03e81d507620e1c05682a914921cac0ee40b180160e1c05682af058209240cf80ed05c602c206ac0ad01d60b9c158854280fb0ba46b4400b80fa002c15480ec801701f4134838701aa002c158873716c9002e070829104de0e1c06a8013003a006c1f682530016144c08640e180fa03b206ac07d05c603b203ec07d0e56002c14880ad1e4e0ad4171813e80fb1afc1c3829104de0ad400e8013003609641f680e080170e1c056800b056a01f435f801d0026006c12c83ed0162038203ec00b053e03b2005c291015a09bc00582c1049a04f403e40b18e56292204ec77d0e1e1d7a03ec29104de02c4148826f00160af405d82cb055e0e1c1fc807d00160abc1c383f905220b2c6fa82c7015a0eac0288c8109b61c3c3be81ab06a60c4c6dc809c80170a44005877a813b0de400781688017002c0568a3b0522078a005c0d5052209bc1c3800b0002006416e81e1013a043639b82a0801703541c3829100160a640f0837b0139002e1c382910016084c1c2400b81aa0284148826f070e02b434786b90d7e0bb41fc83b103a2002c0be83691562275408682c282fb0c4c1b08c8080172c5c1c28313050e136c005824a81ab0e1c14880d5070a0c4c14b80510532027435f81a703ca05f41af8c8107f10356148826f015a03540008019027b0b7409e40d585220e1c20280d50139101617182a91a8d0e1e14886e30eee1abc37180ed0d5e0a4415b82b9070d0a8617182a916c9098e00189e084a31ce450042258f06072210ac279044a0992101c9fb0e5e2b520b5c15f02d507be09d89c482d71c8c0b5814302450446088802683b32ce45f641c988da01e20cac1d9004d041e083802681fb0724728814a80df103403780fd09ba39e20c9c2030282051c07881ef18ce064a0b3c2a1004d027e33b809e82cb0fcc472880f11ce20946c7819482270bfc75840e78396039a071c21504a2098a028c28f0729009e028802713360cec07141038216040c08980150e7901960b2816704f2019405442cd859a0eb2109cfb904260fe600e83f88803073c16d861c87ff27a44fa800112b10ff63918ccc85870b0c55543ef89b613dc1f743f98036004c1eb43f7838a15d459f8de887af005446942c387ae28d2141c28305850046305801080ff0a0c03f43f1925a00421b9c3730021085610a801080cf019c008427b84f6004213cc2790021089e113801083d707ac008406580ca00420a8c1510021029e14180a6810f0a0c04343ef8e860042131c2630021015602a801080930a0c02443eb903a0042029c0530021017602e8010804b00940084183830600421f4ce73002107360e6801087cf2d5400843e59e1a00421f0cd1900210f161418c708773359c00843a799fe00421c9c3b900210206040801084e309c4008438f85061b421c5c6b700210e2635a801087030a0c3674085810a00421bac38f002109fe141827e84fb0a0c13e436f8d92004218bc6cb00210ab6156801085db1b0400842db8d8e0042152c375002108961128010842f085c008422f845e0042151c2ed0021088e1118010851b0e2400842638bf635ca079c26315c600244ef833b01e509961518010848b096c27f41ff868227a20efc7210e2609120cdca850ba905d60cc8be681ff0e2c00840198eb230c43ac8265070225741bc895b073203fc4b981df002205d43ac82650702257416c80ad12ea0f4c429880f08da25e4396896b05621ddc0cd875f03fe1cac00c419b8daa11b44bc82b101fe25cc0ef801102ea1d64132838112ba0b6405689750d1e1d74381819b0c9e0b6c4b1426582ea11b44bc80ad0ec21d8c0ff868112ea1ddc158823083bf05d43ac836f07161adc0ff876282eb0a3c0ba419b88da25e409fc2ef0182035207fc1750522099407f81ff0d5e0a940ef819a81ff0a443b1829107261afc357813f056a09bc13280ff12ea0a340ef40ff87261afc357813f056a0c5c14883b10d821cbc4ac87770ef61bac0e880fe862f1afc357813f056a0a4418b439385221d7a132c265052203b435f86af0e1604fc15a877684cb099433a8974861b06644ac426583fe0a94118c72d12d5039e47488e710ae22b41ed82d101cd07fe17182a9027d06ee09881ba839f)) (q (ReplayFast.packedGroup 6 0xd2456a4083815a033c5008ae903960e64047804f0d1e1a9414682a30559018e00083850272008417f830107ae040c479840f035a0bec0c4802105fe00041c2810302720c041eb81ad05f6033401082fb00020e1409c82ff06020f5c3928cf7008e1d0446f8b39020606b4479840f00c6039c09d804502ae04f45f68082827b237c59c88e910ae02141ea83db07320e7c1688a0302621d3c021868f051a0ab209dc73f079a0bd416f8d4a81cf1cfc02383cd00020e1409c802105fe0c041eb810311e6105420783f30e4a33dc0d682fb08da063c10b82f90c4a1d0446f88e71166209407380ff0eca0e2c07981a9049e15745bb851b0846026c7d68a7681cf189425580f2813703fc5ea406380420bf417d8f20808f008417d80470692018c04d4085836a06fc146813c80c700841a48001070a04e417f830107ae040c0d682fb0406008418d802100c60d2418082ff00020e1408188f3008a04e41eb81ad081e055c17d82fd01ce33b407982a307ca1cac0b54063808e008418082ff00020e1408188f302720f5c0d6840f05f604ec0318349010a039c0c4c0cd0c9a1cbc4f7406394061cbc031413b86360082042c08501cf2804064c73b016902163a088df16722fb406640818c4a03cc56a864b14f9017e061805f18f6280202fc72f19da27ea023c02106361d8a010c00904c600dc474885700be04ec18180e7008e0204010876304720ad41838ca106be2712010c00904c60324049805f0606011c040875f05b6276c324868f0276271c01b88e7115a237c45988e910ae243400080210ec60ad40ee8dd3037e32846dd81c3072e0e6c14d83330b4e071c42f8ebb08fa100c3034081808e002409d89c700be00dc47388ad11d2215c00083850abe0a5c15781cb194236ec2e883970579011e07380090192024c181813b138e017c01b88e5101e239c45688e91012215c48689cb00020e1402381bf194236ec0e181b906be0e6c0c783db066e271457e81fb0faa0c1c45f802100f602042af85990b0e175c0bb80130dfa1be40aa867b07a1020600480e70276032404989c7006e23a442b804719420d7c4e28307117e00841cd890d038606e419e88a500be36ec0c781bf11ce22b43e48001070a1c9409c8cf7000610bc207832f1dee23ca001c003139e0be425c85050335011e0738009079a0c0c09d805f0e9600041c28139055e0ad41b9876508da0e2c0c781a9010222fc0878085066a06340d181e9008e0852040c72501a603640c6855d0312020413781e881cf002418283611389032602f822500be0c0c17680090276271c01b88e910ae0f340008385027203243af82b501ce16642c38dbb049206a2181c0090276271c02f803711d2215c13183030126002c0e583d5072e0e7c10b82e785ce0a42181c13b0012271c02f803711d2215c1318001070a1c9437b8af105b22eec4e283d306060a5c1838305072e0e7c11c818f021e0a441ca81ad0d0224841c04303801200dc474885716e904ee0048003079a04e4181835280bf002402f813b1f3627120f1c30b061222fa02fc00900be0c0c0f7405f8012278c1ad803711ce209446f8b3911d2215c48689cb00020e144e3839b1ba61d3c3a8855f090e0d946818eef021e06b447989db07e6103c34a89cf03c60d5402f8f8286cb0004004803711be2ce413183850e4a278c3a8855f19ee0b7c05f4363823a0a421adc009006e237c59c88e910ae23745f08001070a1c9465083d5169a043c0da8167035a33dc47989db0796055c09e802717da1fb40a7835b138d0d86194800905fe07ba1afc0090732271a19ac10f09ae04f2154c2af05521d8a18fcde907a6002c16c80f285ef0bdc1f8421985fe086217bc3e7020506c6128872905ee06c2188c1bf02cd0bde17382508563057c14f41b184a21cac09881b084a302b4158846d0932292434080cf0f4e09440d842b188da0ac2174c34501650ac62a980cf053e02b41708ab10562002c57482e91aae098a174c345068e1a0424c81a905c20da415c846d05cf1cac08e41d783ae0a6a15cc0ad0872000451d41b182860a7c14882b903660d8a0d4c3f91a8d0536222844b03e504fe0d881a881931d8c2c380c90ec1022e353857300ee0fd424440178016022c35c8017043a053409f42e5868a098a133c33704ce181a171c6490a550b7626c82df02be1452077c10701dd0b2e12380f7037a0d9207bc24700f103d607a80f6858f07dc07b42c38daa0a42160c0f502a60a7c093815f08510af62d3829a856f09744d2424b8e6e04720b7c16f049507960b78310830f05bc0f2416982de05a2013c187004d06360c6802683130624013428d851a009a15ac375004d0ac61728026810302040134085810a009a087c10f004d0abe2ce802685530dfc01342a7871a009a080c101004d0a862cd802682ff05fc013415b82b6009a0aec15d004d01e63bf8078853f1ddc03c429b8ef601e2148c77900f10a3e15b807885170a2c03c415382a601e2137c5c100f109a61df807884b30f0403c4253878601e2127c5bf00f105660ac8078849b1dcc03c42498dc601e208ec11d00f1091e1de8078842f1e0c03c42138f0201e2073c0e70015038e10b80e280c702b41ef40298052018a007c4dd001d02d623680b483f7106c131409f85ee027a02dc0ad00b501a62ff806883c7) (ReplayFast.packedGroup 6 0xb7405882ee8017011c02c8129001e009c00580f30c92014401580671c060062033c00b01e6017e64e8bea8057063c1ca809b07160c5c015801900120fe40df81c7006e23a442b81d68057063c1ca83170716025c0154051801603cc0c78313056a0a9c16c8c9d006e23a44728857101e0f4c03382e2804f0024013812f00b2003c02880470252022402f40578d4a015c07940898272022c67680f302620224043408b801204e401b88e910ae32841cb808b01e604c404489d701e6092c148408b8012033c01b405f801e04a40b3805f02220c54043c33b1a95017e02f80590012011c08c803680bf003c02c8051002600240238129027a016c347869b01e604c439580c080b71fa401b405180a2009c1864051868e003c02f8128804f1cbc007c0c700b2003c0c7802701920062013c347001e0d4409483a900b2002c079805105b2063c18983950d1e0a5c0238263041e2d4c45c883510422cac14a8073004e05bc02d8109026a04ec468820d04b2022a02dc129001e0a5c14c808706a201440c783950d1e002c0238429010207c4307872107e6140c08281630582049c1c08159091e0eea013c29907520a5c0ca81070552009c06d82ee80a31d2c04e80b2805701440e3805b1901003e063802b01ca04a402c804706520024131834912ea2ba400986a5027e14140af82dd016a2ddc09888eb18f60b6450f800f037e023c5ca83970abe01e41b681bd0769003e0b6816702220864193822900c20e44007402b8056031e00486bd04c500ae072812900b204fc282802b12ea2ba40048013016a098c09e8131037e0f8c047803f018d00ae145802a827f00241318349052504f6146811107d504ee0c7829b05220a3c045412d823a081a094c059070a000408f8199070a00045f38385000210e208fc0e501cf0d041a380fa81cb0d1c05940e18c9203ca02dc29705320ea402d40cf8d361fa2066c33b01871cbc1ff40c1823a0542053c72f015502761a48ae9031e026e07f8312812f03e4189408b859e05640a983ad01520f7415f408982be0b7426c82df05d602240d482e1027e0bbc0608186811309241584087831e057c15882ef059a0a6a042c19907fd020e0a9868c80db0a9c3b1405f817e017c07d4067872e0b0a031c85111ea02246f482d706ad017e09682dc80bb091c1dc405b85de074c0b44047808e202a029c217047d003e280800f02ba125c0c6403f872e00fa023c34915aa0cec0664045823a01e201fc2a505ed008625a808a802700041c2802106020bfc17d80450abe00fc023805f008e016c022805300020e14010813905fe0c041eb803f0abe0bf439182970b32161c157846d0026018c033868d04fa0174162821700f2169c2e888b110ae2eec07940678492054c08f8e0301e5018e2af87570d020a44036829e808f016c01f80450272008417f830107ae00041c28723082e08d430e861b0c76011c14b8587055e33146f64047804204e417f830107ae08d43918001070a105c30d863b0c3a016c0228053007e1cfc17d8cc9008e06c4061404785fe0c041eb82350e46105c30e804701da0394079405b80020e14010813905fe0c041eb803f008a0bec17e8723045e016c20b80670802186c07682e10c76010c3a08a2114060904474405b8272008417f830107ae0114029803f0abe0bec000838500c60a5c2cc858701fe11b4009838b0ec2085c0798bc10e5a1cbc02d8d4a80c700fc0228001070a008417f83010abe0bec02fc72d0e5e352c50189fb036e193402dc9ef0a3e0382029c001070a072c188403f808a157c01082fb02720bfc18083d705fa00041c28723143e00fc029834914022ba41cc8b4302ce0b8402f81bf00ce033c02d405f80420bf450f803f00a60d2417d8a01073211b4022813905fe0c041eb83cd00020e14391816705c20aac0df801300ce016c12882490d1a0a4414f82710251016e57483e3011d014e01f802105fa287c236804505f604e417f830107ae00041c2805305c20aac009805b00be11b41458a0115d231ec571405f80420bec064864280bb0bfc17e827d078a0b14148405b8e460944067824905221a3404e827c80a700fc01082fd143e0bec0e5805b00a602b45008ae907321a94047405b807e0084022855f02720bfc18083d700020e143918417046a011c30e80ed01ca016c4d8809715c5016e000838500420bfc09c830107ae105c11a83fc80a702b456a404785fe1c943918417046a187430d81df03ca11dc33680a6807f00fc01082fd143e00041c28045055e0a5c0e5846d0abe0bec09c82ff06020f5c392834901fe2804029821701e6236c39d8855157e22b4658831d14f900fe0108001070a04e417f830107ae0bec3928047064614dc28f803e808f008417e8a1f00020e14022859902720bfc18083d70b0e004c14b81cb08da157c17d805d00b602b4023405b8e46078402d82490522021c346405d88da084c10b8047940229f4571839904a9011601082fb02720bfc18083d700020e1408182fd0e4a33dc47981ad07e6103c0ab8045008e018c2368a1f00be084c0c7821714022b5453e82f901022b8c1cc8f7b15c612e417d846d0e4a03fc3b2805d049e15745bb851b084610ec43588b30135017e50f80e700be0d240428a0115d20e64047808307c5017e50f80e7015a2ba4041805e81cf))) (q (q (ReplayFast.packedGroup 6 0xb641a486f7010229f457484b9198d00b60e280f3015a069c0ea832b15d21a947d7857511f623d447c88570f9222d445683470872328448b8b57097600b41cb85a7008a19047d28607006a00ce104843506620522017c031003200540058003008e008c017869d05b20d241a58ae8805f10bc0e280f3015a069c0e8843905720cac57480130d4a3ebc2ba834b009e018c47d88f711f20b4c16b8a1f116a215c40488ad194200bc1cb833300660474044403390be00cc0bb8179029e03a406f836d0f620984104823d0fb900ce03a80770512100c30640318032000c0058047004600c4019834912ea013453e40338032011c0058003004600c41a4897500020e144ba832b1776213c459801300021e9c34e80c90e763e9c55f851f006633d427f875b17a20fcc19381f7040a18f4307403392ea1cec55f851f00023e9c39c8276806302b404580b10871008e1a38019802a000c0058047016600a40798019004600fc0c040298c92331200cc0b3002a000c0798217001200dc474885700920c7a00ac015001227241928032802b00e40238033002a000c014830f054e00c407980190d3a00ec157811106760864397823300260c9c3a0822911be0e44459805480770e14000817480630a9c10b806d183a1d8408686af035100a6019800b0072011c00a800302fa139c02b80f300321a7464e82d912ae24340e58037017a23a447284b9097a12dc42b87c9101e0f6417182bb006200ec01480b8806323a43e4803080af085c0048957039600dc474885707aa01261cb82e680732f8c1a38033002a05f415780ef017d00ce00a8003015602cc15380970dee194c0008013070a0abc088876504320c9c03f82290722140412f80c50d061c9a00ac0030016011c00a803301e6012408f8057001200e44f14057807e1cbc02b805b0e56044408e8051010d016e19d83fe80af2ccc32681d91919014626c851f037606bc27f403f81320244395803f0331008e004802280930edc00a4033808e0054001800b0c9200cc0248051095625da028c649193a014437b872f0676015c0e5895880b31cbc04240518956255a024c015008e1924001874111be2ce40244033802a000c02f804680470d040f740158006002c02380ab015a069c0e88ae906561a9400a8023057210e41c28013039604440278a1f02da0c9c10c822900c20e44019404f8732023a019c15d0e4e0d9c1b582690d1609fa011c0470016000c05580ad034e0744574832b068e00561318b53161e23c442888f50ae2158c34a82848007005400180f305da085c060872b01e60bb410b80c1015a007639c832a8007016400a800b008e025402d81c5018e1cfc324809b00060cec11180ff12b20ffc0d2800100260c9c3a080dd02060fbc47488df11ce2394071801d03161f2445988ad101e1bd4027814b15fa1d94217868f01fa00a43034003818e026c32481c502fa139c0048759121a272c4e2803711d2237c47388e510ae202445988ad101e2bf400180f917de070c1ea805105aa0e5c1ce8333066e0cf442f87d500461a443038dc70066100c25c8ebb03921c02001c17d0012071401b88e7115a2bf446f88b311d2202442b87590026272c48684e70c921bdc0d2805d00a237a40dc8bef03860acc1998337067a217c3ea88a5004619ec34886071b8e06a41f98033080607cc217800280470d0c2b28155004605dc074807a80bb091c02e83e707260d9c0d48559065a03dc1658117022a019202dc09500b2002c00a804700e60cac324809b00b60c3c19d823307fe004c09e405b86560ad40cf82af034a00243ac87650ec6271400981cb0d1e0e2c3a080a311be136c45987270c12181c10283f318da03740338c850486080408d805b06720934640409b868e0024612407386a201ca04ac015012a03fc04cc72f0165025639780590016025400a80e50132002413182230ca6004c193810307de1ce40c5404f801602ec027824f06ba320204cc3850002194c6868956812b01640058015008e0ad404a81390012000400981cb070a04f415781a503f6272c01b876511d2237c472868f0716215c3e488b3101e313c0d4826d0c0e18241f9803318da037403381ed028901ce15a8072812b1cbc3b64073842630743b08763071604340d4405b82b605fc13c826480ab3b3c280404f85f2395a00ac009002a278c2378009012a278a00ac059013600041c2800b00260024023805b01e602b41518015008604f402789c50e5600fe0218001070a002409c8143023a0df40a38123041a0494390806700aa273c01f844880ab108c004803711ce22b441288df167223a442b89cb121a072c009842f0c9a0a0404c842900aa271c1ea86951dde374c1c14055848e03dc2888210809f00041c28013027204f404e403f854203b41fc401580020e14009800904c60cac111813d009e287c01f82a504f601541d3801501ba0f8403983f680b701640058047013600041c2801300121a6c05a8043027a016a05ac6f70012098c1a482f501630324195409d815a0ca41a9403d807a1d0204dc76d01ce05d204bc2a7011601b43b0810d03c203ca045c213042e2b8a044c0cb00f1019e080810f0029006607080468017002c19f80190056002a028c319138d00ae1a280fa804f0b8426d80d509c605a42ae401985d2002a007c2df02be) (ReplayFast.packedGroup 5 0x1261398000808f04cc0004045853a0002021c197000100fe0a08000807b0884000403b81e2000201cc173000100de10e8000806b076c000403382e20002018c1fd000100be0578000805b3b4400040299b7a0002012cda50001008e0c880008033319c00040158d660002009c61b0001004610d8000801b08ac0004007881a0002001c00b13c600441a089c9006e237c59c800308da001c000811d03e9000e00089c912ae004c078846d000600840d582268007098c4e489570086000c0064011867e002a001c001081a04cc0b88011043e136c07680030a01002e0f7800b068e11b400c800101e20504633822b002a186c1808028801b00044e48263006e073400680928043071c17084db0765005600080f1045600540b883710851006600081cf01e2050463381eb07d200940d484db1c5a044c12d4015800203c40a0822b0442186c0908413023a054c1c7400d8002273c11381eb0c9e12e40b2400b85ca1cbc707400382220f22000c46d000602cc1ac800080070d14000c0470006000400580ab193a0eba005c00b000202ac0068a29008e193400a80091392008c00c803d14790066079811d0286085c1b1829f036609740968717030a0bcc68780a10676154c02983c6801b000405580150006002c02380190c92003451e87bf01a1003601080ab005a00bc1c28c9d13920e9426c851f001a00c407a82748063136428f8161001a08dc163402f815600b44ae864901561d0403888de805b2e9c64e80aa80530bfc12d4019808e000405580150006002c079801912ba07040118029147a1a942ba8755014a23ec47c83850f9222b439680d7146100a6079811d042e0d8c04f829f036602a412982c913d2079c44640238002008639580aa803300040ff80a700030054001800b008e00b40148001001600b400c80150006071402380f3004600bc018864d0e56050c08e80210d1e1a9c35286971296299c3a08cbf11d2239c16882d305ae215c45687191bd212cc2ea823b03420d52010c64d038a32fc3a082d305ae23a446f88e711ca215c3e488b3167222b40108de90b963ebc1cb894b12ee0cec50183a300f2169c2e885d50aca0a14133807d07f600ca018ca7f0086258a017c02d0e5603cc10b800b002a0714001811d06c60a7c1cb85a703660c7c12e88550fde04b2000c00b005a011c00a80030052002c0168019002a03cc00080230cee00bc1c2872b023a0834081805102f6010c118402f89ce0332000c0f3068e00041c2872b042e19dc08e8363041a0a7c04f8103036602a402882b7026e0534178400189ce000402c402d80320054001800b008e00c4017802d0d3a)) (q (ReplayFast.packedGroup 4 0xec29184d9005e000408583a100a20912000c0070006006c01d846d002e002c000852309b200bc1b8800d0026024c00c816f003e166450d801502a61a3401d803f00720a0a00fceaf005200b200dc2af01dd00663a58309061621d4035808d1181005e26c85230b0e093c00880ef16c6320428a812b02d1004e02780028023136c105804d005e095a007c1c705c20bba006c34d000d002e0298007815a01540048017000e2ba40058262800f11b40018007052e063c021800f085200240c78395007600fc00c800b006a00940b181c70042095c06c8c80800f0024003800b807600fc00c800d007a00c400a802d09b638b40054007800e007c02789cf0972193c3a088e5007600fc00c80130022008c1c888bf05b201246e881e301a600dc141801b00ae31b4012401b80763ee4041801a800f00cc0068033008e001c01284db18da012402081f903c6067200fc017003e03cc000c2170001007e003804700b200cc02d84db18da012402081f90642007c0ce4013807e00ec0094043852e011c02282870086005405b40178e96000e0048002802700f402b80128017014412d400380160cec0014001802e000202ec0eb0001016e034800080b309ac000405782ca000202ac1930001014e037800080a3044c000404f83060002026c22d0001) (q (ReplayFast.packedGroup 2 0x600183490001000e025800180020cec001400180060d040038001070a00240024007867e000a002c34f1391000e003830f000600041a28657000a28ea003c0b3000703ec0158347018600060008347000d000605980550006001c01d846d00020a640c7805d001e071c00881d3004e0652000cd4b000e) (ReplayFast.packedGroup 0 0x2b4000801d0e56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461122 : (runProg 6 (evenMask 217) (s2461122,get4 s2461122 0) p2461122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h30 h44 h58 h59 h64 h84 h92 h122 h125
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z4047,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1732,Z2553⟩,⟨⟨Z287,Z3689,Z287,Z287⟩,⟨(R Z1075 u69 69),Z4113,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u37 Z1910 37),(R u101 Z2729 101)⟩,⟨⟨Z473,Z3895,Z473,Z473⟩,(R u121 Z1271 121),(R Z2168 u122 122),(R Z2880 u64 64)⟩,⟨⟨Z685,Z3964,Z685,Z685⟩,Z1539,Z2356,Z3291⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨Z899,Z4063,Z899,Z899⟩,Z1763,Z2594⟩,⟨⟨(R u71 Z321 71),Z3754,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,Z4129,Z1121,Z1121⟩,Z1958,Z2768⟩,⟨⟨Z499,Z3913,Z499,Z499⟩,Z1322,Z2252,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z725 7),Z3999,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1558,Z2376,Z3310⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z4079,(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z1843 u44 44),Z2650⟩,⟨⟨(R u71 Z369 71),Z3806,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z4145,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2034,Z2794⟩,⟨⟨(R Z567 u28 28),Z3930,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 (R u84 Z1428 84) 92),Z2272,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z771,Z4015,Z771,Z771⟩,Z1595,Z2424,Z3333⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3641,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,Z4096,Z1023,Z1023⟩,(R u37 Z1879 37),(R u84 Z2680 84)⟩,⟨⟨Z443,Z3860,Z443,Z443⟩,⟨(R u84 Z1209 84),Z4161,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2106 121),Z2833⟩,⟨⟨Z635,Z3947,Z635,Z635⟩,Z1476,Z2330,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z802,Z4031,Z802,Z802⟩,(R u92 Z1639 92),Z2472,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,Z4051,Z871,Z871⟩,Z1750,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R Z295 u69 69),Z3708,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1088,Z4117,Z1088,Z1088⟩,Z1931,(R u101 Z2742 101)⟩,⟨⟨Z481,Z3901,Z481,Z481⟩,(R u121 Z1279 121),(R (R Z2192 u41 41) u44 44),(R Z2885 u64 64)⟩,⟨⟨Z701,Z3968,Z701,Z701⟩,Z1543,Z2362,Z3295⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z4067,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1813,Z2632⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3760,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1126,Z4133,Z1126,Z1126⟩,(R u37 (R u7 Z1974 7) 37),Z2773⟩,⟨⟨Z523,Z3918,Z523,Z523⟩,Z1341,Z2256,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u71 Z742 71),Z4003,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1563,Z2383,Z3316⟩⟩,⟨⟨⟨Z88,Z3612,Z88,Z88⟩,⟨(R u84 Z952 84),Z4084,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1848,Z2658⟩,⟨⟨(R u1 Z392 1),Z3824,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z4149,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2053,Z2798⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3934,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u92 (R u84 Z1435 84) 92),Z2276,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z776,Z4019,Z776,Z776⟩,Z1603,Z2435,Z3339⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3651,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1032,Z4100,Z1032,Z1032⟩,(R u101 Z1890 101),Z2684⟩,⟨⟨Z451,Z3864,Z451,Z451⟩,⟨Z1217,Z4165,Z1217,Z1217⟩,Z2135,Z2839⟩,⟨⟨(R Z646 u69 69),Z3951,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1497 u125 125),Z2336,Z3211⟩,⟨⟨Z809,Z4035,Z809,Z809⟩,(R u37 (R u1 Z1672 1) 37),Z2484,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4055,Z883,Z883⟩,Z1754,Z2573⟩,⟨⟨(R u7 Z306 7),Z3715,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1100 u30 30),Z4121,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u101 Z1935 101),Z2754⟩,⟨⟨Z485,Z3905,Z485,Z485⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2214,Z2894⟩,⟨⟨Z705,Z3972,Z705,Z705⟩,Z1547,Z2368,Z3299⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z4071,Z908,Z908⟩,Z1824,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z340 7),Z3764,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z4137,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u101 (R u71 Z2000 71) 101),Z2783⟩,⟨⟨Z538,Z3922,Z538,Z538⟩,(R u92 Z1373 92),Z2260,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u71 Z749 71),Z4007,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1583,Z2406,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3616,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4088,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z1865,(R Z2670 u20 20)⟩,⟨⟨(R u65 Z418 65),Z3829,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z4153,Z1182,Z1182⟩,Z2057,Z2803⟩,⟨⟨Z602,Z3938,Z602,Z602⟩,(R u92 (R u84 Z1440 84) 92),(R (R Z2299 u41 41) u61 61),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z788,Z4023,Z788,Z788⟩,(R (R Z1627 u28 28) u30 30),(R (R Z2458 u44 44) u64 64),Z3359⟩⟩,⟨⟨⟨Z189,Z3658,Z189,Z189⟩,⟨Z1053,Z4105,Z1053,Z1053⟩,(R u101 Z1896 101),(R u84 Z2689 84)⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,Z1224,(R (R Z2142 u41 41) u58 58),Z2855⟩,⟨⟨Z659,Z3955,Z659,Z659⟩,Z1529,Z2343,Z3246⟩,⟨⟨(R u1 Z817 1),Z4039,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z4059,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1759,Z2590⟩,⟨⟨(R u7 Z316 7),Z3745,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1107,Z4125,Z1107,Z1107⟩,(R u101 Z1939 101),Z2762⟩,⟨⟨Z490,Z3909,Z490,Z490⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2221 u123 123),Z2908⟩,⟨⟨(R u7 Z716 7),Z3976,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1554,Z2372,Z3304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z4075,Z917,Z917⟩,Z1837,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z362 71),Z3783,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z4141,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2028,Z2790⟩,⟨⟨Z546,Z3926,Z546,Z546⟩,(R Z1393 u123 123),Z2264,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z761,Z4011,Z761,Z761⟩,Z1590,Z2411,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3620,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4092,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z1870,Z2676⟩,⟨⟨(R u65 Z430 65),Z3855,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,Z4157,Z1197,Z1197⟩,(R u121 Z2093 121),Z2810⟩,⟨⟨Z628,Z3943,Z628,Z628⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R u101 Z2317 101),Z3199⟩,⟨⟨Z797,Z4027,Z797,Z797⟩,(R (R Z1631 u28 28) u64 64),Z2462,Z3382⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3666,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1060,Z4109,Z1060,Z1060⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2693 84)⟩,⟨⟨Z462,Z3878,Z462,Z462⟩,Z1228,Z2154,Z2869⟩,⟨⟨(R Z678 u30 30),Z3959,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1533,Z2347,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z845 65),Z4043,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1727,(R u121 Z2529 121),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z4048,Z859,Z859⟩,Z1734,Z2554⟩,⟨⟨Z288,Z3690,Z288,Z288⟩,⟨Z1076,Z4114,Z1076,Z1076⟩,(R u37 Z1911 37),(R u101 Z2732 101)⟩,⟨⟨Z476,Z3896,Z476,Z476⟩,(R u121 Z1274 121),(R Z2169 u122 122),(R Z2881 u64 64)⟩,⟨⟨Z690,Z3965,Z690,Z690⟩,Z1540,Z2358,Z3292⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z4064,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1765,(R u59 Z2599 59)⟩,⟨⟨(R u71 Z322 71),Z3756,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,Z4130,Z1123,Z1123⟩,(R u37 (R u7 Z1962 7) 37),Z2770⟩,⟨⟨Z500,Z3914,Z500,Z500⟩,(R u92 Z1326 92),Z2253,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z733 71),Z4000,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1559,Z2377,Z3313⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3608,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),Z4080,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z1844 u44 44),Z2652⟩,⟨⟨(R u71 Z370 71),Z3816,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z4146,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2048,Z2795⟩,⟨⟨(R Z568 u44 44),Z3931,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u92 (R u84 Z1429 84) 92),Z2273,(R u92 Z3096 92)⟩,⟨⟨Z772,Z4016,Z772,Z772⟩,Z1597,Z2427,Z3335⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3644,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1025,Z4097,Z1025,Z1025⟩,(R u37 Z1880 37),Z2681⟩,⟨⟨Z444,Z3861,Z444,Z444⟩,⟨Z1212,Z4162,Z1212,Z1212⟩,(R u121 Z2109 121),Z2834⟩,⟨⟨Z638,Z3948,Z638,Z638⟩,Z1487,Z2332,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z804,Z4032,Z804,Z804⟩,Z1656,Z2479,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3477,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z4052,Z873,Z873⟩,Z1751,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z296 u69 69),Z3710,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1089,Z4118,Z1089,Z1089⟩,(R u101 Z1932 101),(R u101 Z2745 101)⟩,⟨⟨Z482,Z3902,Z482,Z482⟩,(R u121 Z1280 121),Z2201,Z2886⟩,⟨⟨Z702,Z3969,Z702,Z702⟩,Z1544,Z2365,Z3296⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z4068,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1814,Z2633⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨Z1127,Z4134,Z1127,Z1127⟩,(R u101 (R u71 Z1988 71) 101),Z2776⟩,⟨⟨Z526,Z3919,Z526,Z526⟩,(R u59 Z1360 59),Z2257,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u71 Z745 71),Z4004,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1579,Z2388,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4085,Z958,Z958⟩,Z1849,Z2659⟩,⟨⟨(R u1 Z398 1),Z3825,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z4150,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2054,Z2799⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3935,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u92 Z1436 92),(R u37 Z2278 37),Z3158⟩,⟨⟨Z777,Z4020,Z777,Z777⟩,Z1604,Z2450,Z3351⟩⟩,⟨⟨⟨Z185,Z3653,Z185,Z185⟩,⟨Z1038,Z4101,Z1038,Z1038⟩,(R u101 Z1891 101),Z2685⟩,⟨⟨Z452,Z3866,Z452,Z452⟩,⟨(R u84 Z1220 84),Z4166,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2841⟩,⟨⟨(R Z647 u69 69),Z3952,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1498 u125 125),Z2340,(R u59 Z3230 59)⟩,⟨⟨Z810,Z4036,Z810,Z810⟩,(R u101 (R u65 Z1692 65) 101),Z2485,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4056,Z884,Z884⟩,Z1755,Z2579⟩,⟨⟨(R u7 Z311 7),Z3716,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1101 u30 30),Z4122,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u101 Z1936 101),Z2755⟩,⟨⟨Z486,Z3906,Z486,Z486⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z2217 u123 123),Z2900⟩,⟨⟨(R u7 Z707 7),Z3973,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1549,Z2369,Z3300⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,Z4072,Z909,Z909⟩,Z1830,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z341 7),Z3776,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z4138,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2011,Z2784⟩,⟨⟨Z540,Z3923,Z540,Z540⟩,(R u92 Z1375 92),Z2261,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u71 Z751 71),Z4008,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1586,Z2407,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3617,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4089,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,Z1867,(R Z2672 u20 20)⟩,⟨⟨(R u65 Z421 65),Z3830,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1184,Z4154,Z1184,Z1184⟩,Z2059,Z2804⟩,⟨⟨Z605,Z3939,Z605,Z605⟩,(R u92 Z1443 92),(R u101 Z2304 101),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨Z791,Z4024,Z791,Z791⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2459 u64 64),Z3372⟩⟩,⟨⟨⟨Z247,Z3661,Z247,Z247⟩,⟨Z1054,Z4106,Z1054,Z1054⟩,(R u101 Z1898 101),Z2690⟩,⟨⟨Z456,Z3875,Z456,Z456⟩,(R u84 Z1225 84),(R (R Z2143 u44 44) u58 58),Z2856⟩,⟨⟨(R Z673 u30 30),Z3956,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1530,Z2344,Z3247⟩,⟨⟨(R u1 Z823 1),Z4040,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1712,(R u121 Z2519 121),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z4060,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1760,(R Z2591 u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3750,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1111,Z4126,Z1111,Z1111⟩,(R u101 Z1940 101),Z2764⟩,⟨⟨Z493,Z3910,Z493,Z493⟩,(R u92 Z1315 92),(R Z2222 u123 123),Z2909⟩,⟨⟨(R u7 Z719 7),Z3977,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1555,Z2373,Z3305⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,Z4076,Z928,Z928⟩,(R Z1839 u44 44),Z2647⟩,⟨⟨(R u71 Z364 71),Z3795,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z4142,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2029,Z2791⟩,⟨⟨Z547,Z3927,Z547,Z547⟩,(R u92 (R u84 Z1422 84) 92),Z2266,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z764,Z4012,Z764,Z764⟩,Z1591,Z2414,Z3327⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨(R u92 (R u84 Z1014 84) 92),Z4093,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,(R u37 Z1873 37),(R u84 Z2677 84)⟩,⟨⟨Z436,Z3857,Z436,Z436⟩,⟨Z1202,Z4158,Z1202,Z1202⟩,(R u121 Z2096 121),Z2813⟩,⟨⟨Z629,Z3944,Z629,Z629⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R u101 Z2320 101),Z3200⟩,⟨⟨Z798,Z4028,Z798,Z798⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2463,Z3384⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3668,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1067,Z4110,Z1067,Z1067⟩,Z1905,Z2700⟩,⟨⟨Z467,Z3879,Z467,Z467⟩,(R u121 Z1265 121),(R Z2164 u122 122),Z2872⟩,⟨⟨Z679,Z3961,Z679,Z679⟩,Z1534,Z2348,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z849 65),Z4044,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1728,(R u121 Z2532 121),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,Z4049,Z864,Z864⟩,Z1735,Z2560⟩,⟨⟨Z290,Z3696,Z290,Z290⟩,⟨Z1079,Z4115,Z1079,Z1079⟩,(R u37 Z1912 37),(R u101 Z2736 101)⟩,⟨⟨Z477,Z3897,Z477,Z477⟩,(R u121 Z1276 121),Z2170,(R Z2883 u64 64)⟩,⟨⟨Z693,Z3966,Z693,Z693⟩,Z1541,Z2359,Z3293⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z4065,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1791,(R u59 Z2611 59)⟩,⟨⟨(R u71 Z330 71),Z3757,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1124,Z4131,Z1124,Z1124⟩,(R u37 (R u7 Z1971 7) 37),Z2771⟩,⟨⟨Z503,Z3915,Z503,Z503⟩,(R u92 Z1328 92),Z2254,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z736 71),Z4001,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1560,Z2379,Z3314⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3609,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),Z4082,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1845,Z2653⟩,⟨⟨Z386,Z3820,Z386,Z386⟩,⟨(R u71 Z1169 71),Z4147,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2051,Z2796⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3932,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u92 (R u84 Z1431 84) 92),Z2274,(R u92 Z3097 92)⟩,⟨⟨Z774,Z4017,Z774,Z774⟩,Z1598,Z2430,Z3337⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3645,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1028,Z4098,Z1028,Z1028⟩,(R u37 (R Z1888 u5 5) 37),(R u84 Z2682 84)⟩,⟨⟨Z446,Z3862,Z446,Z446⟩,⟨(R u84 Z1213 84),Z4163,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2112,Z2836⟩,⟨⟨Z641,Z3949,Z641,Z641⟩,(R Z1495 u125 125),Z2333,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z805,Z4033,Z805,Z805⟩,Z1659,Z2482,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3481,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,Z4053,Z881,Z881⟩,Z1752,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u7 Z304 7),Z3712,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1092,Z4119,Z1092,Z1092⟩,(R u101 Z1933 101),(R Z2748 u125 125)⟩,⟨⟨Z483,Z3903,Z483,Z483⟩,Z1282,Z2205,Z2887⟩,⟨⟨Z703,Z3970,Z703,Z703⟩,Z1545,Z2366,Z3297⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z4069,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1817,Z2636⟩,⟨⟨(R u7 Z335 7),Z3762,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,Z4135,Z1128,Z1128⟩,(R u101 (R u71 Z1997 71) 101),Z2780⟩,⟨⟨Z529,Z3920,Z529,Z529⟩,(R (R Z1362 u25 25) u28 28),Z2258,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u71 Z746 71),Z4005,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1581,Z2389,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3614,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4086,Z969,Z969⟩,Z1852,Z2661⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3827,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,⟨(R u71 Z1175 71),Z4151,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2055,Z2800⟩,⟨⟨Z573,Z3936,Z573,Z573⟩,(R u92 (R u84 Z1437 84) 92),(R u37 Z2285 37),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z778,Z4021,Z778,Z778⟩,Z1606,(R (R Z2456 u44 44) u64 64),Z3352⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3654,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1046 u5 5),Z4102,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1892 101),(R u84 Z2686 84)⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,⟨(R u84 Z1221 84),Z4167,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2843⟩,⟨⟨(R Z651 u69 69),Z3953,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1499 u125 125),Z2341,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z811,Z4037,Z811,Z811⟩,(R u101 (R u65 Z1698 65) 101),Z2486,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z4057,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1756,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z312 7),Z3739,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1102 u30 30),Z4123,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u101 Z1937 101),Z2758⟩,⟨⟨Z487,Z3907,Z487,Z487⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2219 u123 123),Z2906⟩,⟨⟨(R u7 Z710 7),Z3974,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1550,Z2370,Z3301⟩⟩,⟨⟨⟨Z61,Z3568,Z61,Z61⟩,⟨Z910,Z4073,Z910,Z910⟩,Z1831,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z344 7),Z3778,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z4139,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2022,Z2786⟩,⟨⟨Z541,Z3924,Z541,Z541⟩,Z1378,Z2262,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z758,Z4009,Z758,Z758⟩,Z1588,Z2408,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3618,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),Z4090,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1868,Z2674⟩,⟨⟨(R u65 Z424 65),Z3853,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,Z4155,Z1191,Z1191⟩,Z2060,Z2806⟩,⟨⟨Z609,Z3941,Z609,Z609⟩,Z1447,(R u101 Z2307 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z794,Z4025,Z794,Z794⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2460 u44 44) u64 64),Z3373⟩⟩,⟨⟨⟨Z264,Z3663,Z264,Z264⟩,⟨Z1056,Z4107,Z1056,Z1056⟩,(R u101 Z1899 101),(R u84 Z2691 84)⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,(R u84 Z1226 84),Z2145,Z2858⟩,⟨⟨(R Z675 u30 30),Z3957,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1531,Z2345,Z3257⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4041,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1724,(R u121 Z2523 121),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3525,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z4061,Z895,Z895⟩,Z1761,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z319 71),Z3752,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1117,Z4127,Z1117,Z1117⟩,(R u101 Z1941 101),Z2766⟩,⟨⟨Z496,Z3911,Z496,Z496⟩,(R u92 Z1316 92),Z2250,Z2910⟩,⟨⟨(R u7 Z722 7),Z3978,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1556,Z2374,Z3307⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,Z4077,Z932,Z932⟩,(R Z1840 u44 44),Z2648⟩,⟨⟨(R u71 Z367 71),Z3799,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1151,Z4143,Z1151,Z1151⟩,Z2031,Z2792⟩,⟨⟨Z548,Z3928,Z548,Z548⟩,(R u92 Z1424 92),Z2267,(R u59 Z3024 59)⟩,⟨⟨Z768,Z4013,Z768,Z768⟩,Z1592,Z2418,Z3328⟩⟩,⟨⟨⟨Z156,Z3633,Z156,Z156⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4094,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,(R u37 Z1875 37),Z2678⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,⟨(R Z1203 u20 20),Z4159,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2100 121),Z2831⟩,⟨⟨Z631,Z3945,Z631,Z631⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z2325 u125 125),Z3204⟩,⟨⟨Z799,Z4029,Z799,Z799⟩,(R u92 Z1637 92),Z2464,Z3385⟩⟩,⟨⟨⟨Z284,Z3670,Z284,Z284⟩,⟨(R Z1070 u69 69),Z4111,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u37 Z1907 37),(R u37 Z2710 37)⟩,⟨⟨Z470,Z3880,Z470,Z470⟩,(R u121 Z1268 121),(R Z2166 u122 122),Z2875⟩,⟨⟨Z681,Z3962,Z681,Z681⟩,Z1535,Z2353,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z853 65),Z4045,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1729,Z2537,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3456,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z869,Z4050,Z869,Z869⟩,Z1749,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z293,Z3707,Z293,Z293⟩,⟨Z1083,Z4116,Z1083,Z1083⟩,(R u37 Z1913 37),(R u101 Z2738 101)⟩,⟨⟨Z479,Z3898,Z479,Z479⟩,(R u121 Z1277 121),(R u59 Z2189 59),(R Z2884 u64 64)⟩,⟨⟨Z700,Z3967,Z700,Z700⟩,Z1542,Z2361,Z3294⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z4066,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1799,Z2621⟩,⟨⟨(R u71 Z331 71),Z3759,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1125,Z4132,Z1125,Z1125⟩,(R u37 (R u7 Z1973 7) 37),Z2772⟩,⟨⟨Z519,Z3916,Z519,Z519⟩,(R Z1339 u122 122),Z2255,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z739 71),Z4002,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1562,Z2382,Z3315⟩⟩,⟨⟨⟨Z87,Z3610,Z87,Z87⟩,⟨(R u84 Z950 84),Z4083,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1846,Z2655⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨(R u71 Z1171 71),Z4148,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2052,Z2797⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3933,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u92 (R u84 Z1434 84) 92),Z2275,(R u92 Z3098 92)⟩,⟨⟨Z775,Z4018,Z775,Z775⟩,Z1600,Z2432,Z3338⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3647,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1030,Z4099,Z1030,Z1030⟩,(R u101 Z1889 101),(R u84 Z2683 84)⟩,⟨⟨Z450,Z3863,Z450,Z450⟩,⟨(R u84 Z1215 84),Z4164,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2117,Z2837⟩,⟨⟨Z644,Z3950,Z644,Z644⟩,(R Z1496 u125 125),Z2335,(R Z3210 u122 122)⟩,⟨⟨Z807,Z4034,Z807,Z807⟩,(R u37 (R u1 Z1666 1) 37),Z2483,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3483,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z4054,Z882,Z882⟩,Z1753,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z305 7),Z3713,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1098 u30 30),Z4120,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u101 Z1934 101),Z2753⟩,⟨⟨Z484,Z3904,Z484,Z484⟩,Z1288,Z2207,Z2888⟩,⟨⟨Z704,Z3971,Z704,Z704⟩,Z1546,Z2367,Z3298⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z4070,Z907,Z907⟩,Z1818,Z2639⟩,⟨⟨(R u7 Z339 7),Z3763,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z4136,Z1129,Z1129⟩,(R u101 (R u71 Z1999 71) 101),Z2781⟩,⟨⟨Z535,Z3921,Z535,Z535⟩,(R u92 Z1368 92),Z2259,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u71 Z748 71),Z4006,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1582,Z2392,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3615,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4087,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z1853,Z2664⟩,⟨⟨(R u65 Z415 65),Z3828,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,Z4152,Z1177,Z1177⟩,Z2056,Z2802⟩,⟨⟨Z599,Z3937,Z599,Z599⟩,(R u92 (R u84 Z1438 84) 92),(R u37 Z2291 37),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z787,Z4022,Z787,Z787⟩,Z1614,(R Z2457 u44 44),Z3353⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3656,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1051,Z4103,Z1051,Z1051⟩,(R u101 Z1895 101),(R u84 Z2688 84)⟩,⟨⟨Z454,Z3873,Z454,Z454⟩,Z1223,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2850⟩,⟨⟨Z652,Z3954,Z652,Z652⟩,Z1528,Z2342,Z3245⟩,⟨⟨(R u1 Z814 1),Z4038,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 (R u65 Z1703 65) 101),Z2487,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),Z4058,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1758,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z315 7),Z3742,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1104,Z4124,Z1104,Z1104⟩,(R u101 Z1938 101),Z2760⟩,⟨⟨Z488,Z3908,Z488,Z488⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),(R Z2220 u123 123),Z2907⟩,⟨⟨(R u7 Z713 7),Z3975,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,Z2371,Z3302⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,Z4074,Z915,Z915⟩,Z1834,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z361 71),Z3780,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z4140,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2025,Z2788⟩,⟨⟨Z544,Z3925,Z544,Z544⟩,Z1379,Z2263,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z759,Z4010,Z759,Z759⟩,Z1589,Z2409,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3619,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4091,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z1869,Z2675⟩,⟨⟨(R u65 Z427 65),Z3854,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,Z4156,Z1196,Z1196⟩,Z2061,Z2807⟩,⟨⟨(R Z621 u5 5),Z3942,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1468 u25 25) u30 30),(R u101 Z2311 101),Z3198⟩,⟨⟨Z795,Z4026,Z795,Z795⟩,(R (R Z1630 u30 30) u64 64),(R (R Z2461 u44 44) u64 64),Z3380⟩⟩,⟨⟨⟨Z267,Z3665,Z267,Z267⟩,⟨Z1058,Z4108,Z1058,Z1058⟩,(R u101 Z1901 101),(R u84 Z2692 84)⟩,⟨⟨Z460,Z3877,Z460,Z460⟩,(R u84 Z1227 84),Z2150,Z2859⟩,⟨⟨(R Z676 u30 30),Z3958,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1532,Z2346,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z843 65),Z4042,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1726,(R u121 Z2525 121),Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3528,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z4062,Z897,Z897⟩,Z1762,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z320 71),Z3753,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1120,Z4128,Z1120,Z1120⟩,Z1957,Z2767⟩,⟨⟨Z497,Z3912,Z497,Z497⟩,(R u92 Z1317 92),Z2251,Z2911⟩,⟨⟨(R u7 Z723 7),Z3979,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1557,Z2375,Z3308⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,Z4078,Z935,Z935⟩,(R Z1842 u44 44),Z2649⟩,⟨⟨(R u71 Z368 71),Z3801,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z4144,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2033,Z2793⟩,⟨⟨Z557,Z3929,Z557,Z557⟩,(R u92 (R u84 Z1425 84) 92),Z2271,Z3052⟩,⟨⟨Z770,Z4014,Z770,Z770⟩,Z1594,Z2420,Z3331⟩⟩,⟨⟨⟨Z159,Z3635,Z159,Z159⟩,⟨(R u84 Z1019 84),Z4095,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u37 Z1876 37),Z2679⟩,⟨⟨Z441,Z3859,Z441,Z441⟩,⟨(R Z1205 u20 20),Z4160,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2102 121),Z2832⟩,⟨⟨Z632,Z3946,Z632,Z632⟩,Z1475,Z2329,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z800,Z4030,Z800,Z800⟩,(R u92 Z1638 92),Z2468,Z3386⟩⟩,⟨⟨⟨Z286,Z3675,Z286,Z286⟩,⟨(R Z1072 u69 69),Z4112,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u37 Z1909 37),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,(R u121 Z1270 121),(R Z2167 u122 122),Z2878⟩,⟨⟨Z683,Z3963,Z683,Z683⟩,Z1536,Z2354,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z854 65),Z4046,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1730,Z2541,Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461122 ok2461122)
