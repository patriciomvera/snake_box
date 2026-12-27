import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2451413 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (lf 102816082665643) (lf 745551) (lf 57731273498697)) (node (node (lf 927837191354318982) (lf 15033171975) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170899) (lf 12544200349672429731860) (lf 7047094321)) (node (node (lf 32437539397651) (lf 13893009460) (lf 32437539397651) (lf 32437539397651)) (lf 68723570810925) (lf 14832853147) (lf 9372081034554964132026)) (node (node (lf 1008894837821505680) (lf 123158724870216) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1153027620231053472) (lf 123710025212065) (lf 3326235))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 59927477723173) (lf 5436448781) (lf 16846266603)) (node (node (lf 1543675923) (lf 13422362648) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 1761367) (lf 2007219)) (node (node (lf 18143888187405) (lf 123157516910646) (lf 18143888187405) (lf 18143888187405)) (lf 106115557073053) (lf 68725987057693) (lf 9445872513900345131228)) (node (node (lf 55528894341157) (lf 16913129596) (lf 55528894341157) (lf 55528894341157)) (lf 97926090784102505085681668) (lf 7181475939) (lf 3424565))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (lf 11879702695) (lf 909391) (lf 8389500973)) (node (node (lf 46732801155093) (lf 13087506460) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 5973401685) (lf 16443547829)) (node (node (lf 8117414155484147122316) (lf 139650460008506) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691405495) (lf 121510330736797) (lf 9445881518900173848766)) (node (node (lf 125906229502117) (lf 138553498501216) (lf 125906229502117) (lf 125906229502117)) (lf 98530627489893313900199942) (lf 13134568226422340206628) (lf 3195205))) (node (node (node (lf 95117487743109) (lf 11543830572) (lf 95117487743109) (lf 95117487743109)) (lf 12953460911) (lf 941365585509941392) (lf 7449927727)) (node (node (lf 84023517546408279781031942) (lf 109962706092076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 138001528627387) (lf 5973286937) (lf 8523849851)) (node (node (lf 14966579355) (lf 1695939) (lf 14966579355) (lf 14966579355)) (lf 7084410014100092207262) (lf 140202833862875) (lf 3449251)) (node (lf 8486322024707295297670) (lf 119311039013063) (lf 1892455) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 1679555) (lf 860261)) (node (node (lf 5436088337) (lf 15435874311) (lf 5436088337) (lf 5436088337)) (lf 12550824099) (lf 119311307530437) (lf 1657384043480219696)) (node (node (lf 87421711769747) (lf 125356405981236) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187757) (lf 14698569883) (lf 1711436586065559612)) (node (node (lf 2885984291) (lf 139651399532616) (lf 2885984291) (lf 2885984291)) (lf 680003) (lf 141302345474265) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (lf 130303739125901) (lf 14027432133) (lf 16040943787)) (node (node (lf 12013707411) (lf 14362001432) (lf 12013707411) (lf 12013707411)) (lf 9002857884217955877012) (lf 12617969311018801217558) (lf 2023603)) (node (node (lf 85837127663781805736230924) (lf 139650191573046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971885) (lf 139103322218715) (lf 9335178535360133824700)) (node (node (lf 12148056227) (lf 123159530176596) (lf 12148056227) (lf 12148056227)) (lf 112713432342661) (lf 15772459235) (lf 3359031))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 1958095) (lf 139104127639725)) (node (node (lf 117110136283283) (lf 116558702215196) (lf 117110136283283) (lf 117110136283283)) (lf 1107986125593821334) (lf 53332287348761) (lf 17114783927)) (node (node (lf 2080595991) (lf 1572943) (lf 2080595991) (lf 2080595991)) (lf 106115691372719) (lf 8265136760400524181660) (lf 141304358772929)) (node (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (lf 8486430125394151096454) (lf 125909316706469) (lf 3227975))) (node (node (node (lf 918828891648401540) (lf 12483354682) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460881) (lf 5704933395) (lf 140203773485231)) (node (node (lf 819742003734659206) (lf 117659287601196) (lf 819742003734659206) (lf 819742003734659206)) (lf 9224227824150620029082) (lf 123709622493385) (lf 8523833451)) (node (node (lf 1318945) (lf 15033172035) (lf 1318945) (lf 1318945)) (lf 106115691421873) (lf 140202699612375) (lf 3211529)) (node (lf 96768164659336) (lf 128107132035269) (lf 13208337187768711561254) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 1925327) (lf 128108608659657)) (node (node (lf 14026940557) (lf 10469212184) (lf 14026940557) (lf 14026940557)) (lf 11363464596172608782372) (lf 121510330671253) (lf 811091)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 53332555817045) (lf 141304224768189)) (node (node (lf 12013838499) (lf 14362992726) (lf 12013838499) (lf 12013838499)) (lf 1728707) (lf 9445746397716005191888) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486540) (lf 15906480325) (lf 1941613)) (node (node (lf 12013756563) (lf 16912449560) (lf 12013756563) (lf 12013756563)) (lf 31339772796951) (lf 9076798002144061571270) (lf 1859795)) (node (node (lf 103914386186381) (lf 12482895930) (lf 103914386186381) (lf 103914386186381)) (lf 9298023808194401632412) (lf 139103053766813) (lf 1720444884832075838)) (node (node (lf 125906229436579) (lf 139652204838996) (lf 125906229436579) (lf 125906229436579)) (lf 125908377247941) (lf 15772442787) (lf 3506487))) (node (node (node (lf 13490004101) (lf 3441023) (lf 13490004101) (lf 13490004101)) (lf 16040583343) (lf 5436448785) (lf 139104127393965)) (node (node (lf 117110136283269) (lf 126454307012636) (lf 117110136283269) (lf 117110136283269)) (lf 3825655861) (lf 6510288981) (lf 1144050110474928310)) (node (node (lf 6375596055) (lf 15033958496) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 9298167940976408625308) (lf 141304157438144)) (node (lf 12282290339) (lf 48933166964805) (lf 130307497435301) (lf 3244363))) (node (node (node (lf 647199) (lf 13422362631) (lf 647199) (lf 647199)) (lf 3959857203) (lf 14295916691) (lf 1144045712696787118)) (node (node (lf 48932092846101) (lf 138550008840236) (lf 48932092846101) (lf 48932092846101)) (lf 1548349) (lf 6241869907) (lf 16980599019)) (node (node (lf 10625473221738958618640) (lf 15435874371) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 141300197744801) (lf 1843297) (lf 3244303)) (node (lf 127555161342088) (lf 8560262142083443769540) (lf 9076870068535266394278) (lf 3490135)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 1053962173398220994) (lf 7449960491)) (node (node (lf 14027071633) (lf 12482723864) (lf 14027071633) (lf 14027071633)) (lf 11363464596172608667668) (lf 9003002018649834406036) (lf 2023669)) (node (node (lf 981886983952629915) (lf 12214460470) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021021) (lf 53332555767885) (lf 141304224653501)) (node (node (lf 15235113123) (lf 15302516836) (lf 15235113123) (lf 15235113123)) (lf 55531042054213) (lf 9445746397715736690848) (lf 3178801))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 15906480269) (lf 68726792478821)) (node (node (lf 29138736029715) (lf 100066027552796) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579666835947542) (lf 9076798002144061472918) (lf 16980549861)) (node (node (lf 6936696433977169445004) (lf 123157785346106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216705583) (lf 139103322218701) (lf 9445881521099734106334)) (node (node (lf 12148056197) (lf 138552827412566) (lf 12148056197) (lf 12148056197)) (lf 8412634141899923931268) (lf 59930430971973) (lf 3522875))) (node (node (node (lf 24740957888517) (lf 196615) (lf 24740957888517) (lf 24740957888517)) (lf 3288702993) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 954862087049461892) (lf 100067101294636) (lf 954862087049461892) (lf 954862087049461892)) (lf 94905178124558541550665754) (lf 5973385241) (lf 720952)) (node (node (lf 12819112095) (lf 17047224446) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 69825498701855) (lf 3252619)) (node (lf 15503646887) (lf 99135754527527676485877828) (lf 8707908163813707907236) (lf 3244369))) (node (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 1744981) (lf 7449944145)) (node (node (lf 84628054252200188107210772) (lf 12886376500) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33539064438813) (lf 104576584825608357357961242) (lf 17114816731)) (node (node (lf 106113677893777) (lf 13422420040) (lf 106113677893777) (lf 106113677893777)) (lf 869299194305052832) (lf 12986944728738332016672) (lf 3375385)) (node (lf 32438613270563) (lf 8560262142083443769480) (lf 9076870067985174806694) (lf 3244383))))) (node (node (node (node (node (lf 286727) (lf 3375457) (lf 286727) (lf 286727)) (lf 102815948431523) (lf 876623) (lf 860263)) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 12544182333624451366932) (lf 1657385143260479568)) (node (node (lf 50031738724379) (lf 116560312827956) (lf 50031738724379) (lf 50031738724379)) (lf 68723570810909) (lf 14967070931) (lf 2072701)) (node (node (lf 1008911880453079184) (lf 125357748158536) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1153027620096835744) (lf 123710025179297) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (lf 90673421238059478307602444) (lf 6241755205) (lf 15906726059)) (node (node (lf 1812127763) (lf 647192) (lf 1812127763) (lf 1812127763)) (lf 1098981675319574692) (lf 52232775720983) (lf 2056439)) (node (node (lf 33537319477269) (lf 125356540198966) (lf 33537319477269) (lf 33537319477269)) (lf 139101174472877) (lf 68725718556701) (lf 9445872513900345131196)) (node (node (lf 55528357404677) (lf 17046683727) (lf 55528357404677) (lf 55528357404677)) (lf 97926681079912863791333380) (lf 6778806307) (lf 3473717))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 1712335) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 109961632350236) (lf 46732801187861) (lf 46732801187861)) (lf 855784546461073558) (lf 48934106603545) (lf 16443416757)) (node (node (lf 8117414157133615890572) (lf 1572931) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691405487) (lf 139103053717661) (lf 9408965512754617893054)) (node (node (lf 125905692565637) (lf 139653010145376) (lf 125905692565637) (lf 125905692565637)) (lf 98531217785703672605851654) (lf 13134568226422339960868) (lf 3227973))) (node (node (node (lf 95118293082253) (lf 12080701492) (lf 95118293082253) (lf 95118293082253)) (lf 12953460909) (lf 1008921229322190992) (lf 8523735087)) (node (node (lf 100615985488019) (lf 11543371820) (lf 100615985488019) (lf 100615985488019)) (lf 105015911211163) (lf 123709622509781) (lf 8389615723)) (node (node (lf 12819095703) (lf 14228676692) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751483038) (lf 140202833862871) (lf 3514795)) (node (lf 11879637157) (lf 128107668906183) (lf 61029942616103) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 1794253) (lf 7047258185)) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (lf 12550824083) (lf 117112149942421) (lf 1007715)) (node (node (lf 102815008792731) (lf 126455917625396) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187741) (lf 16846119067) (lf 14020088513050138345532)) (node (node (lf 2886000675) (lf 14227767375) (lf 2886000675) (lf 2886000675)) (lf 811075) (lf 141302345474257) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (lf 130303739076749) (lf 14832771277) (lf 15772442795)) (node (node (lf 14161191059) (lf 15033171992) (lf 14161191059) (lf 14161191059)) (lf 1098981675319459988) (lf 12617996333166656798742) (lf 2056419)) (node (node (lf 88521223397517) (lf 12886425658) (lf 88521223397517) (lf 88521223397517)) (lf 139100905971869) (lf 123709890977949) (lf 9445872510601273245884)) (node (node (lf 15369281699) (lf 125358553464916) (lf 15369281699) (lf 15369281699)) (lf 125908377215173) (lf 15369789603) (lf 3408183))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 1712209) (lf 139104127590605)) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974220062870) (lf 5973401673) (lf 16577781975)) (node (node (lf 4228112411) (lf 1695936) (lf 4228112411) (lf 4228112411)) (lf 106115691372703) (lf 9298167940976811344028) (lf 141304224555201)) (node (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 8486466157489704943750) (lf 130307766132933) (lf 3342663))) (node (node (node (lf 918828892453732493) (lf 1572999) (lf 918828892453732493) (lf 918828892453732493)) (lf 864788446912544912) (lf 6107619411) (lf 140203773452463)) (node (node (lf 963857191810515078) (lf 123156845821996) (lf 963857191810515078) (lf 963857191810515078)) (lf 9224227824150619963546) (lf 119311374647496) (lf 8523833435)) (node (node (lf 53328528793629) (lf 15033983072) (lf 53328528793629) (lf 53328528793629)) (lf 106115691421857) (lf 8265145767599913156766) (lf 3326221)) (node (lf 127555161342116) (lf 114912455598217) (lf 13208364209916567142438) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 1794243) (lf 15638257893)) (node (node (lf 10805715081) (lf 11543085080) (lf 10805715081) (lf 10805715081)) (lf 11363464596172608782356) (lf 134705007206549) (lf 811059)) (node (node (lf 120409073868947) (lf 12886392886) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 68725718605909) (lf 139105067180253)) (node (node (lf 15235063971) (lf 15033172047) (lf 15235063971) (lf 15235063971)) (lf 1859779) (lf 8302034753247350751392) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (lf 8707709974640019669132) (lf 13758931085) (lf 7315742821)) (node (node (lf 14161240211) (lf 17046683672) (lf 14161240211) (lf 14161240211)) (lf 34638441930791) (lf 8191327264458147414166) (lf 1859763)) (node (node (lf 88521223348365) (lf 13893058618) (lf 88521223348365) (lf 88521223348365)) (lf 9298010295745849426076) (lf 123709890928845) (lf 1720444884831944766)) (node (node (lf 12148121765) (lf 123159664394326) (lf 12148121765) (lf 12148121765)) (lf 117111747289221) (lf 8634112179769926238370) (lf 3522871))) (node (node (node (lf 13490069641) (lf 3473791) (lf 13490069641) (lf 13490069641)) (lf 8781505959783715651750) (lf 6510223433) (lf 1135037413930598604)) (node (node (lf 810733704834072708) (lf 138548935098396) (lf 810733704834072708) (lf 810733704834072708)) (lf 3825655833) (lf 53332287332377) (lf 7047159865)) (node (node (lf 6375858207) (lf 15302393956) (lf 6375858207) (lf 6375858207)) (lf 105015911309487) (lf 1826911) (lf 3162371)) (node (lf 15503515811) (lf 48933703852101) (lf 134705543946405) (lf 3342667))) (node (node (node (lf 647215) (lf 13422878792) (lf 647215) (lf 647215)) (lf 3557187603) (lf 14698602707) (lf 1144045712428351662)) (node (node (lf 48932092911641) (lf 139649520484396) (lf 48932092911641) (lf 48932092911641)) (lf 33539064504365) (lf 6241869851) (lf 16980599003)) (node (node (lf 106113677910173) (lf 15436636262) (lf 106113677910173) (lf 106113677910173)) (lf 106115557105825) (lf 53332690018385) (lf 3260687)) (node (lf 127555161325704) (lf 7969930299079227113608) (lf 8781695141208057757862) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (lf 26941055131685) (lf 1679437) (lf 109412288176133265261609002)) (node (node (lf 14027202705) (lf 1572888) (lf 14027202705) (lf 14027202705)) (lf 103915996995749) (lf 9002984002601856041108) (lf 2056437)) (node (node (lf 981886983952621714) (lf 13893025846) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557138605) (lf 68725987057749) (lf 141304224522429)) (node (node (lf 8338730055520019054755) (lf 15435874383) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55530236715013) (lf 9445746396616225063072) (lf 3326257))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 4228243495) (lf 663631) (lf 8389501029)) (node (node (lf 29139004497941) (lf 102265050841116) (lf 29139004497941) (lf 29139004497941)) (lf 11437233557518980268054) (lf 9076798001593970114710) (lf 16980549845)) (node (node (lf 8117288054694580748428) (lf 125356808634426) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705567) (lf 123709890863261) (lf 9445881521099734106302)) (node (node (lf 15369412773) (lf 139652339056726) (lf 15369412773) (lf 15369412773)) (lf 8412670172895966150788) (lf 59930430971941) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 1105944) (lf 42334217805837) (lf 42334217805837)) (lf 1369121227842879504) (lf 123709085556937) (lf 7449960551)) (node (node (lf 954862087519248516) (lf 102266124582956) (lf 954862087519248516) (lf 954862087519248516)) (lf 94905178115550791936065562) (lf 6510288969) (lf 6980042808)) (node (node (lf 14966595743) (lf 13422362691) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 69825364451415) (lf 3293443)) (node (lf 100617059360931) (lf 99135754527523827993837576) (lf 9003056068993060733092) (lf 3342673))) (node (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 12282405043) (lf 51133264076869) (lf 7449944113)) (node (node (lf 84628054252196339615170568) (lf 13087703092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723570860077) (lf 14967087323) (lf 17114816699)) (node (node (lf 123705863938193) (lf 13893173320) (lf 123705863938193) (lf 123705863938193)) (lf 1153027620231151792) (lf 12986944727638820388896) (lf 3408153)) (node (lf 58827831877675) (lf 8560262142083443753096) (lf 1908841) (lf 3277151))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 12175328519692063703106) (lf 7047274569)) (node (node (lf 5435957261) (lf 15301640199) (lf 5435957261) (lf 5435957261)) (lf 12282388643) (lf 12544200348022960848916) (lf 1657385143260479536)) (node (node (lf 10404368998033204142098) (lf 117659824472116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570745373) (lf 16846151899) (lf 1711436586065690716)) (node (node (lf 1335331) (lf 126457259802696) (lf 1335331) (lf 1335331)) (lf 565315) (lf 123710025113761) (lf 3178785))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (lf 97318390292645) (lf 7315628109) (lf 16040943843)) (node (node (lf 10134659219) (lf 1695768) (lf 10134659219) (lf 10134659219)) (lf 1098981675319574676) (lf 12617996333166656897094) (lf 2023651)) (node (node (lf 51131384602653) (lf 126456051843126) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472861) (lf 68725718491165) (lf 9445872513900345000124)) (node (node (lf 10773348923200854310916) (lf 17047347326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 117111747322053) (lf 6913024035) (lf 3506485))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 1695943) (lf 139104127639781)) (node (node (lf 99516339626131) (lf 10469629980) (lf 99516339626131) (lf 99516339626131)) (lf 1107989974220161190) (lf 53332287348809) (lf 17114783975)) (node (node (lf 4228128799) (lf 1597632) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 139103053652125) (lf 141304359002337)) (node (node (lf 125906229436549) (lf 126459138850916) (lf 125906229436549) (lf 125906229436549)) (lf 127008023060679) (lf 128108474425541) (lf 3162439))) (node (node (node (lf 95118293049477) (lf 12214255623) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 1728595) (lf 140203773485287)) (node (node (lf 118209782145171) (lf 13892943916) (lf 118209782145171) (lf 118209782145171)) (lf 7010609527555859234970) (lf 119311441764553) (lf 8389615707)) (node (node (lf 14966579351) (lf 14362001475) (lf 14966579351) (lf 14966579351)) (lf 9371810785588483047582) (lf 123710025162911) (lf 3547567)) (node (lf 11208532105) (lf 128106595147913) (lf 13208364209916567371846) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 1925325) (lf 7047258185)) (node (node (lf 10805715085) (lf 16912539772) (lf 10805715085) (lf 10805715085)) (lf 6863008549520194945170) (lf 121510599237829) (lf 1007699)) (node (node (lf 102814874558611) (lf 138550545711156) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472891) (lf 9224371956933029675162) (lf 1711436585126035516)) (node (node (lf 11208532131) (lf 14228774996) (lf 11208532131) (lf 11208532131)) (lf 1614019) (lf 123709890896033) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (lf 6936768500368374268044) (lf 15906513101) (lf 16846250155)) (node (node (lf 10403111059) (lf 15301640216) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 119311441649815) (lf 2056403)) (node (node (lf 103914654638235) (lf 13087752250) (lf 103914654638235) (lf 103914654638235)) (lf 139100905906333) (lf 139103053766869) (lf 2089087)) (node (node (lf 99517413499043) (lf 126458065109076) (lf 99517413499043) (lf 99517413499043)) (lf 117111478853765) (lf 15772475619) (lf 3424567))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226791) (lf 5436448841) (lf 139104127590573)) (node (node (lf 117108525670533) (lf 123155772080156) (lf 117108525670533) (lf 117108525670533)) (lf 9076653868811560468630) (lf 48934106505241) (lf 16577781943)) (node (node (lf 6375596059) (lf 14228652116) (lf 6375596059) (lf 6375596059)) (lf 140200686117047) (lf 9298167940976811278492) (lf 141304291885280)) (node (node (lf 10846928735012479320070) (lf 139653412798566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1646665) (lf 130307766132901) (lf 3375433))) (node (node (node (lf 918828892453707908) (lf 1597447) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466419) (lf 14430150867) (lf 1144045712696983758)) (node (node (lf 963870386419851398) (lf 125355869110316) (lf 963870386419851398) (lf 963870386419851398)) (lf 9224218816401005428890) (lf 123159866687688) (lf 8523833403)) (node (node (lf 53328528777241) (lf 15301640259) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744829) (lf 9371954918371161129118) (lf 3162383)) (node (lf 1044931881714614408) (lf 128107668906181) (lf 128108608413863) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 1053944578930204834) (lf 1925315) (lf 15638257865)) (node (node (lf 11879456905) (lf 12080021528) (lf 11879456905) (lf 11879456905)) (lf 11363446580124630417428) (lf 9003002018649834406084) (lf 679987)) (node (node (lf 837756402579759250) (lf 13087719478) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399599773) (lf 51133398294557) (lf 139105067180221)) (node (node (lf 11476983971) (lf 15034081376) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 9445746397716005191840) (lf 3375405))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 15906611405) (lf 8389501035)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638441930775) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 121506840682637) (lf 116560715481146) (lf 121506840682637) (lf 121506840682637)) (lf 1564735) (lf 139103322218709) (lf 1720444884026638398)) (node (node (lf 11611185285) (lf 125358687682646) (lf 11611185285) (lf 11611185285)) (lf 125908377182341) (lf 1876069) (lf 3359035))) (node (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (lf 1450033) (lf 5436416017) (lf 1067481769849749676)) (node (node (lf 954848892909928580) (lf 139648446742556) (lf 954848892909928580) (lf 954848892909928580)) (lf 3825639449) (lf 5973385289) (lf 852056)) (node (node (lf 10805829787) (lf 15436611686) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 69825498701915) (lf 3195139)) (node (lf 12282355879) (lf 57729796874309) (lf 9003074085041039229124) (lf 3440973))) (node (node (node (lf 9961593105864873607174) (lf 1105999) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 14430134419) (lf 7449976937)) (node (node (lf 84626873552489231146975240) (lf 100067638165556) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33539064504349) (lf 6376087579) (lf 16980598971)) (node (node (lf 123705863954589) (lf 16913031292) (lf 123705863954589) (lf 123705863954589)) (lf 141300197728433) (lf 12986944728738600517712) (lf 3326223)) (node (lf 1400875) (lf 8560226109437932765320) (lf 9076843046387410583718) (lf 3539291)))) (node (node (node (node (lf 4630618117) (lf 3506535) (lf 4630618117) (lf 4630618117)) (lf 33538393350181) (lf 5436448837) (lf 16040960235)) (node (node (lf 7674638256168252833928) (lf 548888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996995733) (lf 9003002017000365523092) (lf 2007267)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (lf 106115557138589) (lf 53332555767837) (lf 139104664527037)) (node (node (lf 1351717) (lf 15436734566) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 1859683) (lf 3375413))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (lf 7449600047) (lf 647239) (lf 7315693613)) (node (node (lf 46731190542357) (lf 12886179868) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579116744491030) (lf 1777753) (lf 16980549813)) (node (node (lf 8117414157133615939732) (lf 126456320278586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672815) (lf 139103322218653) (lf 9445881521099733975230)) (node (node (lf 15369281669) (lf 125359358771296) (lf 15369281669) (lf 15369281669)) (lf 1630279) (lf 57731139018789) (lf 3547567))) (node (node (node (lf 9887797121270329483268) (lf 10469212167) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702701) (lf 123709085556881) (lf 8523735147)) (node (node (lf 1237015) (lf 12886310956) (lf 1237015) (lf 1237015)) (lf 105016045559987) (lf 53332287234073) (lf 6980042808)) (node (node (lf 10671579287) (lf 13423370312) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 105784551419033653416149022) (lf 3326211)) (node (lf 127005875298467) (lf 114912455614661) (lf 9003074083391570215076) (lf 3375445))) (node (node (node (lf 1433759) (lf 14362001415) (lf 1433759) (lf 1433759)) (lf 12550840499) (lf 51133264076821) (lf 7449747505)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 14832853203) (lf 16846250171)) (node (node (lf 123708011454621) (lf 116561655005256) (lf 123708011454621) (lf 123708011454621)) (lf 1153027620231151776) (lf 123710025212113) (lf 3490073)) (node (lf 10994736874783114616866) (lf 647245) (lf 7047274597) (lf 3293535))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 1695949) (lf 7047274569)) (node (node (lf 2214731785) (lf 15301927012) (lf 2214731785) (lf 2214731785)) (lf 12282388627) (lf 12544200349672429617172) (lf 1657385142991847472)) (node (node (lf 10404369013426501148690) (lf 123157382692916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187765) (lf 14967070875) (lf 1711436586065690684)) (node (node (lf 2617548835) (lf 138551887888456) (lf 2617548835) (lf 2617548835)) (lf 581699) (lf 141302345490593) (lf 3211553))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (lf 95119232770189) (lf 100344827939109294114897932) (lf 16846282987)) (node (node (lf 10403094675) (lf 14227767320) (lf 10403094675) (lf 10403094675)) (lf 1098977826827436180) (lf 12617996333166656897046) (lf 2023635)) (node (node (lf 85837127663781805736280084) (lf 138550679928886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103915996946589) (lf 123709890978005) (lf 9445872513899808129212)) (node (node (lf 11611185315) (lf 117661971955796) (lf 11611185315) (lf 11611185315)) (lf 125907840344261) (lf 15504023779) (lf 3522869))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 1827023) (lf 130307900350637)) (node (node (lf 117108525670547) (lf 13892812828) (lf 117108525670547) (lf 117108525670547)) (lf 1107989974220161174) (lf 6510288983) (lf 17114783959)) (node (node (lf 6375612447) (lf 13423345736) (lf 6375612447) (lf 6375612447)) (lf 140200686117051) (lf 9298167940976811344076) (lf 141304359002305)) (node (node (lf 8412526040113556504708) (lf 138553766936676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7896134315035445444742) (lf 130307497681093) (lf 3211591))) (node (node (node (lf 112711552966797) (lf 12214919222) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766673) (lf 5839167571) (lf 131407411994799)) (node (node (lf 118209782210711) (lf 116559775957036) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150620029098) (lf 123709622509769) (lf 8389615675)) (node (node (lf 14966841503) (lf 14362894422) (lf 14966841503) (lf 14966841503)) (lf 9371806279240076607646) (lf 140202833862815) (lf 3178761)) (node (lf 15637733541) (lf 119311039013061) (lf 13208364209916567371814) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 1794255) (lf 860233)) (node (node (lf 11879456909) (lf 17046757502) (lf 11879456909) (lf 11879456909)) (lf 1482805) (lf 119311307415701) (lf 1007667)) (node (node (lf 120407060603027) (lf 139650057355316) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665325) (lf 1810525) (lf 141304224768237)) (node (node (lf 11476967587) (lf 14362001487) (lf 11476967587) (lf 11476967587)) (lf 1630403) (lf 141302345474209) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488486564) (lf 14832738501) (lf 9224444023324234498218)) (node (node (lf 12013723795) (lf 15435874328) (lf 12013723795) (lf 12013723795)) (lf 34638441930803) (lf 122609976533143) (lf 2056371)) (node (node (lf 121506572230805) (lf 109963645616186) (lf 121506572230805) (lf 121506572230805)) (lf 7084401006900703232156) (lf 121510733455517) (lf 1720444884832075870)) (node (node (lf 125905692565667) (lf 138552693194836) (lf 125905692565667) (lf 125905692565667)) (lf 125907571875973) (lf 15504007331) (lf 3473719))) (node (node (node (lf 9731907717) (lf 3408255) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 6510223437) (lf 130307497500845)) (node (node (lf 117110136348821) (lf 125354795368476) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 5973401625) (lf 16577650871)) (node (node (lf 4228112407) (lf 14362869846) (lf 4228112407) (lf 4228112407)) (lf 140200686117039) (lf 9298154428528259072156) (lf 141304291655872)) (node (node (lf 10847144907794593103878) (lf 139654889193596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 44535120453701) (lf 128108474179749) (lf 3195211))) (node (node (node (lf 647185) (lf 1597575) (lf 647185) (lf 647185)) (lf 3691421747) (lf 14698586323) (lf 1076488969238724782)) (node (node (lf 48929945346069) (lf 126455380754476) (lf 48929945346069) (lf 48929945346069)) (lf 9224227823600260169882) (lf 123159866671304) (lf 17114833147)) (node (node (lf 53328528777233) (lf 15302418532) (lf 53328528777233) (lf 53328528777233)) (lf 141300197744817) (lf 9371950412022486253726) (lf 3211535)) (node (lf 127554490237064) (lf 119310502109321) (lf 9076870068535266394310) (lf 3473751)))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 1925339) (lf 15638241481)) (node (node (lf 11879587985) (lf 12214255640) (lf 11879587985) (lf 11879587985)) (lf 11363464594523139899412) (lf 8117540287063797563540) (lf 1666398938913718322)) (node (node (lf 981871590655615122) (lf 109963377180726) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021037) (lf 68725718605853) (lf 141304224719085)) (node (node (lf 15235080355) (lf 15301640271) (lf 15235080355) (lf 15235080355)) (lf 55530505183301) (lf 9445746397716005126304) (lf 3522861))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154468903) (lf 14832738445) (lf 7315742765)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 11437260579666835947558) (lf 9076770979996205891734) (lf 9224480056518695862450)) (node (node (lf 121508719763613) (lf 117660227125306) (lf 121508719763613) (lf 121508719763613)) (lf 69823216705591) (lf 123709890928797) (lf 141304358985919)) (node (node (lf 15369347237) (lf 126458199326806) (lf 15369347237) (lf 15369347237)) (lf 7822338331541218279556) (lf 57731139264581) (lf 3440955))) (node (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (lf 3288719405) (lf 6510223377) (lf 1135037413930401964)) (node (node (lf 954862087519248530) (lf 98967589650476) (lf 954862087519248530) (lf 954862087519248530)) (lf 94905178124558541550665770) (lf 48933972287513) (lf 852024)) (node (node (lf 10805829783) (lf 16913006716) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 69825498701911) (lf 3227907)) (node (lf 15503581351) (lf 57729796874249) (lf 9003074085041039229092) (lf 3490125))) (node (node (node (lf 1302673) (lf 1695879) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 14698569875) (lf 7449976913)) (node (node (lf 84628054144109948558278664) (lf 102266661453876) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570860085) (lf 6107586587) (lf 17114816747)) (node (node (lf 123708011454623) (lf 17047249022) (lf 123708011454623) (lf 123708011454623)) (lf 141300197630113) (lf 12986944728738600517664) (lf 3277079)) (node (lf 32438747504683) (lf 8560262138234951729288) (lf 9076870068535266164902) (lf 3211615)))) (node (node (node (node (lf 2483200005) (lf 3457387) (lf 2483200005) (lf 2483200005)) (lf 59927477755949) (lf 6241787981) (lf 15906726115)) (node (node (lf 1204243) (lf 1597464) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 9003002018649834291348) (lf 2007251)) (node (node (lf 18143888236557) (lf 117659958689846) (lf 18143888236557) (lf 18143888236557)) (lf 139101174472885) (lf 53332555702301) (lf 139104127525053)) (node (node (lf 55528357404707) (lf 16912449615) (lf 55528357404707) (lf 55528357404707)) (lf 55531042021381) (lf 6913040483) (lf 3391797))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (lf 11879702699) (lf 778319) (lf 8389501005)) (node (node (lf 29138736029701) (lf 10469531676) (lf 29138736029701) (lf 29138736029701)) (lf 105015642841239) (lf 53332287348821) (lf 16443547861)) (node (node (lf 8117414157133615939724) (lf 138550948364346) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216672799) (lf 139103053717709) (lf 9445881521099197104318)) (node (node (lf 99517413499013) (lf 126458870415456) (lf 99517413499013) (lf 99517413499013)) (lf 56630687899719) (lf 13134568226422340206660) (lf 3178821))) (node (node (node (lf 86321394720901) (lf 10470088732) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783085) (lf 123709085524113) (lf 8523735143)) (node (node (lf 47832447000599) (lf 13087637548) (lf 47832447000599) (lf 47832447000599)) (lf 105016045559979) (lf 6510288921) (lf 2056315)) (node (node (lf 12819095707) (lf 1597519) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 123710025195735) (lf 3350935)) (node (lf 127005875364007) (lf 110514274869385) (lf 9003074085041038983332) (lf 3391829))) (node (node (node (lf 1695903) (lf 14362402902) (lf 1695903) (lf 1695903)) (lf 12148170915) (lf 12544200349672429731908) (lf 7315726417)) (node (node (lf 32437673631771) (lf 12080242740) (lf 32437673631771) (lf 32437673631771)) (lf 33538661785629) (lf 16846135515) (lf 16846119099)) (node (node (lf 123708011454609) (lf 117661166649416) (lf 123708011454609) (lf 123708011454609)) (lf 9445602264933595480224) (lf 141302345490653) (lf 3522841)) (node (lf 96218878664867) (lf 745549) (lf 7047274597) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2451413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136449482d315f1276e5b8831f0d5e1a6c37782a512ee223c15189db014a2e344e488b30d460b240ec89cd09b22e4e2ff86d49723136436d4b8f89aa2dd25c6c6af0d362e2e0dd82a2971318345c24b8781ca0b225c2c4d50da91f463e8840497070b4c36d4b818dde286e18f89588fbf286c3ef4b7f8b3e16fa5aac0ad16a92df6355869b16f7185c2eb4b798c26175a5bbc0c109052dd630786dc96e31bbc5b8890e96e7181c36d4b718dde2dbc36c84d911652dbe3778b6496db0b5436c4b6b866a09541bc4b69966a27225b3c60915652d9616a88b296c71d2c4ac4b178dde25dc4d28ad30de21ab434d8b1696c307441624b5f876217725aec06704692d6e356869b074a139424a4b59848e065410b4b57897a12525aac15d02352d4e405877c96a30ebc2ed4b4f963e06f40f785d70bb610c401483b6969b138436e4b4b8b4e1b2c1e286110be92d2616884db0db52b2e373833715961c1a155c60f0da90a8615086a105552d1e2e0868b0e0d2d1617382e50dfe057408b4b2d8a5a2cb25a1c84d0fd12d06141834105d12cfe1808290967b10d431184189677029c59cc501022d2cde183827d05452cd630486d4966706f40f74b31812e0202591c6ad16452cbe1d88494965b11bc24e4b2b863e292a594c31f0e492c962d383ab0c22176a591c4950de21bcc1d8841896331b5c58c860f11852c7e35f81bd076a176a58cc6d716321b644668b1f16462c944654b278abe11cc2584b258d960f1425e85fb0c12233c59288c909b22242592c46d143a1afc1d584950afa0fc2591c4cf1121286650c87b49643282c5854b1f8c06234258ec1ab0bad2c6e2d485d496331b6426f8890962f27cc1d28494962b025c12280809627167c2e04b1188ae1a22587c3cb0c2a0f1a586c2e90a0e1d0a585c6e10e0d2c2613882f7052e2c1e5058706960b20dc4214b0382be0452580c3c515621ac42fa4aff88ce129a577c6ed05ad2aa634787328fcb210c3b1c8370fc11d863d087a50ec21d8c42187e515511cae19b82b88e4f1c9c34d872a86ab2bbc040810b06aa0ba2577c20115dd2b8e1008ae295fb0eac2ea4afb8cbe1a0a57cc6090db52bde355872895eb1b3c1634a4b8e8e292a579c3c509752bc62d585d68f9f1f3c2024aef86a60b9a576c1bb054d2bae36482c695d30b4436b4ae78bf61b521acc35906b60202572c5630d8e1cf2514c28514512b8e085808095c3134436c4adf84060bb2549c34315252b762ab8732957f055455f4adb8bf61b5a55fc2e905da056455f4ad984ba020256bc6990e492b56358849895a71bc4379841895a31aec567c543064a1c92566c4c70db12b2e3998ac9947620f2563c34f06a2020252bca57102d2b161a082c69587080c1174ac185160a2400c4abf8492020255ec5a70ba92aee0d682a8957319342eb4ab7886210bc3904ab58d7a0ca41514ab389821b52558c3c50d9612da557c6e1155b190c3834aab8dce1c22554c4850d1a1c22553c2c7154b1a8c1744aa38c121b5a550c82b10892a7e13181b303e52a7635f83ab0bb52a6e0e8828505912a6613782d105292a5e1a686c90e752a561c18379069a1d32549c34501012a2e0ea8a8b06922a4635482ca951f202c4234a8d848605640404a8b86920b0a544c26103aa07c23c1c7650f052a1e1308080950b2094407c841101d2a0e0f981f1031a071a540c1a9054529fe1a382e894fb09fc1514a7b88de126253cc7230e561bc44f94a77878a17d253ac0c914cd29ce13181b303d129c635c864d0e4529be0d988ec92c7258c00c4a6d91fa06ec4c14a6b89821b62534c6030dad299e23880b4902320dc4084a65925a21a400c4a638e8a2542530c6bd0d8626ba52fc84b0e6129763978a3b1005296e2d886b694b3058408b4a57909a208a52ac3370e651de63d4884d0ef1294e330865b14a301d4202876f10761f3a527c2c50592058c07544898d6212242ed4a4d8a861c92525c6ef0e45292629a84989013202c4044a478aee291641f88411009290e23684b6948328144124a3f9476208a51ec28101920a9240cc83710311ece3b287b2947721344254a3985460a9406489da946f206441b8850946b169c30985f09467057405680e89463155c2bb4a2f8362071400c4a2d8aa61cba515c19114530a1c00c4a258d561bc43798a24944f150c39447ad90a220dc3d64a258e1e289420c47ed90a220dc3f64a2587621752511c53b0a561062510c4cf12fd287e3b287a6943b11b4258479f8f3e286e420877a9433213441e4a178a461c22417c82f0d2d1d9e03a804d0eda20e43b34a15819e0aa23afc0750ebe1dd2509c5210aed28461808a0f83420a42506c17702fe0202505c9e7108528263b187e4940f09c41494a05908220fa501c84d102d280642687a893ff064c2d949fd8252049c02c810101fe1d6600280750eaa20ec3b74757800a1d643ab49fb8b8227e63d189f79056204a4fac26f052527ce296853f083127c642087de93df01dc03c836093db00142028757106a1f424f5c31f0e4527a620b854e93cf1d843d049e58dce1c1a4f1c8410f3d1e663b688390f31278637b86f90831277e0bd817501012776190817d06fd276e0d481b9003127660c78211082b105400c41cb839619842f349d7898e137c45449d5875612524e9c6090c0627124e8c6091245) (q (ReplayFast.packedGroup 6 0x1b6426084d91166227c45488990dc22eac19b8b8098370cd456386d909821364459889f115222643708bab170320f4426884b0e621b5c32c865f0bf62e044574c19914a305e26c86d8982b14ac0be8bff06422a4c1bc4bff88be014c5ff4c138cca1cea5eac30301862f5225ccbab10921ef43d38b190186281a259c4b30d4e12e2496c50f175624b44a0830318231b843844b818d962e02607c6cb078a12e22a7c407081e153a606cbc311b1302e5fe86d898132ff4410cc050db11dce4108772980f1d341c142eb85d61abc1724c0589a213644554c0389fe14041744547880e103c2a34c018db2136445988970dc209bc5ea4bff813a10dc031854e97fb0b4416a889687770e341dd4a2386120d1c1bf492d925a288c45d4bfb8dfa10625fcc33505cd2fde4898bf5178517660db85a70bb12fd626c889a97e7119c2404bf180a601440408a29145b075416247a18dc21e82165cb05059628b25f2c6030c1e2612516c83f13c31354450483f8daa1dd630788a08cf30cd432c87308597143c18086410e1a20fc4208805107a213442589e1160a0b2c3ba84c10daa22ac45986e10aae1cbc33c85748eeb2c14165877509a222aa3bac50f160a0b2c4f08a2d0ee92c9e27e84fb096128b65e188a9112e2cd40ec8b4b11591dd61e683010c821c3441f8841104a20f4426884b145a1dd42688be48eeb19044408993138626fc3708774945b13045f242cb93c22c142b883cd0a1e0c04320870d107e2104412883d109a212c3d4889f1166216445188a50dc20b2c45484e70eea22bc3658615078a18945f580dd145a2e023bac65f0c061cbc39886830d0a054c045825700ea1dd43dd88010fb615741ff84588c4b139c452889f0d9618541e28b2717d62e0420c86250bea07240ec889705a22eda5f5c42f08560fc23cfc79f115e1b2c1e28ab109721ac42a9872f0cb22fa630a85ee8f3f197c301872f0e621b5c2a9833505a2225c367879e945b12e43f4c65914590b2e18086410e1a1b8441e884d10961fa423384c10db21b5459a82d10bf6180c4568897115e169c36681d90be217d432c83bd0e6212a419a80dd0595121630a83c507ee12c41ca8465090928ae1a58349010127865158b0504321c0c1478be90d922fac44f889b10b622941a68bf10e7a1abc37d89e1058a14ec0ea8333141a0df25f8c5810ace0e04543c269150d2fbe364873f0e7a11243578627058a07643374bed86ba0d7c0404be994562c145f48beb8e92226a5f4cb0517d22f0c44b4be997d210ac515857d160a13542608443113e226c42d88a11152278422f86c7158e1cf25f4ca2b160a0c04287889b112e1904168826f0e1a1b6442484bd09821ef445487a70ac60a4c2cc80c302fa2c625f3c2d116e91d0625e86d88e7f1d04351873e93d310344f44a2b960a28ac44d4bdb966a254a515c70308f208645ed8bdd0a1e2f642688b05060219043868843106e1f8436c82d1112e0d343648b35115a2b9c42d84d117ae11fc1ca85df037a28ac16281d917cb22bc5f1c6030da92f5e23386d51152180c30788af17ae22825f0c4d10da9177e2ef869d0bb12f7e4e886d497bb1024209854697b710d432b84170a8d2f6658288aa8aa3169c2f7454b8aa2102c2a54b3380a22cca5ebc1d916952f563d0829290d321a40404b0589b22db23d0c7a1160a1c225e9c0dd17a3154c25a4bcf8d9e1ada5e6c62904212f2e0d3820304592f26101819a978f014c0f84bc584e20bdc14b4bc385a21b625e0c6e10e652efe41c875300091f0e41a87c2977b0b44489478782e21f0441d87869777131c59a4bb9897a1b525d7c6e70fa71484384479f975e12d2202c7d3080903d6149879f01e92ede13782ba976b0bd41494bb388da139424c4bb18a5a14325d7c6b5058d2eb637e8b4097570bdc5554ba98d86126c35a82a8974f1b0c15386b50935127e18e82a0892f125c34f849e974b1a8c1624b8b902617025c0c3c5164e17bc2d6841896df1a342404b658d822e2a5b1c26f167d0a561378294940f0bdc50347e58fca1202591c707162f29043444ad383a2293a550c3bf0bd12a3e133825f01011e6612d879900e9204e550881294730c6c151477d951e1df2517c63b0e0d27ce37789db13621dfc38889f3111e25dc51c49f38dde243c5b789f2944b132c36a49f38dde243c37789db136225dc4d28ad313e60e944c4877f0db2136c5b189c293e71a6c37789db13621ab44d286f112ee27cc24a84bd16ca1b6250dc77f0e1e1bbc4d286f112ee276c4d889f315a6223c35686ab0d3628941d88b230bba17ec24e84bd1436243c5d088b294370324517477f8dde276c4d88a1b162e1dfc4c4890f11660b5453cc4e116e9286e377877f121e286c4e188b313b626c425e84e913120b545ba477f8dde25dc4ed89b1111e2e0451c47658eca1dfa3b7c76f00e9286e3778a79121e25dc4ed89b1111e286c51cc6af0d3628e250dc6ef143629e63778a791392182437788b305aa2e8e26f86dc94f31bbc45984df134a1bc44bb89db136227cc56986ad0d561a6c32583b10baa29e424e85dd0bf60a7c4878ba185aa1b725cfc4db05552e762cf85e4973727e414b4b99866a0e025cbc0cf0549286e50d890e93b71bbc4ed895882c3058408d4b95847e084a5b8c1d90589276e3778b71063e276c5c689c91166) (ReplayFast.packedGroup 6 0xe8a2aec43f0ab90e861c283a0809b00ec02643c380820f0a1e0c0410781116621d845881c300f4070422786ae089a3cfc44916291e4e35f8b248edb1aec59646738d8628f21dbc38d076d0156021805488c3110c23044638886118a075c04501d503a602280e881db0114076466f889219ba0f0c04703c115b6223856c87730e341dc466d889219b2338c4490ce116f622486728b670e4c4ff456f872616ca2b5c4470add12e6223856a87970e3c1e543c7871e0f1a1e4c38f079111f61258bcc825f04bc59d4189808a28ca06ccbdd0432036423e8c2109720b542de84bd09aa134426086d3114a2ff4448889f180a162444c88a10a46030c41086cf04e21b9c5d58c23107a212442687bd0f6a205c42587a7178a06740c483350f3e039c5f881f303d2185c30a81c9115a2f5445741898dce0b5c16c8bc10e6218640c4823901fe040c21f81fd0aba1db43c94bd58cbe1f862cf85e68b7b12e416a8bd50a46030c5fe86d511322eac42488430f7a20dc3d387e1178a120424385bd17ad2dbe5b7870897f7183c48b4bd589720b4445c8b35119e06dc36a8be30bf623440ec81ea90430d343a4838089732c6429184b888fb2f74184847d06f20d045fe447d97ba0c2423e80d917ba1b6426c8c051122225c291826f18011dce36583c50bdd11f61a0837885971dcc03a42178a462f5206ccbdd026a11e41478321042e0b545fe8379114a0b2c06c42179832085a113c6c90df61d0a10bc21717ba0c8409a8479051e089c1bc80d986420d241a580d91455089e10b8bdd026a11e41478341044e305c44f421798322ffc1378c2b10422f741908135042e0dfc3a486d909b222cc44c86e105ee0cdc5fd847d0c6218ec50388ad0f3a06dc426822f0f6a297e0fa8aee8eab1d540024217864211e41478a5f158e0d441a780d980c604fc0a180a70236036420b800b036a085a52fc33504de0c8436c84d9116622643708bfb08fa281c3ce86d7109a19d452f4c2b97ba0c8409a8479051e0b2c1bc4217842e08b2614c04f03d10b2e19082cb1525301e155897a97f70cdc5fd4205840a08ba5fdc2710dce0bdc38388490f7a1e9c36c8a0708fb0bdc05b847d027a2fd65d580fd10920b643dcc7bd0f712d7625e86dc951b1c0c3a649dd8ae21d323d4c79d0f1321343da4753812e2a322a3c5ab0335121634985c085cb0394163422785060c542a384850ea6019c113841902220b92242c9dd0f521212165c06305961d4e0a1813f0062043406c41a5800a06943a988390f112b8e5f189549583181c36a47a9862a019c3d44485862a12140a1813f045a0444086862301b21064012842d0139277618a822f16ba08d4101820700ca006420c8ac1021a1bfc174482f909a20ba496c60f0dad1ea6032822915820bac173811117f5121618a813f15c608b2171c6fd05cd0b2e18a813f05c608b209ac2cb026a1212312c5530961163e2fd86dc890b2c14449413593ba04d45ee82630909162626084d91151153e36780e7058d152e357873c890b121438184790a9e27a42a5850f18521cb42c78c21097224b416a883d1092210c448885b1132227c42687bd106e030c13887a9102e212c3d387e1052e06742c4838102ee28340ea81e903d617ec36a84d50982228445486cf17e1162616a889f10b61b84242870308f2153c2a5850f0b12301c26a84c10da62284454879f0d9e03740738bf10c4a07cc0f488af0c2e072432f85e70b3e22b225cc4b917e9163e242870308f2152c184858e9853121438184790a96143c2c7830918461d2436483810b022fbc39e81d510d31abc162458f86f2163c1bd448586820d3419a870308f2153c4f4854b0a1e24b441e8843109a20dc42587e118461b843988bc10aa621a460384bd09aa130426c88a11152224402986cf0186197c24288ae980f1b6436a82d51122030c304848117af2f5c456486986960d241a08a2b10d2301c42d4c2391662504603c2d509712c2660a892e92671f94384413593ba04d45ee8263161121a6499886896130c840be8379064205f42878335180e0b5461482710dce0bdc5d5883d109a1ed416c82d701fa07d461186e7027208c411680b70c6206745844c2986822262603c335064205f42878c0704e21b9c17b8bab107a212442687bd0f6a1e9c16c8a0701fa02dc06081391847018c452885b1455301e1a08bf5982e22625eecc25167b2fd436c454785060c542a34a298506151e37e820705cd04d6611826310420b5442d8c2306421c0c23c854717ba2774603837906f604d40bc81730e9a020436481d5058a1abc51481b5046a08b459e824b09f61d0a603c70308f20c842a3834d145605e46034c27869a270a611cc23184b0b5444d4c2395c2254260fc6fd0c3a188c60f873a98430c0c17b88ba983f1aa41734c1d822e0ba24eecbfd13ba2e3c60b88a098372e3c4a34c1589aa0aaa604caa313052fde15589168f0b1cb43a6476d8f7620021e7c575079e12920b8c07502e21db441c878493bb0b2c5fb8c0917fa277460b889293bb2ff428789dd09721b6426c889704de2264600cbfd0982136445488910606030c5ea8c010dbe1d241a38ae493bb2ff44ee8bff982e225a4eec26317fa277460b885a93bb2ff44ee4b8180f201dc1b349dd82fa14ac29d850f08f21c0c5ff8c19182a1d0460d89dd0e92))) (q (q (ReplayFast.packedGroup 6 0x249a661c69710851f9605e85230fca285a660c1bb0bb532f61238cbc997f0a2c08682e8997b06541084cbb950a16fa65cc1b304fa0c3c1514cb780620352562c28315891ebe3ea87ae996b1254659c49900660ee25f4c6a90d662fa2658c875085e2c325dac0bb176932be1428287071932b626786da99531afc1d58ca90bb532ae2b18a1c99531a74358849a994f0c841c14ca5863a22ea651c6ad096132863978a3f0d05327e5858a4194821a1264ec9f7108a1c1a64dc5570e5d32663838a410d05323605e8523191a285a64bc5bf0d2211fa082c1050f02101252eca5d0ae9325645b832111ad31de63d8c76991323440658c88992722e406588369923039423a8ab097e7130c5f94a538d121a1422b844f14a5323e23b82810d6d32364218763090d322e421876308fd322646880c51051321e06580c51061285e37382fd142d22fe220843d0b3a169c2f2899a8eaf1f442d1875690bb217445f8a50990b1b342d781dd0be1315e15182a1050209fc62b4a398d82070451c4c8385ee23e2640c3370e6131de3608c7698ff13844be4c7d86f2153c5474aeb869a2baa63dc31d063622d263cc8cd018a032c00c4c7784f6314415181c5038206c440580c5116931d6140883698e7169c30885d698e3265c4b6888514a131be23986b696531af45944c6d89b21b52579c6cb15e531ae2d585dc98d31b044e34c67972226ba632c34d0589318e4d08017001a005441d485f931a217a589c6f30de222940068b1298c30c7c44d4c5f863e24aa62ec6f10de62d3a62dc6bd18a61c9262cc8d70ca219245d8476f867e0cf43b74c5781962992589c8a50de21bcc5894c55818a032c41c4c53863e0cac45e4c5184f60a92531ca630e8e1d2c4e14a6394c62562627c43b08821a1a626c39107261ada625c31f06522372241c9a30e8e2522211c4810846120a092c12509013126487874711f1311e32686b90e51051e47c874b120d05160a281470e653116220843f0e5d310e1c4838b105d310637683390cc61cc257bcaf70bb930fe32c85f0987b154c61dc65f0e5d18ce31985a10b8130e61d386110ba930de32f8bf1186b28fc3424c338de21914394485f801a217a618c32b0e4930664df8c19136d2d3e4a58b4e9833119c60c4b0f801a2c3a617c64b0c8a2ec64808bb0985b18743374c2b858a0b240b180a501d5308e48d8017001a005441b4c21901e1702542ca850d09306626980bd0a3a1202600c6ed15b92fc63768bc497af09ec1514bcd8bde17d412786708fdb1cbc3f684a4848b09143374bc58cbe1cc20c9c1930d6d15562aa855914a12c960068b249763005c00a800d10652d3e00b8015001a20d259dc7ad0e612cb606082928f2309fc0d682a28c330a0406282a483fb113c52840058c3200143c881fc964b005400b880a962b0f142f786b109612c4e00b801510712c3e00b8015103d217e00b885e8eb307dc3ac4b0d8d361ab424c4b018cca16b43174ad58d3a2b5255fc26306f12a96329823485c7080c171801694ff265426f88a492e725cc4ca4a219072133c41549d58032137c41c49b393ae26cc26788aa92ef09bc436829313c61eaa4bac6ff0a1925ce263899092df245c270889692d722cc270898892cf259c51088a092cf132c27088a892c7258445584e11301258626f84db1141257e25984b50d960f224aec6bf0b521ada4a2c28b0512104a48ac6bf13a923ee21a84310939237e141835711831bec173489f8df629fa447c6a91549223635f85dc91072a4c040810b05d521ee14482ec90eb1a6c356849a90df1a8435a849c90db09bc15c486184de0ada2f9c5f30d4a17da089c1130825217e00a883090830e3424e4355862a0d523b3c4db16e901ee03d87668033220c00c483b911a20ea41cc85b107120de4338836906b21ac41a483390c620ca418c87b12c520ae43f88309053222c415481f90be20a240dc887103d205e447881a9017218440547ff90e61ffa3fac6f3102d1e9e22287a6883321dc20c47bb90ea1fd201cc0390f750e3e024838e879711141e543c7888a0f1a1e4c44507911ff643b87fc878710f41e143c1887a0f021e1c38707850f061c383c0883321bc20c4017802e1062006c00d0831005600a8418803325ac00c483b92ea006241cc89f003120de48a8018906b251400c483391f60062418c967003120ae4b980189053230400c481f92de006240dc9770031202e46f80188fff257400c47fd92c200623fac95f00311eee43680188827104c00c438f871e00621c8c391003110262048018871b0e3400c4393872600623aec7bb0eb91e6e3dd879a8f031eec3c0476b8f761daa002c7ff00091f3e3ff87fc8f1b20d43c647c9906a1f223e2c83b0f9d1d5641d87548f8320ec3e047bd90721f123cbc7bd0f2d1a5e41b86968ee321043b8475b90161d6a3f8c80b0fe1186e415861a8faf20ac41447d59056206a34bc8330d2d1dc641886968c37207c30d44f98fea13e2213c7d5084d1d6e3eb842680eb1dc403a40058eb600123aec75d000927f617c89fc879f13141e74aa7801a2d3a1aac28306a928f626086da94671bfc586476780fe2afa01dc03b0ecd27fe26386d4909b1b2c580484b85062a9a2ecc6130bb1205e2378bb08f6b17fc58947a7871e2c3a395c2750e55073601f81cc839f00fc0e743a3870a) (ReplayFast.packedGroup 6 0x2eba62bc2fb18ad2ed61388bb4840b191c1024c2984ca30a258dc6bf1635356e30b8d5a94931aec5244d618d92358261cc5a7187132562608afe80f701dc03d4b0f8d9e2c3a550c6cf154131ee63d8c9498671ae46194c87819e321a580c6f716012c964728b248bdb011c2f647a780921e9a1e5c04907950f2602483c8840b06bc1024db184020b9a6d7c1b9054d36b610382ec9b570eac24d4da981320fe26d3c6490e45336606f84c919b133f667e84949b4b149c29980169b4723f406d89049b430d0c176818f042133ae30283bf09532d0c5018ceb0951367e35286990bad2eb616a8bac9b3b07643668cd29a7709a469d4d8f8c9a08d26c3c34105060b12614c1b5185134f63678d3894ef185436681d9078a29dc2fa826904c2361a1f1c4bb07c612d25d6cd7b11f2363c5d64a7783b218546cf8a76975b23f426f872d166a24245d68d9c9667185c5994bad8c2e240443181d90d9a169c5a585f115a62eb41348261145619c469e82c50c3a2a4435085d6975b185c4808d5b175a0a1c4194d9f8d661a940ec8615175936765f1890a9b3728143824d99966a24226cbc6170ba9365631e82570d092c6e1d586171635364e06680c7106536466bc8ce514552bde1da85dd15ee16a4296853f0019363e3078d8d89be1b52669c61319a5362e32287229b1320644288bf09b0f1acc6c24a4f9aca293a1e3c049078d3616515854f0101360e04a805503dd360614181d506a60b126bfc2c50d6a12c26bec1a10c7a1ed2027c269009e07ca6bdc2d505a623d26bcc37b06fa098468d40db8c0a197c06d4d7780160094688803303e6176c12085a703c12b265648bf09aeb16bc0e985f095a7004c5694aa188ea039425d46018c02167c5504d738592058c1624d718dc21cba6b7c2f111f222f414b81a1065a2372014c02903d12e6e31e81a117361ed226ec4dd08a6291264bc70b10861d8c4088c969adb0c040d08296903b20743414d6b88e235a435a82a69ad306a40dc83909027126c24c83950a1e16fc409870c9acf126c24c842f0771359602280470591358e19a8b60984320943458c20948b05b4290857b148a1c326b0c1d506ba0b126afc63b193b32746a2402783d6009c0f84ad3850a2b4a5b0c28516c135760ec82c89a9f353c48682f311e1353e17b82fb11ad35263208b0a9a7302b469c4bad9a920b140f8805314550576141834106160b1c16281d503a2353c13182690102220c0ae8bad04211fa61e287730fd212c26adc051037a07ca6acc1a90372205a540c27f1501300619b8c009aaf18ec64f4d55817a148c4994d538dea09f418982e89aa30c7462847f38c761fcc6a24d4f8616346c1bc4d4d89321254064838c9a97247416789029a93010c02381f09a8f0d041bd4d458c761ed26a1c2b3178935062ab8b4314762bfc15a8adc9a7b0a1c5158d3d01011df63be80f69a7f09d419b82bc8bcf167c2fe85e69a7b038c1634d3b80a607ca69cc15d01d529262718a488bdb17b41e44bf38a462fca69bc285071d02560f5809503dd34d606180bb114d2e1e2908a468fa71b843e94b0f850e2e1a548c5a7037a06ac1c785f4918f231c58742c395220b0a06dc3bf098a155c06d868b0d221fb2618c6bd18612cc60aa8b308bef1b2c30a83c50bed25064a082fd11a90936124824d033531be37c86c718dd29f636081b114f934ce17c82d89a5f005c6974d31802a00340694d2f802a003420c828d189934b616886da8eaf16843ab4d2b85aa34a626f86d89a4f2a8c16a88989a4b18ec5c58aae9a47183436a454b8d8a348a28bc5170a952efe5df87bf0741348e335834f0e7534862d38d1f8d72175268dc1791a3534760f283f49a3705cc0404c578602315c36088f698af0bc4180830511ee22ec0dd8c569a331ae4392415b869a1b241be837b02b61e7a57ec6bf15f9345e46d864312751fce4098b0a8fdf01e402a47af82ca03a2266c39509290aee06f84cd077e1fbc25486950d220aec3d785e88fdf1fcc3f787b30faa0aec34985e89a2b158c25884b30d5a11d407481630e7932ee427880f0b7d30d631d8cba96772f1432f8c3490c317d42f781c90cb22cec430454b8dca1c220adc15702b6152a67cc17902e628ac67c4b17962e1c32689c6630cba2942523ca470e113446012803103dd343e229860515f534360b68a129a1707242f54d098c76182c5914d0788da2452682c809079e11fa681c5fd0cbe2e725eac5fd17a93406287870899ff0fcc67ec3950b7d33ee18d8bd68a97152c1634cf9951e0dea1dbc5ab0bb6175c32583b699ef12dc258816519eb02940744cf3978a1a2c2f24ab583662ad2673cce70ba933b63748cec99e3119c2524cef88da12522aac65f178a1cd4374855499db1bac5284ceb8d221792674c5ad0d6d115e296849883fb115c0fe468784aa1a1a673c035076d295e379852d0e49207652b85e481b7179440e88190fe22144252868d1935035e06b800901b533960bc877984d20e0a07dc2bb0ef203ea671c6f10ca9338605486b699bf0ed401885de94cb03240688a6499bb0c7c5b24cdb84fe2b4a66cc16d01f1335e0dc81a914c933560d781c30829331e1538ba7050209fc6634cd38b4e17d2668c0dd0aa6257a667c6b5093133360dd82a09997139424d4cc9893a17443944cc7876a0e32662c9110dce)) (q (ReplayFast.packedGroup 6 0x2fb603f8da486b301fc1ac4b3180fe2cc257bc07f15ed2b1e03f8d78952701fc6984a8f80fe34ba0aec07f02b929fe03f8d84945701fc6c84a0d80fe33e24fdc07f1a35277e03f8c7c801b01fc006401580fe00524d2c07f151d220e03f8882802f01fc00b49a180fe28aa3a9c07f0ea5267603f8bec933301fc563499180fe28324c6c07f1525020603f808092f701fc4ef497393f60a424a5c301139d246e4ab830111b90ece06683b3092d186e309861a914b0c646e84877892a00cc24c436f80fe2a1c1b780e705851e864fb85be8c37169c5488aa71b0515e62d38c331799154628286b6888f1e84148444589ca2452221c3ab092d107e2bb841f0af108f62a1852d0a7e231a03fc07f131a08f430186090c1e26744cc897b088a34f448d899109821b6416988a4847b01fc4c68c6d114901fe03f89a1047a110c3a5894a847b29fc6038a7f047a1b52221c07f1342110c223853510ee1642224c27b19b908f63018609133a08f44cc44458c2a37d2208c65d0c35101e17f89f480ff104403f89a517c61b544ce86090d8a101c4cc441180fe26944a58445097a25cc3a48de11bc63452203c445089233d203fc8a500fe263426c84110daa1b645f18551080e35ec366899c9a7b111422486cb19eb169c30985ee9203138436a4877897a13a460347fd85aa1b5a2f3c26301b110464cc8609166a1b5c4528ddf05a6246a203c5fb080e1542207c60917c101fe6fb89910bce266403f8901081e246c16884110d9629a44ce441180fe240448d82d10aa21b5a207cdf71322179c4cc86cf1b6e154469e407f8d7e11b4396894b0e0621dc222840f0822111c0dd8b370e0201fc48d86cf154209ec35b82a70b5603441c9407f914a0ab4169874110ee06ec222807f088e12cc67a8b328bcf37dc4c8846d0dc2252c22284470c1237ec48087fd107a280c51d86d50dae12f425886cb0d9e267448d865f1a86179a6fdcdf7132237e448d8db714fe2cd26fcc60915d137de6f18df71bf2267268ec2d116c508f6309823d088a110c68e4df9888a110c36a8b350bf6183c4cc823d12f634761d58d1d0f2537de6f18be29b3f132c5f144078376252c3818411080e1aa46cf8a390cad154622284490bf6180c2a8899c9beb076411e4df38c7e14943864df18c821c1a50ac6c3142936866d082e89a7b29fc36a49958d7a3142092c2c51a7a0b0a091c123024925ce4b986c7132937be0d881c51bdb11c41c84b978d862e5a6f5c27b054d26564ca8445088e12f44b984d1143a26326eac313054936de222844709c637722e7c49d0932173c01a83ed077123960da8db68ffb1b0c47287fd0ce62a046ea48e585e20c6c55788e48ffb1b0c33982a1150206e43fe4de983660a826dfc2751b7d379e06786c31aa1377e2228447097a133c26c8dde996f1af418f8bd7196e31426f2c6c318a134564c886c71a29378622384491bc1378e26788a49bc30d3439f4ddf932226346eec6cf1439375e2ff86d69b7736ec3d14dd581a21ff26e0c6bd150133963018ae8979706ac0d3865495bf09442de4a858c7a35f42fe8a8495b30c2c6728a931af121ee6e087b4845721ec18a8011040608ac56f8bcb0ea6069c56c82330216375a56fc315040608ac6ea82ea90f70c5411582030022002c56f80171baa21ea6edc7a313ce27dc4218b469bb32ba448e4dd7886a04fa312ca031476340c61d83bd0c492f4e5e9873285c72ba447c422b8022002c56f831500ce08ac1714bc983a62f221acc2030022002c56f831506b20b8c17580671bab042c56cc0111796099456c435984560c540088bcb04ca1d4c1218dd506b1374637a8b5f8d7629320d7c1af0c9e2d7a1b2c6e115b90d66101801100162b7c18a813f10f6150400b43558c8e3742115c2030022002c56f83150512019c031801715260d642d8887b0dfa057c1aa8365049a0944115862e9bab057c0404dd38ca2192400b4dd18c9e005a6e7c63b0b8537361d285410929372e1d680cd0935372639184350e49050609e8141011a01a26dfc337056d36f613e82a495bf0c5408886ff128a2b7a649c11d1926247433986c3019e36f46df82a49927324c36089d10daa136444b4dc78b122cd2460c347118137161a182ea9b83197c5424c93823a18646e082a5112e324c53e89231b87136459a4dc1823a18646de8dbf837231d26dec2a1054609fc64941ff83fe08b26ddc9f70f6936e628d84869b6f019411a4c7584fe31d2105c34304160b9a6dac6ab0e79325e3218399192d21ee37e887a8eef0804116405f82f2017c0a140e185961ddc0704db39ae60b140cd824906c535be626841508261c025e4c2890b5e069c5e44cc788da287467b81651ace00240744c3f839230fa656c11112e92ed61698cac876f1ae41db4aff8022331a524c2d517690f3e2368a48847b111422485f2829f146c3708709107a28ec64d84bf1686119c2ab84a510861d8c23f884710120f3c56e823d15fe053c220803d0aee15d404480750f92197c1e147e98d961fa2529cc4f14a535366298d6e9a8312fc6a04cf9864233e2689c4411a2507f621d81fc99931ae46644af78d722bda66dc6c31a992efe1c28bbe876f002c1db4cc78026336a599c6bf198d2176462885c91070c2c44142e385120b8a553cb33154d2a463098a9095a700445694baf85fa) (ReplayFast.packedGroup 6 0x1bfc6e94e9b83922f52748ce9109313a6606681429d2f031c0668018876728ec50086ed07661caa74ac67301a220ea749c87719b53a4624a8877018e0e32747c27d06222e5a300ca0303921802746c2a1054609fc6434e8b83b60b0a744c0350719171624a85c50d6d3a1e35686fd0dfe39be6e984949abb031c0668838989b1504297810895eb1b0c06785430656126435a82a48293034406488388147181c2ff8982808306e4737403f808200fc2f4403d8292028c01e4a4d8d9a3572315caf50d9e0a8c1528a81149a03940188c4c833318ac0cc856e9d0b1bd4189827d05ce354c35e8e8505460a945408a4d0062029c20a4e859cbe32f41614e77801a005c6264dfd9bfa236a724c6b90d7a242271cc2750dda39dc6df4ab98c262ae26fec5fb0c06182449e8ab9127524ce0d5893299e31afc6fe44bf897e33c26a1c6cd1a852b3e3778ace835f1afc0d74db3885610b43934ced9c9233b2499c2851c71131626289329acf0a146d9487b8bfa21ea4efc6c31acd1eb652689de8eaf0cdc3d642cd86060b321c5c38b0ead37f63668dfc9cb31b0c6694d77837a35da721c3151c85389e0088e269a870a146a14e038d52380a434c6c910d1038e14380e2862f0c5c72c4e4d8b4e3932561c30f1585042618a810889131afc2444aa78d522a9a3bfc6bb0efd2b3e35d8ace9a37184c68d4c93863a324a0d7c5ab035d20be367882e9ca715c47294af18d822bc26fdc5351bf5077e14181de98271b146094e098d9a38226e0c31f1b8137a618d8de89a0b10cc6824c7584f631d2741ce5d0fc52ae62d38ab88a8b1ae42a2427384e60a4a740c04501ce020265dcbc50b3e32ea73fc64f0c8e2ec273ec61f0add39ee3258b249cf300540068d3c918f1bc437988c69cef0b5c0c5c18b039d39d61c2838b0b7d390e086813d0a5614ec084ce430dfa0052071c0e3021202d2739c1d103d539c66888d82962b1b2c58a4e6f835220ea289c5130e1139b632f85fd1aad39ae65e8c1d882e1bf460e4e698cbe327a733c1b9103d399623384c109012dc63668b709c5b06cc0d481b9101530fe5008a3b1b7e30fc3984af183622bc2070c27d1c5900f601e80e0905f11d407284b48a8b15144174e6384f62a0463c82a49cc30a044054e5f84f62ad272ec6bd06562a0462a4e5b835206e441c463f8c7e344a417c64b0e5111a6234882e9c6b38d44294e598c92081c1174e578b52175a72ac7c10745394e26f8c05114d37be0e282a097530eac5d48def093533ce32f8a03147633ca728c1a703a607b2508ca1114162aba727c2d11599115e35d846f08ad39363098e289ad71b0c6b54d67854e06ec6b34cb3996633ba725c26f05a2085a5cec5ff17393926220843f0e691dde12e877699a306a40dc883697a7282c4fa486d940228ec5e9886c87673344399435986b20c5435a86ad08de11c41c882e70766081c0064e4585ce39141764e4788621952676cd1319da1cc2722c15f022d1eb63768dbf0f5a1cca721c28b021a36b400a4ac3835a2b0a034c07700d139060d881c5105137ee2968dfa9c7f030c4fa4e3d8d5a1bcc6e9849c9a0b00bc1dc47e384fa34123d0c7e30d161e821f2c3e5079138ee2688be29c7307445b085ab1b660b7c0cd4e37898e2f8a4b9c3ab0c2e0fda347c68f0d1625ca5e8cbd1187538d63ea8d029c67036c4d34cc78a5a331a718c1f5033538be570894c9c5b1af418982a29c571bd435d86b69b571afc6d54e298d72176a713c1a703d2097413280809c4b07540f44e23835206e400c4e21835206e441a4e1f835206e44184e1d897a2f8a420c391108137d65268df505850e260918576859b148c1664387870e0e244b285570949386e01e804109553756693893a99e3155c6784d058d7a3752656c6f50e4524ce233884f10aa27c43f88d0486a711bc65642cd81861b8410b86951265077e36681df06a60b326b3c6c3054e06e46b34e098b5e38226a1c0131a85334e06480d118992a9e35086b303b22a9c6694e198a7e3842538c32314e1385e1a68a4d1c0d384600680171c21385637b86f9002d304e37b8c1297172e2c38341c3876a070c446408f811e04ea55cc6b9036e2ae2709c3a70bb5384600a88389c1f003400a8017103538361d6849a9c171be46e94e0983ba17d2520c95d1ba51efe52087068f7b0f0c3de87be954f184c5534c8b99163042434c1d9069a21a439e4c7f89b231fa3d3c5f90f4e17c2703c7470dde056a702c325145505760ae80471b0d380e35981d90bea009c69b4e0199ee126a6ffc6f712b937f630985a7163e334c35b4dfb8a7e377a6fbc60f0c12260a669c1d91a6e334a6fac1d50101373623684e51b99378e23a86b69a6f0a1c69b4a939526126a6f0c00d002a005c4154ddf802a003400b80189ba70ed41d88dd1883236de00a80170719369600a8017001a20a2567c747159d36462d586b6876715041d94d859bb60a42683c4e70a6a341a6bcc0a501a5350e0ee8a4e9a7b005c3ff415b82b62a5a526c045008e0b0a3bfc77f149934c64d4853d119134be298885e9a37169c0db85da9a2b03740e48cf9866a0b0a67ac0b10a19331e29f8b4e98fb11b466384b68f5f1ebc258462d8c5a066a56cc537088b11b4222407f80fe2b62115c07f045529de03f8a76950f01fc5434c0780fe374a1aac07f06a9)))) (q (q (q (ReplayFast.packedGroup 6 0xb6450c87069a0f272c178830106060bdc4aa88ef11a224f40be85370456336441480c71c8533660328e989903242c16889d30dad2e6626789b697172c8414c4b7983a204924cec6df0d5a1a6c4f388430e12267436c4ae38df21bdc6d24a9398660ed43b6800c86ab0d54635475989be133c27089bf136e341c4c2460b85061afc25e84cf09c226dc4c286cf08da11141d58ea30a66149c54943a38c76182c2df427384fe06a450a402180420e8a09bc6c5026d02e605c82728a0f169c5bc44118dda07ec20841618a0e05820c3c1bd009d0286290805c803f1bb416c8aef01fe04043ac40058472007c19b872b1b7e2bbc39880a1030e001255dc2810192277a528c5990aa615943998a87173128c675c829094270eb41d28db69423243417e88b690d721ac6b549f98c8a192c20c49439afa27e46bf47df8fbe0a140cd47df8d6216c46e844198832005c0068015071a0e4424a47818d5a1bcc378849d11f600341dc477b85e20a4414c8271017624ac18c88bc8d1f3614347869317150ece19b83b28ed71bb464045138a461c1442380bd1412121a269c301142112b64038a30880b1f7c66c4001917a0bf4000431184fe2aea0a6c3111179041e37e8e9c810b330c385405d8c820c14386400182da134c29180bd1292250c5b788050af6284c69588f9095a1f9c3b18783108629440948a170a261c34384814d010a108437184050ed61e0408380010c820172256c0bd09a6148c243816d16de20142bd839517e6253c225877b15c21b5416985fb07aa244c4a3827b095a29345714eb38f861f62256c0dd01ee012c1fd84ad07e92dbe4f88a0516dd321e64388c89c331bf435b4e0b8d9611b435b827f1d2537b62d38793122a2c7c0d58dec8b771e7441e85bb05211ece6fb86d6856f09d43dc87b3056e0b5c0e48e309b631a6c35083431b6137fe19d82d9029a1cca6e7cd5d0939371635c84bd09aa39bc4534cad861a32b26d6c52d1c3135fe13881a105e60a42674c31513f608046e24b018c963842576c27b15d90b7e3048dce841b0834173420f9602304c0c782df0492083a603c3391a52226a5abc4cf15f12d1e4bd895294cf25ec47c4339984a23e211cc33905ae08e4398499d8a1e2d5a4bdc751113521ee39387250de6301a0e3c3ef11f200c40e381a710f5071e1f788f90062071c0d5887b906a0294055889b05aa1b5c36c86030c1e12f42678955128e2ac44a741c790f60fbc01881c70026034a43dc3ef11f200c4063889b106a06ac4a987518c121ff22e7c0a7015236b22b7c40b082e19522a0c6f50e490fbe0648e2087cf18f443d435f8a6a12520f1ca0314762f546818bc5187607241de83350aa635fa0c9c0cd018e20d20c6c60d02630b545a6412d83a2389a071c6c31d9e2f5a047c643168d01a606786c304f61b242a08d6500d235ac24e40698d9209ec6b280cf0d860a9c2a0806903621724744847112f501a6067827b0d860a9c152832b0d9235942a08de700d20e940c68e891ac204b46b580e30932173c04084e507de13a41f3808f03b2078c2b7809d0262299c1608750811f0b240f88d39011d06361d286c904f6033c36182a700263b4c0c6819306be0b2423680ea80d3033c13d86c3054e00d415283110a8234141dc840b085204b44ce402d827a050c76a802d00d125ee24e8dff1c161ada2a0c6c904f615040678d651ad515064bd832705e2150429785430d92379c13d80cf0d8633a26d7c27b1b5d345e384870d0dce345a674c95711ba2d3c37b813712ba1adc4aa89530b3a17fc32186d5097a204a4bdc27b172d064e70a819287db055c075418393661b6209bc6f719d104b60678de70d9209ec3618c511ac23acc153832b025a04dc4bd8d6b037206a424c849d1082299c07180e5030613b404b809307da07c416081d90ade1d4276bc6f90a191d463a88bee8adf12e428284170add2676364827b02762d5416382c91aca26740f181e501393b56238846f02353b4e0c681910589115613d82c4889b113422a8cec9d8f06ec36384e319563b1c1e44ed18176282a767c6731c593b360ec8b710d6617d2765c46f14b1395e3238e5685cb0a1c1724ec98c7626aa763ccd30c2e1acc54e4ec58c761372505cbab1416281a761c4350cad377e2a0852f1bbd06960c381a49d83143c2224ebf953a360a655c4e319553a1606580c5102d18ae35e828305d218ac69c8e8487b71f341ed4ebd93961af44854e49938a1b044854c699c9231a44864bf3817a2fca75dc6c901022674335873a9d7309bc138891086c305641b04eb584f63ad275bce2d05453ad60d982a29d6709ec6b24ab7956e192c690456f8ade1ada73bc629049619ba52cc419002a39da528c51d024d21f64c7887c9467070411749658d92089c5198a5890fb259443e8a50988b18a465e45138dca144a13ccc450dc2267a0fcc27903f22bba752c6fd1d4936b637e8dac99cf339c2eb45bb8b762c2a758c60d14493abe3788e0e9d5b242c1e289049d57003c0038838946313245184e2b8d9e38aa669c3ab0d7e185c0dd85db19521a9435585ab19a5374643b8495074a3742754c6b10b5e3a4a753c6e1145d32ee2fe8cba95531bb407f8559155234ca752c62305d939be35686f10de639ba751c6fd12b93a8606886c3054d34960d08d249d3f034406480189d3b) (ReplayFast.packedGroup 6 0x22bc4b889bf0dae2b7c4e9411f935a013c4858a27115e25c44df874b0e92272c68389cd0dc22a8c4e28ad911a202ec08f826f04e2249449e8adf8c161b6208fc04f1216289c45782930db2279c26784e1108626dc08f898495b326b45138aa3138a289c4578971137e1b5c5f28ad917321b6252ac3011a9126b64d688af09b22952317c6c90dde0d343a3873c8b7b105c72286b30c5e2b7c2de82eb00fa2ce2556c347183d2aa61a0828305cd2a861918da6952b0c841318a948eef06d43bb4a758646311a513c04f144e242a52ac04f12161b64513c2d5115d266e1c1837d04ce2632477c04f12160bc439285410e4e2ab449e865105e623ba4b8c8af009e34ac485488985120d045bc8b40900309c417b82908b7716ec36b47fb989a04f23fbc30d1a8d0b6e13882da8ebb1aec513404f809e25523adc28114e919ee3768a548a4b0bec6f842cb84fa23020fdc6df0dc22a844e6874915c9047e51787091d822712027c11f009e2494457819785a605be26786d8823f26dc08f89cd02de26fc0cb88af009e249444582d309b21b5c4d68ec713a5065e0278197124905be027892502de065e36c82d3115d047e0cb831b11de0c7c4e58307127a1b9c027892504ea0c7446882f1133625c444483370596028441e878914762aa457782391a6607ec08181fd023e05be26f88ae823f1b9c050883d0f1234cc0818a3b0e6207e45548847101221243cb85210c821b542bd867b02de047c689875b003d0b2e4cd897111120cdc32086e704ea2c2c5658a19107a212442380ff0202040c3c48a3b0f2e157457781f904721fdc3fd880103f61d743e282cb00b2149412c84510eb71d6c011822294bf1a946da419794be27145718a7d0ce639040cb4ae394be271453e828f1c9222bc027892516ca333414088291aee17ec30b8c7f17052ab637986f11b492a961698aa2868b09f43f180e1068a04bc7528da094bf2a9452f89ac832f065c1504aa58b6a274c45784d9009e2e0c4924aa18dce1b8449e834713992a6e13e8b6494bf19cc3618a811052285e0dc89d981a20a823f2c2d30dad14161698c1687af0b4c694422585a61b62108c225047e0842027c27b12aa0f5c49e8341060e013c34d86a3166e31441638ed300620294414404f92aa0f5c49e83070682013c13d888b16820b9c28281d50c561a6469c82c68c570c1c59b8c511d6a06e405389d88a0b25541eb893d060e2d041a0827b024912b637a862a87af0f5c4aa89cb063e09ec1478ebd0546314401884ad0ce63612256c8af12aa09ec14783d71d7a272c18f82a318a200c44458e07139a013c4d68dc1191220a40528a8b0a0a12b43a5876587060df41a58a86895b26dc4df8c1902da12b2282c9b7111605a44c889bf183212b628e876309590f5e02789b707ae133c45743d787ae210c3b186d50bf61414304804f136e255413d828f138a39245b28aed063a02dc4688765135a032406888290b56074475f47658a463992282c6d50376274a1ebc6e707ae06cc0dd88ef138a0bec55643d78dce0f5c3b288d1142e26b436185048ecb013c4aa827b063a0a8c34c8afe8a0b25545408cfb0a090f5e13d83d70eca285c4d686c301920a9a3b2c27b07ae20a450b8ea1135914161788df111dd0f5e4aa88d11912127a07bc6cf058e153c5438b6105ca2d045a28c1d022e08442058aa4809f013c1478e49115e03dc6e189ac809f22bc07b89ad09b2255413d899b12e2222c444804f18a20a9c6a882f1060e0c7c18d88d1127a272c477852307ae0cd41a689a1139a020c60887e5191a20f434a8789037607e44e2839f003d0f5e027827b054e1b3c1728ed31b6d013e05b895507ae32242828bd705e20c7c4e580f7135a148c45784d912aa2dbc42786d50bf6013c1a687651399013e367895504f6115416382e503aa20a40278e808ecb222c19a89a1178234ec027855307922a844144505915e03dc4d684d904f60a7c5b28b3513890f5e07b89550026002c06a831d150103de4aa827b0d860f5c49e80f713960c7c33982a501a22a0441443d78d861b3c4aa827b06822cdc18382e51da60a940cbc0d1105103de0cb84e3137e25546f388d10a4222bc0b684e5079212f423686c30d9e1b9c17e8baf148e212442385530eca202425d857b01ba1b544c2860d07ae271407b80b715d9065e3678e9901a203244148505032e2a6a282ce9901a2032441486c31501065e0738e9901a20324414895508da1b0c45786cf04f60a7c0cb8cef0a0a26fc5f685b11d3a1ada282c88b09be1b542fd81d1150e07aa0cbc955063e272c183893d0dce0c6c4778e99053e0bc406880c91052379c46888af0d9e09ec1ca8197074a0ec41e48985138a2874270860d0aa6297c4e68cab137e05b45c341979d320344064882908da1b0c367895504f614144e6834d15c611540cb86b68a0b0e544aa831b11de0c7c4e58307127a3a6414f82f101a2032441486c30d9e09ec28289c513a6297a282c72d08da1b3c2d583ab0d6e0f2450e85050e023a760e8862c94bf190c557883d10861e2440885bf03a22d842ce869303360cd452f4e9988da25546f386c304f6222c62882a70936126418d8035085e01b474c80e503523a2274cc6cf058e290c4d0836906d60f241ee83df0139390e25e84cf096a26da6dbc1b9105136160d488289433)) (q (ReplayFast.packedGroup 6 0x35dc2fd8ba699a7060c48389c1063e370458a892111560b4c3048ba6995f060c48389c1063e1af415282a10502388a5ecc6730032388c4ec4ba791561b6c5c884bd12c626a433980191c4603441d68ba6962b060c48389c1063e1af45eb84491c4626f433989a91b8622aa266c6db0b8612f4266418397b227040c18b14995712f40138962962b22ac16a8b150db13246322861311a12c564908ce5136611b44b184bd12421aec1e2866d192238020c1c8ab05aa254465581828fef1bd418687f706822d041be8261162932ae45582d50db222ac16a896314d221ca653c6bb1bf63742648c2d11bf226f41d58c89925a2602642c645163532063a889bc98e716bc30882850d6d313616a81b7183130fe16a88aa987326341744c2d847e2c5260fc6b91b1530764cc873c97b32f644d44221844208743424a919406197c30183bf1a162a4260ccaa31379304e1bc82e902162a1a607c2f5052d19e633c82c484830df41208157012e02025f6c013040608ac7224be988ca12725f2c46d0cda1ada3b2c6c30549001e0038764979b001c702499b800e266a315c0070c5503de00380f6804f001c0134bc9800e33a2528c00714a1284e0038a128767001c1d94ba9800e3a222f3c0070bcd28d60038a349733001c6694b71800e3a424e9c00713a52d2e0038e9286b3001c1ac4b45800e2ea2599c0071ad52106003884082b7001c0ad4b31800e396203fc00700fd0dbe003836e90e7001c4394a87800e2a1a595c0071add2c560038b30958f001c5634af3800e35a2572c00719b529fe0038a7e9457001c5154a0d800e28324fdc00713f52b8e0038cae95bf001c66a4ad9800e2cca089c007022525160038944934b001c4d2438d800e0e321c9c0070725104e0038412882b001c20a4391800e0e42204c0070811220e003888292bf001c4af40d9800e03624d0c00713411d4e00387529333001c4cc479f800e1e7a4c6c007131902060038080803f0be400f4abd83a617ca55cc6bb1c7905162ac81450aed2ade27284b095631abc41a831f05452a9e189854095230efc303865f19d6037467c8cf295071a8434c8a4e93ab02ec3d7c30313e917863d784b686bf001c41c838d072212f426c89d510621aec1af45bd8bc216f2122c5e1048906662f0819894ef178473b40279bda009a283c507004d29467058026826f04dc013420f841e009a526c5e1185928d675d8026944f3b340134a0f956e009a4f5cc3f004d274e7548026939b2c5401349cb9aea009a4e2c5e11cf926fe5268026936f2dc401349ad9b3a009a4c8cab9004d2616726802692e3394401343e58bc20f920efc1df004d25566a18026927b28d40134925954e009a485ce03004d23be609802690d321a401348d1957a009a457ccf1004d222e68d8026910f382401347a78f4e009a43fcc0f004d15e62bc80268c37186c013487394ee009a433caf3004d218e5e480268fd31fa401345f78bee009a430ca91004d152e2a5802690b7218401347738ee6009a426cbcd004d20a6690802690432fa401347a19922009a3c9cc39004d1d6663980268da3321401345d98bb2009a366c793004d1b2e5a580268d8b2ac401341d783ae009a0e9c1d3004d07760ee8026878b0f14013466b8cd6009a332c665004d199e33380268b5f16bc01341d983b2009a337c6c5004d19b636580268c27184c01346158c2a009a308c6cd004d182e30880268bf3178433741e18bc207822fac5f9004d17ce2f980268be317c401345ef8bea009a2d9c5ef004d16b62f0866c8b4f17844e943eb8bc216ca1f4c5ad004d0f2e2d38026879317841e541fb8bc20f22024c5e10da1011e3d0847e808b09bc1688a0f034236ea021c6bd13d5004635e8b2a800f001c02386d8801f1d1c5944007800e011c25e80111d56138443980430dad001e0238011000e003c41880450dad011e0fd82d310b5010e2fd804900860fdc1d58609110d01162fd84bd008e011426084d510fe21cc4268603004d07ee43381fb0d9a009c3678011000e003c5108be283f707ec43183e90022001c0078eab14422db21f4c85b03f6218c16a8011001e001c1f48c1710610fa60fd8863009200440228a43097a2db475541fb90ce001c63a8d64823f1b9c2924027804e2552027ccbd0249009e4d68971137e013c485811f004e341c35d853511dd009e08f8971137e222c0fd8263004e24f4184838306f605fc4c64027809e242c4578971137e047c0fd826307d2234405d89ad144e292436c879d099e138451d89b7130a1b5c013860b124a272c6408ec114150fa60be8ca683f726b4027890b144e22bc4b889bf03f602dc05d88d102fa14dc36c811f135a22bc4b889bf009e222c25e84cf09c2125c2cd8595136e26141d583ad07d20fac2b28a87150507ee4d6804f1216289c4578971137e271414986d90f3a279c26784e11476210c4db89850dae009c492860b139632040fd8d010889182e457875913a5009e2fd89ad115e133c4db846d09c2261425e811f12e226fc44586cf0c1624f44e68a87104226441a481d505ca2d840138828939b22bc26789b70d9e25c44df80e70aca390a410c971137e222c1c088211342273422f86ed14a1182e457811f135a25c44df804f111601fc30589d2938b047c4d6804f1216222c1378271124a24f403f804f144e) (ReplayFast.packedGroup 6 0x126a095c337056d0436009800b01a50416361827b06360a9200cc5cf15be395a002c2df03061c0c0028019119a22ac16a82d3120e24844a881b3093e04ac1318105152903be132825d0101006600288ab00320b4c4904019915603bc08e800505be0b544838951036609ec18d8de916ca35bc4de810d004a00640528b93137d043616f800511560b54483895101de2b9c54f40ef800a0b7c07789071156301416989a91242038c4a840ef987e001660c8c890306001446680ef12721b9c16f8951036e185c086890704e2085c68d89a8821b0b7c0db8de914721b0467d8cd481eb098c18d837a81c7086418d80e281df0b7c0778a6910c503be4a882df061203bc4838bd9150503be4a882df0612001407780f5068204340c0814b82ae0554425410d92a20b7c184826306820dec14189b71452001403c810d13862bac44f85f9015a2592086c1830e061e1207ac0ef1242060c00288cd060622ac05d826f02d21b6436b8c1719f212f44d985fb135211b453486c5078a03740ab80f50302012c6d440ef92a20b7c1848005119a098c0c1896911020434511837f1156270c19a8341131a02ec490808301dd04364a882df0612098c0868378826719b41e28cf6821b2a344a840ef8dc20c0c4fa89770f3a279c51d88430e661cc428b870702a218fa002c2df12a2047400289390456043409580ef120d04ae16f8c791bd1043616f822b064227ec5e4810d02561ddc00c40ef83060b7c11589510642098c06c89a91d2e03bc00c81b500ca336411682071bbd03be08687fa800b0b7c4a88321000a2b1c16f80ef1156052c0998c4d120d03be0c1814b0266241c19a895105be0c840028a2b124209d44558263045e18c466d883d1092280450f86d9057203bc503414b92a20b7c190800504c609244fd8382800b22ac16f8951023a098c0028907036637a40678c791352136409981950b1e07aa099c2df12a20c840d98de9023a31e453e89bd0f221a740658ba70336375c0e94105864227ec09981fe800b22ac0c182f704e200143db878913ce20f45968cdb1352052c21289bc800b0b7c4a88263020a0b6c1b8800485b709c40c182f711560b6c66d8849143e2cb44d48c81084b1d3467c42db85be2544190826306f20b7c4a8832104c618c447289fb02f20b6c0a589bc85b706dc117824703d607a430b8054829718ec0c1410584e2060c17b86e705be2544190811d04c6264c4b480b7140e282c4f3850f1086336c318842511ca200409982350462069c0db81f5003226f416b82db013e18e40a584f3020920060c188ab05be254413186d901b226cc4b189a9088a3202002c27103060bdc373833505be0c8410c8969110204e403189991342270c49080050a1e04f407e815f14320b6404086310f6e09244f3822f033a2002002c27105ee1b9c5d58a0b088e20f450087891476001209cc27105ee1b9c0a181390a1e2fd23b2c6c10a0d1d3635f82df036e0eac30b85db1cae1ac42d58ddf1d2e12721b7c6111b0d0b7e655890711d6060c320836f0e9a06744c089a90d863a7c71181bb08e226f46578d21119a25443b2884310220b7c59a8395097a126a690ccab120e1d347118281130226a44a88d01863a2e5a657ccab120e1d347118281130226a465788ea984f10741d08eb308b1260645584d90e9a32ac48381bb1a411d361b78cab120e22ac3a6898105a624844a88c65184e31b44d44c658bf6180c0ec89b7012a2682613c6c31d3e0a9a4c0c6d70c06183c3048981137a1b34541cd010db11d36655890711561acc3508ba704f6248416986d70c1e18244c08d6b1379149632c85f486df0dbc4c0896305550dbe65589070026388c1b785250c2e26f2292c6090a4a233436b8cab120e09fc45581830e060b4c490895103a20c741518a2b0d3231943a6436f8a4a2334655890704fe0dbc55189bd12a20c745b2436f919a004c4558cab120e0b4c490895103a20c740f58e6314560dbc54145259956241c13f818311d6190445583051aca26f4304852515460b4c490895103a234ec0f589a104aa0b144db8e691a8514966b289bd1aea18544a88cab120e26cc60289a908da1b0c25e8609030623ac4558b3712721b9c29286d7107a0b4c49081d10d9e11543128c269aeb2e4c30a4d6f84fe002c00982a105461b0c06a4d658c2e16ac65589070d82047413f800b002622ac0c185db153a0e544d480d509b232346b282a89ad7185c5a84d698d862ccc24c4d6592720c1c4a8476583061c1c38686e70a4624e44d4827d060e1d926a8c6150fd135267358aa89a871b244e14d21966a26f268ec27b137d342e18085ff0b3e3492655c8eb1a1630144d48963136612f445582d503060c0468e86410ea232ac4de4d1d88da22ac16a818306021d444de83ab0d7e126c05b8299033a346e53486cc9a172db44554d07943e3472680cc05135133e64b186d89957060c45589e710861c345348c170db2143c3098cab135133c62d58392808b0c04321804489131afc1d58ca909121272546c183068e2a32675c3cb0d6d33a618185230e19336e17b89e499ab35dc5d34cd38a46325a657c18305e20c145cb88cc974f09fc1408018962b1ac42ee4183830625424e0c4e50d89060e58a89210306241c4e0831f1b822f646578c79023a1af445582d319a626f45b2828101aa))) (q (q (ReplayFast.packedGroup 6 0x17ec30186bf0cde0f2c46886cd03621eec064847111f604dc35b86f90e9909e62fd8607079633020ffc81d00dd01ce03783ab12f2136c36a83ab0a2d01c6140827f0f7501be1e7899f080610041fe807300e201bc21f8441087607fc4a4874913461b8413c82b910ba328442988ff0c62190431d87d50d86238c63888bf14720704140827f0bba0ed43dd41ff90ba0d641e7899f03fe265c31d83e11346158c4c788e50da907fe1ac86bf0572217447f890712f213a41d584a511d624844c789490d7e07fc47181c106362b641aa867301a21eea0ffc3cf133e110421d864103fe1a0a490c6bf09d20eac47582b911fe0f3c4cf846d088a158c24d853313460344064874d07c21eec2d4863103621772483c9210da923ae27d8503092920062368cb286b321745dc8949079e267c1ac8801120e263c42e82b911fe24c44d188eb04f20f844298d9f0c6219043ea897911c622fc1d581c1111924c61ac8907131e217415c88ff12621294512897892630d64483898f10ba0ae447f893103ff208c47281fe92630f3c4cf844108761a0c62786310c82095447181c1063608bc11a8a770e7e26640bf80910009241e4cb8359131e2cd4472c4cf1145217642e8609132d217630182b911fe129428bc60f12f112960dd86cc85730f3c4cf840308020ff4039807100de145c15c897909d212942fd860918e2009c1e586cd15fa2c7c28785330a4e14dc0ce81b703561d3442e88e30f76188402e8471115e2124683891890d3182c1e58afc90030f3c4cf844108761a6434d86bf0d86265c47f863b0c120f8434189a3104a1cf45028cdb12620d1c4a4435991ca23fc36188e511fe0f3c4cf840308020ff4039807100de252440086a90cda1b1c30189a306b20f8463886411472238a400c8e511fe138c236840308020ff4039807100de2874400886903f60d646388445075614cc293849b0e9a034406485a90f7609fc0d8895d0c4217721acc3cf133e110421e843b0c760d62434c8011292239447f83c512f223ac4d18869169a228a434c94911460b4c434891891d70f3c4cf840308020ff4039807100de10fc220843b0dc2328431886410c76238c638831b079607042ee83b50ce61e443dd48e588da145c15c89790cda21ee1e28ab69003180c30783c512f102662ca80990b210f3e1e7894889071c94393887b0de239bc72343cf90020f3c15c88ff0d7a0c7c31f8483124223944bc487d8a721c9a400c81d09072f8c1e741ff887e10f40ff43cf879e25e428b88ff11d621f44d186ef079e25e428b88ff0d7a20042418725173e14d2241c87d0905200643e8483080601bc03983fd080201c41e7897913162e24638887d13461bbc28b88ff0d7a1c8c3228b9f100121f61e789790a2e23fc43e88eb863e252243ec3cf12f223ac483851711fe09fc43e4907879e25e4483851711fe1af4151490791d60f3c483897892431384451487d8c1a145c47f86bd080610041fe807300e201bc5c286d51d62262c25e84db10fa11b429a8b4a920f18340ce851711fe10fc220843b0366238c31e8ca118421a0a475c40308020ff4039807100de31c41e789790a2e23fc35e81bb0a0e18c428b88ff087e110421d860f19421bb4070893090970c7c1e586bd16ca33343098dc108921aa41408d77082a21321e7c3cf129120063928dc90a521d321e7c80110960f3c47f831f0d7a2074472c887119b262c26c88a29157158c39c48878c72220629a8724909718fc400881d89be228a400c6d5079e23fc18f86bd080610041fe807300e201bc3048c7116ca06ec6e083cb050235ac3dd47fb866e38e23c9c6e7143108e637682388eef1bb46ff474f860234923a5c4e9194d009e3098026829705640a5463989d218e21a9c52f06a515c629a8d3089df15c427741818ae206022a6c5710a9915262b8854889db15c427645998ae21d3a231c57108c515b62b8856c897315c425c40058b3200122c9c5930009165e2cb80048b2b165400245918b2200122cdc59b000905fe0bf800482eb05d4002417782ee00122afc55f000914ae29580048a5314a400245278a4e00122c1c5830009138e271800489cf139c002458b8b1600122c6c58d0009117622e80048b0b1614002445f88be00122c0c581000915f62be80048acb159400245878b0e00122b3c567000915862b080048ac7158c002457f8afe0012299c533000914ee29d80048a7314e4002445b88b6001229bc537000905ee0bd80048a7b14f400245358a6a00123a2c74500091d263a4800482fb05f4002463f8e960012274c4e900090f3e28b89790572185431f877705b60f3c4c58741004d0f3e16d82b90a2e25e430a8ae1000a0f3c36c47778572145c4bc863f0eee262c58288a28f0b1ae432587928eef1ae41e586150d9a0eac58f853f0a5a06ac64880150f751d3600b8015001a1eea31fc9970ea2228a1e7c4bd11461364267898b131e1aec29a866d078a11b41e78a4310ee04cc05288870f7518e635686f10de6329a2c7c66d078a17ba28bc60f094b0b6c36b44258d7e06dc28343e1887e110421d86e119410d662cf881c83ff2d0c50184a50d2207fa16fc301160d0b6e16a88a28573099445142b789b62f8a132c2d514d1085e2708b7283ff10f422085e4832b08ac1ac8b7083070cdc4f541578de22ae20a8c3e107ba) (ReplayFast.packedGroup 6 0x1ed42ce87c482b7056c36081c11262247467d894c926324c42fd88fe926324c44be860f11fd24c60ad864f0c8e217c43e8931114e070436089350dce0b4c49c89490e0e065c534883d134e0f2c0c18c6f136125261788b6492731b04359828104fe35ac4184931914e0b4c534866d02de269a0adc8a70366056a48cc8bf1239056e48c89ab0c1225343f2815b123924863f2891c923326ac304894d10fa24d447282fd1192100c483c91d11ff1f9445348e59362182443e89350dce3a9c36b8b35107a238e45388cd897a26c416984cf18fe24744d388c790e6231636781e28ca7102c20b865288070c9c20148bf914e394c11248a3946626aa43ec94d114e09f451c894d10fa2474169888c90fb0d0443e488d954626aa43ec30f13360dec0a589a490f705dc0bf8080900f201c2ba485d8492020242bc6c70ac61cf238ac6110e29207626789a68fdb11bc29389148fa30c7430c47c584f6184435b47c380de30cc2a280148f77137c28447998aa61c3e336846d10f5142e4e88d8c8a070c7c15043a187421f0c285400f8dde003a11ec9d314a104c62998527184501be098823d129a1bc43798b4f0a061aac35c870f0875007e037801e8eeb01bc4f6403d80de00f21c5c06f071505c603781708edf01bc3cc455580de15523afc06f0edd1d3603787c48a2f01bc3af450b80de1f4203ac06f00e900ee037803a856f01bc4fe41318a2e142c09885030d561ae415b870f874e365a15bc23d056e240c60a88fc856f0c9415b819d047a286c37a86df0d461aac387874d12fa230c48b892f01860b4454c8ae919ca1e742fd81828e9b183c5c28dd88e1f0adc0de81ab0e1e1022389c9ad03b22c3c1e3470f94360c9417882b7033a08f437786f30de21bd436f86a30d5a1abc3878271161224d2387c70f066a0d2c1a481190ce21c4c38ac1d912791c4e5f18bc510ae287c14b80b7016a03944b3470f936e0b9430185df92ce1b52285c23d0a060adc37986f10d561ae442f8015002e00345d48d97182a1ffa098c517056e06f40d584090a06173411e8a1b0d56177c481850b1a3e0e9c4be860f0262229a285c6130c2e079c285897d161e38ca2efc5030b9a13442ef8ae70a061aac68f83a7055623f22efc5030b9a13443558d2b0daa17ec68f83a70ee9173631f887c8af305fc4d0451783760ada281c2b70dde1bcc37886a30c961c542e68713002a005c006838f0af2180c28181bb185d110618f8bd6856f08f415b844112061bcc3788bb10d721aac61785dd074e23f42eb85fb1709110637986f10d561ae428b8015002e00341c685db0bf6110228bc6b90d56192c2ee842f0a2e0b541d388a11b8a15465f185068a2f1aac35c864b15b6175a285c90319ca247221eccdd12990ade35c823d0d5e0a8c18f894d0d5e1ae4151831f0d560adc32585dd074e10ee60a8946856f1bcc37886b9002a005c0068ab0847b1bc43798dd30d5e1aac35c85b5047a0adc30b843b14da23f42ee8cdd0c962d3a21dc23d08760ade11e86f10de6374c50d86ad0d561ae468f85db163e192c3898bcb0376005473787ff087a12f43a58dcf175a1b6211ec6f10de6374c35686ab0d720adc68f85db163e192c38981bb002a1274617823d038d10fe08e80d2856f1bc43798dd30d5a1aac35c82b70bba192c38a8713002a005c006849d106a2e34617823d81a6047411e42b7837a06ac0f381bb0bf6286c37882b70a6a36b45d686d6856f17ec37886f31ba61a8c35686af0d7239bc24e84bd056e20cc44a80a5059235ec5a642b7838e17ec5d086f10de6374c355843f111a06f40f38613047a047437886f31ba61a8c35686af0d720a3c15b849d01a6029467282c9112d0ade15b8534887f192c589423d8d721bc43798dd30d5608f4463864b0baa17ec21d8131112108f635c86f10de6374c355823d1cde12f41478325087e347c325870f162628ac284cd7b0db110fe35c86f10de6374c356823d093a1aac2fd843f0bba140e32584418ffa2c4a21fc5fb018e03340d587fd107110ee37886f31ba61ab435c843b093a14fc00a8017001a10fa21dc6ab0de21bcc6e9828f0876047421e888d0a0606ac22045038de21bcc35c85fb002a14fc73784bd0c2e2e8445044418d561bc43798dd3051e10ec08e843d111a00c421fc6170ffd10f637886f31ba61ab435c864b0e26005400680d3093910ee35c86f1047a39bc25e861716da2282201ca0d08030df41c1834b13490ff6281855087c3142428586b6879f34ec4504137837629ba037c13700de262c45183b589b22f8a1b4c45f02fe00121acc27b035207445b08d7313422a1c02981e882b733ec18d869b02b504de09b8997166a01bc466435589ce12c216dc3510573159c39f41ff878a139c1f8413783fe04dc4bc427984f6184c13c41ff8c16228c4a481ff05b60b4c47f891904f609e60dd8b65136e07641b481ea83ff01bc4c58c17114504de0378c15131501ce26d8d2280e3137c59a406f80de265c0ff8b3480df01bc40e807111fe2db445140718d7e01cc0ff86d50bf609e44bc82b9134604dc3598071038a176a09bc6bf0bf607fc1e7899f00de10ec09b80d1038a0aa42ef82f10c62228c52289491a02231215cc6bf00de0f3c4cf843f088210f421d86e114ba143c2908445118a263c0678be90fd904de35f827912f2)) (q (ReplayFast.packedGroup 6 0x1f742638acd05a601042dc889b08ce0c7c20e86ed08fe147424080b7054a0a04324447f91223a0c44c441d898e2b34169804111361b5440187dd079a119c2ab84a10e5a2b7442788550fe20e1c64a84bf05620ef41e1877110961f1c3e080210a2214643a685a111590086240847f0aea16dc20e80208b731af4360804108ce2b3416984c70daa22b445886e10a3635043ee883d08fe16e438240418e5a010434486c30d7a27740a5468980822b3416884c712061afc6cc4041959a0b4416980411129127e26382aa8083010456682d3114e0a0406482a70376131c5ed8281159a032415381bb0ce60b442ab84c70fa20c7c24f8b35138d127e1788bc1109e28143e98b0b18f6190c4674041959a0b4c020884f140a1a24453889b1162396c59b8899175e2244067849e8d13226c33bc8a70cee0d9672d8502808330041b280410c92229c33bc0d11072370444d46498fc624ac66b85028083255c0208b37127d022604485748c57032406884088b0b2f84261c63f0b09110622080e3119231b4448444184f606cc632443d91ea324c45c42b98c860ae21b7c1d906dd099e1408de280c3099c030823487d7251461c42b983421a3a108c6b5050217820fac341024a2d0207bc617153900263618009002603245a5849d09d20ee2055c959057202ac10888b31bce26c426c86c116d102ae4ac82b90156273c220830701ee1a6c3518b3718a22b140528d5881ef0ae413d8341060e2d945a08889155204940ea862b0d322b1469c80ad1ab2205c07b802b054102ae4ac82b904f622cc35e843d089205a418f8dc1136232dc62889db015602944df8649098626ec36786b7138a0fac394840d03e9130e2618be28c930c7c53185858eea1942220c95912821102254c6cf134228b453f4441857209ec459844111e6190425484bd09b225ac26789b113761b0c5cc846d0d9e21cc4e485a706b2167c40980d10192205a254c2b917c609e45b44441857209ec45980e3147226c46e189c8887b0c7c21e42b9857226c449488b305a61b0c53487e50bf6182430789c9131206ec1d583cb0bb510f63618673150235644ec8816857322cc26c8929044a22ca108c31d0fa22a046ac8e85093d0606225867719fd05a635e844082b71aec29a872082b3197c50184a919e634542f5414b929a052c0ad89af063e01bc59486c11b921c8c322885f0a0213ec318843d0c0605646a9837b126a0954122873f13621bb42248b3b066e24720acc14b02b626bc0378b290d820c7c39186451146372442f88e5114e394c21e8603042205a41c18159030201e42fc82b9152e238a15cc44906cd05a60ad89af063e084449a8335029601bc36087230c6210f430182550c9230dc4d8415b887a2f8c729843d02b6239c0a586c103762cdc49a811f17c612f442287d7107a28ec37386410c0605a415c89b10fb6112c344868304aa19642c2809913321cfa2c2c5630b0a269c1c084cb1332117c4be47db897a16442b18421903a229a15cc65f18761a0c2a9844b0b2105a60a5843d0c06056c47386c103762cdc49a811f11fe23245f188450fae21243c1883d1476315c32088790a1e0ae44d8865f188239a45f886830ed6095412c8335067624741c0851715da05a43ed80b7114e04a4270842108b10ae621e860310ba056c381814b087a1b040dd88ff13d23b0c5f182b9070216044538a5f16f631fa15cc24505722a1a47fc6c1063a06ec746417b82f6020221ec43d12fa183c36a8c7f114d10f60a583cb0d82056c30581bb1272141c2ed88a7086210f430583cb0cae187438a8773123a065c4d348e58a6230c2471cb83123923361698b4c914714a429c885e90fb32b449a47cf85f62792215c595085600123c7c5390e410f4e57d8a3f17e1052e4d586090296241a108c15b135e298437a8cad068a2ca203dc27d06f60df4543807b02aa1a6c37e82eb166e2a04108414b87a624d43c7894d0682351c1be814b150d1e3e1e98935060e2532201ca8707010f4e20187cf05e226ac304815b11ce18f443e894d063e26bc373811f107a210c4088aa30f1e247413d89b70b3e35145f185bf0346067c1e98255070205dc0bf88a70102358446643d38c1221e459187bf1cda10741e9865913622efc39f856315d6027c2b380ea90fb1f3c4d5894d0c12056c473831f135e1b9c08f883d10fa1b5c4718b3490fb182442ec34d120d1f3e4d584030f9e25323fdc35113322a1c0bf83828f9f19443ba891d0f1f182447f4775934205fc00347659d1a186470f44f584ea1bb43fd82d90f1e13d43e7855c8203040408187748ca30dec1be8177150d19261a88a86890b182432444039ca62cd44d541f5882e15220adc94d0636056c31881f4845f158c25841f5836603d413181c10705056e0ad894c838308d4117808d10b9056e1318651135e0c6c43e893506f60e0c0ad82fd1192100c48c817c82b70cd40ad87650ca226bc18d887d126a1b9c383883d10861e2440881c1011a266442e88e51145070611a8231033a07040fa89ab090a0b5a42ec15910b91d963048603135606cc3b2465182b60ca435e872300de26ac304832902b61af439187270de21bcc42f85391b1a229a324ce530da9056e0ad89af14c21944324885f0de60ca439285290c9a26ac3048949123a229c1698ba29293397c4d749318b82) (ReplayFast.packedGroup 6 0x164294867e9043182430184a511d9205e27480268d1f06ac347480791ae1b0c0678b450f6d00b646b817d08d2239c27486c3019e14dc24b87dd09320e941548e8f00590aae15588e08fa31ae42784273819e1b0c13982a10fa22ea2401c78d00e91fc623784e30abe257c0c489748fd711bc1e680491a1e138c2af87f50fc706244af47e184fe39823dec2d30c1e2e8a155c7bd05551f763508cce8fb734b446b47c180f2236416887c08edf1a143b786828fa701e4606446980f22364282889284ef09dc23441378d8204dc283467f80de346203cc67f11c2305403c47b7954623b23cac31f13291e1e037865a8cff1e1c33f8be3097e23723c3c67f0daa2cd43ca88ec8cff01e426c88928cef2eb4694462d8c1223b2120c24106f5091e5a08c2d155107d6554828313f6091c0fa41f386f60df411f89fa80f3237433b88d704f61e1c4db889300f212a447484cf17c501e633b88d711ba1f4c470826900a601e4476813703e501e646e826900f219dc46b88e70cfe0c7c478830711b61b9c13d8787136e0bc444985ff0daa12f426f84cf0c5a23a4479846d0d9e1f6a3c3c8dd11ce19dc46b827b069a0d0447988db0dda1e1c178831f11e21edc23686cf0fa6238427284bf173223b43edca2f0c4a20f23e9c8dd1126138436a860d0c0e09e447647b791ba224c47484cf0daa1edc47083c70c1a181c4d688ec8f6f17ec4d084bf1a7617fc09b47878cee235c33f88e68cef19dc3c387b70f8f23843e0c6d90f7b138444947b791ba19dc53484bf83b2185425f44f788da139427b47878cee1e1a3b7c08b0edd1e56301877d8c2207643be47878dae29a4304861103b223b43bec92505891dc61428d908e8718fc1c44735936e3a6c162470b899e137c474874910ad1bae543862c8dd32d7424a46e383921f840ec469789c633ba347c1bd10151a2623684710d4e1b0c13d8af3054e2b4c59842af8c2a0aba340c5ab01ed19fe3618a8109e6314233bc2d5112519762a18b708cb71ae467544f7878a1b1427b8a1c8a630fa470c44f782ca15b2279c67301a2202a204c0c7019a1022278c06f064a1c8c392853100b3191473d40578dc6196c3df401f80b2015c13a801e810b13c416c84f309ee0212278c7b70f121a5c41e84f10e1507ce30b81f28c5b1d24316464987f613941e4462d90f60e022dcc6b50d4e11c423683ed058d16de1bc837b13ba21ea2d8c4e314850f6e1918d8e82b318141df815907b515de43b8d79093115d6092888e8ae32b2408f451f87020dec0be83328a3316c431686b68a2305b43be87d2898b138c11e4029806a00a225fc34b13422a1c5e344b987c21432255c64b0c8a0052253c6c31bd5097612e8e24844f29dc113449f8d8636ba113c6c90e86089c37b8b5885e709c417944898ad6164a240c271181d007e0fc801e81b7036c31f447f89f612e2235c52316dd107e0198ae285e70bcc5cd422f89c611b4363822e883b185c24443c388e20e421c4c6bb11010cfe22f8080867b117c2cd42b588c21642157c5af03a6163a0a7c58f10fe072406e8bb6814f0b440b740898dea15c435d872480ff22441698b188083185c65440219c9e029c020833f066e155c263872d093e053c19e8467044a2b3415782b5192a1fac5a188030daa01fc4f886e10a361dc404485770f0e008203fc957127e01fc469433d829e0484020833707ae05c645388991d1e22420a7c121098e1b640538041066e0cd4263872d02e2053c4ab893f060e277403d417185a6010415a82af014e0cf419f8337098e05c44ab893f135e0c1c1e141718aae131c370852102e2200c4028a3b140a35c438286750da905c629086e10aae131c044857507122d0c51d8c431c36129c6b8846b02e10e26370883d0daa19fc382414f8a421b842ab8467029e35043ee880307110f0e33986c315020f0c13e8cd714ca0a821e1c6c3054a08940a4414d87860c1c0a643c3994a24aa03fc9dd00fd048e1eb88948243131c112889481c30344549402b827a00ac09f40a7898e1b5426386d9014e06741eb8041066e10740708898814f0f5c71b8041066e0cd42ab8acd05a20ad41e187950fba200c20e82b10242226437a827d1aa603843f182e7031e029c018867710690486263846708fe14742bb85750902048c340867f016e048411187e31bf910761eb82d111290f0e2fd8557098e2d0c51d84a70956226434683bd193619642f988950dea0ac413e8d5301c21f8c17381b3035206e4053841519790eee0de8d6a811302242bb41fd8796175a0b8c65d1a2607f420f85750a3e05c21c3c61312a50ac61898c5e808338dc56682d100820b4c44a4041959a0b4c020851109420e1c1e38acd05a6131c396889b109637dc36a404189420e1c1e3804108ce2b341698557098e1cb456e8d41109e21543ee88030fe21b5464a84bf05621dc41e185190776226a1e1c467098a1ef401043bb909637da1c3c4c7159a0b4c02085b911360f3423c855709421cb430a841d168628ec6a08387097e300439a86eb0dd214441de83c30cb20c7c42587c70be611fc3a6851d0836208415282a3016e06e40f28e6507760fd43b1844b100d10762638acd05a601041e684670aae1f7440186d5083a144456e884f10aa1fc464a84bf05620f0c3b887c70f82008428cc51b1161144637088b0883b))))) (q (q (q (ReplayFast.packedGroup 6 0x76c0278ad1042a046e5fe8d7b1129013e2a181db081a013c08d84ca83b7033c4378b9682372b3c20586bb0a8608543ae843903b60dc41a58143027e031c08d42158d5e1ab4351849d1856074420441db881a0854204828503b5085624e85b90285076e10a89550b5a076c5bc813e83b727ec1bb81db04a508565ca8213042a0de4745801307d9013e37a8e8f09962d0455482830682013a265cbfd0243241409088f489831aec6e6813708d3275c36c44058c3a17ca176c2ed129a10141928469111910164a6863f1ca61b6203cc079080911a6037867f0a8a0bd4697440585da24b20fac1f506820a0c60942f58de2307a176c94d064a229c16a89030d7a1d9203cc2ed064a2e7c03c42ed8d760aac47c832b0c32388474642ab984a24b2139c4cb16e90506037875d0a8630cc2a286bb019e038410581411ba617440878a1504fe2102044c2730111083636787708417150c5498c330d761db424e87c3002e0e420f9c6bb0a8619fc393878115a105863dd8896816706842e140ad8a8a30cc5a74089819e1274437847115e6285203cc6bb0a86047431f817d0e8619fc04486ad0de21bcc02f8017002a003442080cf1c1e38440c68d9280bf150c39386bb1b6623ec21c8597018e058409f402d816600b2017c6fd0a6e05f4066813d0286017c085802f010221bc10540418dfa0a24106402d8f8e0bb423488e7015a23c402084e9005a18244768603094a235c18188b50a6e009a016c02d11d201e446c8bb5112502b603c88d9015a235c168802d11d207cc47384c10db600b4474807911b20bd4010862d00820bc415542f580820bc417a84050c1223b4155c6b90555101601688e903e6239c260807911b202b43ed42f583e6239c01688e9098201e446c80ad11ae0b4417a86b915f223b217ac8dd11e61d1c0f988e713b600b447480ad11ae010417887251b920bd42788bbb11d90bd602082f111ba22d42a482f50a0213ec46d8347111e1cf20f9c0ad11ae00b4474804105e2237403c88d90d7604dc01088f30e8e1bbc5258acf0e4a372445a852d05ea2c9455688da826f1aec41040ad815a010417888dd0d7a140c15282811c5902b601688e900820bc446e807911b202dc6e084f31126239c47f82d3004223cc3a3800f0fa2143c45a84051cc900b601688931146139a016c02d120d016635583e90e46372432a402d805a01041788059015a2d7c35d86f10de604da056c04105e2016403c88d911260b4c403828f1a9e236c056869b0dfe1bf409bcdcd164902b602082f100b201e446c88dd11260b4c403828f1a9e236c016846d015a04dc0f982e6826f0104178805900f2236446e889305a6201c1478d4f11b600b44c681791a56117c29b859a815b0104178807911b2237444982d3100e0a3c357813715a2353c46d4059916a1edc016804105e2016446d82fd05ea23c446b88870d1e234202cc8b50f6e02b402c47b780821b0c35d88d7060623c2056c6f5015a23c202cc8b500b21f0446b4059805a0104178807911b20b4418188f10a821c8c29680590f6d1f0602082f10fc10bb603c888111b104de35082890516372c40540ad88d2239c02082f106061f8446b402d80f22364056802d1a52224a016c02d0bf61f02059c079015a2362016c02d00f2236453480ad85a6224a016c8dd0c7e23c43a4804105e219b41e2813711ae00b445a82fd11b609f4441858f0ee621346228627082e0bb472280b3015a1b12441c13711ae0f14336869d0d561ac4258857f047a241a09bc8dd0c7e1d2447183c50cda23c402088dd0c1223b41e586cb0ee621340eb8c450c3a04dc46b8d4f0606236c45a888307f3117c02983f8927f0b4457c493989ce158c42b836913310106020890788d2239a3e8c07911b20b4c46e87d10f6d23fe47388dd063e1af415588ed00f22364304884b85a62e42155c8dd0c7e212c03787228083010415548e58d860c7c31f85350de21c92470cb2717651f863f086c30ce63ada468c8f300f2236444984df05a6239436e44f788da04cc22b84f6904318fc44340418082235c41087c180f21f0446c47e18d6a1f4c3f048a380f20f5c46c488187ae224a414c4df17c51f4e36183ad01a2126a3e0c7e511251c2e1d5860b11a11a3e36188dd063e003c00886ef1b9214b4592861f0d1e1b0c363846d0d6e1f841d680d119951a3e46e831f0022003c29686ef00b223b41c48bbb11d10cfe43d85950b36159c19f40418f82228c479807911b20b4402088f10e161b5c1d586ef0d7617ec30188290cde1b341e580590d1e11bc670876c8e172204476404180f2236416887b70fa61f0445188f300f22364168826f11ba0eac020819d0522279c4ce884311c2143c5d5870b11b5238625e891508e21a3a020c7d3097a1f04020850f122a1ac407b40418f820eac3e988a311e601e446c82d111ba010405b8a0b13ea236c4ce870b868e1c2c44940418f821f4c25e80408f831f0447048a3914623c447188e50c1e2382472c5fb0c0618b403c88d9075620a402c87ed0a5a008422288e889ef19b427b48e380f22ba446c48a380f2236416886d7110223b403c88d905a209bc2fd860f11c2180c1e586cd15fa06743188b210521220603c8df911b121b6236866d10d921fe23684e309311fb627487ec90bb1b5c53485fb03f921563018a529097) (q (ReplayFast.packedGroup 6 0xd1c39d41f5861200b20f9c3091b6106663e4807483271d543af417b86d23072095ca81025505c6318863d0e460566191802c822f233c304811711a6056445b81550dad05660b888b90882056417d802c82e318243f2889082c30cdc2b841599632055445b863b0c12224459a84bd099e136427088cb1192230c367846d0d860d6443987d30b3e207c064881282ab0b544484117919e045c03f88b8825719cc73389d9103d04961698890811311b404441178c12044c45b8dc102d2314c73386730b0a2322089c89105aa2c6206dca491ba901a62618e1705061fdc1a0836f0dea04ac5548b4103ea049408b8155197a103420b8645186616a42a48113163601a448788b313120b543b340699b4601a406d8d2b1151045e37a8aa906de130c0cc85a702b21b52089c34105061bd45a0812503aa1fdc0fa888914fe1b3c2a7826905ca0de408b8d49011a044c1f081b50e2e08d20acc2831ca6275c2368e2a82ab29d413181b707b610dc1418341168207d418b8c0306f2055400a81168283138c50e412b862612b2090c21f043a1ed2056c1711129025e36486c7123d022627183b280bf0be43768d3303f20402024c17502f500ce019808900921c6c02f832911f206dc66385a9128e14d426d86bf0bae17ec69640498112251c019806f0d7e183c024408980661afc385806f0c06012458d8cc680931c840258ae9065223e2019c6bf0e3e19143258b4f08de022401984450d9a1fb44eb8603015900ce322864b169e11bc38f86bf128e183c019804911f20b4437440498d7e1c7c322864b169e11bc01984950112025c4a384790c9a013c38c863100de0bc415883130192034414e889b106a0b4c2d58e290d6e01243368c6f0255012644d82d3128e183c15685b5129e13b40908049070d0486337856105763b5c0e48b030a8e29dc39f40338d7e1c7c322864b169e11bc0448097128e183c326863100de0bc424780330b96171c090814105622b9414e889b0d6e0b4c09586c7129e0aec0e48e7082570ab44ac87eb025620b20a0c60f05c504864a38479009e048447c832f05a225141398be5129d04864a3860f047a226c4b38b82812f19143258b4f0d7e29ec25e89470c1e02b2044c1c70ba2127202fc94700de1aec0ad872109b6331c2d4805f0bba347c2fd808880bf01bc35d8721198e16a44a3815b09b6017c04b820f12b20084307894f1a5a2f9414d88f8812f251c30380899a5a06ec47c405f80de1aec3908491091a331c2d4894702b6175c02f8ad911f1017e2fd8b4880971c6c38c805f12a6012c35d8097097a022204bc3ab088624540e38b148097012c47c82ab128d012e38c87110e361aec1898121019203441f7829d113620d457885ab18d617ec1ca848f0756122c4a385c509c2233448987c50d921b3c4ac894f077e1664548815903a21f34025854703d20f6411f826b012e2e542258077082e1222095c6ed0255048635d8aed0376244c283860315b212f4056c6dd05a6226a02fc71b0d7625ec47c805f0c1221ac03ccbb90931017e4bd88f905621c4438d80c901a220d4016863d0c12226c35d86d705a6244c3448c7317c612f426f84cf092a298c4a783950dda1b3c6b18cba809f00b403c82ed009e0cac19288f9128e02b4274805f0e322d1c35d85430e16110c1298a6880bf02b431c84e9064a1aec2a1815b00be254c3f689f880bf02b431c815b0c6213a4192832b11f20c6449585430242125c1ca80b3102a287c02f4121864a0cac47c81a1015a18e40ad8631063224ac13886bb0a86047405b8d4d113630943d189f715f2182426784cd08da253a056c3250656301a044cb3517c61c2c4a9405f913630946bf877b12a6067420e404f85da01e4027894700be02240a0806911f9017e31f817d0e8622940f986ad0de21bcc06680c700be34f2044c9830d76150c056808911f902b655182d5114101a669588a0809f0bb42a1804f00d22d7c33f8ce30e4d01a61768069026e13a4056895315ea299a056c639026e150c3f680ac80d3013c176854300d2048447c859902c20eac222820b04a611a20b0c2ed009e31743ae802d12a61954304861f0c3a188c57489530d76244c46f84f10872064a090c069009e0bb4090840902c21aec2a18bb309820dc4278c6bb0a862ecc265c60913ae1b52260c90917762412250c259162102ce30480b282c310240b084a1162619dc4f944a1805a031c06686bb0eba195430f861d0c4610545548439112a19dc6244439850a02dc21c82d5115a22640e882f30bee184461544398db2137c4eb86d7115a17f45f244098756082c066854318662b3c0b0840900de1aec308860b0796213469b8ecb0cb510262a183ed888a0dde4eb8be284a70b546ae812383561a02090c2ed00d2150c1568121088a275c26586d882430bb40348acf04a60ab409181211bf226d2091c2ad09ca048c27b43719a5622b2091cce50245094e1568acf0942131c0108121127e2722034c2ed0d76150c0448068842b22cc0edc021115101a6176814112a61aec2a180cf17662eec4a7404f85da1aec6e6804f1136253c26781db042a01a41128912842b1aec6e6894f1136133c31c854517b501a60348b6d11f101a6034859883b71aec6e6894f11360e942a1877f16be19fc4438021042a142a027c3a50d7637342a181370982) (ReplayFast.packedGroup 6 0x1ed4341819d0ae607a43978a370dc505c600f80731159027e00f809f02032e7c450409f9136385c18f8895115a0c8c016834d00d2226435d801f0c121b54045cb61097a275c439846d05ca0bcc41c80b71c1901a61868068803f060c0458c610306007c459889b0ff6194200fc1830116226c18f84c3003d016e4d0837a803f060c045889b063e0c5c45686090d7a225c3288335013e143c29c853d0a6a0ba45898891114e2a843918171005a0d1430e861f1132007c0ce830905461b545c286a90d6a0a0425e85891142178409983bd1c6a2fc200fc2f90dda216444e8101101a2054408801f14761e5c1ce805b0e62088c33e842682032e2445087b50c2a1dcc6e3409f9136060c045831f0ca20cd46e08317115a182435e8859113a2ca4553872706561abc36f8b13113218c455a82a50546106c6d9843104ea00b40a48e5d1cb6229c448809f1712228400f86330f6a170c2e08615073e1a442d1838b03fe017c080851511521ee42ad84f8803f0be413a880d102a1e2451d87971a661ddc11c801f020633b412c8222865706740c1808b11360c7c35e8b290d5e0a8a184c1830116226c18f819d0541060e31f889a8117225404586b9115a18240c1829797fa1b5a0eec45f09d5060e44a889b01161ae445686090d76229c35084c3179a1fdc1918891113200b469a82f3136e2e1425f88a08117226c045818317fa2f343fb82970e420c24456864b0c8a38440ee883f17c60c4e25f877c83bb12f4189858912ce077445343138abe11cc417850d0b2a05dc08a430981160a5c39086311136060c1848323005a2ff43fb8899179a22442da8609034215bc59a84bd06260bcc24081d90c221e743d18a3b13ee1704195859d0d1610b42cd859102ee05fc1b58553146a37d4459856b095e1494397432b97fa18440ec86550c3a187c54b88b30dda1e9c19588731002229a189c4bd016e34d4189887f092e1a9c2388967075a2b4c1af42979136060c1848bfd0fee22645e6889101161abc356806f162622b43048bb9064600b418982f3136e0dac4d0845d0b35060e04582970e4201bc0c1429781160a5a194c589114d0a5e36b8a690db2183c30484bd114222b43258645004e384445385890abe11cc33683c50961060e55188ac8117226c174808b0e3e1914456860906121b5a045c53d112214e4589889b05d22a8401682ff0a6a34d4453850f195a22641388183011622a42c48e650fce287c14b819d03421544456408b97fa09c419488b30dda0cbc301860f01150cbe1958297033a068445685a90bae185c5c288a086572ff4367879d14762e1436a88a1097a21cc0f18c3b178a22b42a983350b520eec4178b6110710ca62b1862e830709c4149879d0f4a282473288a903062e3c4504183927222cc36b86ed14d217ec1f488730cda060c44b43178cfe0bd41744313816e34d429a84988613130c5fe42ed8d8206ec70942e98a5214e470842e38d862f9216fc1c50c162d4215dc19d1bd50ac6274891485571bc45898dad16b50a76623802c853711b423883c3078e2184340428d8d860a8c0e382a484e7229c44d88990d862cda135c4bd0b2902a6054828c847f1b840b6855709922e1a015c3090dfe05f42958111027e00ac03183ea840f190416f8b3e81a702a406941dd88de24520dbc017001a00541c7417b8e921be42b0817a828f16bc1c94121836e00b2045c8731141019e320868480471c5430881d9124a19e200cc4df0032051c25e84df099e241426c890309c223f400c8535088a2424304802300ce1b3c11f40238d7618e429a87210c622414011890f088a24243048cef072a0ef4756859f0b7e20345018d0280cf1aec29a8cef176618e423684b1148633dc2af8577083e1d2c52d865c80471aec29a8cef0d8e158c3a28a1d07ba164200cc4e111fa136448184cf120a137c47c8019121e1d2449c86f70df22ec42998b5a8033243426c8903099e241423684e111fa137c25e86e10032008c48486bf07561fb448a849b0a1e14dc2998c11176220f42d48a3b16360eec6a8862101a602a4534895d0d9e35ea011c019121a136448184cf120a11b425e80230dc23a9c534883d1af61b3c3124023899e241427088fd0c1209ac47c4019921a1b8447c84d91206133c482846d09c223f426f84bd05e2006447b8a111a9e14dc0be8445121218ec011866d13820f1425885650abe2d5409f813d00c6019c6c9813301022ec42d781dd0cce17d2011c90308da197c0118a3b0c4a1dac36788f48047167c304880d1046008a00cc2f10e5a243426c8903099e241423684e111fa137c25e808b12121afc1d587ed122a126c29b8533116e2ec418286fd005a006473f82070b9e16f4305408b85e2243437088f909b2240c267890508da138447e84df097a182431d808b060a22dc29b817d024227044398133031204f2090c17d0a6e0bc432f81210e5e2f142a9833506a6164c22d8bb10dfa01040178cbf106504864278853101e1f5c09086848117243431d84df099e241426c84e111fa182447c826b0b3e197c139884f10a6203c3eb80238f6a16fc34286830046022c6134273805a23e4131890d0dc21cb45e28335047e1b3c6c085b684d721cc11fcd7b0dad08f623689c10266062458687dd05d1087e1868136843b1c4c0ec861a841f159c375420b8df6))) (q (q (ReplayFast.packedGroup 6 0x413c811680472c64092802311aa22f4089820f116d008e08988b700d2234c45e8023109e281408f807f117231dc4678dc31121008e58c812500d222f446986e70882008c08b4331868e1bec3a4887b0e7a0cc42b38332829b1af45534069963201a4092c125117101a60a680691179053622e86bd0299117645d88bd088201fc45c8611022e114e189821c88830ed4448420f84f6083a219c72d13b9053608988b6825705340954311860a08fa15dc61104f61a24639893116620aea184c27b112d0aa606880c91655092618882a9037e0f0a121c249048604e2101c30904063912119c6ad092a2d2c20c8701086210cc18482030465079e2188435092900b60f3802c83ff07fc016402b805600b221cce7f0059086610c856e80970864025404f8432013a21bc2190a3d016610c80588387070c01641c1838200b2082c105005910be5f6802c81df03bc0164401880200b2071c0e3005903d607a802c884b1094016442d911600b2213c5d90059106e3c8802c882f25c4016440f90c600b2204ccd900590fbe4cd802c87db086476141f383e600b21f5c2191a2d04b6096802c86230c4401643dd9d6a00b21edce5700590f6610c8c4487a7264401643bf9cbe00b21cfce2700590426084802c873b086448d422b845600b21c9cde900590816102802c871730a401641af835e00b21c3cab500590d9665c802c86a728e40164345957e00b2199c9a50059036606c802c8663288c016432f843211f2196ca9f00590cae539802c80c7018c0164229845200b212fc25f005901b610c806c864f086432b43238c8e00b2190c2190ca90196032802c8407080c016431b865a00b2131c263005901ae10c806a842708641094233846600b2118c23100590c5e327802c846b08d4016431584320cc2187c21906650c26187802c836b06d401641a7834e00b20d6c1ad005906fe0df802c836706cc01642f9864200b2174c31500590b0e193802c84bb0c6c016425b8682361c56283070481094e36388aa845b2b0c016422783762b62107c749069a35841078bee844712fc6fb42018bce00b20f8c5371ad1079e0378a70830336245ea415d840200b209cc22d005901860f886d305a2131c26f84db09a212f4450889b114e275c44b86cf10e6018445881391132057456283411b02361c44880e701ca3a045b08521150e20e46ad88ad03ce18ec386884513ee1f546be818083cf0eb402980e501ce0a0c3678061116206d401881e7005a125c43a83f71a162ce417784af044e22ca09cc4df05a2225c4eb86cf00c222c426d88a1113621cc26888a703e21b4c26384bd0dce04e44488521175e20f442488431406287c4088253115a0b0c0c0819d1abd0606450889b005a07fc111826310e6167c367825d03d2072437185e9077a0f0431d86610302290c3e58b171d021e6c041825a84a7224423688a1051e36ac30b80b7021a1204111819d151203dc1e786b314fd04e616888970d9e018445886e7113621cc2368139005a0b0c45682531b550b0e32181a1193904e6236832103fe357416184a902f2018c3d6833502710b0e35082871b960e3424d422380a2014c41c8215850e12a20ffc6cf050a2d840e884a90696014c71341f185a2137c0f888b113ae225c367806083e30c0c17b82d109be226c4eb889711322244367815c839b1f243c683c1039a17aa0c1c1830059065600c8894830714dc0ca40e18296240a045c6bb063e120c5a5401183061af400f8061112e022c16180e10c9610bc008821503e21acc66e41f18bba099c0d881c51071038607082c300c2225c18f81830d7a007c70886450b52004410a826703e211b435b827f1072071457b41f180c2225c070808b058638443228011030616a435e801f063e0854133854903e209fc41c8c551bdd07c666e82c28117038418f81830d7a1ca404588ad0c8a2c02070c31f030607c4007808b115a038444c827d19b9038600f8061112e0854459841701c211147298be30796182c1e2884c81c3018444b833708e61af439486310816007c450860f08a60f4c1e5865b191e09fc41c80e1170a229a0f8c1830d7a007c29684fd03e222b47298be30445022e00788b303fe022a161c1f11159088e1e5865b191e09fc41c82df0201060e351818283ff007c44d822303fe018436784ca84471cb4304801f0556225c10a82230da90aae3088060844712f427b8e5283ff007c5518be317fa07fc72941f183e21824030889715d207fe0f1889483e3121400f41e3863e3704339814906c9060e0308183114e01bc45688970dde007c10a82ab00e622820c1c06f115a103c00f4171940228ec6df87310392149204fce5317c5018644d801f00c2394c5f186d50c1e182445083131159022e4508b9f003d018600f80610202226c00f8313190a36b41f64061913601a444c86bb003e22b404f88b30dda05c445080610306022c0e481d5166a2f5425e89d7103211b4740885117a1022e4d08b6108aa0b1416188950d6a0a1c41c8051075a2cd425e89d70116126c740802d006209720c1c873099501860b888a1113609a4029806103b218540f840619136027c0b888a100a609a403b8069113222cc376801f115a1aec59a84bd13ae078c155880d1046060c318863d005a0c8c09687290a5a15b44178839036a01820c1c65f0c12) (ReplayFast.packedGroup 6 0x154c2b28581013620f451d8733066a100a04dc3e9182204ac02086fd125d005e0fd84e109be31fc2938e7907d214dc0008535130e143c336846d001e02ac25e84b5002e024404d8349068625bc49782d301e1026e33684bd18fe11b404d84b481e319b4095883d0112245c36b82c10bf617c2048c00f015613844c383e918fe11b426f84bd01e20104608883d1092287c048826d0d4203ce079819504fa1f14497896f05a60eca079c2d509820a4a078c00f09c2261c3368c7f08da137c25e86af0d361bf4497812b1092287c524819513be1944265829f015f074c28c409b801e02ac1f4866d09c2256c4388c7f066a058c0408083012e024437e892f17020bf409582c1107a21242f887891476287c3c185fb1882292436b819501c603cc07881f9056d025e0b182bf015e03a2048c3e90cda31fc23684e105c6257403ec195008b1d444c1404186060bf40ca892f04fa0b8a00bc535130e1b8429b80010a4e39e428781fb0cb218a430e866710f60014230809101360e0419a8731109e2814608805d05e208c2007c4e109be12f43a4800f0ac6005c63f822f03f6010402285270a6639e2022c749013216544cc887b0cd61cfa020c6f70cca094a00bc4df001e158c36380170e92136425e84c902f61a6c35686ef0dee12c4013850f036e14cc29d89af01c224d400082d51da1009e2c8845b0832217a007c4bd090e259c007819505aa0104534802709190106007819505aa133c00b8937090e137c28785370a6a000476889b8801f259c24384df0e92133c25e800f069e010419f85351371003e267848709be1d2400785270a6614d46f080451371003e24386c312ce005c26f8749097a0cfc03e800f07560e9404b86f90ac211bc53d850d0012033c08a4097801e259c24380971425003e267800f137212f426f874912ce0cfc24386c3092a1ab4001854a812f133c00789b909be1d242438045800623ba020c4cf12ce121c1a6891f05a6000c55184a51369005e26f8749099e12f41a386fb10ae121c4b38153032a025c09788c1008a0104104833f0a4e005a097c4df099e1d2437d834710ae121c0a9819505aa07d40978a690cdd04be3a486fb068e215c4b3821f097a082c55189b50d7e29a4332854b0e160fb419f40978e921bec1a388570d421aa435a828905161cf40bd882b075a21dc24d85330afa00946f083f3079223ba022c21f13721d2444f88c103321a9c3378097039a011419789b505b604bc48a41cd82ba21ec1be41998e92082c125832f0661054e18386c302a636f40c7c0c901a220aa0a9c30705961b0c0c78b36802f14cc00b4003851e000c1ff815280070a3c001845902a504be0978daa80070a3c26784e109be000c0a9c20f0155000e30187030e5a1b8432f84cd05e209743208e690e0e073412c8257107a000c2d28a031476179461d8bc50782054c0cc44cd8d8612f46f2867301a218ac20a8413071e0f0c51084190d9e132c2bf84b088b30a3c1ff8a690d86133c27084bd05a6247c48b846d0fa620dc63a80c90ce62e6415382f1124606743f943ff832a1b0c00983ff14d20b4c21e8cd1166e13321ffc1850c06133c27084df039b379c00082ad0cbe1b840718641060a39a464c870704b2095c41e8a031476073461d8bc50fb21fe40a9845907fe1572266c185099e1384169886512222a0417e807504b9132e06480d1071e11b43618cf704f6096c154420f832a136426f84bd0e920384361820f08da1b1c11781fb09921f4c0bd86f714261a5c24d8533019238541c7420f94d2133c26f82d3041e247a264c7491271130605b80bb053a21fa256c19515f1123636c86d7099e18244da448b8c12183c4e38817130d122648e891f17e6225a243c4d910390bfe481891d05fe27d2242c0bd0176240a241c4cf123d12060ec8611149d11f60e9819a88d7272c55e866d078d11a631c815a88bb133c5d04441929e29ac4a643d5897a164a19dc0cf000101d6301811f107a28ec50186410ae2310432f8e690676073412c8074863717fc5bf42e988da13946d5403b80761442121c51d08d620142bd86d507aa121a0c1c26302b20e0a032c00107862dc201ac53704560ba40c18b71078603340328409092e012401a824285f30be400040ab88d222cc18d80ab121e0b4460b89c9088226c418d80ab121e0b4436b8a690db217ec1e5896b02422a72220c9b108ba22cc18d80ab121e0b441378481139e252c320847d052227d40ce80b70176000429b841d088111f618d80ab121e0b444f388430e1a29a436c850f08f912064d8845d063602ac48782d10a6a29a436c847d897a009c4b5445d88ba22ca234c31b015637e448742ff85fe013c000445d815634ac487429b935a184c0ec83cb0c2222bc58f829a863702ac48788b305aa0c6c220c96b0db10c6e4ac88b306362724055890f05aa24a45348312863702ac3a8890e853b14dc0004279863601bc2a1829c82ab05f4000412b85fa2aaa092c2fd13c900060008b18822f18fc0ad411389c620ba03fc27f1b21000603f8001119222f40aa88b70d86045c095407f8002232445e8155116e1b0c0dd889105a622e413c8aed0192034440f8681118613845604069863e1d0a011c46d13810006448800111762c6422082d3117a0dbc45c4001822622dc03488d30882008c03f88b91122)) (q (ReplayFast.packedGroup 6 0x202441e8a3b028a210c3b188490f061e246468d55017a05b434a8243024e04a411c803d003a00ea078c25d04c604e206dc6c309321f7412440d38d3610bc1318653045902d60a18000815f19041808b8a813719241fa40978b5606c454e408b8646070a044c0e508da0f841fe80b5091e20ba03ec4d90599013e36085db054e0e5405b8db8808b26d43cc89aa808314bc00040358656098c5ac813880571a9c35886ed02e1005e19b872b1b7e1ddc11c876b0cf6128c2f184f480272284007c4df18fe259c2368013009e261c00b850f0a4e14dc73c8001128e003c055802b032a0b5405d83031416304449788490dfa287c3d78293122e09b436780f08057004c26f8c7f002e149c73c802b0b521afc4a3804f130e12f40dd82270922176c00186128057013c4c3894718fe259c01580410cd900ae4a3800f0156137c63f80170a6e0004287804f130e259c236802b0d86124c0ca82d501760c0c01a8c1117a625ba015c02b128e003c05584df18fe005c29b80010026149c73c850f009e261c4b3846d097a011404d85311092287c06d819513be0aa40d480ae808b013c4c3894718fe010605187fd00060652015c94709be31fc00b8537009e259c23684bd0d4200ac0fd8141096e31f42b285810afe025c13d828307020df4187833280571abc350826d0d66013c4c38947001e02ac26f8c7f002e14dc00080130a4e39e4287896708da12f4020809b107a212450f80f2802f251c63f896700560654022896f05a6013c4c384df002e000c097402f8abe1f8c286402b808a25bc672801318fe137c0228967097a013c4c3896f021a02ac4a3802b011224bc3f88e7905a6005c137846d0cda01f4017822b0512134c4ae8982811309bc169846d03be022426085bb0d7e260a03ec3e909be31fc022896f128e259c1698017097a034c35f80759bee2ba2017cb7106161afc01783b90ffe031c24b402b85e20c0c17b8301000224bc0be802b0456102408487fe808b011408680aa808b01f40c289670d9e0ab40278987002631fc23684cf09be21c425e808b032a1b0c0228801092a1dc40008107125e0bf453e894704ba01d410e408b809e261c03e896718fe11b426f84bd05aa1d444c186bf0b56083424a84c1020e24bc50386d713ce17ec4218cdb0c622c7203ecc7f01161b0c35f807c821b003c4a3408b92ce1b3c0098c7f08da137c25e880110fe21dc24a8b4b16e2107c3ff85770002044c2d8855f03f639e45208153128d013e26f8c7f12ce12f400985350d762004027806f08da21dc43f808b06be02944af855f0956045c4a3408b8a6a1aec43f810d1b82251a027cc7f09b2013c13c40138026251a022c6c3019e21fa009c4bd18fe259c23684df0122260c299840d0816003c055808b130e01140ca86c3169621fc24a80cf072a004c0bd8643155e210c40881a9166e1c0418d812e82f731fc25e84df12ce01140ca85330d8621fc067846d169609740d68d6e8027000413f80130d86261c18282fd035a24bc1198202808b11b40488044811712f463f896708da137c04889830a6618fc35d808b0929024635f8198806b228426f85270a6639e42878035012224bc14180f192ba1eca048c8a1097a04ac4248a1f1492065413d89de806b228426f84bd0d5e2c34658850f0a4e14dc73c80010dfa24bc0958849143e29244ef8194802f003c05586a30d3631fc23684e1097a25bc00b81fb039a33dc63e8001161a126c03781070a1e261c49783b3107a04aa00bc00f01561a8c34d86ab18fe11b427084df097a00d400b8cf70b62050463e8b0d0936157c03781071ba6143c29b8987125e189c00080f1012100d64b7800f01561a8c63f846d09c2137c25e863f130e00d4000817b19ee05042bf8b0c806b1a6c23684bd0a6e2c3405b80cf032a09bc0ef892f006a3a1c269898283bf281c1d9879c839b31fc25e84df0a6e2c340678265032905ee27084df002e18fc4c3800f01561a6c63f846d097a2a8c4c1819902f6143c2938e790dfa189c04d892f107a022438a891682f712f426f8c7f08da1a6c270800f002e18fc5518983033204744c380ab0cda21dc743892f02a639e42af84b50aee2b940d8817b107a022410e891682f70494318885c82a7138426f80170c7e261c00780ab02a605ea0ccc533165d005e34d8c7f08da138426f84bd002e14cc24a83b10852260c2c884af0332261c045c08b0ea206520ccc4df18fe14cc25e859b10f613844c1840d0816003c381870103be2a944b74017801e02ac34d8c7f08da138426f84bd002e2c3440080b71d0e01bc4978987033200040be8b71019e16540ca855f05aa39e450386d70c4e1e742fd80890da2245a0ccc01709c2137c25e81991cf2157c04c82b48333047400780ab002e07ec2708c7f09be12f41f4815302f604bc0ca82d501a61afc60440d3825e11b443f887701a62f920bdc4e118fe07ec08e86e10cda11b425e86af0d361bf43108801125e04940bd81950aee0b54524895f0f3a1b5c2a98a3b0cea1cba0bdc87715ca06c457885ed0a31054e1f48c7f09c212f44248a1f02a61a6c37e8621100224bc2da8507149229b20a9c4e11092287c63f84df008204bc0ca82d5149202ec49789f506de245a097c6c30989005e0fd8c7f001e02ac27084df0a1e149c29a85371cf2261c00086e1002e) (ReplayFast.packedGroup 6 0xfee1f489ab071f1b0c3398a81071e276440d43df82fe1de212dc9530ca21dd44a942098682351c12d837d0d4608221c8c0d10a050d5e10c8356858f090413682c6871f06e40d4881a852b0ae4162428b87b20b12135c6d50a1e09aa144c247065d08ce13f8281071a0e3c13d86b50d521a8411941e584fe0a040f2881b154a31d2119c4bd1c0228820f2c6b503ca08cc169827b17bd08ce35a81e50db107f61728a8683df02f419741e5897a1f4c00741518d5e1a84625872481f70a2c144883281f30f2c12581fd064e0b7c12385b3083e0f1a06fc04d0dad021e13c82e10701006e4e3801b0796261c30b81ee8037271c1e589870c2e01340e481d303b2249c06f89b901f622c407c89af0d7e1b341d58b1f010e06ec0f283fb078624340a880b7003503ee0ec8927009a22c407c89af08b613a207cc84b1161037e4e3804d01be117427340df83b2249c45882d3078a021c633404d8bf61824301860f138e0f2c4c3848b11620f7c0e481d9124e123c486804d003626e427383c5010e1012060c69f08ea0eec1c840878d9a07944b9401b85a6133c00d404d891e2434458848b017603044d7829d0465006e06f8bb70f622d4c3d589f113c609bc4c389c701f60a5407c819d0036021c54e804d135e1da42338b7708463952247c60307be076449388b10c1e261c30489c7094a101628289ae87bf180c30489c7079617ec307898703df163c4dc88b1099e07bc5b6890c83df0f2c36081bb0286176c0fe895703d607bc13183df080a0c9a245c60f130e18244e38603079617ec245858f137222c424786c10376176c4ab8313124e07bc01083df049617ba247c90d05aa2b32245c60308bb22c422dc1d908b30f5c4934283850607542ba8d8088af1b0c6de44558d862a0474a43198d760d3418c8724885f1b0c19d829d1765036e19d82c3053a036a214c1a91ce503a63568249048e00540db80bd048612ec1768163169e09e4074441f817a090c0554411817a090c0a0437384820dca206c27b179d102663f89e08807092c18d41318a4e04c41698e1087ff055418e838287fb0b0415f808087ef05ec44d43f5924e0b4448643f38d820f2c3e243ef848209e419743ed8a0a22821f4c50511590596272816486c71a7434c85ee8047008c1b1870e87c31aec52b43b9928e183c44d83b3801e1b521d8c0bd0b290eb635d85408753018c00043a18aa60374433439f943e08c21c2c6310c8204842eb437384da0c6a1b3c3f707e2014c23141e788da079c400416588da008c387813302ca115c19f436382ca0cfa1afc05308be018c04e435d88b60ea41fd435b88be027218ac3c5026612c42bf8587027905d62ca809902ea020208ec11d06290d5e08e8548861f04742a6413f823a0c3a06ac11d01a901b608e806c80d704740354119823a046208ac11d0229035e08e80d6800304fc000413b8276000209ec13d00010b0e161800082eb05d400043518a7a00021a7c52b000105ce0b9800080c7018c00040cd819a0002065c0cb000105e60bc8000869b150c000431986320002185c30b00010c961928000863b0c7400040c7818e0002062c0c50001044608880008217042c000410f821e00021a3c72d0b310d0e3968366867f1cb42b643318e5a19c2055c73901550cbe39e80aa86371cec05542ed8e7e02aa172c56701550b863a480aa85bf199405542db8cd202aa165c35b01550b061a880aa857f0d3c05542b986ba02aa15ac56901550aa633580aa853f0d1c0554279869a02aa136c3570155094e3a380aa849719bc05542498df202aa123c6f70155090e36380aa84831b2405542398df602aa042c6e501090226143808880af18d402b4237860a334a119c6030915016634e805882af055c6644231859e2752117c385074102ce31e80b284231aa4108400988e20022116c6e10e6108ae18082b8844f1844513421f8d72283a107c4711575083631b841082731b0c09c40f1836603c203fc6c100fd082e1e582de84130dcc123407b860e01ea0e0c7530381080e35d888683e307d41f741df8d3a274a0e6c6c31695070e1e18ae4811716a404541098a5204220d7c30715350666068849e83171ab434441858d822bb20bec237031505c636782e482a709ec4db400f89c2003a0a2c5051135050e30b82ec819f1abc14686a30d5a1a6c35581c7019e0324068889b106a05ec57f81d116c205c428c819b1ae609341708e150426054c0a181af128e05144a9417b85a6244a0b8c6a30d5607445b082e11acd051644d800105e21bbc762895682871a8c34d86af08da138c073817113be2aec0a180d1106a024470a814482e31abc146869b0c721f4c0a98b0d19620a9c0f8852703662d3c37e831482a71abc14686a30d361aac0e380c9106a07445b085190336093417082130102014c1cf414389c611b407386af051a1a8c34d86ab13be2aec0e380d1106a07445b08519049a0b840a18363010214cc2b187370131051644d8c2505a623e44898b9915762bb4068828d126620d20a1c6ad0d362d3c27f8cb4827318ac47d412f91f211744a74129929e010c482404980920002093c5610155039e36780e70aca12d2086c27b08aa090416341098c7e1bcc5944107914e34ac48140f399861c1a05ec563015500f63578ba4807706e4150401d8dc2136428d8709108e)))) (q (q (q (ReplayFast.packedGroup 6 0x6fc4a340eb835a0a7409682411136039c00b89570c8603ac16a88f90d860cec0c5827b093a129c43f849903e20e540ce894f09d201244a38d050c1a04ec2e18d39101a347430082c881d706b414e812d01d602f4271817505720bb453482a881d7226c4a784cf01d507c612081f08463226c114c4d9044b2cd400b42238c3a009a096c01707ee2a8a02dc0bd048608e420f805b065d011e2918305046e1a3402340ef8a460172073c1ad034a1b0c0d9807507ee0664253818b04460324067841109c6039c206883501de051c21483e50259088e0cc84a704822bfc0fac0c9106907c60ea8294835b005c4a68dc31135069619c80748107090411c808304da0a2c17740478c860e640238c96821b0bf449540fd803e22c2075caf9002d020e11c837280eb2a8c00b405b84a20b2c0404017844a005a00ec34103ea0d14141887a802f005c4a9810d1159005e04181ad138e0074484805b1246005c45681a50461005e041892312a60074484826f035a271c370805b060601d41688e4b135613a4456823115d22f0c3ce89e7099e28043c48a3b108626d400b8c111276143c0fa85a710da0cd411e407580ea248a041c05b035a0074041895305c2001e01e8087000e098c543813f05ca08e41f7403d84f20b84120817710f6075454582c5007a0a1c1f780bd01d5020e4918075003a242416886d70b4e020a03ac01d00ea2422041c8ad182e12340df89aa80b7020c02d895301fa22b205fc24105c2055413c8381150e0b9419782ed016b1abc1238245136d016e02d892307ae22b202dc05b124602d445681f1053a007448482cf035a271c3708301017e20f44248a3b143e27d405b848d0db21b5c53484e308da003c2fd8ad50fd107c600e8909115a02d402d8923059e09bc0d689c7060226ac59681a593ce210c05fc01d121206b452a89c680b7248c00e890905a2248c45683d7115a02fc4a9829d02aa0b840b684e90b2a02f402d416d801e1b6205fc16d115902e6358858e810700740418908816b089405a895305f202e44d588ad017e248c086c01d12120b5407eca690dae1b646fb84cf021902fe456801d12120ab467280a7136a138c236866d15d237dc3628189062902e64a9815501f902d64a982f904be254c17c80b5032e248a05ac01d12120b440d689c712a605540f8893b044626ac14e80b5066a0bdc373827112da221453488ad014e26d4271886d0b2a1e742a98a07052202e43ab80bf0349088e4a980fd835a271c00e8201121102d619a81ad138e007448482f70dce09c417c827907fa248c03183a905a202d407e80b705b21ea414941f192a605540f88952835b254c00e81ad044618fa104c33517e212fa101c3c50cda1a7435083630ee6216c1ec8bf883cb187c30e8772800304441d48001131a08a417541ad915a00744848d2b035a007448481e50e3e1c7445682d5182e1b6436b89ab097a003c26785a7136a21fc23688730265079600e8909098622b45fe8c171356080c3d9414f89ce02f40a741bf878a10420d6c01d121208240d686f106e2045a0d6c1e513561aec0df8e0f0a7e1c84356801d121206b425e8495074a003c4564225803a088e1b88908837f088c37982250e4214b40df42258d7606fe4d584d1037d088e3798117041326ac0f2c1bf09b222b20dfc01d121206b636c808385aa22b200ec953003a271c18f8083021218fc0d680430b9a3aba0d6c953003a271c041831f0986248c4568109035a383c4728422835b254c00e89c7051e31a4041863f063e130c49188ad1b82372435681390845065e200857904bd020e45684df010606b2051c2f104ba0c1c1f5401d803a22b2022c23905da0b9c1978a770495007600e8197135500764a9801d008a248c1c7836d0146254c00e838f06da011449186d50006054a0cbc4d912a6011449186d50b4e37dc0b7c4bf02a5043643989b4821730e40858080808b254c022893b060e0fea022c2d3003a254c1eb82e1021a0bf4022825d036610140b6cc17135501161698a690c820fa40b68197008a2b2a086c3d707d205b40cb89ab085e26d202dc16f136900764a9805b060e24ec086827505a6007412e82f114d2047c0cb86d90dae20f44da800f09b228043c48a3b078a26ac00b841082db003c112410d92a6248c086800f09b2133c4d589b5000621ca086c92301071b5404180a38b4e054a041c9530b4e088a00ec95300b60c1c49d86e7063a0bc426f852102da291c2a983d7124600741f78279048e00f4176824f0bf2054a00ec953063a0c1c49d83d7124609ec37382f102da137c2908a470aa6097418886d5136a17ec254808304d2007421489ab0332206c41780e509ca028c68e405b92a6096c0df805b12760d040d6405b84b60f5c0df895312462684041805b05f6043412d84df000e09a40bc83110daa00742fd89ab085207920dfc25b09be1b64169892302a6169c36a410d84b604344a9405b84b6254c02d810d821a06b61eb8922821b09e4120810c80b7096c26f8953035a248c13d8401041224ec02d82fd0daa08fc2fd89b50952024c196405b880205cc0bc833300b506b622d81bf035a206c339842288b71014211c50513550a960bc808084bf0dec1be825f10f5096e12d83fb1245079620286730d86206c01881e50549101633986c305420a8c068827f1035) (ReplayFast.packedGroup 6 0x3d41c1829f07fa0704046809301e2188c01a403d802e00f431e80270156020c04280b500b2001407f83050142211c4048be1023a040444b84dd122d04061eb8100823b27fc08e8897123e247426f87991a19047630a89ff07ae22fc36a88a9097a1c3c15783c508da0ad40e68beb061d03fe02c8459116102ae0418085016a01641478005004e10f41eb80f280b309e40a9404784ea03fc15e403d816a02141258083000a094c4f986bd00862ca418f843500b2011c190831b01560b0423f8267004e047401e82e304fe285c20a411d869a2f840a540b5816a04660ca8224822705cc15240e982361b6205ac027002e015c0024085802e17fc07480b50b3e020c002863d022603b436a80a1060a148425e84df09a2136c72989d7107a212442188451546227442c88a10d86090c236878914061e0c40887d71026351425080b7029203240ce819f06b217841398897077a1b9c13a81cb0bd20adc159816b010a0b5c10d88548227001400b8083016a17fc41480f3863a2f84453833b0ce6396c15040ed905222c2074c9f3010602d418f82530d7a005c00285ff01d200f46c681e281d3094c4f98b29069a394c5c940b5802e001404c88291129028e69a88a71a960bfa038c01700e2226a04ccb9300c2375a047c4d10449021e5dd80168107226c03cc00509be089202bcaa300c21b5201ecdc90e460d5c3924005802e01e4170800513e6023c18f80b502b20c3404c805710f600f41b580a30bfa35ec4a1808280af00144f9807905c2015c08b808707022a1c13082e505da0cbc526824a810f01e4170800500ae02d429a89f3010e023c18f8d7b002e0ff40fb8af880af01e400289f3010e02d402b8016810f0b841f781fd010d015e047831f064a1214186809902b227cc170805700160e04543826105ca0bb4197824b1af617f452682f3025228f40704057811e0c7c17083fd00ae35ec05e811d15f1015e6bd8056816b007c002408f85c20f7c1fe808e81470aa4201408f93e60b841be817d05da0c6c2c08ad68107065436d405b950e0b94197404585c201140fe817480af121c57c40478e46372430e8320804f182400b400580f20b840028279007a021c54382e505da02d41f74005802e01e400282e1124e011c45882d300ae26e412180bd065e1a6c1248247004e2be202bc2d316ad011e00b8079000a249c17083fd0c12011c05e88b105a604ba023c609124e26e45da80fc8017090c0f7400984c6044a002c079002e001400480bf007a021c131804701050026002807905c2005c005805700b60c14041817710f62a1c21b80a305da196415482db0012090c19786ad0dbe28bc59a883d097a280c25883bd173900265c984bd060a0b842c4808f0296002455140a390f60c1417080bd0b02160c59a808f8c7618242c4814b0d8606fc2cf8003112e226413a86e70f9e03cc4218465102233f2041c0170c12001403c82e107020df412a8a87027e0b94176865900ce2094502826b0145016e07a81f080af0b8403d81f0808f0c1411c82e100f618ec304825504d22a1c02d82e505da0cbc32c824b00ce1efc0418057150a20943728905101e28147588d4500ba37cc0d18523045d002e31d860905c20554005825504c62a1c17282ed008a1964033837d104a0bc418e880f140a1f3c04781a111ed002e0aa8380801314cc098400583c208dc18280170c8603b403c83fd02fe0afc1608279053e0b8430483df027e002400284bd09ce138c0a58c6d008e2282004c01707be04fc0bf800b023204542058501001216540ee85968133349c47b40058486026421580050a1e112c38688450fae1a0c32c80e90155078603c83fd058209e41708017150e0ffc11181e083cf065436c40ed80f20ff416082bf04f20a7c00b82e1017a049c0f38119046e002e1ef813f0c12002c59a87e50905002e0bf8a87047a052c076875b047e396c1e684e908be014c00583ce847f259c41f423d96ce22a211bc07907fa0b841ef8279002e097411b82239af6088c256423780f20ff417083df04ba09e400b889504472ff455141f182362a8a0f3c07907fa0b8413c80bd02fe0b0454383ff03ce35ec0f8829d0db207de25e833d001d07c624386d883cf01e41fe82e1058209e400b81e187be0be454383ff0c12077e08d822b112905f61be837b02ee1e7a022c2e104720c2c19786a9008903fe16b82d903ee05f407f8802837f092c0ef82a903ae1e9a0bac15506160dfa005c59b013a07a430a853303c2002c036402798c613640138533135d009e25e8027001d04be36d811d897a0da4007411382aa0be41bf40eb8496091c16f831a81cf1b0c14e833b0931020e3df868b186901e600b80e7113604b412080790106298c3048c6d129a03ac44d894f099e2cd2041c12d0482039c0d68479010627cc29a86bb02b6086408980bd09c6107c11181e68227005c3048535113604bc0cc818b15fe04e40048834810706b403c812d0482039c00b808301d702f40898a67033209ec1468835023a09b45b04083835a01e409680e7168e23e413d828d023a020c69c82c680f304b444d80e7002e06b414e80eb14c6255c304817505aa23e4361833b031601e20bac29d045623e4361833b031604ee3a0849881d706b414e889b01ce005c07589f30632316c49588f90c1230940c68943025e)) (q (ReplayFast.packedGroup 6 0x1b5402580230d8611e40398003079a001401c86e1002e12f426d84e1041e00fc1828a2f00b2259c42c8e5b08da19b41398b37008e25bc13d8153033207641a48839028e066c28c821280b3210c408883d140600e400280170b3e340c1e883a28097009c36a802300060f34039800500721b8401380170c7a12f426d84e1032a259c0ef889d10b20684685874f060211b4336836f03b2376c34985a1145e22646b6883d108602dc3c4881101660e541cb839b0936125c350829d058a0cd402f4047802e001401c86e1145e21143eb80590c7a009c42188111cea20f451d87891402000c1e68acb066e09d42a987930eee257c081844d01ba342412c80468047000c01386d509c213544534003802e2cd4011804b00c200e425e803f060a12f4039804b00c2008c00186c3000a00e43708027002e18f4517883d1476019c00784cf0fca05bc48f846d026635442ce881280cf012c0308073004612f401f800308f2228430a816f112e019c139889903520c1c0a4845680cf216400b800500721b8451788450fae016431e80271086204473a883d14761e2450084bd15960cdc13a811d011a07e43c988a90206128c69f8047039e09643c58b2308a21d3201fc33b1666039a001c479051e00e40498225060a0bec00180ac8047012c0308017007e2cd426f89d7098e228401182af029100fe0258073000a00e43708027002e18f432f859f0106280c51d8d0317aa00fc64d8c3b178a0f0411d85590f96145c12c8be3193e137c18280f280c3012c039802700c225f4453806702de2482033c061114e001400b80270072021c3708083012608945018a3b05e20c1417d84bd090e340c61d8bc502aa24d446283bd0aa60cd413e84b306f20624447807a80c3001400b80270072021c0308dc31141018601c802700c20bc418282fb02aa019c36a861502aa12f426c8589113219b41e2827d00f60de41fc898c80f709a454382610aca328c0854067800a00e43708027002e18f432f859f010628ec5e2833506f209545f18067186a209423d8d9a80c3001401c86e1002e28bc59a883d097a13642c48a3b00c218540b7866d078a023444b8335066e2264183807b010a21ec2c381d7017212c2042c0050072005c3708a2f107a28ec59a84bd0c2a023419a809d06f2196454385651399018600280390dc2005c59a84d910b222742c484bd145e20f404288c5112d012e03980a5002e009c01c80ed00c2012c05a40ed91fa228416a822a816b00e401384e901da0c0405a40ed8c2a001401c86e1004e005c36b8a2f166a046c41e8843032a076430884bf1406204439a822701661a8435a8d37072a344424d4061804e005c36b8b3500c20652052c073002e2cd4052840912f902960028039004e005c36b8b350236065468582d510e60ca204ec017000a00e43708a2f107a28ec0138d5716d608b2043c70317c210cc0a54073804e01cc480889a80e701c4013801700e6226c0d680870daa12f400784cf129e11b415787d3154620d43d0817a810f11e401c8093044a0c1400784cf085e253a039c039004e005c44d8b3500323094115404b8072001400b8d0b023100e601c80270096240407e4059800a009c09f8016809701cc01cc0a5009600e40438059130e249c13d80fd045226bc1128199031613a426780e713721b3c254835902fe09a422f8053039a0274299806c814b00e401387e501f901660258039010e0c7c31f8059029604dc055405980720262025c039010e255c4a386bd00b2244c13d80fd045225340cc818b09d214d414681c3092a012c0d481d1074a11a419082190c461f7a02cc027055a00ee1fb86d68073021c01c803b12ae261c49380ed02dd00ee01c808700e2005c04780f104f61e5401d89d7172634740528480807705a40dc8dc10076137c5c98d1d10e60162078cdc1063e24743398cd1072220da01dc0110d9e225a01cc03907ae22c201cc0ff010e0c7c00280211b82023c01c89a7031e19cc01d882a8073370418f80f110f221c423684e50ce61f4c01c40f18d7a0c7c078819d05461aa4098413f8cc63652078c017027e03c45c984df113904fe336813187ae004207fc3d71135021e04380ff023104be18683ac8253009c5c240ff802e01cc0c680fc80e701cc00b4087810e046205ac1950da9026600b8dc301f9021e04380170ea203f2043c01701fe021c47e8987122e0264094408781fe02d400280870cee225208ec005002e16841064087800a005c04c808f010e04740948873137104a63a882aa823b249c48e8165123d03fe156802701eb046c36b40f1800a009c00b863d1bae0f9c3da825704b220344088a031476209c5ea8afb0566113c2aa40b591f2015e00b802700ad02ae4c3831f1b8219cc50b87fe81430c7c09b4093800a1b8400b8a2f1086204431e865f0b3e17f46af8e6d193216fc0d18259184d02363708bc10e62154c32c89cc810b00143708017145e20f451d859f1abe39b45e28277033e068c12c81928107005c2fe80050cbe18f44068823107a35141108b0a80f31dcc0f2858f049e0cc2011c00511421b0c45484e50cda008c1e288e080570f14015405981ca1ffa015ca3b14020cdc33d872b00560e8201ec24304920ad4197400580f2005c59a8083016a00f412e80051ca60e4c3618a81029100d60d9826304ba) (ReplayFast.packedGroup 6 0x25e00c8bfd02ba020636b86d90c1e004a02ac30100e22c2c36c884912ce25bc0098a1f04de136c149829d016e21fa020c01917fa037c090801917fa025c0b4807102ee03740d38263033e04fc3188055071a010418186d71616183c42488a1073e245a02ac17708d6105c3f783308083031c038819f02ee04fc096826302d2037417c8041021e04f40b9817900aa02040eb81ec812f01c403a819e80cf01fc1c640198032025c03341398c22066a04bc1bd00e2062c0ae8615012e06640d983c3037604e43108326837b1844038819a80070e1400140c199e2000a00dc0c100050016002801a83770fcc00140f981f2000a048c0910005022e0458002809f013c0014097812e000a0d7c1af000506e614d8002836b0ba4001407f80fe000a090c121000506c61898002835b321400141ab87a6000a016c02d000506a62138002834f109400141438286000a0d2c2b10005068e1a98002834336ac001419f885a000a0cdc21d000506661058002832f1df400141938872000a0c7c4ab0005048e0918002831b1e1c001418b90d2000a0c4c2f5000500ce019800280df01bc00141878e2a000a0c2c7ed000503de07b80028307107400141818776000a0bec713000505ee3c2800282ef184c0014175927a000a0b7c9ad000505ae283800282d30f2c0014167843e000a0b1c75900050576366800282b3110c00141578d96000a0a9c985000505460c280028293061c00141478892000a09fc3db000504de6738002826325cc001412d9ba6000a095c445000504a658d8002824b0814001411d94fa000a08cc861000504366ad8002821735dc0014105876e000a081c157000503fe66f800281e7333400140ed99ba000a073cc2f0005038e5b2800281bb2c7c00140db96fa000a069c00514d903461918002819f191400140cd8bb6000a065c1ab000503160de80028173071400140b58362000a059c5d3000502b61d78002814b0c5c00140a18c96000a04ec5d1000502662ea80028127175c001408f8b92000a046c5a90005021e0dd8002810b1b0400140838d72000a03bc3a7000501d61d5800280e7185c00140718d7e000a033c8f90006006435f804480af143c095829c808b000c30884528033011400c804b8006129400183cb0d7e184c58f81bb1b06074c0a4883905020a9a022c019112900a600186bf0492049c293846f0971009e3208305161500660018019094a003c36c86d505a62fea00cc0190a11005e14f8044800b16d4001c00300ae005a001c0270006019c0028903077e009c002804b01c100160028071002d001600b800300ce00a4002807501c62eb2033c12d004e000c03a811b04ba017c030c8a705a6247202fc6730d8638b420d82a30542052406882d318e9012e0028433002d00ee06680c71071009e0478016804b0be4350869b03e6042a00bc025002e229c0128017129a000c01d82f900ea009c16a82d3120624741c983dd018a032c34c883106b231fc36a403f88c2165a00bc017034a005c01d800305f2055401f80750096000c1a28201032a2f8c09484bf008d012e03a8017023500fe01d815500060be400b8075007e065c07e863f05aa243201fc05f07e9005e1188075000600ec01f81550586005c025822907260f7406280cb0d3220e41ac80668097000c161828f000a10f41698263072606cc1bc80c501960cd441c827f15021a7434c869f00c2093444c834300ee058c0b3804b065607ac02a861507c616245f1404b800a005c0e4818103a500fe1a8804a807700fc01280750076240c16a88a6807700fc012803b114d0186350800304ba034a01dc025007e01cc4d7803b1d9201d400286e1002e000c169891d003a24d40928b35107a12f40078061090d01ce01d8003004a00fc0ac863f0986009c14b80e0807f00ec01f80990a4601cc114800304c60014370825d002e182431d8ab30e0a1b54454883d097a28ec03d833506f221ec0bf808311320cdc44b83090951020e0f9836480f71b845e28615011901ce00b822900cf2e244504061918a05ba025c63f02a20e1a01fc0990076009401f404791420b5447e403f8a46001437080170c1218ec36b87050daa046c41e84bd0812231c2c4403b804a06b2014c8950d860974082841b029100960028029113600942748003002e182401d86e10c7600fc023804b0dae28bc59a83f7107a210c267819504f620444a786c303660a9c46280cf0575012e08680db190623da023c003008e23e201dc0170c1200a40018957007e23e41df803a807f2d1c014c00304c6009400280170c1200fc31d804b0052038c08c807505aa216444c82f704e2336c41e88450f1228ec3eb8c410eee08243b7865f0c2a242c4db404b80060074014c0750052046a01fc0170006009407e803f0ea2012a01fc0a1007d017e31f8182804b009407e80170c120eca02cc0c7019a20ea025c90d02b218fc29a83e118b21c9a012c025077200a600181b30d86005c12e8393054603441198b34804b001400b863b0dc2000c03a811b0232309416a8263003a226417b827119b62cd441e84bd12ce1e2423688c503b22c3c02586a1050a20e40da802903d2009424d404b83b22c3c0018005095226dc1c583351072051c57781a71c61011e3618364807f097422a8392807334ec2544023810205741754003804e))) (q (q (ReplayFast.packedGroup 6 0x1b62015c023003e18fc0d58c17000605dc0418169123a240c05186d90f3a121c03c802b10f9008e31f806f01060d441928724800b18fc016400180060094000800500462534014808502ee05a404380cd08620fdc535894f006a2d3c0f2843a806b000c4a6824b049211cc03f80090875008e014808502ee05a404380cd08620b8401a80f91a76018c19340058046000c4d78005009a2e12011c001005218c400186e10046011448e85230e0a210c60a8763122e00c424440458092015429182d3010a021c0b48177019a01141788c1507da0214043816902ee03341ca8029006222a42c484671915015600180608093000c042808702d205dc06680490db213541f6802900621622024c087051e253407081af008a24d412e8375023e07ac41e81c9140236fa011c001010a021c0b48177019a006c01189128067306c4a64023800605144a6401b863a0112000c01b009e00040118025023600cc001805c80670c0c0198e3f00920c0c71f89e7108603ba024c9e71086148c06183030ec233a41ca8631035100ce0bb800302d21b5c307897d1a6a1ebc5e1879d1402053c210401b8036008e1fa800300a9006e02780010036046c02486e11c960b3426a89168037013c00080250236000c00d80271092287c019840700462472019c0031a69006e370801b1c96008e03e88968037000c69a86e102ee05a448e8023114e2f0c3d7840f090e1e7400d8a3b0065018e1fe80ea80ab26bc5c780048003000408d80030092102436c4049800605b445340018002015200bc003088100261258169017a0f1400d835480030094000801900920f340bb800305c2001400b811b0012079c03380631239019e09a86d9097a0ec42c44063800605a449a88a70db2047c243883d1402053a004c2e104c600241af83fc8003000402ac8f9177a000c59e894c8003000c0128155023600040f3805500b9000608d8003000201765ff891c80ab05dc01182d1079a0014370820106021b643208c170b121c1c44c802b1079008e168800302d226bc49a88a70dc20cdc05389a70cda0f1442d4001804a0f3418580010046015402e82d10062162436c405d80aa009418583cd0002008c018811b14d6241202ac02506160f34000802302ee0014370804f05a209bc36c8207033a058c06d82030b11013e08d81e6806705a427387e8804705dc0018169135e240c370830105a2008c31886d90e0e12f441e8a3b114e121c157801b0fd1008e13782d10dc205dc00182070db206740b180db04061082000c1550006008c13180a501a20014000819301b2217a000c30b069e0002012c02507ee00ca012c02500820094042800302d205dc0d78087005203343188e53072a011418e804f123a249c6628513112d013e0bb808502d2021c0668045063a0bc401480031ca618c402a85210db21c3403088430ec6013c13f8281071a06640804055800a1ef44584045810a038c079811d0502042c1c6401984960aa400c4041863e020c0bb80ed1b8203cc043828102160e340a94033800638ba014c085010e05aa012c0031ca603a2011c2f90242098c014823500c60092000c111000205e40b9898d004500c60b4861500f100a6090816a802701bc009401983ae05d2009c0a1019e2962001c003002601bc0dc4013800601c400980451135004e00c800305aa184401481d9030e05dc057816f0372046431381c70026027436c84bd10e9004e308807102d2062c04c8013078d00a603880448027022409640038082092c0388169000601bc009853514c60e240ad80a1019e00c41478033025e0c94547812700520cbc3fa815f021d00c60378a630712092c0b4803100d200ca018c06f14c6056c1c480e7024e00a419787f505ba057c05888f9022a0c92009c0b71816092c009806f00e205a40bb80dd010e05ac0a980cf025a11bc64780668027092c01880b7002500c60ae808702ba062c03a80e708de1db40c68031032203ec054404b84a600b2001c00300a90106020804b0a6a025c034805d016a02e41e181f50066040a02ec0410096025c03489130082012c04b805d003d01a6037806880bb0b4c049816902ee054c06e805d14f2251a04bc093003e003c07440938a6a01c40c5818509d205ec040c0cf0831012e05b80410096021c08d80810126225c4508be71129024e6958b7501a502060b2808103b6225a040c087010234ac47a4081804234ac482404b816e057404088a10096183c08d86dc810301040ae80b7010234ac009408182a601c40bb81690126033c096852d01ba01bc02e83470e4a00ce019891280bb0c7c6e086730719004e08d8b7511f9000e381801917fa010409980c7012e000c44b8913060206740098299146202ec00b401393ce210c0b4817701ba032c1e18081034a143c02e829c800706745fe8b630602279c421816900e205dc06e80cb00060f0c38686d70db2143c30781a5002504ce0908096821f02c408a40c780322ff436c80b7897a275c4b0846d026606d2020c01900822ef40b480711136244c4ab826f016e0e740bb80dd015e06740e380cb088e0f0c287813a816f226c0908bbd015f05740b6405580320a3c1fa80de808300645fe80df008200645fe8097033a01540638897017602ba02ac0c7112e190405786d900aa02dc26781b5123d031e370826f040d) (ReplayFast.packedGroup 6 0xc0348987001e2b02003c00d0012000c00380248013000400486e1000a004413d81a3000607ec0128027097a259c005883d002e3772004c01100120012008c003002a004400080030026001c5f1401380060402008c0110002001400989270006245c3018b8501e1004600086030026000c00880fd001e2e0a008c013000a008400c801d01da000430180050d522334008401d8002180c46688b080330004002800303f6261c4bf80ed015613bc10840138006004c00ac96f17ed004e0008603000a06bc00981610fca2262009c001000a000c12e8a6917c6017c00540058002180c001800d000a1b54003c00103f6259c208800a800b000430180030bbe0004301802d001a000c002800700260ecc07e40138002180c0fd86e1004e20f436b8a3b0236011c16a8c3b182a1b3c2a98141114d001e00180070002180c00940078002055401186030006138c14e80150002197c37086410602001c585844b107a164c00bca3b18790016000860300060014009c6d50017003c20488a6800b0004005800d000a00b4001801500020034271846d012201c400181fb0dc2009400780130d9e00746ee8a431132154c2af80e518763844427808b140a10fc02b887e80170034016800105f2001400182630016005c00ac987002a22c200bc00104c6055400180d9114e25f400ac2d5042d002e00081fb00e2138c236829d012221dc00581250832157c0a08ddd0d4600ba009c001001e228430380f4801b000c4b08024801701c403240078c820c0464c4003800601bc00380230c7e00d40058013063e04240218189031e003406a80f2802700040018007003e002c30183b50065002e001863f006a01bc041818509d214d40408116800f00ac000800306ee06b4039807502561394296853f036e0d9a001c001000622c400383b5135d001e00d80031162243416a80de8007005400380030002005c170814b17c612f42c484d9017a0da41fe803d00161aac12381431c21000e00380150002000c0098019005200dc5f18589035e00c444c8161112d00de042839303461acc140818101a900a61da80008033000403080310051001e00b801905c2000c0098007023500ce3fe89028033000400a801900532f8c2c484208033005c0018013023601cc00c8077015a2b8c25482691a7605fc090808f0166012200cc00300520c0c1828019009d00a600080730006005c00a86e1005200cc30180d718222f8c41e819514761ff4574807b1876225c19a85530d9e20bc5b08839021a0524062805106ba098c0358036806738740004029800200540018523114e099448140158036000401483c9002e000c01c8033002e14cc17084e9030a01d40018073024604c41f8805300a215f41fe83c305da068421f80150c3a04a201cc001002e00a41e480030dc2197c019850f005a0c0c384883d14762f1419a8001108a1f5c274807500e60fc4225858d0b16180c3438380806713a403881a502b21ac423880328053005c2748185000611b40da8091007600e43e98028807304ac28781b500e200e4016403b89d211b4048818505c2104405e824306d206dc1fe8288807300043708303182220f451d8bc5066a180c3fe8a691c22046c04681710067060421f401b810e0214091801b0d4a1aac3598b31054d005e000801706ed00c613d8073010e00e200bc0170057027c0004017802e139423687d3036a00a606480c10037021c07b4017802e00ac083401980e6098c09081ff021a34ec10a8832802f005c001800109ca06d4095807500e6006421f80ff00a2052421a8463013500660388171105e0d2c13c88eb067d000e0018009063a021400d4003803200a4486800111620b543018c67053a000c091805880530064016801700520c0401881350002055405f86e10c06190432f8c991616112c41e8a3b0e5e1b542a983d48063004c16a88a7053a000c091803a805300a400b402d800206545f1402b9c76000200dc073010e006c07186b3019900660008e3b003100a617c807304c604840f58d3b03aa26840898344803300640148085063a2464628811d190d00a6083801982460064012cbe30001006626f80188007048c03a8071000500664eb803b0369005e08d801394d20002001c183093a03141e140018006000413d80850c22076409c815102ae30aa004c27b010a0c7404382a28007000c004894d17ba23e2004c00903620002004c0010c22065c0be81d902ee268408c8094800300940008009008201bc04181690356021c01481530142033c00b824b14c600640098213005600b41c68199001a14a4093832f13de0d8401f402d80de020c647818e8057021c0b4827f08f9004e041827d029a14a40094017800200240018041129a10ec0008003001201044a680290062253c1fb8a6a80130094015802d00122ef447c4009800600cc0048016805b0094000802b005900d6037808301421e3a016c0230096298c125806f0106000c0b481770032059c43d802d008a0b041fe8a87009200d409b80cf151e14a40938149082611dc67a818c80930604036805306b50116531824b00de020c19780eb024e2a3a004c2af001100b6531806f061a0a7c02d837e80570094000802b005a23e201ac0cb020900b6001891305a225343818c1701f900ae01280010236007c015800318fe)) (q (ReplayFast.packedGroup 1 0xeca003c3b51299001600080030c061ff447c4003800e003407e80090002001c00280110006051c4c389af0c0a135c36a40098002001c00680fd000a) (ReplayFast.packedGroup 0 0x30002226c00380010006226c00286030036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451413 : (runProg 6 (evenMask 217) (s2451413,get4 s2451413 0) p2451413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h59 h60 h64 h76 h84 h92 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2451413 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1051,(R u37 Z1879 37),Z2650⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3925,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1271 121),(R Z2140 u58 58),(R u56 Z2878 56)⟩,⟨⟨Z605,Z4024,Z605,Z605⟩,Z1518,(R u101 Z2311 101),Z3155⟩,⟨⟨(R Z806 u76 76),Z4107,(R Z806 u76 76),(R Z806 u76 76)⟩,(R Z1657 u92 92),Z2465,Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1094,(R u37 Z1909 37),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z389 1),(R Z3948 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1335 u92 92),Z2170,(R u121 Z2934 121)⟩,⟨⟨Z663,Z4043,Z663,Z663⟩,Z1540,Z2345,Z3205⟩,⟨⟨Z882,Z4129,Z882,Z882⟩,Z1734,(R u57 Z2493 57),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),(R u37 (R u7 Z1974 7) 37),(R u56 Z2768 56)⟩,⟨⟨Z456,Z3967,Z456,Z456⟩,Z1384,(R u60 Z2226 60),(R u121 Z2981 121)⟩,⟨⟨Z703,Z4064,Z703,Z703⟩,Z1580,Z2373,Z3262⟩,⟨⟨Z908,Z4151,Z908,Z908⟩,Z1787,(R Z2563 u58 58),Z3633⟩⟩,⟨⟨⟨Z285,Z3902,Z285,Z285⟩,(R u84 Z1213 84),(R Z2060 u120 120),(R u56 Z2813 56)⟩,⟨⟨Z519,Z4005,Z519,Z519⟩,Z1477,(R u60 Z2243 60),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z746 71),Z4084,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1600,Z2411,Z3333⟩,⟨Z969,Z1849,Z2594,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1060,(R u101 Z1890 101),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u7 Z343 7),Z3929,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1279 121),Z2145,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z626,Z4028,Z626,Z626⟩,Z1528,(R u101 Z2320 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z817 1),Z4113,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1677 1) 37),Z2473,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1112,(R u101 Z1932 101),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z421 65),(R Z3952 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1339,(R Z2194 u59 59),(R u121 Z2938 121)⟩,⟨⟨Z678,Z4049,Z678,Z678⟩,Z1544,Z2358,Z3209⟩,⟨⟨(R u84 Z892 84),Z4133,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1751,(R u121 Z2519 121),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),(R u101 (R u71 Z2000 71) 101),Z2788⟩,⟨⟨Z476,Z3971,Z476,Z476⟩,(R Z1391 u92 92),Z2230,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z716 7),(R Z4068 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1584,Z2377,Z3300⟩,⟨⟨Z917,Z4157,Z917,Z917⟩,Z1814,Z2577,Z3645⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3908,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1225 84),(R u57 Z2074 57),Z2847⟩,⟨⟨(R Z540 u76 76),Z4009,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1496,Z2260,(R u57 Z3116 57)⟩,⟨⟨Z758,Z4089,Z758,Z758⟩,Z1634,Z2420,Z3352⟩,⟨(R (R u84 Z1017 84) u92 92),Z1856,(R Z2618 u59 59),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1072 u69 69),(R u101 Z1896 101),Z2676⟩,⟨⟨(R u71 Z364 71),(R Z3939 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1310 u58 58),Z2161,(R u57 Z2926 57)⟩,⟨⟨Z635,Z4034,Z635,Z635⟩,Z1532,Z2330,Z3188⟩,⟨⟨(R u65 Z845 65),Z4117,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2482,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1126,(R u101 Z1937 101),Z2753⟩,⟨⟨(R u65 Z430 65),(R Z3958 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1344,Z2217,(R u121 Z2942 121)⟩,⟨⟨Z686,Z4054,Z686,Z686⟩,Z1550,Z2365,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z899,Z4139,Z899,Z899⟩,Z1755,(R u121 Z2532 121),Z3578⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3883,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1175 71),(R u56 Z2027 56),Z2799⟩,⟨⟨Z486,Z3975,Z486,Z486⟩,(R u60 Z1398 60),(R u60 Z2235 60),(R Z3050 u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z4072 u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1589,Z2381,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u84 Z945 84),Z1820,Z2586,Z3665⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3915,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1242 57),(R u121 Z2100 121),(R Z2856 u120 120)⟩,⟨⟨Z562,Z4015,Z562,Z562⟩,Z1500,(R u37 Z2281 37),(R u121 Z3136 121)⟩,⟨⟨(R Z779 u32 32),Z4093,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1642,Z2435,Z3385⟩,⟨(R (R u84 Z1021 84) u92 92),Z1865,Z2642,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z369 71),(R Z3944 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1314 u58 58),Z2166,(R u121 Z2930 121)⟩,⟨⟨(R Z649 u69 69),Z4039,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1536,Z2340,Z3199⟩,⟨⟨(R u65 Z856 65),Z4121,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1726,Z2486,Z3545⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,(R u7 Z1145 7),(R u101 Z1941 101),Z2758⟩,⟨⟨Z443,Z3963,Z443,Z443⟩,(R Z1364 u59 59),Z2221,(R u121 Z2977 121)⟩,⟨⟨Z699,Z4058,Z699,Z699⟩,Z1568,Z2369,Z3258⟩,⟨⟨(R u84 Z904 84),Z4145,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1761,Z2553,Z3596⟩⟩,⟨⟨⟨Z264,(R Z3895 u76 76),Z264,Z264⟩,(R u56 Z1198 56),Z2033,Z2806⟩,⟨⟨(R Z490 u76 76),Z4000,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1470,(R u60 Z2239 60),(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z739 71),(R Z4078 u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1594,Z2392,Z3322⟩,⟨(R u84 Z952 84),Z1839,Z2590,Z3691⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3921,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),Z2117,(R u56 Z2865 56)⟩,⟨⟨Z569,(R Z4019 u32 32),Z569,Z569⟩,Z1508,Z2299,(R u121 Z3143 121)⟩,⟨⟨Z798,Z4103,Z798,Z798⟩,(R Z1653 u92 92),(R Z2460 u64 64),Z3432⟩,⟨Z1028,Z1869,Z2646,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1054,(R u37 Z1880 37),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z334,Z3926,Z334,Z334⟩,(R u121 Z1274 121),(R Z2141 u58 58),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z609,Z4025,Z609,Z609⟩,Z1519,(R u101 Z2313 101),Z3158⟩,⟨⟨(R Z809 u76 76),Z4108,(R Z809 u76 76),(R Z809 u76 76)⟩,(R Z1658 u92 92),Z2468,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1102,(R u37 Z1910 37),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z398 1),(R Z3949 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1336 u92 92),Z2177,(R u121 Z2935 121)⟩,⟨⟨Z664,Z4044,Z664,Z664⟩,Z1541,Z2348,Z3206⟩,⟨⟨Z883,Z4130,Z883,Z883⟩,Z1735,(R u57 Z2497 57),Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1988 71) 101),Z2771⟩,⟨⟨Z459,Z3968,Z459,Z459⟩,(R Z1388 u92 92),Z2227,(R u121 Z2982 121)⟩,⟨⟨Z704,(R Z4065 u32 32),Z704,Z704⟩,Z1581,Z2374,Z3263⟩,⟨⟨Z909,Z4152,Z909,Z909⟩,Z1788,(R Z2567 u58 58),Z3635⟩⟩,⟨⟨⟨Z287,Z3904,Z287,Z287⟩,(R u84 Z1219 84),(R Z2061 u120 120),(R u56 Z2815 56)⟩,⟨⟨Z531,Z4006,Z531,Z531⟩,Z1487,Z2250,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z748 71),Z4086,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1603,Z2414,Z3337⟩,⟨(R u84 Z997 84),Z1852,Z2601,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1064,(R u101 Z1891 101),(R u56 Z2659 56)⟩,⟨⟨(R u7 Z344 7),Z3930,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1280 121),Z2152,(R u57 Z2923 57)⟩,⟨⟨Z628,Z4029,Z628,Z628⟩,Z1529,(R u101 Z2322 101),(R Z3183 u58 58)⟩,⟨⟨(R u1 Z823 1),Z4114,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1678 1) 37),Z2475,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1121,(R u101 Z1933 101),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z422 65),(R Z3953 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1340 u92 92),(R Z2195 u59 59),(R u121 Z2939 121)⟩,⟨⟨Z680,(R Z4050 u32 32),Z680,Z680⟩,Z1545,Z2359,Z3210⟩,⟨⟨(R u84 Z894 84),Z4134,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1752,(R u121 Z2523 121),Z3574⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,(R u71 Z1171 71),Z2011,Z2796⟩,⟨⟨Z483,Z3972,Z483,Z483⟩,(R Z1392 u92 92),(R u60 Z2231 60),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z719 7),(R Z4069 u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1585,Z2378,Z3306⟩,⟨⟨Z935,Z4160,Z935,Z935⟩,Z1817,Z2579,Z3651⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z3910 u32 32),(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1232 u120 120),(R u57 Z2076 57),Z2850⟩,⟨⟨(R Z541 u76 76),Z4010,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1497,(R (R Z2273 u76 76) u124 124),(R u57 Z3117 57)⟩,⟨⟨Z762,Z4090,Z762,Z762⟩,Z1635,Z2430,Z3380⟩,⟨(R (R u84 Z1018 84) u92 92),Z1857,(R Z2619 u59 59),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1073 u69 69),(R u101 Z1898 101),(R u84 Z2677 84)⟩,⟨⟨(R u71 Z365 71),(R Z3941 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1311 u58 58),Z2162,(R u57 Z2927 57)⟩,⟨⟨Z644,(R Z4035 u32 32),Z644,Z644⟩,Z1533,Z2335,Z3192⟩,⟨⟨(R u65 Z847 65),Z4118,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2483,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1127,(R u101 Z1938 101),(R u56 Z2754 56)⟩,⟨⟨(R u65 Z431 65),(R Z3959 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1346,Z2218,(R u121 Z2943 121)⟩,⟨⟨Z689,Z4055,Z689,Z689⟩,Z1551,Z2366,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u84 Z901 84),Z4140,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1756,Z2537,Z3579⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3884,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1177,(R u56 Z2028 56),(R Z2800 u120 120)⟩,⟨⟨(R Z487 u76 76),Z3978,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u60 Z1404 60),Z2236,(R u60 Z3072 60)⟩,⟨⟨(R u7 Z725 7),(R Z4073 u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1590,Z2382,Z3317⟩,⟨(R u84 Z947 84),Z1829,Z2587,Z3670⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3916,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R Z2857 u120 120)⟩,⟨⟨Z565,Z4016,Z565,Z565⟩,Z1505,(R u37 Z2285 37),(R u121 Z3137 121)⟩,⟨⟨Z787,Z4094,Z787,Z787⟩,Z1646,Z2440,Z3386⟩,⟨(R (R u84 Z1022 84) u92 92),Z1866,Z2643,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1077,Z1905,Z2722⟩,⟨⟨(R u71 Z370 71),(R (R Z3945 u32 32) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1319,Z2167,(R u121 Z2931 121)⟩,⟨⟨(R Z651 u69 69),Z4040,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1537,Z2341,Z3200⟩,⟨⟨Z859,Z4122,Z859,Z859⟩,Z1728,Z2487,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1962 7) 37),(R u56 Z2764 56)⟩,⟨⟨Z452,Z3964,Z452,Z452⟩,(R Z1365 u59 59),Z2222,(R u121 Z2978 121)⟩,⟨⟨Z700,Z4059,Z700,Z700⟩,Z1569,Z2370,Z3259⟩,⟨⟨(R u84 Z905 84),Z4146,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1763,Z2554,Z3613⟩⟩,⟨⟨⟨Z267,(R Z3896 u76 76),Z267,Z267⟩,(R (R Z1203 u20 20) u32 32),Z2048,(R u56 Z2807 56)⟩,⟨⟨(R Z492 u76 76),Z4001,(R Z492 u76 76),(R Z492 u76 76)⟩,Z1472,(R u60 Z2240 60),(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188)⟩,⟨⟨(R u71 Z740 71),Z4079,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1595,Z2394,Z3325⟩,⟨Z954,Z1842,Z2591,Z3696⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3922,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1265 121),Z2128,(R u56 Z2866 56)⟩,⟨⟨Z570,Z4021,Z570,Z570⟩,Z1509,(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨⟨Z799,Z4104,Z799,Z799⟩,(R Z1654 u92 92),(R Z2461 u64 64),Z3433⟩,⟨Z1032,Z1870,Z2647,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1056,(R u37 (R Z1888 u5 5) 37),(R u56 Z2653 56)⟩,⟨⟨(R u7 Z338 7),Z3927,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1276 121),(R Z2142 u58 58),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4026,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1520,(R u101 Z2316 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z811,Z4109,Z811,Z811⟩,(R u37 (R u1 Z1666 1) 37),Z2470,Z3469⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1103,(R u37 Z1913 37),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z415 65),(R Z3950 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1337 u92 92),(R Z2191 u59 59),(R u121 Z2936 121)⟩,⟨⟨Z668,Z4045,Z668,Z668⟩,Z1542,Z2349,Z3207⟩,⟨⟨(R Z887 u20 20),Z4131,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1749,(R u57 Z2503 57),Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),(R u101 (R u71 Z1997 71) 101),Z2784⟩,⟨⟨Z472,Z3969,Z472,Z472⟩,(R Z1389 u92 92),Z2228,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z713 7),(R Z4066 u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1582,Z2375,Z3293⟩,⟨⟨Z910,Z4153,Z910,Z910⟩,Z1799,Z2570,Z3642⟩⟩,⟨⟨⟨Z290,Z3905,Z290,Z290⟩,(R u84 Z1220 84),Z2064,Z2843⟩,⟨⟨Z535,Z4007,Z535,Z535⟩,Z1494,Z2251,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z749 71),Z4087,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1604,Z2415,Z3339⟩,⟨(R u84 Z999 84),Z1854,(R Z2615 u59 59),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1067,(R u101 Z1892 101),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z362 71),Z3936,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1282,Z2154,(R u57 Z2924 57)⟩,⟨⟨Z631,Z4032,Z631,Z631⟩,Z1530,Z2325,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z840 65),Z4115,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2476,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1123,(R u101 Z1934 101),(R u101 Z2746 101)⟩,⟨⟨(R u65 Z424 65),(R Z3954 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1341,Z2205,(R u121 Z2940 121)⟩,⟨⟨Z681,Z4052,Z681,Z681⟩,Z1546,Z2361,Z3211⟩,⟨⟨Z895,Z4135,Z895,Z895⟩,Z1753,(R u121 Z2525 121),Z3575⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1172 71),(R u56 Z2023 56),Z2797⟩,⟨⟨Z484,Z3973,Z484,Z484⟩,Z1393,Z2232,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z720 7),(R Z4070 u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1586,Z2379,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R Z938 u20 20),Z4161,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1818,Z2580,Z3652⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3912,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1235,(R u121 Z2093 121),(R Z2853 u120 120)⟩,⟨⟨(R Z544 u76 76),Z4011,(R Z544 u76 76),(R Z544 u76 76)⟩,Z1498,(R (R Z2274 u76 76) u124 124),(R u57 Z3118 57)⟩,⟨⟨Z771,Z4091,Z771,Z771⟩,Z1636,Z2432,Z3382⟩,⟨(R u84 Z1019 84),Z1858,Z2630,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1074 u69 69),(R u101 Z1899 101),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z366 71),(R Z3942 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1312 u58 58),Z2164,(R u57 Z2928 57)⟩,⟨⟨(R Z646 u69 69),Z4037,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1534,Z2336,Z3193⟩,⟨⟨(R u65 Z849 65),Z4119,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1712,Z2484,Z3527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u101 Z1939 101),(R u56 Z2755 56)⟩,⟨⟨Z436,Z3961,Z436,Z436⟩,Z1347,Z2219,(R u121 Z2944 121)⟩,⟨⟨Z693,Z4056,Z693,Z693⟩,Z1553,Z2367,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u84 Z902 84),Z4141,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1758,Z2541,Z3589⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3885,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1182,(R u56 Z2030 56),(R Z2802 u120 120)⟩,⟨⟨(R Z488 u76 76),Z3979,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u60 Z1410 60),(R u60 Z2237 60),(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z733 71),(R Z4074 u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1591,Z2385,Z3319⟩,⟨(R u84 Z948 84),Z1830,Z2588,Z3674⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3919,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R u56 Z2860 56)⟩,⟨⟨Z567,Z4017,Z567,Z567⟩,Z1506,(R u37 Z2291 37),(R u121 Z3138 121)⟩,⟨⟨Z788,Z4100,Z788,Z788⟩,Z1647,(R Z2456 u64 64),Z3390⟩,⟨Z1023,Z1867,Z2644,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3791,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1087,(R u37 Z1906 37),(R u101 Z2729 101)⟩,⟨⟨Z386,(R Z3946 u76 76),Z386,Z386⟩,Z1320,Z2168,(R u121 Z2932 121)⟩,⟨⟨Z652,Z4041,Z652,Z652⟩,Z1538,Z2342,Z3202⟩,⟨⟨Z864,Z4123,Z864,Z864⟩,Z1729,Z2488,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1971 7) 37),(R u56 Z2766 56)⟩,⟨⟨Z453,(R Z3965 u32 32),Z453,Z453⟩,(R Z1367 u59 59),Z2223,(R u121 Z2979 121)⟩,⟨⟨Z701,Z4060,Z701,Z701⟩,Z1571,Z2371,Z3260⟩,⟨⟨(R u84 Z906 84),Z4147,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1765,Z2557,Z3620⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3897,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1209 84),Z2052,(R u56 Z2808 56)⟩,⟨⟨Z493,(R Z4002 u32 32),Z493,Z493⟩,Z1474,Z2241,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z742 71),Z4080,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1597,Z2404,Z3327⟩,⟨Z958,Z1845,Z2592,Z3707⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3923,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1268 121),Z2130,(R u56 Z2869 56)⟩,⟨⟨Z599,Z4022,Z599,Z599⟩,Z1510,(R u101 Z2307 101),(R u121 Z3149 121)⟩,⟨⟨Z800,Z4105,Z800,Z800⟩,(R Z1655 u92 92),Z2463,Z3437⟩,⟨(R Z1046 u5 5),(R u37 Z1873 37),(R u56 Z2648 56),Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,(R u101 Z1889 101),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z339 7),Z3928,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1277 121),(R Z2143 u58 58),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4027,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1527,(R u101 Z2317 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z814 1),Z4112,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2471,Z3470⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1108,Z1931,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z418 65),(R Z3951 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1338 u92 92),(R Z2193 u59 59),(R u121 Z2937 121)⟩,⟨⟨Z675,Z4048,Z675,Z675⟩,Z1543,Z2356,Z3208⟩,⟨⟨(R u84 Z891 84),Z4132,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1750,(R u121 Z2516 121),Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),(R u101 (R u71 Z1999 71) 101),Z2786⟩,⟨⟨Z473,Z3970,Z473,Z473⟩,(R Z1390 u92 92),(R u60 Z2229 60),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z714 7),(R Z4067 u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1583,Z2376,Z3294⟩,⟨⟨Z915,Z4156,Z915,Z915⟩,Z1813,Z2573,Z3644⟩⟩,⟨⟨⟨Z293,Z3906,Z293,Z293⟩,Z1222,(R u57 Z2067 57),Z2845⟩,⟨⟨Z538,Z4008,Z538,Z538⟩,Z1495,Z2254,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z751 71),Z4088,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1605,Z2418,Z3351⟩,⟨(R u84 Z1000 84),Z1855,(R Z2616 u59 59),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1070 u69 69),(R u101 Z1895 101),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u71 Z363 71),Z3938,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1288,Z2158,(R u57 Z2925 57)⟩,⟨⟨Z632,Z4033,Z632,Z632⟩,Z1531,Z2329,Z3186⟩,⟨⟨(R u65 Z843 65),Z4116,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2477,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1124,(R u101 Z1936 101),Z2748⟩,⟨⟨(R u65 Z427 65),(R Z3955 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1342,Z2214,(R u121 Z2941 121)⟩,⟨⟨Z685,Z4053,Z685,Z685⟩,Z1547,Z2362,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z897,Z4138,Z897,Z897⟩,Z1754,(R u121 Z2529 121),Z3577⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3882,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1174 71),(R u56 Z2025 56),Z2798⟩,⟨⟨Z485,Z3974,Z485,Z485⟩,Z1397,(R u60 Z2233 60),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z722 7),(R Z4071 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1588,Z2380,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R Z940 u20 20),Z4167,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1819,Z2583,Z3663⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3914,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1239 57),(R u121 Z2096 121),(R Z2855 u120 120)⟩,⟨⟨Z550,Z4012,Z550,Z550⟩,Z1499,(R (R Z2275 u76 76) u124 124),(R u121 Z3132 121)⟩,⟨⟨Z773,Z4092,Z773,Z773⟩,Z1641,Z2434,Z3384⟩,⟨(R (R u84 Z1020 84) u92 92),Z1859,Z2641,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1075 u69 69),(R u101 Z1901 101),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z368 71),(R Z3943 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1313 u58 58),Z2165,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z647 u69 69),Z4038,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1535,Z2339,Z3195⟩,⟨⟨(R u65 Z853 65),Z4120,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1724,Z2485,Z3534⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,(R u7 Z1141 7),(R u101 Z1940 101),(R u56 Z2757 56)⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,(R Z1363 u59 59),Z2220,(R u121 Z2945 121)⟩,⟨⟨Z694,Z4057,Z694,Z694⟩,Z1566,Z2368,Z3241⟩,⟨⟨(R u84 Z903 84),Z4142,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1760,Z2544,Z3593⟩⟩,⟨⟨⟨Z261,Z3886,Z261,Z261⟩,(R u56 Z1186 56),(R u56 Z2031 56),(R Z2803 u120 120)⟩,⟨⟨(R Z489 u76 76),Z3999,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1469,Z2238,(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z736 71),(R Z4077 u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1592,Z2388,Z3321⟩,⟨(R u84 Z950 84),Z1837,Z2589,Z3677⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3920,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1251 57),(R u121 Z2109 121),(R u56 Z2862 56)⟩,⟨⟨Z568,Z4018,Z568,Z568⟩,Z1507,(R u37 Z2294 37),(R u121 Z3142 121)⟩,⟨⟨Z794,Z4102,Z794,Z794⟩,Z1652,(R Z2458 u64 64),Z3427⟩,⟨Z1025,Z1868,Z2645,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3806,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1091,(R u37 Z1907 37),(R u101 Z2732 101)⟩,⟨⟨Z387,(R Z3947 u76 76),Z387,Z387⟩,Z1331,Z2169,(R u121 Z2933 121)⟩,⟨⟨Z654,Z4042,Z654,Z654⟩,Z1539,Z2344,Z3204⟩,⟨⟨Z871,Z4128,Z871,Z871⟩,Z1732,(R u57 Z2490 57),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),(R u37 (R u7 Z1973 7) 37),(R u56 Z2767 56)⟩,⟨⟨Z454,Z3966,Z454,Z454⟩,Z1379,Z2224,(R u121 Z2980 121)⟩,⟨⟨Z702,Z4063,Z702,Z702⟩,Z1572,Z2372,Z3261⟩,⟨⟨Z907,Z4148,Z907,Z907⟩,Z1773,(R Z2562 u58 58),Z3632⟩⟩,⟨⟨⟨Z284,Z3898,Z284,Z284⟩,Z1210,Z2055,(R u56 Z2811 56)⟩,⟨⟨Z503,Z4004,Z503,Z503⟩,Z1475,(R u60 Z2242 60),Z3105⟩,⟨⟨(R u71 Z745 71),Z4083,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1598,Z2409,Z3328⟩,⟨Z961,Z1848,Z2593,Z3708⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3924,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1270 121),(R Z2138 u58 58),(R u56 Z2871 56)⟩,⟨⟨Z602,Z4023,Z602,Z602⟩,Z1517,(R u101 Z2310 101),(R u121 Z3150 121)⟩,⟨⟨Z804,Z4106,Z804,Z804⟩,Z1656,Z2464,Z3439⟩,⟨Z1050,(R u37 Z1875 37),(R u60 Z2649 60),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451413 ok2451413)
