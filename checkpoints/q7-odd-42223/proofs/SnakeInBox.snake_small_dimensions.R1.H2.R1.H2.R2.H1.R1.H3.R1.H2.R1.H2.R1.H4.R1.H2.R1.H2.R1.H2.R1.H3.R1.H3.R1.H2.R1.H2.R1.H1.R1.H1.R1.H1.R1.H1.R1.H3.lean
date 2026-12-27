import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478386 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 136354475212896) (lf 141839281831940) (lf 141839281831940)) (lf 130304812916909) (lf 119311441748119) (lf 208915397312572)) (node (lf 10403111059) (lf 1107989974220161190) (lf 69825364418591) (lf 3424567)) (node (lf 103914654638235) (lf 105015911309487) (lf 9076843046387410583718) (lf 3342703)) (node (lf 12013854883) (lf 119310502109321) (lf 1007715) (lf 136350717116456))) (node (node (lf 40134926082057) (lf 12819226795) (lf 119311441666201) (lf 9445881521099733975230)) (node (lf 47830836387863) (lf 34638710399003) (lf 141302345474209) (lf 3293511)) (node (lf 10805829787) (lf 106115557105825) (lf 128108608659625) (lf 3391869)) (node (lf 15369347237) (lf 100344827939109294114897932) (lf 1728691) (lf 109963377180726))) (node (node (lf 42333143965709) (lf 106114751733905) (lf 14967087323) (lf 3416479)) (node (lf 963857191877664914) (lf 4362575901) (lf 15772442787) (lf 3539285)) (node (lf 53328528744465) (lf 55531042021381) (lf 16040960235) (lf 102264782405656)) (node (lf 127005875364007) (lf 114912656949392) (lf 16712130743) (lf 109964048269376))) (node (node (lf 5436088337) (lf 1540274) (lf 6510321693) (lf 3522841)) (node (lf 1269787) (lf 69823216705583) (lf 1892455) (lf 3514795)) (node (lf 106113677861009) (lf 179227241021511) (lf 130307833233580) (lf 125354795368476)) (node (lf 1044931881915957384) (lf 1531274456545771540) (lf 1040507) (lf 117661971955796)))) (node (node (node (node (lf 10872832132) (lf 136354743648356) (lf 10872832132) (lf 10872832132)) (lf 8707709976289488437388) (lf 8191327264458147414166) (lf 14093884496544902529118)) (node (lf 945853788618670227) (lf 4362526761) (lf 140202699612375) (lf 3309881)) (node (lf 121508719763613) (lf 9371810785588751483038) (lf 66527500755045) (lf 3424627)) (node (lf 55528357404707) (lf 8560262138234951729288) (lf 811059) (lf 105564659515436))) (node (node (lf 110511187370117) (lf 16040583343) (lf 123709622493337) (lf 141304358969569)) (node (lf 10256777031044749778962) (lf 7010609527555859234970) (lf 9445746397716005126304) (lf 3162443)) (node (lf 10671579287) (lf 1153027620231151792) (lf 136904835899593) (lf 3506557)) (node (lf 56627600613411) (lf 15906480325) (lf 8121147495) (lf 125356540198966))) (node (node (lf 112710479126669) (lf 3959840803) (lf 16846151899) (lf 3162383)) (node (lf 1677910037) (lf 12685107373) (lf 13134568226422340206660) (lf 3473751)) (node (lf 87046200935750735069642768) (lf 125907840344261) (lf 16040943787) (lf 1245208)) (node (lf 1384489) (lf 6107603027) (lf 16577781975) (lf 125357211287616))) (node (node (lf 11879456909) (lf 1499191) (lf 123709890928797) (lf 3522845)) (node (lf 10404368998033204142098) (lf 96111964126363120197550110) (lf 108203214782563847118798918) (lf 3457381)) (node (lf 8264866511433774596240) (lf 15436792007) (lf 69826438324327) (lf 139648446742556)) (node (lf 32438613270563) (lf 119311307530437) (lf 8523833451) (lf 1736788)))) (node (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 3154468903) (lf 9076798001593970114710) (lf 14093884494345342271550)) (node (lf 15944596496389) (lf 8120623145) (lf 1144036915530088606) (lf 3350935)) (node (lf 2214846487) (lf 4362592305) (lf 66527500754985) (lf 3408249)) (node (lf 11611185315) (lf 1794253) (lf 2023651) (lf 123156845821996))) (node (node (lf 110512261177481) (lf 35737416605737) (lf 136904298930377) (lf 141304291655872)) (node (lf 118207768879251) (lf 9224218816401005428890) (lf 6778806307) (lf 3342667)) (node (lf 14966579351) (lf 1613893) (lf 1117020816129425576) (lf 3408255)) (node (lf 10846928735012546469922) (lf 1712209) (lf 8523800663) (lf 139650191573046))) (node (node (lf 1433759) (lf 1466515) (lf 1810525) (lf 3293455)) (node (lf 10330320810210796666888) (lf 12684992669) (lf 13134568226422339960868) (lf 3211615)) (node (lf 106113677910169) (lf 125908377247941) (lf 59930565189677) (lf 94568469331996)) (node (lf 97318121824421) (lf 14430150867) (lf 206716307161192) (lf 139650862661696))) (node (node (lf 11879587985) (lf 4228309015) (lf 1826911) (lf 3391779)) (node (lf 102815008776339) (lf 106115691405487) (lf 108203214782563297027211302) (lf 3424615)) (node (lf 8265006124671490523280) (lf 57729796874309) (lf 140203773485287) (lf 105564391079976)) (node (lf 837765199746654370) (lf 118761551708356) (lf 8255135803) (lf 125358687682646)))) (node (node (node (lf 13221798021) (lf 7449600047) (lf 123709622509769) (lf 141304358756543)) (node (lf 10182728842672787832836) (lf 8120705049) (lf 1585320401457250336) (lf 3195205)) (node (lf 6375596059) (lf 4362477601) (lf 57731139051561) (lf 3539321)) (node (lf 11342749829) (lf 5436448837) (lf 2056403) (lf 136350985551916))) (node (node (lf 900812294115631236) (lf 106114751783081) (lf 9150593986187843240136) (lf 3227907)) (node (lf 100615985488019) (lf 33539064438813) (lf 15772459235) (lf 3391829)) (node (lf 53330676293663) (lf 46734143692805) (lf 7315742763) (lf 3539327)) (node (lf 100617059377319) (lf 1513254010118275088) (lf 7986667575) (lf 117660227125306))) (node (node (lf 2214731789) (lf 12550824099) (lf 6241869909) (lf 3211543)) (node (lf 118757994471574) (lf 69823350956087) (lf 1062977070778040484) (lf 3375457)) (node (lf 106113677893785) (lf 1026932878649892996) (lf 59930162339885) (lf 109961632350236)) (node (lf 128104447402121) (lf 981902380739747986) (lf 140754200477912) (lf 126457259802696))) (node (node (lf 1204243) (lf 93696104730988573316399126) (lf 69825498701911) (lf 3457325)) (node (lf 1286173) (lf 106115691372703) (lf 131407143526567) (lf 3195245)) (node (lf 11476967587) (lf 12101532530700077023240) (lf 1007735) (lf 123156577386536)) (node (lf 90673421238059478307651620) (lf 12618104422856248672326) (lf 16846250171) (lf 139652339056726))))) (node (node (node (node (node (lf 1204357) (lf 139653010145376) (lf 1204357) (lf 1204357)) (lf 103915460010125) (lf 122610110881943) (lf 1711434935858593852)) (node (lf 12013723795) (lf 1107989974220161174) (lf 12913153249393756520478) (lf 3522871)) (node (lf 103914386186381) (lf 140200551866551) (lf 9076870068535266164902) (lf 3482023)) (node (lf 1351717) (lf 128106595131529) (lf 1007699) (lf 139649252048936))) (node (node (lf 84122371432581) (lf 16040452267) (lf 136903762043033) (lf 9445881521099197104318)) (node (lf 47832447000599) (lf 94905178124558541550665770) (lf 141302345375905) (lf 3375433)) (node (lf 10805829783) (lf 141300197728433) (lf 136904835915977) (lf 3416479)) (node (lf 15369281669) (lf 14027432133) (lf 1126035161941164210) (lf 116560447045686))) (node (node (lf 24740957888517) (lf 797232803100295312) (lf 14832853203) (lf 3449251)) (node (lf 963870386419851410) (lf 4094009373) (lf 1053968771944571042) (lf 3359063)) (node (lf 53330676293657) (lf 11953940561512800755716) (lf 16846266603) (lf 105563317338136)) (node (lf 819750800968704162) (lf 123159329734800) (lf 17114783975) (lf 116561118134336))) (node (node (lf 5436219409) (lf 1458340) (lf 6241820749) (lf 3195163)) (node (lf 32437673631771) (lf 69823216705567) (lf 57731273482311) (lf 3375461)) (node (lf 123705863905425) (lf 127008023060679) (lf 130307833036972) (lf 126454307012636)) (node (lf 1044931881915941000) (lf 1531270608053633044) (lf 1007723) (lf 123159530176596)))) (node (node (node (node (lf 1409392645) (lf 139653278580836) (lf 1409392645) (lf 1409392645)) (lf 1433647) (lf 9076798002144061571222) (lf 14093884496544902529086)) (node (lf 15944596496403) (lf 4362526745) (lf 140202699579551) (lf 3359035)) (node (lf 846764701413228684) (lf 1581121) (lf 57731273498697) (lf 3506547)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 679987) (lf 109962706092076))) (node (node (lf 110512261111941) (lf 1450033) (lf 136903762026697) (lf 141304358969537)) (node (lf 10256777044239291965458) (lf 9224227824150620029098) (lf 9445746397715736690848) (lf 3195211)) (node (lf 12819095707) (lf 1153027620231151776) (lf 136904835899561) (lf 3539325)) (node (lf 56628003282983) (lf 13758931085) (lf 8121147479) (lf 126456051843126))) (node (node (lf 148437157003280) (lf 1499315) (lf 14967070875) (lf 3211535)) (node (lf 2214797335) (lf 12685107357) (lf 13134568226422340206628) (lf 3490135)) (node (lf 88521357631641) (lf 125908377215173) (lf 9224444023324234498218) (lf 136349643374616)) (node (lf 22542605918217) (lf 5704933395) (lf 16577781943) (lf 126456722931776))) (node (node (lf 10805715081) (lf 4228309043) (lf 121510330736797) (lf 3178785)) (node (lf 87421711769747) (lf 96114251527134608856825886) (lf 108203214782563847118798886) (lf 3506533)) (node (lf 8265006124671624773784) (lf 1646665) (lf 69826438291503) (lf 94569274638376)) (node (lf 58827831877675) (lf 121510599237829) (lf 8523833435) (lf 136353669906516)))) (node (node (node (node (lf 13221568645) (lf 2031736) (lf 13221568645) (lf 13221568645)) (lf 4228243499) (lf 119311441764553) (lf 141304358985967)) (node (lf 46731190542357) (lf 8120623129) (lf 1843297) (lf 3522881)) (node (lf 4228128799) (lf 4362592289) (lf 57731273269289) (lf 3424633)) (node (lf 15369281699) (lf 1925325) (lf 2023635) (lf 125355869110316))) (node (node (lf 110512261243017) (lf 26941055115281) (lf 123709622395033) (lf 141303889002688)) (node (lf 100615985504407) (lf 9224227823600260169882) (lf 7181492323) (lf 3457357)) (node (lf 14966841503) (lf 46734412161093) (lf 1049465172316979368) (lf 3441023)) (node (lf 10847144907794660253730) (lf 53331750395977) (lf 8523800631) (lf 105565599039546))) (node (node (lf 11678236816) (lf 12550856883) (lf 53332555817045) (lf 3326223)) (node (lf 119307817394327) (lf 864795044787617948) (lf 125909316706469) (lf 3244383)) (node (lf 123705863954585) (lf 125907840311429) (lf 7315742765) (lf 100066027552796)) (node (lf 92919941079177) (lf 14698586323) (lf 141303956185305) (lf 116561655005256))) (node (node (lf 14027071633) (lf 3691307031) (lf 53332690034775) (lf 3227943)) (node (lf 981871590655615122) (lf 106115691405471) (lf 131407277777123) (lf 3457383)) (node (lf 2886000675) (lf 44535120437257) (lf 140203773452463) (lf 109962437656616)) (node (lf 1053937981860438178) (lf 120960574963908) (lf 17114816747) (lf 126458199326806)))) (node (node (node (lf 1122313) (lf 11879702695) (lf 136904298930391) (lf 140204578824383)) (node (lf 10182981044251920580612) (lf 8120508441) (lf 1585320401323032608) (lf 3227973)) (node (lf 4228112407) (lf 11806208975238779502624) (lf 66527500509225) (lf 3187075)) (node (lf 15369314469) (lf 7315529805) (lf 2056371) (lf 139649520484396))) (node (node (lf 900812294652502148) (lf 106114751766697) (lf 8265118743802991411352) (lf 3252619)) (node (lf 118209782145171) (lf 4094124077) (lf 15369789603) (lf 3424597)) (node (lf 53328528777241) (lf 55530236715013) (lf 7449960547) (lf 85772107743256)) (node (lf 127005338443943) (lf 1513262256791060496) (lf 17114800375) (lf 125356808634426))) (node (node (lf 5435957261) (lf 12550824083) (lf 6510321749) (lf 3227927)) (node (lf 118757524684936) (lf 69823350956079) (lf 1044961022799544484) (lf 3408225)) (node (lf 123705863938201) (lf 1026937276964839556) (lf 7315497005) (lf 116558702215196)) (node (lf 792726454291169416) (lf 1744981) (lf 136905708339416) (lf 1638472))) (node (node (lf 1543675923) (lf 105015642742935) (lf 53332690001951) (lf 3522861)) (node (lf 33537319477275) (lf 140200686117047) (lf 9076870068535266394310) (lf 3211631)) (node (lf 12013838499) (lf 119310502125705) (lf 974947) (lf 125355600674856)) (node (lf 90673421238059478307602444) (lf 12618104422856248672278) (lf 16846119099) (lf 125359358771296))))) (node (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 130304812884133) (lf 119311441649815) (lf 208914457788476)) (node (lf 14161207443) (lf 1107986125593821334) (lf 140202833862871) (lf 3211577)) (node (lf 121508719730843) (lf 140200551833775) (lf 9076870067985174806694) (lf 3359091)) (node (lf 24741763391523) (lf 8560262142083443769540) (lf 1007667) (lf 100067101294636))) (node (node (lf 92918464454789) (lf 12819226791) (lf 123709622493385) (lf 9445881518900173848766)) (node (lf 47832446984211) (lf 94905178124558541550665754) (lf 8302034753247350751392) (lf 3457353)) (node (lf 12819112095) (lf 141300197728417) (lf 136904835915945) (lf 3441021)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 2023543) (lf 117659958689846))) (node (node (lf 9887797112474236461060) (lf 1466419) (lf 16846135515) (lf 3547567)) (node (lf 1253401) (lf 12953559227) (lf 1876069) (lf 3408215)) (node (lf 53330676293649) (lf 11953940565911115702276) (lf 16040943843) (lf 117657945423896)) (node (lf 1035923583082487970) (lf 1728595) (lf 17114783959) (lf 117660629778496))) (node (node (lf 9731940489) (lf 12617924772) (lf 6241820701) (lf 3277083)) (node (lf 32437539397651) (lf 69823216672815) (lf 61029942616135) (lf 3391845)) (node (lf 123708011454617) (lf 14362935495) (lf 130307430383788) (lf 1277980)) (node (lf 1400875) (lf 1531274456545656852) (lf 1007707) (lf 125358553464916)))) (node (node (node (node (lf 4630618117) (lf 1884262) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 9076770979996205891734) (lf 14093884496544902398014)) (node (lf 46730922074131) (lf 8120705079) (lf 1008928926708973726) (lf 3522875)) (node (lf 990879889489084556) (lf 4362592317) (lf 57731273498665) (lf 3252619)) (node (lf 55528088969221) (lf 8560262142083443753096) (lf 13651140118577370775602) (lf 116559775957036))) (node (node (lf 92919001391241) (lf 26941189365801) (lf 119311307448473) (lf 141304358772929)) (node (lf 87421443301523) (lf 9224227824150620029082) (lf 6913040483) (lf 3244363)) (node (lf 14966579355) (lf 1153027620231053472) (lf 128108474212521) (lf 3359103)) (node (lf 56628540153895) (lf 15906611405) (lf 8121147447) (lf 1490998))) (node (node (lf 1302673) (lf 1532083) (lf 14698569883) (lf 3244303)) (node (lf 2214797333) (lf 12953559213) (lf 13134550210374361710628) (lf 3359067)) (node (lf 106113677910173) (lf 117111478853765) (lf 1941613) (lf 139648178307096)) (node (lf 57727649128487) (lf 6107619411) (lf 16577650871) (lf 1572928))) (node (node (lf 11879456905) (lf 3691405335) (lf 1008927827197264028) (lf 3211553)) (node (lf 102815008792731) (lf 96114251522628260181950494) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 8265006124671624773776) (lf 44535120453701) (lf 1648378493627318318) (lf 100066832859176)) (node (lf 10994736874783114616866) (lf 990910679573217476) (lf 8523833403) (lf 139652204838996)))) (node (node (node (node (lf 11074117765) (lf 2080894) (lf 11074117765) (lf 11074117765)) (lf 7449468971) (lf 136903762043093) (lf 141304358985919)) (node (lf 46730922074117) (lf 4362412057) (lf 1585320401457348688) (lf 3547567)) (node (lf 6375612447) (lf 4362575921) (lf 66527500738633) (lf 3449251)) (node (lf 11611218085) (lf 1925339) (lf 2023603) (lf 126455380754476))) (node (node (lf 756688309946753156) (lf 35737416605713) (lf 136904298930329) (lf 3187075)) (node (lf 118208171548823) (lf 1548349) (lf 6913024035) (lf 3178833)) (node (lf 1318945) (lf 55530505183301) (lf 7449976939) (lf 3473791)) (node (lf 100616656707747) (lf 53331750395921) (lf 7986798679) (lf 109963645616186))) (node (node (lf 1187857) (lf 12282388643) (lf 6510321755) (lf 3195157)) (node (lf 119307280507017) (lf 1564735) (lf 128108474179749) (lf 3277151)) (node (lf 123708011454623) (lf 125908377182341) (lf 7315693645) (lf 102265050841116)) (node (lf 128104447402149) (lf 14295916691) (lf 1153058410315186392) (lf 117661166649416))) (node (node (lf 14027202705) (lf 30239992635415) (lf 69825498701915) (lf 3522857)) (node (lf 981886983952629915) (lf 140200686117051) (lf 131407277777063) (lf 3506535)) (node (lf 87650737709102135901454371) (lf 12101532530700077023300) (lf 131407344877742) (lf 116559507521576)) (node (lf 1417261) (lf 120960776315076) (lf 17114816731) (lf 1753174)))) (node (node (node (lf 40134925950981) (lf 12819243183) (lf 123709622509721) (lf 9445881521099734106334)) (node (lf 1237015) (lf 1405189058061467672) (lf 123710025179297) (lf 3162439)) (node (lf 6375596055) (lf 106115691421873) (lf 136904835916005) (lf 3219847)) (node (lf 125905424130181) (lf 5167947789) (lf 1859795) (lf 102266795671606))) (node (node (lf 1155085) (lf 97318390276241) (lf 9150593986187843141784) (lf 3326211)) (node (lf 118209782210711) (lf 4094124061) (lf 15772475619) (lf 3473749)) (node (lf 53328528777233) (lf 55531042086981) (lf 7449960491) (lf 92369177608216)) (node (lf 127005875314855) (lf 123709085524113) (lf 16712130791) (lf 126456320278586))) (node (node (lf 5435957257) (lf 12685041829) (lf 53332555767837) (lf 3277079)) (node (lf 972865490711134344) (lf 69823350956063) (lf 1062975421309026468) (lf 3440993)) (node (lf 106113677893777) (lf 1630279) (lf 13429720636300764741676) (lf 117658213859356)) (node (lf 1044931881915957412) (lf 46734814781461) (lf 140754200363224) (lf 136352864600136))) (node (node (lf 1812111379) (lf 135802505322663) (lf 69825498701855) (lf 3309873)) (node (lf 85837127663781805736280084) (lf 140200686117039) (lf 9076870068535266394278) (lf 3285391)) (node (lf 15235063971) (lf 119311039013061) (lf 974931) (lf 126455112319016)) (node (lf 97318390292645) (lf 12618104419007622332438) (lf 208915397443676) (lf 126458870415456))))) (node (node (node (node (node (lf 1335443) (lf 1867876) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 9076798002144061571270) (lf 2089087)) (node (lf 14161240211) (lf 1107989974220062870) (lf 140202833862815) (lf 3277113)) (node (lf 103914654638221) (lf 140200551833759) (lf 1908841) (lf 3391859)) (node (lf 55528088969251) (lf 7969930299079227113608) (lf 811091) (lf 102266124582956))) (node (node (lf 92919001325701) (lf 16040452263) (lf 136904298930389) (lf 9408965512754617893054)) (node (lf 10256632915856673923090) (lf 138001528627387) (lf 9445746397716005191840) (lf 3490121)) (node (lf 14966595743) (lf 869299194305052832) (lf 128108608430249) (lf 3473789)) (node (lf 1368103) (lf 14832738501) (lf 8523817079) (lf 123157516910646))) (node (node (lf 95118293082253) (lf 3959873587) (lf 14832853147) (lf 3178765)) (node (lf 18143619768341) (lf 106115557187741) (lf 57731139264581) (lf 3424599)) (node (lf 87045020344130017658339344) (lf 117111747322053) (lf 16846282987) (lf 126454038577176)) (node (lf 1035927981531652258) (lf 5839167571) (lf 17114783927) (lf 123158187999296))) (node (node (lf 10805715085) (lf 1540260) (lf 121510733455517) (lf 3326235)) (node (lf 50031738724379) (lf 69823216672799) (lf 57731273252903) (lf 3424613)) (node (lf 123708011454609) (lf 15436677319) (lf 1957999) (lf 136349911810076)) (node (lf 32438747504683) (lf 121510599237843) (lf 1007675) (lf 126458065109076)))) (node (node (node (node (lf 4630683653) (lf 136354877866086) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 9076798002144061472918) (lf 14093884496544365527102)) (node (lf 46731190509587) (lf 3691323417) (lf 1144037465621479582) (lf 3277119)) (node (lf 990895282853224588) (lf 35738356260897) (lf 66527500755017) (lf 3375481)) (node (lf 11342749859) (lf 181426532859980) (lf 2056439) (lf 117659287601196))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 136903762026649) (lf 141303956119745)) (node (lf 100615582834835) (lf 9224227824150619963546) (lf 7181475939) (lf 3293515)) (node (lf 12819095703) (lf 1153027620096835744) (lf 136904835670185) (lf 3383707)) (node (lf 56628540137507) (lf 8707854109071898083468) (lf 8523800679) (lf 136351656640566))) (node (node (lf 1433745) (lf 1466531) (lf 16846119067) (lf 3260687)) (node (lf 1677893641) (lf 12953559197) (lf 13134568224772871192612) (lf 3391835)) (node (lf 123705863954589) (lf 125907571875973) (lf 7315742821) (lf 92369446043676)) (node (lf 89464347790445215167578120) (lf 5839151123) (lf 2039929) (lf 136352327729216))) (node (node (lf 14026940553) (lf 4228309031) (lf 995415378645057692) (lf 3359011)) (node (lf 102814874558611) (lf 106115691405495) (lf 108203214782563847118569510) (lf 3408231)) (node (lf 8265006124671624741008) (lf 57729796874311) (lf 1648386740300103726) (lf 102265856147496)) (node (lf 102815948431523) (lf 120960776315090) (lf 8255266875) (lf 123159664394326)))) (node (node (node (node (lf 13221601413) (lf 139654620758136) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 119311441764505) (lf 141304358887615)) (node (lf 46731190509573) (lf 8120705065) (lf 1585320401457348640) (lf 3178821)) (node (lf 2080595991) (lf 4362575905) (lf 66527500738601) (lf 3506553)) (node (lf 95119098552453) (lf 15705260236) (lf 2056419) (lf 1409068))) (node (node (lf 900803498022609028) (lf 11215841098488869093392) (lf 136903761928345) (lf 3195139)) (node (lf 118209782161559) (lf 4362575931) (lf 15504023779) (lf 3375445)) (node (lf 53328528793625) (lf 55531042054213) (lf 7315742819) (lf 3506559)) (node (lf 127004935774371) (lf 53331750363153) (lf 7986798647) (lf 116560715481146))) (node (node (lf 1140957193) (lf 12282388627) (lf 53332555816989) (lf 3326229)) (node (lf 87971199107208) (lf 69823350956091) (lf 1062977070778040516) (lf 3318163)) (node (lf 88521223381137) (lf 954875284611965060) (lf 7315693613) (lf 105563585773596)) (node (lf 128104984289447) (lf 14430134419) (lf 140754200477928) (lf 125357748158536))) (node (node (lf 7674638256168252833928) (lf 34638307581975) (lf 53332690034719) (lf 3195179)) (node (lf 981886983952621714) (lf 106115691372719) (lf 128108608413863) (lf 3359083)) (node (lf 11208532131) (lf 12101532526851584983048) (lf 139654017663150) (lf 117659019165736)) (node (lf 59927477755949) (lf 1761367) (lf 17114816699) (lf 136353804124246)))) (node (node (node (lf 40134926016521) (lf 16040468655) (lf 136903762043081) (lf 9445881521099734106302)) (node (lf 47830433718291) (lf 1531963) (lf 141302345490593) (lf 3227975)) (node (lf 6375858207) (lf 141300197744829) (lf 128108608659657) (lf 3375485)) (node (lf 11611185285) (lf 7315628109) (lf 1859763) (lf 105565330604086))) (node (node (lf 24740957921293) (lf 106114751766673) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 819742003801809042) (lf 4362575917) (lf 15504007331) (lf 3490133)) (node (lf 53330676293661) (lf 46734412128261) (lf 109412288176133265261609002) (lf 100065759117336)) (node (lf 127005875298467) (lf 123159329734856) (lf 16712130775) (lf 1523770))) (node (node (lf 3288604689) (lf 12617924772) (lf 6510321741) (lf 3375385)) (node (lf 118757994471560) (lf 69823216705591) (lf 1062977070777794724) (lf 3490145)) (node (lf 123705863938193) (lf 56630687899719) (lf 130307900350637) (lf 123155772080156)) (node (lf 1044928033423917192) (lf 1531274456545771588) (lf 2056315) (lf 139651399532616))) (node (node (lf 1812127763) (lf 855784546461073558) (lf 69825364451415) (lf 3359031)) (node (lf 85837127663781805736230924) (lf 140200686117023) (lf 8781695141208057757862) (lf 3309935)) (node (lf 11476983971) (lf 128107668906181) (lf 974899) (lf 1376296)) (node (lf 103915728511141) (lf 12618104422856248573974) (lf 208915397443644) (lf 1835104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203240cc18f0011 0x125a40dc8070a12 0xff222bc45708e6 0x2240ec5b90146) (w 0x20860c7881f8332 0x208e0af814f00a5 0x20962f985f5072d 0x1c84413c7230e21)) (q (w 0x20ae2f385fe9053 0x1ab2237c39508dd 0x41c786390e1a 0x20be39186b8905b) (w 0x1ba2349c6450d25 0x18ec31c48318e06 0x1c7432546398002 0x18ee000804b0c6e))) (q (q (w 0x3f402180e501c6 0x5f4261404381fe 0xc00381a49067 0x19fe397867e906b) (w 0x1762376c72f0dd9 0x1c8c3904837885e 0x20ee23084969073 0x20f60a8816100a5)) (q (w 0x18fe025863f0ca5 0x14a329c7050b19 0xea41ab483f82c6 0x210e23286009083) (w 0x210626d884109b1 0xfba422c0090976 0x1cbc38f484787aa 0x1c162c686010e0a)))) (q (q (q (w 0x168a424c3d1080d 0x1c54363484b87a6 0x15da427c733109b 0x140428184bd0452) (w 0x214612581bd0502 0x1a0639987150d01 0x22429c2570011 0x215e0c988558346)) (q (w 0x2242cc479092d 0x2176128885b849e 0xa0a42fc7150e25 0x1cbc39648618496) (w 0x117409f84968e5b 0x1a0a432c75910c7 0x1c5437846838c8a 0x219e12882608de3))) (q (q (w 0x168a434c3d10819 0x1b6a435c351104a 0x125c436c7210e46 0x21c621785da90df) (w 0x21ce2e984d507e1 0x175a36fc6e10dbd 0x175a43ac5bd0a3a 0x11a41f748778b76)) (q (w 0x16741f484da90f3 0x21f62ca826290f7 0xa04142812f0181 0x22061ca846c90ff) (w 0xe3c325871d0d55 0xb7c30648838096 0x16fc20a85d8910b 0x22262ca8260910f))))) (q (q (q (q (w 0x136a445c4c10b45 0x1cb436c488d8b3e 0x224629585dc911f 0x77a449c5c10bb1) (w 0x1fda44ac52d0336 0x1b9a44bc4370842 0xf5404446e78e2a 0x10dc21687ea9133)) (q (w 0x22760cd87d69137 0x97a44fc4370bb9 0x1c7433b48a1849a 0x228e29485da8cef) (w 0x1f32452c1950f2d 0x198a453c7970476 0x11741f246638e3a 0x22ae1e383e29153))) (q (q (w 0x1b72456c59d07e1 0xe8c1ad46438c86 0xfba1adc38b0712 0x10cc3ff48af87a6) (w 0x22ce0c7825e9163 0x14a45ac7230dc9 0x209c37248b78472 0x1c9c38186788dcb)) (q (w 0x19a632286688cf3 0x14a413c2f704fd 0x1b8439448b9824a 0x6d412a827e9177) (w 0xbdc2ca8286917b 0x1af2143c1b9104e 0x14a413c6e90e06 0x171c30f42f385e6)))) (q (q (q (w 0x142426648bf85f6 0xd2c26d48c1895a 0x231638187269187 0x19e60fd86790bfd) (w 0xda2463c4a302d9 0x1802464c5bd0b7e 0xf541f848cb8bce 0x17842ab85fe919b)) (q (w 0x23462fb82b2919f 0x190632087110ba1 0x77a469c28d0f59 0xc1c14148d5837a) (w 0x64413248d78b8e 0x886110805291b3 0x14a46dc5c10bb5 0xbbc14148dd8372))) (q (q (w 0x7840bb81e291bf 0xbf417f805291c3 0x2396396871e91c7 0x239e42e882104bd) (w 0x9fa44fc52f113d 0xa0a474c1b90602 0x49411048eb8606 0x23b623c860c8443)) (q (w 0x214a178c2f105e5 0x171c14142f384aa 0x23be0cd826290a7 0x19e2478c6ab071d) (w 0x12ec26c48f38aae 0x3be077889891eb 0xfca47bc34b09ad 0x48c46348f988a2)))))) (q (q (q (q (q (w 0x1aee38a86ba918f 0x161430648fb8e4a 0x17b4151457f8afe 0x18442bc860e91fb) (w 0xddc02e83748c1f 0x18461e383fa80bb 0x23fe096844b091d 0x5ae0b5804d02e1)) (q (w 0x17fa0b8c7150e49 0x149c1b249018bc2 0x12b4265490386d2 0x18d4354838e920b) (w 0x1aa617d861e8c6b 0x14a483c5470b45 0xd5426d49098166 0x147c26d490b833a))) (q (q (w 0x14a486c4b70696 0x2446093890f80e2 0x14ac489c19d03bd 0x193c37e868e922b) (w 0xbb602582ed0d1f 0xcb248bc2c51141 0xab248cc1610482 0x1b0a48dc25305de)) (q (w 0x16042ff46c38e5e 0x2394300491d8996 0x178423c845b0c1a 0x2dc142491f8b62) (w 0x54e0a9883e9243 0x136c1d4801306ad 0x67441fc1df09b2 0x160426549239216)))) (q (q (q (w 0xd3c26d49258c06 0x249e09480f6869f 0x1362494c1b50501 0x564087492b8a42) (w 0x24be21a85d8925b 0x1762498c5290ba9 0xb5414049338846 0x24de05b8282926b)) (q (w 0x22aa49cc33707c9 0x117449c48ab866e 0x249e04089269277 0x14bc49ec4370bb5) (w 0x250605b840c927f 0xe3a4a1c4ad0991 0x16b43d846ad8d5a 0x251e05d8284928b))) (q (q (w 0x24124a4c19b04bd 0xa024a5c5d10dca 0x1c6c324494d837a 0xee44a7c04b0d6a) (w 0x175629185d492a3 0x1982325c64b0095 0xb3412f46458c8a 0x1ba646286e88cc3)) (q (w 0xd7c27648c58bfa 0x255629584da92a7 0xf824abc41b0bb1 0x256e301895991f6) (w 0xa124a1c3371285 0x160c1f0495d834e 0x258622d83e092bf 0x258e25984b51059))))) (q (q (q (q (w 0x14bc4b2c0330711 0x209c2644967886e 0x25a61e3833707c6 0xfc24b5c2cf04cd) (w 0x9fa4b6c2630b42 0x17e448d496f8496 0x258447d86008bf3 0x9fc0e9826291f7)) (q (w 0xa0c11288b884ff 0xedc1bc48b9850a 0x25c62c983ec9237 0x9924b9c6310bb1) (w 0x98a4bac24d0592 0x170443049779042 0x1ac6358838e90c3 0x179c4bcc4610c01))) (q (q (w 0x20442db87b092f7 0x190e32186c692fb 0x19b2363c09d07f9 0x19b60a386990e3a) (w 0xa0234cc03303c1 0x1c3434d497f8c2e 0x11c0ab810e8d37 0x26062d585d0808f)) (q (w 0xfe24c1c5e10c19 0x7824c2c3cd08e6 0x15240f949878062 0x5c60b886008a93) (w 0x201a489c02b1225 0xf1c1fe49898aae 0x263612080529317 0x263e300858307bd)))) (q (q (q (w 0x1c5439187250d72 0x181235cc7130e22 0x11ba35fc6bf1176 0x163c311446f8726) (w 0x2dc06e458f8c4a 0xc1418380528c47 0xa040de85748c4b 0x163c310859b0a8e)) (q (w 0x90445b48bb8b8e 0x1dcc28887d8916f 0x146c287877c9323 0xbdc02949919322) (w 0xe941c2499385f2 0x110420343a5874e 0x6e414044438886 0x265e05780d6932b))) (q (q (w 0xa0c14080b311b9 0x190632087209333 0xf82390c1a703b9 0xf74266499b878e) (w 0x6c06d499d8b0e 0x26862f387be933f 0xab622284470559 0xaa24a2c5a71289)) (q (w 0x193a154c2af0b36 0x1a3c02542af8dfa 0x1802175c2eb0c9f 0x164c207468f8bc2) (w 0x1c6c33544098812 0x12c0a3840f8c92 0x12541b683f8828f 0x103e207804a8cd7))))))) (q (q (q (q (q (q (w 0x1bf6240847f1105 0x37a4d1c8290bf9 0x2dc20449a58066 0x26a64ac8600934f) (w 0xa0a4d5c59b0c41 0x101a05ec5cd017a 0x17840b849ad88e2 0x1c7437d41718e26)) (q (w 0x1aae1c7856d0d56 0xa0a329c72f0ca5 0x1cbc34547138176 0x1a3634a868c8d17) (w 0x76a4d7c517100d 0x18dc00049b1804a 0xba632782e88c6f 0x193e2e385f70c4d))) (q (q (w 0x2592157c2af0095 0x28c1fd496586c6 0x18b419649b3878e 0x257c30049b585f6) (w 0x88e1118548936f 0x22522a4c3030c9d 0x1cc463464f8066 0x231e12988e8912b)) (q (w 0x10a474c5091209 0x18f400040438572 0x18f6326804a8003 0x12a324c6490095) (w 0x19c40ba404b8ca2 0x5d633781748c9b 0xe821c7c6af071d 0x1b3c21f43a18d66)))) (q (q (q (w 0x10fe366843e8ca3 0x163229fc6f70a7d 0x1c242c6466f8e0e 0x1636385858c8ce3) (w 0x10fa0bac72f02e9 0x1cbc29f443f8e5e 0x1a9638186a48a7f 0xe82357c7030de5)) (q (w 0x1b8435343a18e06 0x1ace37086ca8d4f 0x1942326c7230c99 0x1c8c33746518e46) (w 0x19c638a86708cdf 0x19d233dc6950cf5 0x1c6c34e46758d2a 0x192638d86488d2b))) (q (q (w 0x1be232ac71d0ca9 0x1c7431b469d8e3a 0x1b2e38e88f08c6f 0x196a34fc70d0d3d) (w 0x1c34339465b8e1a 0x1a8636b86a08ce7 0xe3a025c6d70095 0x1a4432b438f8dae)) (q (w 0x199e34886668caf 0x26ca000c6910001 0x172c42846918b72 0x13fc2c885028d9b) (w 0x35c20b80c289ff 0x3b4154459181be 0x222076c2f100a6 0x96c1ea80ad01e2))))) (q (q (q (q (w 0x3c62588652815b 0xfca12dc5f70555 0x2342154c3ad0752 0x168a178c2530606) (w 0x17241b346cf8972 0x14a36bc4090816 0x2b406b88c7005a 0x12f42a540ad815e)) (q (w 0x13412146e18ae2 0x16f42df87f28487 0xa24145873c8de7 0x1be62de85d48def) (w 0x22381c35d0811 0x93c46c470790ce 0x1c2e1e583e08e13 0x8ce119803f03f5))) (q (q (w 0x1c3623a847d1105 0x13b20bec17d0b45 0x1a7c1b04715895a 0x16c4476469f8c7a) (w 0xedc1d9870c8e37 0x1c8e10f85748e3b 0x1cbe304884f07f1 0x13ec28082270aed)) (q (w 0x214638d87a4909f 0x982468c24b04bd 0x147426c48d9856a 0x17b438d48ed896e) (w 0x241611281c491e3 0x26ce049845d07c1 0xa1411281770389 0x26ee0c182629373)))) (q (q (q (w 0x1c6a4dec18b0995 0x1ec24dfc5ed05ae 0x175a4e0c5bb0b82 0x18d432349c38b82) (w 0x7ec0fc804503d6 0x271e2d887f6938b 0x27261e4845307c1 0x14a44e5c41f0bb5)) (q (w 0x273e29185da939b 0x9824e5c5231395 0x27461258281063e 0x18324e7c431139d) (w 0x16fc4ab49d385ae 0x12c44ce865292af 0x275e12489d5830e 0x44e08981150c19))) (q (q (w 0xf242298475087d 0x10fe1cc849a822b 0x1a5c12480f10685 0x3c635886350002) (w 0x132a229c24b04c1 0xb943254187830e 0x16ac308463585ce 0x92c17d828093b3)) (q (w 0xbec19549db8b8e 0x61e258818693bb 0xa924efc2510011 0xb343a84117822e) (w 0xbec42949e1859e 0x278e168879690a7 0x198c07449e58eca 0x279e16f860a8cc7)))))) (q (q (q (q (q (w 0x19824f4c2cf0ec9 0x161c27646618342 0x179c15e884293d7 0xcbc11f88e293db) (w 0x12bc4de423f8656 0x27c625b880c93df 0xe641dc49f389b6 0x50c22d849b07be)) (q (w 0x1aec1ef494f929e 0x1aec1f249f58e4a 0x39c08a49f78e4a 0x27e641c8600822b) (w 0x125a43bc62b10ed 0x11e44b083fb018e 0x31e22d83c70b62 0x9924fdc24b04c5))) (q (q (w 0x16fc4e649fd85a2 0x9441278854939b 0x19824ffc26104ce 0x236a500c1a1111a) (w 0x8fa501c5290862 0x27d4300423f859a 0xf261e48459140b 0x14e407486670d61)) (q (w 0xa9403f82a3054a 0x13242c383de80ff 0x14e619b851908b3 0x13ec0e1c2270385) (w 0x982333c5bd0a02 0x26cc3b48a07859e 0x1c7c36183c7018e 0x1ca436f87250d76)))) (q (q (q (w 0x28262ab89bc818f 0x254257833d01e1 0x11cc32983df011a 0xf1c348899b0b72) (w 0x27b2257c2470d86 0x27de049846513ee 0x1ac44ea818d0001 0x162c2be83cb133a)) (q (w 0xf241ef85550a9e 0xcdc28c89390a72 0x1c9437386bb0e3e 0x220a000c45b0c02) (w 0xf2e1f289c90666 0x14e62d884790c11 0x24e641887270bfd 0x9824ceca090aae))) (q (q (w 0x13a24e4c24b05a2 0x64438349d58ace 0xafc3c38267033e 0xb3c3aa4a0b856a) (w 0xd2c45684da941b 0xf341e7882c941f 0x28461258284879f 0x24224f7c55113dd)) (q (w 0x264c14082830382 0x5dc17b81c49213 0x92c4fd8861050a 0x26e64dc886085ef) (w 0x237a49ac1a71269 0x6544ba48df84a6 0x894113861e9427 0x16fc20a8848942b))))) (q (q (q (q (w 0x11944ac89ec942f 0x14bc2ed49598126 0x282e15b8a0a9433 0x22338c6710e49) (w 0x66c1334a1b86aa 0x287e25b8500943b 0x25b4128824f1435 0x275430e4a1b84c6)) (q (w 0x98c2ca85d693ab 0x1bd2510c19b0a56 0x109c2ec4a238d66 0x209e41383de944b) (w 0xfe4513c82f0d89 0x14e2514c3c707c2 0x1acc39983f90b06 0x1bc627486f50de2))) (q (q (w 0x13341bb81cb09d9 0x1b2445a86a50d5e 0x10ac2ea41cb8d8a 0x14942eb45d58b7a) (w 0x12b40e54a2b8b7a 0x641ab41cb8a16 0x28b62c384ce86af 0x36a517c34d07e1)) (q (w 0x168a518c3f10026 0x17ac4414a33897a 0x28d61e383f88bd7 0x25722f5c5e90bd5) (w 0x191c022495d848a 0xd5c26b40458c92 0x107c1b3435791da 0x26ac14144d786d2)))) (q (q (q (w 0x11e423d82ec8c8f 0x26ae374860485db 0x9840c182b50996 0x174251bc24b13f6) (w 0x28e62bd85811346 0xa0a51dc64307f1 0x250420485a10c32 0x19ac1ef4619816e)) (q (w 0x1ec0534a3d8dbe 0x28fe20f8a18814f 0x33e1b980cf07c9 0x185c1b9c2290611) (w 0x140e29285029483 0x260a521c13b1075 0x21bc3004a458e5a 0xf1c22d88fa90df))) (q (q (w 0x291e21585da91f7 0x100c1414a498a5e 0x293629585d69497 0x49e09181270c8d) (w 0x12342c784f50ae9 0x166c2f985f50502 0x170441b46478b82 0x275623889d4949f)) (q (w 0x1252528c6af0d79 0x20e43624a3b9476 0x16ec315883694a7 0x16f428e85da94ab) (w 0xe7c22a86ac94af 0x3621cfc6010bfe 0x14ac2ed4a5982b2 0x2976168826694b7)))))))) (q (q (q (q (q (q (q (w 0x297e2dd8629125d 0x17944c28a530c01 0x298e361898a94c3 0x1762532c5bf147d) (w 0x24f2533c5bb0c56 0x25431b493d8a46 0x22d42644a69811a 0x28c1af898a94d7)) (q (w 0x11042474a6d8b6e 0x21a409883ef14df 0xf4420a85bf142e 0x1834447849694e3) (w 0x29ce22d8496911f 0xb3c4ff4a758286 0x29e6317895694ef 0x17724e5c5bd1395))) (q (q (w 0xd9c5384a7b8c5e 0x29242ed862b0a4a 0x29c62df8415110e 0x29f613082511041) (w 0x29fe3c385570f75 0x163c2f98a2b0ae9 0x238c19589110c42 0x90411c85bb0c56)) (q (w 0x149429783669223 0x178c2a985fe9503 0xf4420a83ee9507 0x2a1e20a85da950b) (w 0x99a0edc1c703b5 0xfe2544c195059a 0x5340294a8b93d6 0x48c06d414d82ba)))) (q (q (q (w 0x1b94265415d81be 0x24262e589088dcb 0x21a2546c4730cd5 0x2a3e05b85cd082e) (w 0x2a462f1854f0bfd 0x1cba549c2b90549 0x11e437885810b0e 0x176a378c35f0b62)) (q (w 0x2a562de872f8a4a 0x18c254bc0190011 0x14943668365139e 0x6f414280bb1456) (w 0xc0c1694a998496 0x9844e881951532 0x92c1408a2b13f6 0x208446a49d1837a))) (q (q (w 0x14942ed887f01aa 0x23560de824b050a 0x101428186170d99 0xa1414089d111aa) (w 0x176c51581bd0496 0x9402948d58a4a 0xa04004812f0452 0x14042cf84bf050a)) (q (w 0x27460de85250a06 0x13f4202859f0509 0x10160de85250a06 0x12f414086170aed) (w 0x95c4a34a998b3e 0x2a644838576928f 0x8a430b8285010a 0x25e2042c2570502))))) (q (q (q (q (w 0x118443749078bc2 0x28ac0de8a9892f3 0x77403681de9533 0x2a76232899a9537) (w 0x30254fc42d07e9 0x17bc1524aa18252 0xabc332888301d2 0x17be01881e281d3)) (q (w 0x1d12332c03303c5 0x17042df87a50516 0x2a8e14587ac8e8b 0x2a9612382df04f1) (w 0x233a553c0c70bf9 0x5a41964aa99072 0x2aae09d886e82d3 0x277a556c5bb1029))) (q (q (w 0x47c17541818302 0x28c13c8691041a 0x25643df411f8b72 0xb3c162876905d7) (w 0x2a94340871a8d23 0x1a062d880a305be 0x266a4efc24d04c5 0x223c39880cd105e)) (q (w 0x178423c845b0e36 0x6041314aaf8b62 0x8ac0f1802b03ba 0x18ac40a402b8a5e) (w 0x1844138871a8303 0x16c423c86c30e5a 0x238647081c69563 0x1b9c26783dd0e09)))) (q (q (q (w 0x18321eec5fd0e4a 0x16cc31a864b08fa 0xb0c2f0895a8c6b 0x1e243e887058aae) (w 0x116c04985bb0f92 0x175c0cd8195078e 0x1f143e387c30eae 0x17f40fb878e9567)) (q (w 0x116c2f08ab10c02 0x7de35d87250d6e 0x139c2c285e7023d 0x132c07f860300ae) (w 0x12b42ab82c301a2 0x202c3cd80a3103a 0x1c940fb87f91022 0x1b0c32286691062))) (q (q (w 0x1b0435e86bb0cfe 0x24c09d89b30d6e 0x2a9a02bc45b0516 0x1d4408fc5e10aae) (w 0x15c3b487610eba 0xb0c437405788b6 0x178423c813b08c2 0x1fb43f0875b0f1a)) (q (w 0x15c1e387f483ef 0x15e2ca887703ee 0x11942ab82c312b5 0x1e442f083c70126) (w 0x1fbc3f1875f0ff6 0x28ac43b80571006 0x60c2eb819b032a 0x177420f84310856)))))) (q (q (q (q (q (w 0xac1458ab30a5e 0x107c218842b0e92 0x1e1202bc52f0bba 0x6544e087a90e0a) (w 0xf1c04985d70336 0x1e943d3875308b6 0x1d2401580570f46 0x177420f84310856)) (q (w 0x15e29789c30a5e 0x982273c52f1385 0x1b061658585849a 0x1e8c3d3891f0f61) (w 0x16ec188828b0e8a 0x1f4416f891e8e0b 0x1e7c3e287c70f86 0x16ec13082b50e0a))) (q (q (w 0x1b043df85d70b2a 0xb3c44485d68e0b 0x107c02b84e70e0a 0x1d242ee842b0862) (w 0x1a3c34840578a5e 0xf1c15a862b018e 0xa2c3d840c788b6 0x1afc4d944e78fa2)) (q (w 0x1f243c487570aae 0x179c3df82cb1546 0x1efa348c45b056a 0x1f243ab84af0d82) (w 0x24c35d8aa30f3e 0x180447d871f0e4a 0x66c22d80c70d22 0xf1c12e82b5032a)))) (q (q (q (w 0xb14175875e818f 0x1e9c14587c7059e 0x1c1c3fa83c7018e 0x10c420f8199031e) (w 0xac02b874906d6 0x12be53d87cc85d7 0x6640c780c70e0d 0x16fc3fa40c78ffe)) (q (w 0x176c55184af018e 0x1d24297836b05d6 0x233a063c02b00ae 0x1ac2175c6e70e4a) (w 0x133c31f854f0aaa 0x1c6c2c383cd041a 0x1b0c39686e707f6 0x1c9409b805f0196))) (q (q (w 0xcc4300886f0e3e 0x2443383f1056a 0x17e40384790bc2 0x114402f818109cd) (w 0x281c0fb405f87de 0x1fd402f87c3026f 0x16942dd85bf0ffe 0x17e2ed85950b26)) (q (w 0x1f8c128862b026d 0x10ac20f80090f86 0x18bc3e6405f80be 0x1d240c1805f026f) (w 0x6640c780570a5e 0x31c01581950336 0x184202fc7491546 0x6043e640c7944e))))) (q (q (q (q (w 0x13fc04289d083ef 0x176c0de81e106f6 0xc9a106c52f0b82 0x114a1bdc2c7029a) (w 0x83440644af859e 0x18c422d811e841b 0x1ffc12587e90f2e 0x65429788db0862)) (q (w 0x47e30385c11492 0x20bc30880c91335 0x125c36c86db0d86 0x1aec36f894e8193) (w 0x324392872908f6 0x8bc11a85b50c0a 0x8341e3845b0aae 0xc5418c87e90f2e))) (q (q (w 0xdac3ff811f03ee 0x6542e08a490456 0x201c29788db0862 0x170451f87f50336) (w 0xac3a4805700be 0x15e53287f48057 0x233a02fc45b0191 0xc4c43740c9857e)) (q (w 0x10c446d87ac823f 0x14bc3a4828b0c62 0x112106c6070616 0x16c04a833d08f6) (w 0xf7c539849b0426 0x7ec0fc89611366 0x19ec35d86df0636 0x1cac39287290d26)))) (q (q (q (w 0x1e5c2ab82bf0c0a 0x60c0cd8195100e 0x50c1e3845b13f6 0x1eb452487ff0fd2) (w 0x205414585bb0c52 0x15c015820d0e92 0x11622d8aa68057 0xb3c2288aab0ec9)) (q (w 0x219c1ea83ef056a 0x155c02287e90856 0x24403879704a2 0x63c0cc819b032a) (w 0x18c43ff84790bc2 0x11609b81f70c0e 0x97c34083230e41 0x292446d85950f5a))) (q (q (w 0x245c3df852f0856 0x27ec16f87ac80b7 0x1efc02d87e9155e 0x1d243188045122e) (w 0x7dc2f0860700ae 0xae01581370ffe 0x33406580c712c1 0x2052022c3c700be)) (q (w 0x16ec2d2804508f2 0x175a02bc52f0bae 0x1fa202dc52f155a 0x29943fa87ff00ae) (w 0x14bc2ee84310856 0x99a015c7490056 0x11944d440578332 0xb2c130405f8126))))))) (q (q (q (q (q (q (w 0x32e16f88f0818f 0x22ca022c4790089 0x15c47340cd849e 0x112106c86700af) (w 0x228450540458b62 0x6740f1422b856a 0xc4e05c88d6845f 0x16bc16d856b0c15)) (q (w 0x13c40b981b0862b 0x153c2b4853f0ce6 0x1bb42f088830c7a 0x7ca0d8c4ad0b5e) (w 0x14c07681290bf2 0x6d41bd823b0482 0xb1c14182810372 0x2a82076c25305de))) (q (q (w 0x6f414240818102 0x7ce4f583fc8253 0x78a18cc2551251 0xdee11e8025032e) (w 0x10042ba85450b45 0x152414082830372 0x10062fb830304a6 0x13fc28085731531)) (q (w 0x78223dc5bb037a 0xff2273c1dd0022 0x16042c184ed1446 0x26ec266453f8b6a) (w 0x142c25683370dce 0x1efc50588ca8a93 0x1b7453a84710802 0x16ec27085490e4a)))) (q (q (q (w 0x1012200c45b0496 0x100440681bd12fe 0x7dc2dd83db0876 0x1f6c31487ff0c0e) (w 0x23e451b44018496 0x1e5c1c9855706b2 0x98c2d181951066 0xa0400183d50c2a)) (q (w 0x131412585bb10fe 0x1f6c406850b095a 0x15264f28260880b 0x179c4bd85ff1312) (w 0x17fa2fcc7bf1416 0xafc2ab809d0a7e 0x284c181879710c2 0x13b437788390bf2))) (q (q (w 0x16d41af8405034e 0x11ec40684ad0a16 0x1fa420a83650fea 0x16ec2ed84c50802) (w 0x18a43ff860703ee 0x201a200c24b0fb6 0x92c200847b91de 0xac0fb828b0f5a)) (q (w 0xc1414044018c0e 0xad443341b98372 0x126c43686048a7f 0x98a2fcc13b08c2) (w 0x2a8c0fb461584a2 0x284c3cb463d8c0e 0x28dc22d87e88d23 0x1e5c05d8557080a))))) (q (q (q (q (w 0x6640ca82850012 0x12b44fd81d5031e 0x16ec3ff8807101a 0x149429585070c52) (w 0x1004015863d0496 0xfbc1d383588803 0x26842ff440587e2 0x20bc41c898e8c7b)) (q (w 0x20842d082628d7f 0x10043a4470587aa 0x116c4d589428803 0x1aec37384588e43) (w 0x218222cc6030e4a 0x15d41ca848d0806 0x22ec51585d90d52 0x16ec17d832d024e))) (q (q (w 0x166c52586468d53 0x175c19681270d52 0xbec45d85bb0bb2 0x14c098896e824f) (w 0x49c0ebc24103ae 0xbec2dd85d71176 0x14411c8168824f 0x49e17d8127009e)) (q (w 0x1274243898d1369 0x3020b4c2fb1176 0x14414381b904ae 0x16ec2ec895702d2) (w 0x188420180c082d3 0xa1c0dc859b04ae 0xcb2323c2fb00a2 0x5a4093814d03ae)))) (q (q (q (w 0x176432388bb0bae 0x256a093c2fb0b76 0x5361e384650126 0x238c0b4c9110651) (w 0xff4359858c83af 0x13b432686ee8b1b 0x16dc0d781e90312 0x5a20c4c247095a)) (q (w 0x76a0b4c2c505ea 0x75c197804f00d6 0x33651580cd1222 0x75e15a82cb0c79) (w 0xa14371809d14c5 0x141c0c181d5099a 0x1eb419b824b13f6 0x1fa425685b506be))) (q (q (w 0x109c40687f50516 0x28ac4ab87cd0fb6 0x201c01585d70bb2 0x16ec2008a4d0e92) (w 0x1b142ab8a6a83b7 0x12b45368797066e 0x1fd43d68a890fd2 0x201c2838427101a)) (q (w 0x28ac4ab81270fb6 0xac0ed85d714ce 0x1d242dd8401149a 0xa8c13784ec83b7) (w 0x180c38f868b0dda 0x7ac167876508c2 0xcec0c183cf019a 0x24e426484cb066a)))))) (q (q (q (q (q (w 0xd7c051858d0312 0x16dc25685d70a0e 0x91c2f38a2b101a 0x293440385570f5a) (w 0x2a243cb82bb0b76 0x1162066c1690f7e 0x1fa422d8189866e 0xaec06687f5082a)) (q (w 0x1efc3cb85e70aae 0x201c28381691512 0x299c09387ff0fb6 0x1004526802b0bae) (w 0x3360ed87490b76 0x49e3cb819513f5 0x1d94373872503ad 0x28dc0c184610996))) (q (q (w 0x49c2ab845313f6 0x28ac283880d095a 0x1ffc14585d70f5a 0x76c06688070f9a) (w 0x1d242dd8401149a 0x5a62f08608819b 0x75e142812f0501 0x11e438d858307f1)) (q (w 0x7ae19b84cc83b7 0x9be19a833b1059 0x98a139c27309d9 0x12b44a94401911a) (w 0x51424d44c98a16 0x2ec208463d876e 0x4ac184441187ae 0x1aa619884da8c8f)))) (q (q (q (w 0x18123a2c39306b1 0x142c38a47519072 0x1d7e2df8a868e2b 0x1f323b4caa90e61) (w 0x24ea3c2c7ad0516 0x15042b147918126 0x110454242018402 0x90401281e28f37)) (q (w 0x1ec62d08406804b 0xde54d803703bd 0x2f64c980bd00a5 0x213c1c9854106ad) (w 0x287a1abc4b709f6 0x14b448947e38a42 0x65e0cb89b08fdf 0x1fee17782530501))) (q (q (w 0x17ba40ec2411361 0x172c3f142418482 0x132a2f7c80f037a 0x21e23f1c4ad0a16) (w 0x1ba4301486d8b26 0xe2c44a80da90f3 0xe2446c03301be 0x574061489580d6)) (q (w 0x239e0cc82629167 0x86c0e3435b86b6 0x23c6013891503c6 0xff41bb809d133d) (w 0x1b8c37586c30d4e 0x12b42858337099a 0x362371c35f078e 0x29441f146eb826a))))) (q (q (q (q (w 0xf1c1af833709da 0xb3c10643e3895a 0x1b862f986e091f3 0x1042488c1370ffd) (w 0x17344a344118b9a 0x21b6214886c9227 0x140a48ac5bd139d 0x17344a045038b7a)) (q (w 0x6e62e381b8923f 0x250a494c5b31549 0x8f40cb49398a16 0x4562f88114832f) (w 0x25ea11ec5e50791 0x1fbc49143c9857a 0x17c62f686808bcb 0x212340c50b0e41))) (q (q (w 0x16c40ed40858b96 0x1b8e2da86e283b7 0x1592390c3cd1519 0x25422b0c5610726) (w 0x125c24a80610732 0x1c6c10c86110236 0xf7c39486df0cd6 0x16c423c87250d76)) (q (w 0x1cb429c86c3078e 0x116c2f086010e3e 0x15962e588d48a73 0xbda02dc1f700b5) (w 0x16f41ab42f78b82 0x184601680d686af 0x19ae1a5842d1159 0xc05f47ef91ee)))) (q (q (q (w 0xf444248131080a 0x5262078148817f 0x118409f8479111d 0xabc32e80aa881f) (w 0x197616c87ac8157 0x17720c4c5570311 0x12c37f4849886a 0x183410c8608915b)) (q (w 0x155c0c586788433 0x20a641488ce8cf3 0x1c2a12dc2f504b5 0xe4c440408d811a) (w 0x7e00f891a8e17 0x2206211843706c9 0x235640385190fb5 0x1dfc403850d1019))) (q (q (w 0x214642887a69237 0x1c6a491c19113f9 0x148c1b449418bc2 0x248a1c6c38d070e) (w 0x1704490492384b2 0x87e10f85769287 0x1fea252c4350949 0x1cc430549478b82)) (q (w 0x1db41468780929f 0xd924a9c7710edb 0xd924abc4310836 0x24ca4adc75f148e) (w 0xdfc1ac49338b7e 0xfcc1f784d50032 0x25ee0d0897492c3 0xa1249bc5cd126d))))))))) (q (q (q (q (q (q (q (q (w 0xc34447497f815e 0xafc4ce498d862e 0x267e04e83fe931f 0x68c4d0c3d50011) (w 0x21c450d88730326 0x5641934873885e 0x26c62118408864f 0x13ea4dac35f07f1)) (q (w 0x16f443849c18a4a 0x94c14249cf8a4a 0x27ae2918a4693a3 0x1dca4fec52511b5) (w 0x782503c5250a46 0x136250fc06f00ea 0x2fc2064a3f896e 0x16d43fa40bf87a2))) (q (q (w 0x292e22883f4948f 0x1eb2528c5f3072d 0x16d43fc4a638b6e 0x69c16a896e94d7) (w 0x2042539c09d14db 0x28540e24a6b94d6 0x146e28d87da94eb 0x23aa1a6c34d07e9)) (q (w 0x12ec2d148eb84a6 0x2a361a88396950f 0x136a54dc3d70b45 0x1f6a550c5f5151a) (w 0x1b3a552c8070a2a 0x139c1794aa78be6 0x16d440744e7837a 0x16ac3f94aa98fee)))) (q (q (q (w 0x1412554caa90b52 0x13f2555c571097a 0x1fca27ec5051206 0x240e53585af0b62) (w 0x1a3a535c9f50d1d 0x11441f74aaf9072 0xa041148a989567 0x8a628084ff0b3e)) (q (w 0x127c4a181d901b9 0xd9c48f84090b42 0x2dc53288db0bb2 0xf0a0ecc43513fa) (w 0x16cc3d54409809e 0x1a5a24fc97d0b5e 0x37a34ac3610d2a 0xbc029469782ae))) (q (q (w 0x1a5e0178696923f 0x2662011c02301bd 0x18a43ff497d8c4a 0x2ad60ab80529533) (w 0x37c1f880130809 0x2ae62d887f4956f 0x1a40864abb902a 0x122e2458052957b)) (q (w 0xfc255fc0b311ad 0x9ec2c74ac186aa 0x15cc18286269587 0x122e2458620958b) (w 0x1dda4e3c9c7102d 0x1012563c7c5052a 0x1fa564c2630332 0x67c004407f822e))))) (q (q (q (q (w 0x23fc20841178322 0x23fe1eb80bb0112 0x3ba565c1571171 0x2b2a077c253015e) (w 0x14741ab40d381a6 0x20bc3598a3c86af 0x28f61e387310e6e 0x2b363bb85390ee9)) (q (w 0x172c44085250451 0x12f410f4229837a 0x1fa210fc50109fe 0x13401c44bd8a72) (w 0x2b3e37484d089ff 0x2568c2b50a71 0x2b443bb87f10bc2 0x108c1258261056a))) (q (q (w 0x10dc440842f06ae 0x10dc3ed842f0fd2 0x103a1abc7ff102a 0x4427f440f8bc2) (w 0x31c131830909ff 0x2b4e15a845295a3 0xe21abc3571025 0x13409280d70022)) (q (w 0x2b5e16a894095ab 0x284456cc0af12ed 0x92c1ab8adb837a 0x1cb44df43578b96) (w 0x1e3c4df878695bb 0x1d744df875495bf 0x28d623c8a3495c3 0x31a571c5e10c15)))) (q (q (q (w 0x2b4406b4ae58496 0x1eea573c24b0506 0x2b7c06487f1137e 0x1c3c388872d1072) (w 0x2ba656a826295bf 0x2bae3b783c90e9d 0x1dfa576c2b504cd 0xd5e1ab8aef852e)) (q (w 0x2bc609f82c112f1 0xfca579c5e108f2 0x145c2e84af58032 0xd5e1ab87cc95ef) (w 0x2be625f88e70011 0x2bc57dc82113f5 0x172c1ab81bd1422 0xecc2b585ea86af))) (q (q (w 0x1254306860f0272 0x18f4387872d092e 0x125a2f5c7170dbe 0x1f82307c983061e) (w 0x1d6a57ec7f7085e 0x125257fc767085e 0x51436f88830766 0x21bc53087290272)) (q (w 0x5162f084790d1e 0x94c4e889050505 0x72e19b81ca920b 0x183e29c845b0c1d) (w 0x12cc2b4866f129d 0x7140bb825e929f 0x2dc5088283044a 0x5dc131425f8496)))))) (q (q (q (q (q (w 0x28441418225038a 0xa5c3fb85cd016e 0x25024e8c24b06ae 0x14e2530c70f0e5a) (w 0x27464e88b0195a6 0xa5c3fb84170fd5 0x117c3474b0393a2 0x7c4c281391106)) (q (w 0x20e435386b30636 0x1ce439887370d26 0x4e616b89bf0462 0xb2c16887bf0f32) (w 0x4fc4bc4b05856a 0xad45828aff160f 0xd7c22985690ad6 0x17843ee85130de2))) (q (q (w 0x11e414b880f1136 0x27461ab89d11606 0x2184508822515cd 0x64c00480af15cf) (w 0x92c06989fb0346 0x13aa581c4370b82 0x12cc2b48ae3126a 0x4fc41d849b0e3a)) (q (w 0x1b7c18a8b030eba 0x1ca43f886ed0e5a 0xad434780010e3e 0x114c2f0845b0a26) (w 0x108c12587f30faa 0x13ae58084370b82 0x27243df81390f19 0x1d6a09cc24b018e)))) (q (q (q (w 0x15ac2f08139160e 0x144c378835f0ad2 0x1f4c3f38479056a 0x10bc2758afd08a6) (w 0x27442e78423086e 0x5c42e8413986ae 0x97c4c882b502e3 0x97e1ab85cd0842)) (q (w 0xb043b780c70e9d 0x116c12f8acd056e 0x97e09c824b07b6 0x13ae399885f0ba1) (w 0xb2c3a785e1160d 0xad427589bf0ede 0x1ddc4c8845308f2 0x97c3ba8417085a))) (q (q (w 0x2b3212fc3570272 0x1e04211842f15a6 0x4e63ff813904be 0x12b419b88270999) (w 0x209e2e08ae684bf 0x205a09cc1390f99 0x4e43c187d1052e 0x1804529898a8fa3)) (q (w 0x1efc41385e7013a 0x170412580c701a6 0x2bc4824817886e 0x684004882785a6) (w 0x202c482c1930346 0x27ec130818304be 0x204428985c10496 0x2b4c22d88170f06))))) (q (q (q (q (w 0x1f7c3f683c706be 0x108c21b842f0ff2 0x4e440188110fa2 0x9c004413986ae) (w 0x23fc0da87d181ae 0x2dc2e6828501a6 0x1f7e2f689d2836b 0x182c18a85690e19)) (q (w 0xc2410e81e09007 0x202e46e896e843b 0x23fa408c4790fe9 0x52c55a481784ae) (w 0x1f7e39687de91bb 0x23fe016815701ad 0x1ed43dc835f03b5 0x1f420edc60d0bda))) (q (q (w 0x23fc45e880b0296 0x13ae28784ea8fa3 0x1efc16a80ef0fa1 0x3be23c89bf1306) (w 0x161c3068a6d09d9 0x1b0c37683f90b06 0x6d612581b48b07 0x217c2e8850f10c9)) (q (w 0x260c39b87330dbe 0x11742f0888e8fa3 0x1f463e88763027e 0x143c2e884610bd5) (w 0x1f443f387d30eb6 0x10444bb45eb85aa 0xd9c0da85eb08e2 0x173420b84210506)))) (q (q (q (w 0x6d6125813906ae 0x104628785091139 0x10443ec85151009 0x31c56f85d08823) (w 0x230440345eb8496 0x125c22883f30662 0x242c980ad026a 0x60c52282d50506)) (q (w 0x98c0cd8199031e 0x22d409c84390496 0x1c3c38b86df0e22 0x69c26440ad836a) (w 0x25bc3dc87b50f76 0x2b40ed82d505ae 0x1c3c36186ed0e5a 0x6d412582630336))) (q (q (w 0x66c20885d10272 0xd5c09c824b04c6 0x1c4441c80c8815b 0x76e3ca88050ba2) (w 0x114432b809b01f9 0xcec2a883f30d62 0x23043f18331066a 0x1c643888669116a)) (q (w 0x226409f80e10ba2 0x1fc43ae807907aa 0x11e43ea878f0012 0x17ac0ed80ad08ea) (w 0x6540cc819b0822 0x98c15a8183031e 0x31421c83db04c2 0x6d4125813906ae))))))) (q (q (q (q (q (q (w 0x1f84431875c80f3 0x1c3c396860e8137 0x241a056c7170dbe 0x26c056875b15a6) (w 0x1b7c388883915ca 0xb5440540ad8e2e 0x23fc06b814b1306 0x26fc43187b681c3)) (q (w 0x2b4070809b15c2 0x1c3c38b872d0dbe 0x260c1868538815b 0x116c4c6853881c3) (w 0x178457841db8bc2 0x1fd40edc1db0eb6 0x9f410e433595ca 0x35c0a58acb1016))) (q (q (w 0x1b620a5c24b11fe 0x76c04d87b90fbe 0x174428383350296 0x2044019842d015a) (w 0x1e603c8139036a 0x26e125881712ed 0x3bc056c8e50191 0x66c40481950f32)) (q (w 0x512077c24b04c6 0x15ac0778aff08c2 0x202428586f10ad2 0x98413182b50336) (w 0x1fdc21c835f07b6 0x92c1b387dd0136 0x2c0444b409b901e 0xd5c03c809b1136)))) (q (q (q (w 0x142432040798272 0x4e456c80788137 0x160a03cc7cd0496 0x1e43ff40ef8e5a) (w 0x1b9c39280c880f3 0x12b42858337099a 0x6540cd878f0fe2 0x2bf43e289fb0306)) (q (w 0x108c21b87d50b9e 0x12f20a2c4230fe6 0x92c2178261056a 0x1e409c8357028a) (w 0x190430040798ffe 0x1e603c88148273 0x22e20a2c1770011 0x36c0a5c0d900d6))) (q (q (w 0x28220dac5cd016e 0x220edc4ad0a1a 0x8760d18193119a 0x1dd4566845b1319) (w 0x9f62f0877708f2 0xfbc1aa81931341 0x233c228877b07ea 0x26fc39888390d1e)) (q (w 0xb2c168876f0ed6 0x98415a8b070e9e 0x11e42f0827d04c6 0xa5c12581b50eee) (w 0x11341ec433580f2 0xf6612581b486af 0xcd63e683351025 0x1de43e382971001))))) (q (q (q (q (w 0x267c0774335866a 0x12f638f80ef8d86 0x1012264c4ad1339 0x67c0c885519342) (w 0x170403c89728b07 0x1640a44335866a 0x5262e0897280b3 0xe222f5c0af01b5)) (q (w 0x183e019834b0a5a 0x25da320c50703c5 0x1ac612586578bd6 0xcd23dcc24b11dd) (w 0x1742358c0790d62 0x2bec19a47d18e1e 0x2bc45c80d88fa7 0x92c03c87d30fbf))) (q (q (w 0x1f4e19a86b1005a 0x984090810102d9 0x2bec057808901b2 0x92c03c87d30b26) (w 0x1e619a86b1005a 0x98c0c7819b0aa1 0x195c090c033004e 0x195432c43358496)) (q (w 0x1ec00780a70132 0xfe41f083df023a 0x1c44361882f07fa 0x143c1af85d10e1e) (w 0x1e440a407b878e 0x101400c83f08133 0xb6416b879c814f 0xd061a084cc8aa3)))) (q (q (q (w 0x6ca32ac2b70f0d 0x28f44a041b38ce6 0x133232bc47908b6 0x5dc0e146598306) (w 0x15420e1c50109f6 0xa5c3d746738d82 0xa443e746b18512 0x254c358c6b10f3e)) (q (w 0x1614505479d8132 0xb6432b47d3856a 0x116c51e80e08fc7 0x1e8c3d287a108f2) (w 0x10dc211827d0512 0xd62070c0990f3a 0x1ac43b84017802e 0x202e04c86b084fb))) (q (q (w 0x2bfc3ae87e30eb1 0x236429c47e38ea6 0x195c16f87b3049a 0x108c21b87c50f82) (w 0x1e7c3b887c31016 0x1e9a070c09901c2 0x1f1c3bc80990512 0x10bc35840e181c2)) (q (w 0x2643b6809901c2 0x26413e80e1085e 0x1ec2070c0e1085e 0x6341a0427d8b2a) (w 0x12c33e8236831b 0x1c0c276404b80c6 0x20e43e9868e846f 0x19cc22d89830e62)))))) (q (q (q (q (q (w 0x16fc4b943418132 0x27e2339c7a50caf 0x260c4478731062e 0xc3408f43178bc2) (w 0x19ca08fc5e1062e 0x3841a0809908f2 0x1e7404c87a30ea6 0x14e433943178512)) (q (w 0xd0604c80e10582 0x1e8a095c12b01e5 0xc5c3ce80990682 0x195c56643178512) (w 0x1d3c3608a0b0683 0x19ce18b879d01c2 0xc5c33982c10681 0xc5e3e6879d01c2))) (q (q (w 0x1aac38083b50c7d 0x14a447b43418ada 0xaac09582b0876b 0xaae2de89728257) (w 0x264158c2890f59 0x19f638f86008ce7 0x1dfa355c59312e5 0xd7c54546738ce6)) (q (w 0x4c453747038a26 0xd2c1b38a17081a 0x1db62df8a8507e2 0x1c0a3d3c99d0f11) (w 0x1cdc39a86b30d5e 0xffc55786c48f63 0x14fc3d8894104e2 0x1f04004847906be)))) (q (q (q (w 0xd2c50d81930f8a 0x1e7c0d68ac10eda 0xfc41f784510132 0x1e9a29fc7cb0d56) (w 0x11b415682b50592 0xb7c3d986c1049a 0x21f2156c5e105aa 0x22d426689730306)) (q (w 0x1f1415689410e62 0x1f2428684ad0cae 0xfc41d383310a7e 0x3843e586ab07de) (w 0x1e743b880990f3e 0x1e741558673062e 0x982070c7ff01c2 0x1b5a156c24d0592))) (q (q (w 0xf5c05880db0066 0x6de0db8500862f 0x2c42ed8a810819 0x101a266c5bf07ae) (w 0x238450f453f878a 0x1d61e1804f00ea 0x382339c28d1025 0x28b41ef46ab841a)) (q (w 0x198a36bc6e70d76 0x198e1e5863500fa 0x1eb23b6c6d70e49 0x2643e6879d8ce6) (w 0x195e21186568f4f 0x1f1e04c85390f4a 0xa9410a853d0cc5 0xb2c3df824711fa))))) (q (q (q (q (w 0x182c2e782b50fc6 0x26ec267466385b2 0x133e25b87f1066e 0x93426786f31381) (w 0x15a40fa87f305a6 0x1c7402585530a76 0x4fc18d849b041e 0x11f429c81c901f2)) (q (w 0x1c94373872b0d26 0x182c2b387290dbe 0x116c347871f0e5a 0x18da025c5e1056a) (w 0xe840f4807d0016 0x1c741e5855b0666 0x15a440188fd0c6a 0x1fcc12382a5062a))) (q (q (w 0xb2c155878f0f7e 0x12c3ae866305a2 0x1aec36f860b0c7a 0x11d423e868b0e5a) (w 0x1c7c39287270e52 0x14e434787d5023e 0x195c1b285e108b6 0xad404c87c705b2)) (q (w 0x2e07087a70d56 0x1e9c0058631113d 0x195c3e2400b81c2 0xad43d3800b0a72) (w 0x18c4510400b8d56 0x1e3406487e50097 0x834207875b05a2 0x1f844a087311072)))) (q (q (q (w 0x38414687eb0cae 0x1f0c04c87a305b2 0xd1c03a400b8016 0xcc29789670716) (w 0x484058885a80eb 0x1f606f80d9004e 0xf2e131819b1591 0xdea267c97707aa)) (q (w 0x5b41b3819709ee 0xb4c00480b5145e 0x934127827d0816 0x110418b89770b2a) (w 0xe9c106810908da 0xf441f883ef00fa 0x66c51f407d882e 0x141c28a87a902db))) (q (q (w 0x1eac48089810a9a 0x1ccc275883910be 0x1b042a888510e62 0x11e457887530fa6) (w 0x1ebc3d287a10bc2 0xfbc228811e832f 0x65c3828479085a 0xd7c0d941978f4a)) (q (w 0xffc1cf821102e6 0x1fc54188fd04f2 0x1efc3cc8901048e 0x1a0c34688390d66) (w 0x117c22a86c105a2 0x1d9c39c87310e6e 0x11e42078941023e 0xa3457e820d0fba)))))))) (q (q (q (q (q (q (q (w 0x10b42f082d90392 0x1cc20b9c7d307b6 0x1c144a08ab3155e 0x6ce16c828d0fee) (w 0x6ca108c19b1435 0x5ce3e9819702e6 0x14bc446810901bd 0x20da0cbc89f0066)) (q (w 0x65c1f741b38c62 0x164c0cbc2610796 0x273c1b481b30b2a 0x26403e8173085e) (w 0x1f220b9c00b01c2 0x1534283851502da 0x217c3e589011302 0x1cc439984eb1072))) (q (q (w 0x145442f898082db 0x66c48387c90e4a 0x93436082630eae 0x5b44a082df0f66) (w 0x10bc21687cf0f82 0x4820b6c20d056a 0x4d406f802710ba 0x114423c85e110de)) (q (w 0x1f43e2816d07de 0x1e7c382820d056a 0x38404c800b02e6 0x1f629588f08017) (w 0x19bc2c686ef04e5 0x2661af850b095a 0x98a002c00500f9 0x2c3ff407d8b3e)))) (q (q (q (w 0x149425f81b68017 0x2e00588148243 0x236a0b6c4b909b1 0x89432341738a5e) (w 0x1db42fe41b38112 0x2c3a441b7866e 0x9f614c881284e7 0x107c4b9427384e6)) (q (w 0xab43cb43178b7e 0x1dca156c2d70f7e 0x1f6a18bc777062e 0x1d9218bc3170056) (w 0x24c130837b8596 0xe7e18b80cf01a2 0x191435d86df0936 0x27439587250e52))) (q (q (w 0xc3414187bf0c02 0x178430382d505ae 0x92c022814308b6 0xc2c14a87850b82) (w 0x18ec12480e8881f 0xe7c04980950f7e 0x33c1d980ab01a2 0x126c1078063062e)) (q (w 0x1b7c305831b011a 0x1cb434986450d76 0x1cac39287290d16 0x103c3e986010e3e) (w 0x47c125847d08ea 0xa540a180450f0a 0xc2c139800b0516 0x18e22d85e10c0e))))) (q (q (q (q (w 0x244c1eb81b310c1 0x68c0c980090176 0x1d22046c24b04c6 0x181c185800b00c6) (w 0xa5414b874a80c7 0x2ae12387be812b 0x23d2031c0630ffd 0x45c3b540cf8326)) (q (w 0xb243cb40e99042 0x6ce2e5894c823f 0xaba107c3190011 0xa744cc868700aa) (w 0x58c06f40558f02 0x1a7a139c999005a 0x1dec4c585090a2a 0x641c6428b8eee))) (q (q (w 0x215418cc1a50a66 0x37c25181530382 0x1cac33a81cf0036 0x5dc0d381c90306) (w 0x236c28385c1125e 0x11943b241cf886a 0x2dc05781cf0c02 0x7d42e088610502)) (q (w 0x14344de41cf8496 0x73c409438d895a 0x18c14b87bf0596 0xc3418882d705aa) (w 0x9cc3bf41cf8bc2 0xe7e12585c1086a 0x9cc0de84330821 0xfc47942738502)))) (q (q (q (w 0x9cc145877b007f 0xa0c05b809d0306 0x217c2e8871f0d86 0x9ce23286010e4a) (w 0x1dba145c81f0e9d 0x9cc14582cb1042 0x2bc0bb805510ae 0xe7c12582830502)) (q (w 0x202401f82ae80ab 0x31c3b3819b0d0e 0x60c3df8781053a 0x1df42ab88e8807f) (w 0x54c06b40c78ef6 0x2bc4b788c703a6 0x31c0c781990012 0x66c3bf40c78306))) (q (q (w 0x180439286e7018e 0x7d407c846505a6 0x1dbc165874e84e7 0x1d8417580c68517) (w 0x23a2063c1f505a6 0x1ef446785570dd2 0x60c06382cb0f76 0xfc139828b0336)) (q (w 0x73c1cf80550b96 0xb54031830b13f6 0xb7416d82d905ae 0x1784156830d0622) (w 0x1e0201fc24b0e92 0xfc22940559042 0x288c277403f8cba 0xf8a063c35f1316)))))) (q (q (q (q (q (w 0x255c36641cf8a16 0x21fa139c52513fa 0x140c10f808509ce 0x17044fe841b12ae) (w 0x1efa042c1bd0a4a 0x23c22980f10592 0x1c7c1ef89a9067a 0x119430087250d76)) (q (w 0x6344c183c708fe 0x182c2b487250dce 0x1194300871f0e5a 0x1e5c4e487650582) (w 0x236c28384ad131e 0x3c62f08063086a 0x250c05b81a7046d 0x260c23880f10fea))) (q (q (w 0x180438f86ed0e5a 0x27243b282c108ca 0x17843bf898f0f2e 0xdac25685070496) (w 0x236c27084c50a66 0x26d2078c063086a 0x27406c418d878e 0x22e210fc35f1316)) (q (w 0x87c4c58163013a 0x11c44d387f506be 0x92c361872d1306 0x215a10fc5c1086a) (w 0x56c06c89fb015e 0x87c33e4237886a 0x8dc3b282c108ca 0x201c50187db06ce)))) (q (q (q (w 0x3c403184e10bc2 0x1b2a078c03f0e92 0x8f41ef8a9108c6 0x87c19b86b70e3e) (w 0x1fd41e388070fb6 0xa7434280630fa6 0x76450c8a5b1502 0x10d446d80f10392)) (q (w 0xfc03185cf0b82 0x210a078c74904d2 0x65452e41d98582 0x8f63b08793043f) (w 0x2022156c41d134d 0x265a16bc77b052e 0x64402380090072 0x56c52e82d1033e))) (q (q (w 0x196216dc7670f32 0x1d3c3888a5d116a 0xcdc14b85d10ed6 0x3c4577881285bb) (w 0xe3c23f87f685d7 0x11c42b48555055a 0x1b9c4c1860b1272 0x178438f87250e5a)) (q (w 0xc36270836b06ce 0x3243b3821f0f31 0xa74344830d03b2 0x9a401f80631012) (w 0x7242f080f10e92 0x1740d8429d85d6 0xd7c23f84810aaa 0x1d843ae83371272))))) (q (q (q (q (w 0x60c52e878e8363 0x1fc419b88c10192 0x18415f831a861b 0xcdc37e823d046a) (w 0x35c00d837706f2 0xff403d809d08c6 0x56c18683c706be 0x11c42b482ad0362)) (q (w 0x260c305831503b2 0x1a4c45a88390d4e 0x1c4438b86c30e5a 0x143c2e8870f0e32) (w 0x9a401f8063053a 0xbac0e485e10e92 0x23bc270836b06ce 0x174200dc2eb0496))) (q (q (w 0x1384392885f1036 0x32410f878a80f7 0x99a0d8c7d70eb2 0x2084064823593ca) (w 0x10cc01985eb100e 0x18c03d81d90362 0x6c40988ef0bc2 0x3c4125874905d6)) (q (w 0x92c20e81b48037 0x6fc568828080f7 0x4401c8009009e 0x56c06c80df015e) (w 0x27ec2e084350496 0x11944fa81d881e3 0x201c3b283370363 0x1fd41e380f1047b)))) (q (q (q (w 0x236c29985e10c0e 0xc2c031836b086a 0x92c0318435036a 0x155c0c58ace853b) (w 0x114450242ad8192 0xf1c0d88ad305b6 0x1ec3fb42db86d6 0xcdc28c82ad05b6)) (q (w 0x18c14e87811012 0x295c406429d8bc2 0x204c0318435055b 0x2a54406429d853a) (w 0x13f2175c43505b7 0x2be413382cb06e6 0xc2c2f081b10ece 0x20843fb83c70c0e))) (q (q (w 0xa0414281d7015e 0x20242e581bd066e 0x1ec12582eb101e 0x170421a8a5a85d7) (w 0x1ec1b282eb0bde 0xa761b58063053a 0x2bc023803901ad 0xf7c074819f08a2)) (q (w 0x56c2c38a5d05a2 0x3243a782dd0ed6 0xdac03185e103b2 0x20e44178337052e) (w 0x1dec28a85d10e22 0x87c3ca4047852e 0x1c443b188390192 0x14541e385d10362))))))) (q (q (q (q (q (q (w 0x178440287f3066e 0xb762e58ada82b7 0x1ec14e824b02b6 0x11e14e804700c6) (w 0x17442b3850709f5 0x1c94396885f0c16 0xa7c14581d90e3e 0xa0c56a81c10612)) (q (w 0x114c42b80af1422 0x181c185836504c6 0x12dc2e5836b0496 0x18c3be807b0bc2) (w 0xa5c02388ef053a 0x1f52023c24b053a 0x176a0adc7f7122a 0xa763c08a07086a))) (q (q (w 0xbae03189150fb5 0x36406f80b3123d 0x162186c43302a6 0x1a4c4c1831b0902) (w 0x3e438f872b0e5a 0xb4c06482310cf2 0xc0405781170f32 0x82c0e08281050a)) (q (w 0xbac16b87dd061a 0x124c13184530fa6 0x56c18585e10496 0x203403185cb053a) (w 0xfc3a4801b008e 0x2bbc3a4806300f6 0x203c50187d880b3 0x45e21a8a5680f7)))) (q (q (q (w 0x98c0e0897f10ad 0x56e2e5824b061a 0x1ee03d81170fba 0xa5c3b9815b0ef9) (w 0x11c031805900f6 0x11e01f87490036 0x6c02382dd1019 0x176a00dc7490496)) (q (w 0x257432940478a66 0x16637684ad0e2a 0x1dfa016c02d01bd 0x6c03dc7ad0512) (w 0x1c94373893882b7 0x26b2105c0c90aae 0x1cb4329860d078a 0x7643df871f048e))) (q (q (w 0x82c3cb89e51426 0x1eb440385e1095a 0x16fc52d84cd00ae 0xd9c4068063086a) (w 0x914130405786d6 0x6c4105809913ca 0x201c19b83c70bc2 0x66c43e8a5a8133)) (q (w 0x6c404c87ac8363 0x1fd44068063086a 0x10d40d8405780ae 0x1654464835a8133) (w 0x7662978a190066 0xf6c02b80990fb6 0x6c01f8063086a 0x6c3ce874902b6))))) (q (q (q (q (w 0x16f4397815a807f 0x18c01f8749086a 0x37a00dc01b0f3a 0x6fc0a981a50022) (w 0xa543bf403f8382 0x2664fb876480af 0x1e5c50989c90f7e 0x2034403820b066e)) (q (w 0x15c185878504e6 0x1ee430380630036 0x6c02b830b0f0a 0x31402b802b0fb6) (w 0x3ac04440638036 0x18c40940898172 0x1d2200dc01b0532 0x18e2e08047086a))) (q (q (w 0x17040048237104d 0x56e256898e81d7 0x99a0dfc91b100e 0x1dac168886701d2) (w 0x8de4ba876a8417 0x24ba122c19f12e9 0x279410642898b82 0x2160428a2a853b)) (q (w 0xd7c36186c700b1 0x16fc20d85da80b3 0xdc03e85e485af 0x1d9201bc52b0336) (w 0x248203ec7971392 0x15542fe42dd8b9a 0x68411b42eb88c6 0x195410f8754846f)))) (q (q (q (w 0x2744c54311856e 0xcf63608764862b 0x203a1adc8a504cd 0xeac00b43738b96) (w 0xde63178848802f 0x256a1c7c2cf1111 0x170c555439f9192 0xf8e2e388ea8757)) (q (w 0x1842090c5bd0241 0x171c562440f82c2 0x10ce2168a2e8823 0x13320c6c5b50319) (w 0x95c04444638846 0x73e2da81ce8113 0x28d223ac42112c9 0x173430c447f8b62))) (q (q (w 0x128e2cf8af88903 0x1ec225cc5b509d5 0x16d406344bf8b6a 0x76621b81d8818f) (w 0x253a188c2c10621 0x16d438144cd8b5e 0x139e0978ae889b3 0x11d218cc3190a61)) (q (w 0x171c4be44758a4e 0x160ce800489d7 0x97a188c2bf0621 0x17a4266425f8a16) (w 0x13be0d08582899b 0x172425b8a9b10ad 0x9cc3188a2a89ef 0x21d408b863084e7)))))) (q (q (q (q (w 0x8a611489fc822f 0x4a2043c08706ad 0x108c0da41298b96 0x1eb412587490fea) (w 0xd5e00d85b30b62 0x98418482a709ed 0x2153c4e704c6 0x704153880915a6)) (q (w 0xa0c40087dd0f02 0x108412581291422 0x1ebc05b83d9083a 0xd5c3a589c7101e) (w 0x16942bc85af0b66 0xa9e303830b0036 0x98a184c5a70035 0x7240df43578346))) (q (q (w 0x1f7a0dfc4e10bc2 0x6441868009009e 0x10a44fd8063033e 0xa9c3f488130f2e) (w 0x13840e481bf0496 0x181c18585af0016 0x241413140638e92 0x92c185806304c2)) (q (w 0x3e43a484e10392 0x6fc2e08812837f 0x68c0758812837f 0x98413181930342) (w 0x13840e4824b00c6 0xc2c2d787490016 0x21b43b340638c0e 0x6fc03185c10fd6)))) (q (q (q (w 0x16bc3a4800b054e 0x56a031c6070616 0x52c2f540eb8a1a 0x152a0a5c857015e) (w 0x2aec305415b8ac2 0x1144300871f0e5a 0x54c06f806f094a 0xc0402984910ace)) (q (w 0xa040eb850505aa 0x16741e9803f05a6 0x3c405384ef06ca 0x181c185880d122a) (w 0x98c13085e10392 0x1fa41258435036a 0x18c15388130fa6 0x21cc3f3403f8e92))) (w 0x98a078c289022e 0x3c43f584290296 0xa9c303830b007e 0xfe3a480630496)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36875964177444977156522025),(2,75264118804708954087825541),(5,1144037463540572278),(11,125357748953229),(13,69826907906113),(15,99135754568056224639950865),(17,972865490711093381),(18,8560158537849054044293),(21,136902687924376),(22,972870438983245969),(27,9187509982984530083992),(31,609134508157840772246878363672),(33,47189459978138878384724701075998933008),(34,572010484829167641),(35,75264709105048204342788264),(37,9372067511660782813353),(42,1116983427096051752),(43,11274821657),(44,68626385208281711219426285001946841161),(45,1121506819476275264),(46,12101532526851584983057),(47,4501388405037460594713),(49,55313042260852591464620056),(58,41376886877676773881656363538500100249),(60,76775054551665718510739574),(61,12215189569),(62,12281282588),(63,427414925790639929054041973843213276119063),(64,117658147291287),(66,76775977064532881213563032),(67,117661972979867),(68,945856537733341331),(70,76775977055520185004802231),(74,136349642924073),(76,702608275677863961),(77,1715937986401329253),(83,8412688192243150422181),(85,12482699315),(86,1724948483049791533),(94,7932969247040450445456),(95,4990037328446152376214733440073880),(99,272378244514514779922241994774),(100,1711437684167680045),(101,14093884482798926389303),(102,140204444033176),(103,129757943210147),(105,74356944617484283339317401),(112,76775054551657472173531254),(116,90719507546152),(117,4501469480276449402921),(118,9076667381809801404573),(119,8377088290750267007067692016001094),(137,14093884496544901898271),(138,124826276785104381853261853),(143,12685107244),(144,1121523314097201315),(147,12282306604),(148,1040432131183288470),(149,619035913036677177452637946002),(155,141303956119616),(156,4501550554418208538684),(162,91820295078020),(163,19344510362924130330935312),(164,9372067508911466873015),(166,36876222386826011943870489),(173,75566645434564681091350698),(174,118757927362696),(180,1720444884563640414),(181,1008911880453062808),(182,1062978720246833316),(184,4686017995155304054844),(185,1121515067961434281),(186,124825206662251983023669283),(190,9224480037823776596131),(192,141303955857534),(195,13134568226422339739683),(196,302088805383599448223119802413),(198,12618036868861838139465),(203,5050854845789285638649874839052441),(216,136904567357609),(217,1040435979809603753),(218,972895729294393497),(219,36876222449880256695836708),(220,1148518522240229545),(225,609136625549358428175966994597),(229,849262534061933689622128803881),(231,31133566489239492302782484),(236,9187505485984119988377),(237,1603338098971090985),(245,107598235323386772274618404),(249,7261949424761318277198634274832406),(251,141303955308608),(256,1076490616761196721),(261,92369513185320),(262,1540265),(263,9076653868810956324996),(264,125908578640041),(268,14093884496544902397999),(270,1031443076219437221),(271,11611218077),(272,105014837387408),(273,131403183644834),(276,1121523313090568345),(277,11006386237),(279,8560320671284265549957),(281,742796666782169733297973993489),(282,11006214172),(283,8449451054008323375144),(286,68914527651670749625262145),(287,1153061705292816544),(288,8560194579840548241553),(289,797232803100295327),(290,12550774917),(301,9408708775686597656746),(303,31133566511757491043901476),(311,32040260867454665727688722),(313,9372067512758146883753),(318,16643530777),(319,7010587004609315913865),(323,869295345141883030),(325,851272692442398748),(334,11341758492),(339,572023129078505496),(340,130306423800013),(341,9372067512760294637760),(342,136904567357542),(343,220455168622608),(344,12214345769),(363,136904768757975),(365,136903694557286),(366,968374537145335961),(372,19345137664825822487494672),(373,1711434935388774477),(374,240189082819596848264777154576),(376,1148520721598988442),(377,12282388612),(379,9187514482736806297750),(388,69827109232705),(392,102265923313725),(393,1148518522240098451),(394,12618253054838091456582),(395,628948803854250310033870487592),(396,317181385900117708693969229146950726860936),(403,7121298999746992775321),(410,972894629782691993),(414,1531932),(416,274854729019146898384798203934),(422,990910679573143685),(423,8560320698774203957381),(427,15369388165),(429,12617850924),(441,1117028509555818598),(444,1121523865665151129),(445,12685107228),(454,13134568225872583958569),(455,16577470621),(463,136904768659655),(464,128452353245149422426816524),(466,8560284664479895593158),(469,1148547113099509926),(474,9187541524128665870537),(484,208913719320605),(485,7969952822025300361385),(487,3911101602428839280644),(492,118761685704857),(494,166077403361106128383645356489609153118229),(497,140200283398294),(512,127558718357668),(514,8412688192243150422148),(516,123159329734831),(519,869287647083937937),(520,9408965504507206623407),(537,959382182840967301),(543,12986944727638082101280),(545,9076793500193768792262),(553,1540279),(555,12986944727088997072925),(556,302090014420140063540294221884),(561,1121514516057890963),(567,129207449059484),(570,8523364146487770816665),(573,11946762340),(575,12618144956902162473030),(576,77682892722613246647263385),(581,633902378359595173931600167056),(591,139653413257335),(593,127008828104850),(599,12953510045),(604,1724945184649306185),(606,7728051183433413553501379974848582),(607,115758447680766126273667110),(612,36876074884939812398538793),(614,4685954936512707018802),(615,972894630923616425),(619,136904634474695),(620,886468435086361993005005873190),(627,7379557914880458875033),(629,9408663734191557648528),(631,972894630923575461),(639,900812295525097609),(641,9187550532425552830630),(653,109959283810345),(668,572010484829167676),(671,9076798002144061472851),(676,11945738268),(688,15906668716),(690,1121523313090568348),(703,1720444882952634419),(706,1540283),(711,1153061708313116862),(712,64382015229984645896618120),(746,1153058409308397769),(760,38386973832960382815485977),(764,3984933613069609967641),(775,69218973125754597615673497),(778,1343635),(785,7969961814378463568008),(786,140200551833744),(794,970660447901533819813868453904),(795,216056316706820),(796,218255339962372),(798,12986944727637813633041),(799,224853215133712),(800,792726454156722281),(801,2892119),(804,213858098855952),(805,215507366297616),(806,126034132481866612198375459),(807,1031434826929193113),(808,126035018123768025208995866),(809,15237560108916392214578),(813,3252503),(816,125907034849453),(818,8560194570494699405465),(819,616564265785070709825361739938),(820,3547421),(821,1031449123533430937),(822,98227584175565337524371472),(823,15385134061506068627506),(824,14056968488198980911154),(825,16643530807),(827,3219755),(828,36875964010791448099495948),(829,3547437),(831,3383607),(832,32644797613791066267918396),(837,3383611),(838,3547451),(839,208915732856892),(840,12550742060),(841,3547457),(842,178677485207623),(843,972888030967963793),(844,8560194570494699421849),(845,3252549),(846,3219821),(847,3763460089245669244944),(848,3318087),(850,3481929),(852,1044961022799282245),(854,217710416576588),(855,3481959),(856,136352328237097),(857,3514711),(860,1697907642758365244),(861,3449173),(863,1878051627853185084),(864,1532061),(865,3383639),(869,216061149134924),(871,9224480051571094864050),(875,127243427466073787505082404),(879,3514721),(880,1148547663124029610),(881,534836342184368728903346888740),(882,13909331477518141374500),(883,3449189),(884,3121509),(885,118757524684833),(886,3383655),(888,38387453524891685003911241),(891,92369177813047),(892,1153058409308422345),(898,14295916713),(899,12617793668),(900,12617883811),(901,129207650459804),(902,38387305919409498479771664),(905,9076766462650871070867),(906,108203214751036998446268454),(909,14093884496543493054526),(912,7140254967139149950700523096711237),(913,131407344877745),(918,3383679),(930,1058471270181019780),(936,229255422902332),(943,136904768676053),(948,1724948483049750573),(962,12886392857),(968,102762421346442267177754649),(973,1121518917460353237),(988,15369429161),(1000,226507516461160),(1001,532541),(1015,8707908163812835532953),(1021,1107991623756079270),(1036,92919806705796),(1037,126459139006569),(1038,7121204412059384684677),(1040,11342749842),(1041,123706736386205),(1042,17114816716),(1044,1697926885285527597),(1045,208914457526331),(1046,3911115109376611991556),(1047,3416405),(1048,3481957),(1049,1053968771944571045),(1050,1026915284316102803),(1051,1153058410315030681),(1052,3416445),(1053,1585320401456857117),(1054,106114550341785),(1055,574473397570472579473670979748),(1056,70126147164364328548991108),(1058,70126147101307334279970948),(1059,120960776315027),(1061,9224480046622621474994),(1062,3449175),(1063,76775866397583089350754502),(1065,1148524020133937302),(1067,15369281682),(1068,12987079838376689066016),(1069,12013682820),(1070,1466500),(1071,3449209),(1072,136901949841558),(1073,12986944728738130567197),(1075,1540243),(1076,9076770979996407218326),(1077,631423777423076956279640989874),(1079,4501442454832206544928),(1080,1121531562716471449),(1081,9482747985449224675481),(1082,140754200355045),(1083,140204444549313),(1084,1607852144429072444),(1085,8560320693827207323812),(1087,74356833937019841417511058),(1088,136903761911961),(1089,3911115109377417396240),(1090,115457101795695840444506167),(1091,140754200223957),(1092,2023612),(1093,9224480051569819533475),(1096,1153058409174204585),(1097,140754200232119),(1098,900812295256481924),(1100,959364587500781715),(1103,1153058407294771353),(1104,12617998500),(1105,1121531562515169481),(1106,11342749740),(1107,97318120980524),(1108,12544222866020157857812),(1109,12544240881519320178708),(1110,201763470950416),(1111,120960977666261),(1112,119310501748832),(1113,65289890285392778077814920),(1114,3416421),(1115,106114751733918),(1116,9076622340864248823952),(1117,77380661294717442215755945),(1119,9445881521099196866743),(1121,8560320698775009566884),(1122,196271013724252),(1124,16712130759),(1125,208913383784507),(1126,118761551593619),(1127,1711437684167639085),(1128,12617965732),(1129,12214804545),(1130,125357748199465),(1131,1148518522240098454),(1132,1458237),(1133,136904768684215),(1134,95668317429913),(1135,1107991623756079254),(1137,140200686117008),(1138,3137917),(1139,11946762373),(1140,13134626775416653520932),(1142,1121526065091354788),(1143,15369388201),(1147,8707908163813708046537),(1148,12953395357),(1149,4501442450983446085652),(1150,94905362591999278646181930),(1151,761194658957279377),(1152,208915732987964),(1153,139653413519479),(1155,1711437683899203613),(1156,8523265057399155925136),(1157,8560320698775009304709),(1158,1040457422299799716),(1159,97318457319582),(1160,141303955062848),(1163,12953542820),(1164,9445602264932320223377),(1166,114861087431616193936982052),(1167,905319193217540233),(1169,102815948365981),(1170,940942028239799860733904650276),(1171,119859250946199),(1172,11437553315291882373142),(1173,8707903660214080315556),(1174,8117436690524915572876),(1176,9445854497301805596873),(1177,140754200223897),(1179,968378385771675801),(1180,13134568225872584286281),(1181,102762421346442267177754644),(1182,1121531562649264281),(1183,1121531560635736217),(1184,1720444883154165822),(1186,139650191532151),(1187,1121502422638190758),(1188,125906699305129),(1189,36574359961389869262741540),(1192,2988714853098133372944),(1194,9187509997279993208996),(1196,382851052262891545),(1199,1531291499445788692),(1200,8597173647378755453093),(1201,3800475185030400983044),(1203,9187383881097264046233),(1204,267426484283635823224025587732),(1205,12953354397),(1206,118761551593636),(1207,104465886920854),(1208,1112510068736827588),(1212,4501442454830058831901),(1213,15369461933),(1216,206716307046487),(1217,1720444884563509310),(1218,12618104424505784590406),(1219,8560194570494699421841),(1220,15301713965),(1223,36876074875930964211900457),(1224,1035937876733272169),(1225,106115691372688),(1226,9076653868811560542377),(1229,1531274456680013844),(1230,36876074875930963876356137),(1232,117112149655684),(1233,207266130002012),(1234,972888031773327513),(1236,4501419931885596278804),(1237,196270074069052),(1239,125352446599209),(1240,9187478466035421749398),(1241,12544222866021097381913),(1242,103367511472574634396368969),(1243,14021056770475804819476),(1244,616568496988352207100021350550),(1246,107598382910851810972770345),(1247,14093884482798926438459),(1249,140754200363191),(1250,3345258796717459880927393157022775789674954756),(1251,1144050659156230263),(1252,12282339485),(1253,136904701567177),(1254,136904567349449),(1255,1121523315103834265),(1258,487326889899282490291595814244302061297734),(1259,562205623273948927328412147479558953918485),(1260,12618117933655130808342),(1261,140200686051494),(1262,9445881489759759949984),(1263,1532068),(1264,106115556016156),(1265,12684861484),(1266,12683935772),(1267,115457101795695841518247991),(1268,12953559068),(1269,1121531562649362633),(1270,208912914014237),(1271,13134563722822712401961),(1272,15369789542),(1273,1044961020786016358),(1274,1715922041267961924),(1277,1499300),(1279,1876156),(1280,1044961020786253997),(1284,13134550210374361522217),(1286,869298644414054428),(1287,8560320693277451428004),(1289,12550774953),(1290,9445881521099733590183),(1291,1121518367436087494),(1292,1121531561642631337),(1293,125908578640036),(1294,15369470121),(1296,140754200338601),(1298,1153058410315129045),(1299,2810197),(1300,35666780080896418228256788),(1301,140754200354985),(1304,7969952822022146015365),(1305,9224480051571229081778),(1307,6751994776918835347548),(1308,544994935519862876),(1309,292183169190877664491053121606),(1310,948297736983371661381382873161),(1312,9482702919763586662558),(1313,1585320401456832537),(1315,14362271847),(1316,1121531561441304745),(1317,118761551593565),(1318,1153058410315161769),(1319,1153058408100192409),(1320,140204578652364),(1322,1148554808472903833),(1323,136904701681880),(1324,972883632921452694),(1325,1121531562515169449),(1327,140204444491929),(1328,1697926885017313342),(1329,12214788199),(1330,136903627710633),(1331,140204444418241),(1332,1769961385082691605),(1333,4685887372622691860540),(1336,9187487473235683451049),(1337,100609542119447),(1338,633902378359595182176460923042),(1339,15369511069),(1340,136904298913985),(1341,1121523865665339585),(1342,12617851045),(1343,1026922981165473850),(1344,136904835653801),(1346,136903963369685),(1347,9224480048271284650147),(1348,12953428137),(1350,1053968221517553861),(1351,968391031162069145),(1353,777463219196379063835288641562),(1355,108312969625746),(1356,141304358969440),(1357,9224480046622352752787),(1358,1531271707766267924),(1359,990909029500354713),(1360,631425288764845945698136006820),(1361,12214345753),(1362,125357748330601),(1363,9408947492308190380210),(1364,136354878636151),(1366,16712130686),(1368,124826276897697671206838327),(1371,68916741670855888258465945),(1372,14362337399),(1373,17047404663),(1374,8117364617537714864273),(1375,1148518522240098457),(1376,1031443076219551877),(1377,77380661366792628439670935),(1379,963875884648546329),(1385,1499197),(1387,1720480069539602519),(1390,15237582615368918638651),(1394,12550856861),(1397,14020363257919396651048),(1398,1343549),(1399,11275280449),(1400,549492487161913373),(1401,572010484829003805),(1402,990909030104080517),(1403,1693419988264460329),(1406,8006850782430895980628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478386,get4 s2478386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c62ec842315f9 0x1fac4e3841707b1 0x38431885b101e2 0xa9c303830b007e) (w 0xdca01fc7490392 0xfe031803f0b82 0x1fa421783350efd 0x18e1538749007e)) (q (w 0x105c21489c700f1 0x18c3f58781066a 0x181c185803f0e92 0xa9c3f4403f854e) (w 0x72401f807a80c7 0x386277826280f3 0x1012078c2ab093d 0x65a08bc033004e))) (q (q (w 0x10bc2ca85931192 0x45c25080de8297 0x292426785a107de 0x1dfc0d8814b106e) (w 0x2a0a5c42f0616 0x181c185814b01e2 0xfc0318079085e 0x1fa201fc8130e92)) (q (w 0x272411e40638036 0xfa03cc7ad0f2e 0x106c16d40f180ae 0x3c403185af1572) (w 0x23544c780788297 0x15e42bd857d0b66 0x6c403877f0fb6 0xcdc18b40798fd2)))) (q (q (q (w 0x1f4c3ff845b14d6 0x72406286070616 0x54e40385b10afa 0x54c3f382730f45) (w 0xc2c03185af0b66 0x1e40a5803f0c0e 0x27e04f83fc80f3 0x5220a5c295007d)) (q (w 0x133c0234149882a 0x54e21385c10496 0x65e3ff8af30fe9 0xd7c23c84bd0191) (w 0x1dfc3ff87f5053a 0x54c0cb850b0b5e 0x2143bf419789c2 0x31430381530363))) (q (q (w 0x1fcc57987fc82a7 0x1de45798776837f 0x6fe07c81bf0aca 0x1efc3ca80ad137d) (w 0x92c13082cb05a2 0x2b63f987630ffa 0x3241458add0e3d 0x1ddc3a7820b04c2)) (q (w 0xb2c52040c98ef2 0x6f409782610a06 0x28ac09481b30aca 0x2b4185824b0192) (w 0xd940cb8153037e 0x2b60a58079007e 0xf4412583cb008d 0x11e27085c1082a))))) (q (q (q (q (w 0x31430381b11019 0x181c18580470292 0x11c05687da808f 0x11e0a58079007e) (w 0x11c1858785007d 0x240c0314047900e 0x1eb2031c08505ae 0x1fa403cc01b0b66)) (q (w 0x14ac3038062810b 0xfc0628057010a 0xa543ba4063808e 0x17c1458452810b) (w 0xa7c2f082950fa6 0x21403c801b0afa 0xc2c0468ac680bf 0x1e1400d85b10c0e))) (q (q (w 0xfc02f87e90616 0x181c185804b008e 0x1daa00dc063008e 0x285c3fa405f846e) (w 0x1e60d089fa80c7 0x842042c19b13bd 0x6c02380f1084e 0xc2c303804a8037)) (q (w 0x23642d82628097 0x11c00d804b01e1 0x192435a83ba8037 0x6e00d8812808f) (w 0xd9a025c15f1171 0x15fc54940ad94ae 0x3262f680e308fa 0xfc062802b00ad)))) (q (q (q (w 0x44507401b8036 0xe241c2806f006a 0x6443cb40358696 0xd2071c009007f) (w 0x204a01ac42b0a52 0x92c49b401b8036 0x526184801a81e3 0x38e0cf886701c5)) (q (w 0x1fa20a5c5150ba1 0xafc02f41538292 0x17e15a824d1292 0x17c18882b70edd) (w 0x9240f488fc80bf 0x65e2fb881482bf 0x18820d8ca991029 0x6644fd41bf8c66))) (q (q (w 0x22ac513818c83af 0x8de26185a28417 0xa02043c08705e1 0x18a42ec423d844e) (w 0xc0c14042738ffe 0x18942b9861e8513 0x2a72145c5c700a6 0x33402b42a78126)) (q (w 0x52440a827d018a 0x56e30b815a8293 0x289213eca250ffd 0xaae3038aad0c52) (w 0x2a820d9c1b31019 0xb4c13342b78b2e 0x9dc38a42d793be 0xbc62568a3684ef)))))) (q (q (q (q (q (w 0x6940018a7510fd 0xc0612585c713f6 0x1372184c24b0795 0x95c389430d951a) (w 0x296c54080be8623 0x2fe20a8a190ebe 0x3a20b6c55f02d9 0x22b42b7431790ce)) (q (w 0xeee125828086e7 0x124631386290919 0x2e0b1883d0015 0xa020a3c30f028d) (w 0x37a187c17702f6 0xf4c07b449f8852 0x74c03b44a187aa 0x18940bb81a503a2))) (q (q (w 0x249c1688283050a 0x171c125810d021e 0x22640a2828483a7 0x11241ca8236828b) (w 0x18cc45d4237891a 0x9ec0de82370893 0x1c4035837f03c2 0x33405d816f087a)) (q (w 0xfcc00488990112 0x1c140cc818f07de 0x40408488dd1046 0x92c22981b904c6) (w 0x692035c4af0b8e 0x98c168810915ea 0x17cc519407184c2 0x1296044800886ff)))) (q (q (q (w 0x1c6035824b00e1 0x15841d786e1072d 0x13c03981c503e2 0x5bc09188b880e7) (w 0x41c004801900e6 0x27ec43f82d10212 0x171c1258ae508a6 0xf4c1ea806b095e)) (q (w 0xa543a5407180e2 0x1cf202ac7cf00aa 0x1d0a039c299052e 0x1ce03987710536) (w 0x1872083c5e701d5 0x104c215848d0c66 0x151423483f1095e 0x171c12585f30b46))) (q (q (w 0xfcc2358467072e 0x33421e416f87aa 0x4140d28899015e 0x27ec003800305a2) (w 0xebe229824b08d2 0x2ec44c810510cd 0xfcc1f8816f075e 0x5be183824b07aa)) (q (w 0x6fa0bec82502f9 0x151430e41bf88d2 0x142409c43af8c66 0x1b3c3e587c90b52) (w 0xe5c2f385f306fe 0xa643a344bd8f66 0x4e42d48aa9082e 0x155c3a844dd8b9e))))) (q (q (q (q (w 0x17443c387bb0e22 0x137626e85790bce 0x5bc05d8237037d 0x12bc12580891132) (w 0x114c08284690b8e 0xb4426e84bc837f 0x11ac22982b50596 0x12bc2e3845108ce)) (q (w 0x8dc1d744bd8496 0x22642f980bb0b46 0x642528009072e 0x171c257824b02fa) (w 0x414235846708d2 0x12961f883af88a6 0x180430285e714fd 0x12f4252826289bb))) (q (q (w 0xe5a25ec24b0b9e 0x11ac25e84ef86fe 0x12f612585c708ce 0x1376388883909b9) (w 0x75c4c8843300e5 0x222c1cb44f7895e 0x6fa27eca510012 0xe5c2f98263075e)) (q (w 0x13bc27b84fd000e 0x119c23585cf097a 0xe5a0dfc24b0b8e 0x92c0df83af954e) (w 0x6fe23584670b8e 0x119c2e3824b075d 0xc1424843af88d6 0xc0443f81c500a2)))) (q (q (q (w 0x641f88415085e 0x75c2e3824b13f6 0x203c08388088603 0xc043e787810f32) (w 0x1514260800903ae 0xe5c2f9837f0b46 0x41e3df85c70496 0xfac1ac81730949)) (q (w 0x6942a2862702de 0x2ec13185a3046e 0xe5c44c85f306fe 0x41c00180070112) (w 0x12bc12581bf075e 0x11ac23384690b8e 0x114c08282d10596 0xc6420481c4820b))) (q (q (w 0x1b840e081f0820f 0x37c2b0887f020e 0x27ec46d80110346 0x204c0eb85c70496) (w 0x64c0ad41078012 0x27ec449830f02f2 0xb2c23481071026 0x1674229810905a2)) (q (w 0xe5c1f383d507a2 0x11ac23381050b32 0x13742e841078b8e 0xd941d589911552) (w 0x5dc312887f0d2e 0x56e2e385cf061e 0x2400880df00e5 0x98c382885702b6))))))) (q (q (q (q (q (q (w 0xb2c15a8451095e 0xf44229810905a2 0x4141cb83e707aa 0x41c125846b08ce) (w 0x41e118877e820b 0xfca084c9270219 0x1cc02a415b90d6 0xc3c18288dd00ab)) (q (w 0x74c03581a5000e 0x5c1ac83910746 0xb2c2e38105095e 0x98c00c826105a2) (w 0x1a5c06040738496 0x189414283d107d2 0xc3c0bb817d060e 0x171c1258263000e))) (q (q (w 0x20455e416f868e 0x11220bec28503c2 0x1dc081889904f6 0x5f40de81d1046e) (w 0x10b41c0842506fa 0xfbc4b080530826 0x6e403587050112 0xd1c0b781a5152e)) (q (w 0x171c08284af00e6 0x98c00c826105a2 0x5bc0d240738496 0x98416885c71492) (w 0x1cc12582630032 0x30418288dc8113 0x514003830f0246 0x74c0358101034a)))) (q (q (q (w 0x5c1ac83910746 0x4140398a850112 0x98416882cb0b8e 0x5e12582630032) (w 0x134c54b83d502b5 0x98c08280170326 0x3da00bc5c70496 0x1c4086808111ae)) (q (w 0xfd416582ab085e 0x69400a83d307a2 0x215c382826105a2 0x41400b83f307aa) (w 0x43200cc24b04c6 0x1ae0a788d70102 0x1284060804b0219 0xf442e3843d00d6))) (q (q (w 0x42406b404b87aa 0x64025406b81a6 0x694008801500d6 0xf5442b870505a2) (w 0xfd41f983d304c6 0x41413082cb002e 0x15200cc24b0b8e 0x5403580190856)) (q (w 0xb2c25781a50022 0x1c141e9826105a2 0xfcc1ea885707ea 0x98c2e38105002e) (w 0x179c02c40198496 0x1dcc3bb877d0e1e 0xa5c2e8877b0ede 0x179c264404b9322))))) (q (q (q (q (w 0x1ecc3e487710f96 0x12e4c8804b0f12 0x1e042f382310cf1 0x1f3c3df87991012) (w 0xe5c1d58aa90096 0x1ac1b2803d0092 0x21fc06a8a9f085e 0xc3c0bb8625050a)) (q (w 0xf4c38288570032 0xfd41e283d107aa 0xb2c168801707e6 0x4141308263056a) (w 0x5e12584af0b8e 0x247200cc8b301b5 0xc5c46840498aae 0x15623081388097))) (q (q (w 0x7e202cc5191411 0x10c035c1e7045a 0x1cac334867b0466 0xae42ab85e70c06) (w 0x182a021c13b08c2 0x1c617082a3042a 0x10ac01a88c91261 0x108c2df8a5a80e7)) (q (w 0x1fb40a4874c8103 0x155c0db40898036 0xa9408c860c81a7 0x171c14440d585c6) (w 0x40623c83fe81ef 0x40e4178839136d 0x4162f1854f0bf9 0x24f2084c2c30c09)))) (q (q (q (w 0x8040f141198b7a 0x4c00c414586a6 0x56e3388602829f 0x5be488853903ed) (w 0x76a0bec6d91485 0xb2c3ab41b78dd2 0x19bc2ad8962837f 0x26e20e8c8390c06)) (q (w 0x179c32941d38496 0x78605b83e283af 0x13420f1c5ed13cd 0x79e2ac81fb073a) (w 0x133a0f8c2510795 0x227c41b81fb8b2a 0x28c42024215885e 0xfe408083c5013a))) (q (q (w 0x11e42d7836b06be 0x5cc03a422d898a 0x296a03ac9cf085e 0x1f6c116880703f6) (w 0xda439b86b300ea 0x20544e783f71282 0x123a116c42f14aa 0x21a420380b50f36)) (q (w 0x1d7c1e885bf1502 0x4dc488822d0fea 0x29544e78215101a 0x85618587e9085e) (w 0x1d7c2df88730a65 0x29641e48764845b 0x4044a3809d0f7e 0x6b441c86b30f5a)))))) (q (q (q (q (q (w 0x12fc3988737034e 0x1fd423c894106be 0x1dfc40685af045a 0x1f6c52a8815085e) (w 0x20ea116c30b1222 0x8de52c87650dd6 0xf243df824d01c1 0x1d940ac8ab681c3)) (q (w 0x161c504879701c2 0x8dc04e83fb078a 0x22d441c86b30dbe 0x11e44a087310e6e) (w 0x205421787f51576 0x2354185891114aa 0xc9413340e1900e 0xfc4202801301be))) (q (q (w 0x295c07083d1014e 0x386217877f045a 0x14cc1f884d51435 0x20dc2ee85930b7a) (w 0xfc2070c42f01c2 0xde42c9849f0706 0x1ffc4888a2502ca 0x99a116c42f0616)) (q (w 0x38e3cb82cd01c6 0x5ec11bc4330011 0x99c13088670b42 0x153429487ee82f7) (w 0x20e40ed8605100e 0x25042308731116a 0x205415a82cf0eca 0x38c116880d14aa)))) (q (q (q (w 0x1fd4070877f02f6 0x76c2ab88c4845b 0x178454280e308a2 0x203411689cd100e) (w 0x38452a88150efe 0x8b42de89ea845b 0x53a070c7e901c2 0xe20283f10006)) (q (w 0x1640a7c55710f1 0x8b63b4894080b3 0x76a070c21501c1 0x2bc141414f829e) (w 0xbec078421585f6 0xf5c058840c84f7 0xa1625b892a8163 0x77e019852703bd))) (q (q (w 0xd0a144ca390995 0x20e449242a3801e 0x62c02442ab916a 0x1252024c839116a) (w 0x18ac31042cb876e 0x23fc2754301955a 0x32212bc0af04ae 0x12438840c985c6)) (q (w 0x10e0c58042860f 0xc5e2df841f0bb1 0x221212dc24d04b5 0x94444c43198bda) (w 0x21cc38588328687 0x20dc3608263150a 0x17dc1e885a314be 0x21cc41b4347849a))))) (q (q (q (q (w 0x40e081871086f3 0xfba1bec42f0bb9 0x8ba1bfc3d1082e 0xbbc193422f804e) (w 0x238c2454327858e 0x108431143818b8a 0xeae216860e873b 0x1eb21d7c45b1195)) (q (w 0x1d243bf83cb851e 0xf9e232813887af 0x20321f4c4790631 0x13841b343eb90ea) (w 0xda6270836886cf 0x20ca1fcc4e10985 0x13e440643fb89c2 0x104e279880c8813))) (q (q (w 0x203221ec4e11035 0x1404406444989f6 0x122e282880c88cf 0x15d20e3c4e1038d) (w 0x13840e2449189c2 0x127e28f880c838b 0x2032252c5231019 0x149c40644b78b96)) (q (w 0x12fe290880c897b 0x2032260c5bd1019 0x170c40644c38b92 0x132e28e880c8993) (w 0x2032269c4e10a65 0x15c440641bd837a 0x13ae27a880c89bb 0x20321b1c3631019)))) (q (q (q (w 0x70440641bb8376 0x13be486880c8383 0xbda279c8ed1019 0x242440642f789c2) (w 0x13de333880c89eb 0x203227cca2b1019 0x272c40644fb8baa 0x1406427880c89fb)) (q (w 0x203226bc4e109ad 0x273c40645038aca 0x11d623a880c8a0b 0x2032208c4111019) (w 0x128c40641c38386 0x1627080048947 0x2032090c1211019 0x8a440641298252))) (q (q (w 0x146637c880c8453 0x2032145c28b1019 0xa1440641df83be 0x46608c880c850b) (w 0x1c8a0e9c4e103a5 0x13841a3451d89c2 0x176426984c0868f 0xb143df44e18bba)) (q (w 0x14864af86028a3f 0x125a280c5d30a01 0x136a089c47d0226 0x176223ec9f10996) (w 0x1eb2240c4230902 0x1d22291c5ad0496 0x168a292c81301c2 0x4aa261c3d10986)))))))) (q (q (q (q (q (q (q (w 0x4ae00381ef1246 0x9820f7c4a90ffd 0x243a129c253058a 0x12a6195821b0246) (w 0x18e238847900c5 0x245c0d385f10f7d 0x1d241eb819b006e 0x147a293c7ad0fea)) (q (w 0xde4292888905be 0x6044888527018a 0x1eb42e783db0616 0x149e06683d68a3f) (w 0x6c40a8aad06f2 0x147e2e7851f0f9a 0x7ce36186ed03e5 0x11e4077817d0ec9))) (q (q (w 0x1f340fb8911095e 0x1ee43bf851300ae 0x147c2e083790e92 0x1f6c3fa835f148e) (w 0x6a425a864c82fb 0x1574124818503d2 0xa3c34e8a6905d2 0x125c08981470c96)) (q (w 0xecc41c86d90bfa 0x1b0c0e5860d076e 0x28f45148a3b0d8a 0xf1c23f853908b6) (w 0xd7c23c85e1148e 0x144c37885690ad6 0xa8417441858fea 0x220c14783cd0ca2)))) (q (q (q (w 0x1ccc3068113028e 0x15ac52386c5109a 0x125c28986f10ad2 0x11e424a83b30596) (w 0x44444141478fea 0xecc0a38101130a 0x291c24a84970596 0x15a42b5835f08f2)) (q (w 0x51e3fa85130de2 0x1d240d4c42f01b1 0x4d4088864b0282 0x46c2924111813a) (w 0x12641db88830142 0x1b2c3f485cf0222 0xb8c12987be8143 0x183431a88830f5a))) (q (q (w 0x21343528733003e 0x1b2c05081010d92 0x291c0a3845508be 0xd7c23c85e10f9a) (w 0x144c37885690ad6 0x1612088c1850fea 0x46e3e687bf058e 0x1ccc1f484af0f59)) (q (w 0x46e3e6811b109a 0x18240a0c5690141 0x51e23c85af0432 0x69c2b4853709e1) (w 0xb54170896f0142 0x1cd434686af00fe 0x28c3d681470e72 0xd7c23c85af013a))))) (q (q (q (q (w 0x16bc08d891080ff 0x29f448b40a183ee 0xa7415a82bb0f7e 0x3e43e681110efe) (w 0x46e2178a588223 0x1eb43df85c101d9 0x46c3a480a300fe 0x1fe04e87e901f2)) (q (w 0x136437881ab0281 0x1abc03f877f0a26 0x17fc22f81470e6a 0x26142c581110d1e) (w 0x2844da818d0202 0xfdc2d785e10f9a 0xd7c0fb891108f2 0x1fe38f86d90fb6))) (q (q (w 0x20ec3a481350351 0x1eb2050c6d91486 0x5f4430880704ee 0x1bb4396860d05aa) (w 0x2743ed835f0142 0x11e41fb85af0bc2 0x1d2405187ac8143 0x10ac03a817301db)) (q (w 0x1d61fb83690142 0x10543af8a8110d1 0x3bc07640a18b7e 0x1d43b2807f0236) (w 0x4dc488835f08f2 0x176428387db03ee 0x1fd418585db1492 0x27405082db148e)))) (q (q (q (w 0x165429784ce80ff 0x29ec03a891081db 0x29643b280ed06fa 0x17043d680a30e92) (w 0xc2c16d807f155a 0x1fa404e80a10fea 0x1fe17d886080eb 0x1fc40a806310dd)) (q (w 0x1ffc2f382bd08c2 0x1d942e088df0f7e 0x1fe32886c480c7 0x12bc3b2813b00c5) (w 0xd943ff80a30f5a 0x10ac21387f50e92 0x27403a80a1085e 0x29e4538406387b6))) (q (q (w 0x164409a886e80eb 0xdfc08b85e708a2 0xc2405f83470f7e 0x6c40a8a990456) (w 0x7c444387cd1042 0x4c423885cf00ea 0x16fc1e88415081a 0xb6c52d8367142e)) (q (w 0x14a03ac4150b7e 0x105c0da40a18822 0x2fe12583568147 0x21ea076c3630161) (w 0x622077c3d510ae 0x7f4111411188ca 0x46e194861f02f2 0xb1445082f504b6)))))) (q (q (q (q (q (w 0x4d62ef85e70f7e 0xbd412d85f70235 0x2bc0e9411b9142 0x51422441378b82) (w 0x9c4aa8365050a 0x50604080050a56 0x16841278a9707e1 0x219c217826104ce)) (q (w 0x108c0568480828b 0x10dc45140ad8b82 0x52e414814a828f 0x20f44c9827f01ad) (w 0x5ce1258287081e 0xb20bcc30715ed 0x14b41a7402d82c2 0x160437285d082c3))) (q (q (w 0x63c131417d8af2 0x11942904185849e 0x63e41c882f0586 0x12a0d4c0af07c5) (w 0xca2025c1f5059a 0xcb20d5c23b059a 0x9820e5c62b05f6 0x126a0e9c24b059a)) (q (w 0xa020f8c3b308be 0x10c43ff41fd89d6 0x88e21287fe8433 0x1ffa11dc4270ffd) (w 0x18b43ff42538836 0x9de31787fe84b7 0x1ffa13fc4350ffd 0x11a43ff42878852)))) (q (q (q (w 0xb1e24287fe8543 0x1ffa165c4870ffd 0x10643ff42d5877a 0xb8e20e87fe85c3) (w 0x1ffa174c49d0ffd 0x5543ff416582ca 0x59e0b387fe82ab 0x1ffa0b1c1630ffd)) (q (w 0x12ac3ff42f5894e 0xc26249848c860f 0x5aa1a3c493091d 0x124c1df416b8926) (w 0xd8e24983c286af 0x11b21bec4930875 0x124c21c43b78926 0xefe2498630877b))) (q (q (w 0xc62005c04f0015 0x16cc0f143198b66 0xc06303830083c7 0x332076c42101d9) (w 0x16c408043c3818a 0xfa62da89b48203 0x35208dc62b0235 0x17b403840d58bda)) (q (w 0x103e315850080e3 0x10462df82530bb1 0x106624f89f111ed 0x176a20dc16501b1) (w 0x27ea20ec4c1094a 0xe2178003014e 0x772210c19b0c29 0x25240d981bd063a))))) (q (q (q (q (w 0x77612584bf0336 0xc1a18ec2cb0b1d 0x2bb2183c2d502ce 0x1742212c6050306) (w 0x168a081c45b0206 0xe1a213c44d089e 0x9d427642d585aa 0x14412142758b12)) (q (w 0x5de0bb81c48487 0x1ab21c3c27f0bb1 0x12dc2d144298d36 0xb3c43344318496) (w 0xb5e0d182d6886b 0x22e072808b01f9 0x251207ec6a10dfd 0x16ac3fc82e307b2))) (q (q (w 0x25bc12a81c487b3 0x12fc327883e84ab 0x14a21cc9f10336 0x88221dc15502ce) (w 0xcbc104820700ce 0x81e1b2844880cf 0xca41958155116d 0x394073882c82ab)) (q (w 0x22dc0b3832e8413 0x17720b3c2ff11c6 0x88629782198432 0x20aa195c2c30295) (w 0x92c55f432f8576 0x72c174858e889b 0x72e17d821b044e 0x37c0ae821b121d)))) (q (q (q (w 0x136c009822f0872 0x5764f884bf0336 0xba628e831d116d 0xa1a0b9c0af02e5) (w 0xdac28a80a700aa 0x47410b8046863b 0x4762128288808f 0xe7405b800b1171)) (q (w 0x42622e81088017 0x2f2144c5570c09 0x2f62e68993132a 0x37a1cec5150271) (w 0x94454d4425907a 0x117e0fa80e288ab 0x1dca234c0610929 0x1dec00c8515085a))) (q (q (w 0x2baa00cc8570022 0x2362236c91712d6 0x1dec00488cf049e 0x11b442b80e90032) (w 0x6639e87750ee2 0x2a92046c8190119 0x1c14046890b0866 0x1cea046c5070946)) (q (w 0x245c3a083c912d6 0x23604687431042 0x25ac15a89070eb5 0x2343e18821041a) (w 0x20e442f85d10032 0x9a44a087310e66 0xa34148829307ee 0x155c3b0408d8b5a))))))) (q (q (q (q (q (q (w 0x20e4483890113c2 0x10d415a89830e62 0x66c43385ad08f2 0x1e22219c25104c6) (w 0xa3421987c9045a 0x6540cd8867056a 0x10ce046825104c6 0x1dbc48388e50195)) (q (w 0x10d416282b50e9e 0x234219877110ce 0x37a046c28d0522 0xa8a065c033085a) (w 0xf7c24a84c70732 0x28f434a82a387c2 0x9b4337845b078e 0x1acc2e889d908fe))) (q (q (w 0x1cdc35b86d90e1e 0x11e438d8ab10e62 0x178404683c70b5a 0x9b4271866e811b) (w 0x1cdc35989d908fe 0x11e42d6871b0e62 0x9b62f083c7011a 0x16b41368a610ba1)) (q (w 0x10f41d587e884db 0x621ccc7490fb6 0x1dec216834b119a 0xe6439e87750ee6) (w 0x1744284836904d2 0x1ccc25c883910be 0xa342d6871b0e62 0xfdc04682930522)))) (q (q (q (w 0x1dfa00cc5e104da 0x11a424b408d897e 0x5860ce816084db 0x12520cec64310b1) (w 0x1b0c36f83ff06de 0xe6650687b286df 0x6fe1cc82c5037d 0x6416f833d0f7d)) (q (w 0x3a4195877a867b 0x1dc43b7891710ae 0xb7c16c85ad0522 0x219c106833d0032) (w 0x1ca4138836e81d3 0x118448380550e3e 0x6423c85ad0bc2 0x3a607482b5067a))) (q (q (w 0x1c7c2fe839b12a1 0xe6c4d1432b8bc2 0x1ad427283b90ba2 0xffc0b486490d3e) (w 0x125419586c30e5a 0x11842f0847904da 0xd8407e856c8657 0x17f42e8853509ca)) (q (w 0x20e442f83ff02d2 0x1b6c36e86c30e5a 0x1784230832b0db2 0xb9417385ad08f2) (w 0x3f600c827101d2 0x5a63a086c10e75 0x1b043db817b0f69 0x5ec2c2875482f7))))) (q (q (q (q (w 0xa4c0b4417b837e 0x6416f82d902f6 0xa8a0b4c0fd01d2 0x19bc13684970cda) (w 0x174441785e108b6 0x1b1436186d90e1e 0xa4c135827113b2 0x3a407e8169078e)) (q (w 0xb9c16c84790b5a 0x22c44d240198032 0x3f6256880681d3 0x7bc17a88b10781) (w 0x6f416e87f482d3 0x5ee2d485ab0a46 0x1f420b9c1731041 0xd7c28785a903e6))) (q (q (w 0x1fa40e78806837f 0x142c0f541cf8fb6 0x5cc4fd41eb895a 0x59414380de82e7) (w 0x9ae28787da83df 0x171c136c27f04e5 0x9ce4fa83ae84e3 0x11cc36f843f1059)) (q (w 0x2bc4394800f011e 0x4fc1d7827311f6 0x31a151c45d078e 0x10b40a940c78ace) (w 0xb96226881485b3 0x25bc1418177096d 0x139c16c80d885cf 0x49417280b30496)))) (q (q (q (w 0x4941738262824b 0x49605980510496 0xc5216cc01b1029 0x58c16a80dd06ba) (w 0x6d206ec053123e 0x261a0b1c24b05c6 0xb5617c8993116e 0xc22172c43b0659)) (q (w 0xbec45f858f0bea 0xb9612d82e485cf 0x247a17ac2870835 0xb7400582250266) (w 0x28c420582f3126e 0x2a3c2e683d106ce 0x20b2005c0b7082e 0x12d425983b3003a))) (q (q (w 0x13b4052837506ee 0x1bb40f986a5130a 0xf7c35b86bd0d86 0xd7c0d685b9078e) (w 0x2944b1401d8a26 0x1bb40f9898509da 0x1242052c5b90d86 0x163c2cd85f3047a)) (q (w 0x224a05bc2fb0602 0x10ac20e42258476 0xb7645b82e4847b 0x6f60de84bd05a9) (w 0xca2091c12300a5 0x4cc18442d58952 0x1122099c61d0c3e 0x9642d142f38992)))))) (q (q (q (q (q (w 0x4b418442598976 0xbc212412d8896 0xf541e880c2805f 0xbe60dd86988187) (w 0x36e06c889501b5 0x17b4549815f0411 0x11dc365415f8572 0x1c342b783730df6)) (q (w 0x12b438a84e9042e 0xae62148344842f 0x178422d818b01a5 0x54409880d881a7) (w 0xc0616588b682a3 0xc564f884cb05e5 0x144098825510a5 0xb2c16e425585f6))) (q (q (w 0x1bb44ea818c85bb 0xca62da835f0d86 0x23f2195c5410891 0xcb219ec24705be) (w 0x233a1a2c16504b6 0x188204dc5a70136 0xc0612d82e50602 0xa5405c80a10f05)) (q (w 0x126c1d880771546 0x179c30087290dbe 0xec2e7801b0286 0x2ab42d183f9047a) (w 0x3141ea85cf0036 0x2e6062816b0f9a 0x8f4202842f0e91 0x6c55685a307f2)))) (q (q (q (w 0x11041a180b90f9a 0x11441ca8445088e 0xf5438382b50b9e 0x15c3e640b98012) (w 0xe9c1f8842f0e92 0x241ea80b9076e 0x7fc101825d0f7e 0x117c38382c905a2)) (q (w 0x6840c8819f032a 0x50e22f87cc8173 0xc1db8489142d 0x25b41b38705074e) (w 0x292421788730a0a 0x2ab41e1821f0e92 0x2e42e781430036 0x27ec15841918efe))) (q (q (w 0x2e60c880b90286 0xb620a1c9fb0f59 0xb41b141918b9e 0x259c01983490716) (w 0x1e5a016c52f086e 0x131c36b40b98172 0x4ec23c897884bb 0xaec11642d18bc2)) (q (w 0x6c3e6422d85be 0x16121a4c81505b3 0xd863df835d858a 0xc1a0d0c1a10f2d) (w 0x122163c2e1058e 0x127c1a740498586 0x59c0aa42e18346 0x215c4b6415584b6))))) (q (q (q (q (w 0xbfc12182e482cf 0x266c3fa405180a2 0x2052121c62b1266 0xdb427642e5816e) (w 0x63c2fc86ef06e2 0x69c3cb854d056a 0x280426f826708fa 0x201c295819b006e)) (q (w 0xcc453287db1276 0xf943fa857d0b0e 0x9dc22d82a71366 0x1d2404981490f9a) (w 0x1efc1618690806f 0x1aec39289ed120e 0x1f3413b8181006e 0xde40987490292))) (q (q (w 0x7ea03aca6500e9 0xb4413b827d0476 0x149407082bd0056 0x1d43fa85cf05be) (w 0xae47c87650fd2 0x7dc40a88370199 0x1fa4185802b155a 0x40423882e48057)) (q (w 0x2052070c5c107fe 0x7544ed83bb15ae 0x384426873313f6 0x291c03189c304fa) (w 0x1f6c07c850306be 0x1d43fa85c11492 0x40409d819c81c3 0x3840c0827708c2)))) (q (q (q (w 0x18c07c850306be 0x1fd42e08a490fb6 0x18e0b9874900ea 0x1eb403188f90ec9) (w 0x29f2015c7e90056 0x1efc031c917058a 0x1143fa402b8056 0xdc185805b062e)) (q (w 0xac06288f90eca 0xb3403340458b9e 0x26243cb88a70356 0x7ac49c81830a9a) (w 0x1f6c3c886bd1062 0xdc27c830b008a 0xac06288f90eca 0xdd2022c4c50b9e))) (q (q (w 0xff4274805d008e 0x1b0c37686a50aaa 0x142c35b86bd12d2 0x73c105835f066e) (w 0x291c3ed83c71336 0x11420882210fea 0xf6c26284ad08ca 0x1d9401b84f90126)) (q (w 0x173c01580c511f2 0x1145108806808b 0x31447c8765006e 0x75a01bc02b0b9e) (w 0x1bb43df83fd04ea 0x60c35b89170d86 0xcdc285825f07be 0x201c1e3835f095a))))))))) (q (q (q (q (q (q (q (q (w 0x298c3ed8a210fea 0x1eb427c889f1266 0x1d94232874902e6 0x116015803711f2) (w 0x142c07182c30311 0xad4106404788ca 0xb6c21187f502de 0xac01b87490616)) (q (w 0x99c15a816e80b7 0x201c040819b0fea 0x6042f087db008e 0x1d2418588f90eca) (w 0x11402d802b006e 0x7641b4802c808f 0x11402d804714ca 0xac01b874907b6))) (q (q (w 0x245c0558652805b 0x12b41ef81830d6e 0xf1c37185e1066e 0x291c3ed8815100e) (w 0x299c16d88910fea 0x9fc13b84110442 0x5cc3d68465005a 0xdc3a488f90eca)) (q (w 0xbac10b402b8056 0x6342ef805d020a 0x1bb419486a50e4a 0x1adc35e86bb0d86) (w 0xcdc256845b07be 0x141c13f83c706be 0x1f6c3fa8a47100e 0x24cc52685d70bb2)))) (q (q (q (w 0x1d242dd84f9113e 0xac2e783490786 0x4141cd8216805b 0x63402e83751272) (w 0x1bb435288310e4a 0x1adc35e86bb0d86 0x116c19b850b07be 0x180201bc35f078e)) (q (w 0x66c422404580be 0x1efc1f180050842 0xff404e80450bce 0x1adc35d86c30e4a) (w 0x1f341e187490392 0xd7c1e3845b07b6 0x1f6c01b88070a56 0xd2454c87f5148e))) (q (q (w 0x1601685cf0056 0xf7c198819b0801 0xdc403852b000a 0xf1c523845b0fb6) (w 0xd240168a990fea 0x9ca002c5cf0056 0x218c3df84710a7e 0x1b6c3cb829d1426)) (q (w 0x8ac34086bf1312 0x20440383371042 0xd9c00284630846 0x1d2449f87db08b6) (w 0x2a642dd87cd0786 0x173c0158349005a 0x262434887be800b 0x1aec392860504e6))))) (q (q (q (q (w 0xcdc3e9845b07be 0xde01587cd100e 0x66c004814104cd 0xf1c01b89f10842) (w 0x220421181210fea 0x2a6400282db0452 0x1d2449f87db005a 0xac1a485bb0786)) (q (w 0x1c1400140058b9e 0x1fa403a88710a56 0x1d242dd893f000a 0xac2e783490786) (w 0x4a2015c673000b 0x95c05788150136 0x27ec0cd8821100e 0x87c3cb82bf0496))) (q (q (w 0x204c46980051026 0x9741ee402d800a 0xb447c87cc806f 0x23e414c87cc805b) (w 0x14409802d0e92 0x2052022c2d3005b 0xa340a140478b8e 0x204c3e68045032a)) (q (w 0x6ca022c20d000a 0x16e552843d037a 0x17601682bd0ec9 0xbec0dc82dd1175) (w 0x774120826a80bf 0x1fd428380bd0336 0x25642be83c70272 0x1440985e708ca)))) (q (q (q (w 0xb43b281730e92 0x1eb43df804500ba 0x19e3d6824b0fd2 0x1f6c19b802d0131) (w 0x92c40381b3037a 0x1eb40b9874900ce 0x1d63df87e9008a 0x204c01683e70ec9)) (q (w 0x20542f68081800a 0x96c02f40998f7e 0x24c04c810300bf 0x19c125805b00ba) (w 0x1143d681730e92 0xb43b287bf0fd2 0x1d42d480051026 0x56a033c0051026))) (q (q (w 0x23bc4038989095a 0x1440985ad078e 0x1d6016876508ca 0xb1c3ed811108f5) (w 0x1d9447180750fea 0x1e5c12d87e9005a 0x1d2203ac155059a 0x2661a280938526)) (q (w 0xb2c1c9846f02d1 0xd1448c88b705d2 0x1d4149874902ca 0x19c12380051026) (w 0x179c15e804504b6 0x1d601687650f7e 0xa4c3a4816501d1 0x204c03a850f0fb6)))))) (q (q (q (q (q (w 0x1d60338045000a 0x154055c8ef0879 0x1d9403a805d0bce 0x19c2d687bf005a) (w 0x2203ac0051026 0x10843ed824f02c2 0x179c02a843d0a1e 0x16b40168765057a)) (q (w 0x2f600288130b3e 0x38603a80670f7e 0x238c17e81c71039 0xc0411c80988207) (w 0x93c41080090206 0x16542cd80e104a2 0x114002881300ea 0x10f203ac06704d2))) (q (q (w 0x119453585070d52 0xb43b282b50102 0xf1c0028813102a 0x83412888210b3e) (w 0x1405588128133 0x1fa404c805d0102 0x17b400288130b5a 0x1efc0338075102a)) (q (w 0x3fc03083a08103 0x7b404b833f0ab6 0x10449481af0c72 0x19dc36582af0152) (w 0x1b4c36886d50cb6 0x14f407280e70906 0x1c40f1860d0526 0x19a419e82a501aa)))) (q (q (q (w 0x1c9c33f868b0e5a 0x11944f6871f0e56 0x1fa40168765057a 0x91c00288130b5a) (w 0x1d440a82df0bda 0x10604087bf00ce 0xaf405e80ab0271 0x20542f6804108ba)) (q (w 0x1fa4016876500ea 0x19c00288130b5a 0x4f431f40418f7e 0x15b41a087010936) (w 0x1c406a81e30a7a 0x1cb408a86df067a 0x91c38f87290d16 0x16b41e4806188ba))) (q (q (w 0x1fa401687650082 0x19c3df80051026 0x1d602e87be80e3 0x11d4552819b13e5) (w 0x2a7445487f50662 0xb43b280051026 0xe041de40818a0e 0x8bc0b080250646)) (q (w 0x240dd859b02ba 0x108421c89f104c6 0x61410680050336 0x188409880d6804b) (w 0x238c02983230642 0x90433281bb0b36 0xcc26481df04c6 0xcc0c180368067))))) (q (q (q (q (w 0x944038aa51312 0x2a243cb8507041a 0x117409c86bb0102 0x14409802d0eca) (w 0x1c9414987490fd2 0x1c440a85e713da 0x16b43f4802d0eca 0x19c12380051026)) (q (w 0x1d402280410f7e 0x201c5528110804b 0x204c3ed802d0eca 0x8041034033800a) (w 0x574117835305c6 0x98c42084db0b2a 0xa1404689f1143a 0x3a43cb80330336))) (q (q (w 0x5943f481c91512 0x11402087bf0bce 0x19c049802500ea 0x7ba012c0051026) (w 0x1d241438211022e 0x1440987050526 0x201a019c025008a 0x1ee43cb80378136)) (q (w 0x1440981c90096 0x17c40a87bf00ba 0x10602280330f5a 0x1ee43cb814b100d) (w 0x6cc0de87db0096 0x17440a85a70082 0x1440981c900be 0x11401987ad0f7e)))) (q (q (q (w 0xce01987ad0496 0x1062f3864100a9 0x1d410680d70642 0x9440048199004e) (w 0x148c3df802d0eca 0x11401980051026 0x9c42d404b849e 0x1d92013c04b0106)) (q (w 0x148c3df802d0082 0x9c01980051026 0x1884191820c804f 0x4bc3fa8019102a) (w 0x9c45b80b50262 0x92c3d6859b0b2a 0x11401980051026 0x24c02580831042))) (q (q (w 0x14409824b0f5a 0x1ee402d402780ea 0x11401380051026 0x205417d81b28083) (w 0x1042e885a70b52 0x217c01382930f5a 0x204c02283c90e4a 0xb43b28033000a)) (q (w 0xc8417c40418f7e 0x1f6c06584bd107a 0x201c4c4839d11d2 0x98c2d681830336) (w 0x1043a481730f5a 0x11841e487250dce 0x83416687970bce 0xb43b280051026))))))) (q (q (q (q (q (q (w 0xcc01280450f7e 0x1f32012c02700ea 0x204c012829900c6 0x18c0124027800a) (w 0xc0c2e3820e8067 0x9c3a480250352 0x20540428036804f 0x1f3414687ad004e)) (q (w 0x239c15a82c50f2e 0x94126820d1426 0x234a013c0051026 0x1ae42e84037866a) (w 0x1eb2020c515066e 0x1440985ad02f6 0x25ec16b88408097 0x201c4f8808d0336))) (q (q (w 0x7241ed84650082 0x9c01280051026 0xcc3e682c10096 0x1061b5802d0eca) (w 0x2a9418e898902f9 0x1c143cb8183100e 0x1fa45098263010a 0x14409836b0082)) (q (w 0xb040258025049a 0xb43b280330f9a 0x204c2168036805b 0x1f6c01987cd000a) (w 0xc0c0d9402d805a 0xdc01587ac806f 0x1f340168153102a 0x94013824d0066)))) (q (q (q (w 0x9414c8748804b 0x1f32002c0051026 0x1dfa002c0050066 0x1e5a013c0050522) (w 0x12bc3b2402b83a6 0x1414d877e805b 0xde0028aee8067 0x1eb42d3827b1029)) (q (w 0x26041488af70fea 0x143bf89af100e 0x12e45a811c8083 0x1c44025898901c5) (w 0x1dfc4d7804108b6 0x20e44038749000a 0x1063a480410e22 0x1eb402ac85713f5))) (q (q (w 0x16e002877f0522 0x144428d85cd01d9 0x169c29c85d10fea 0x16c0578853102a) (w 0x217c14887ad0496 0x1d943df83c90e4a 0x27fc15a82cf058a 0x1dfc01b87cd0082)) (q (w 0x1742020c749000a 0x36455d88b10a36 0x1dfc057816310a6 0x1760b2824b000a) (w 0x16ac1ec827b0fe9 0x16c4038af70b4e 0x1dfc14887ad00ba 0x27b43df405b800a))))) (q (q (q (q (w 0x1f3202ec2c50eca 0x37202dc03700b6 0x1f6c19886c51162 0x62c0c484590556) (w 0x1dfc40389af1312 0x179c02a85ab000a 0xb143b287bf08ca 0xd1410d82b5059e)) (q (w 0x276c4ee82150fea 0x92c2e3827b05f6 0x59411f80510f2e 0xb3c02e4055800a) (w 0x1eb202ec83913fe 0x96c02a805f804e 0xc9c034892c80ab 0xad43b287bf08a2))) (q (q (w 0x124197804b09ea 0x38c4c481db119e 0x205401387ad0496 0x17440389af00aa) (w 0x20e445a80050efe 0x1d24020805b0e22 0x9c14b87cc804f 0x1fa401980050efe)) (q (w 0xccc345815e804f 0x29ac266800f0e3e 0x11942f089a90c02 0x1efc12382df0586) (w 0x27fc29482c50fb6 0x1194161814f100e 0x1e5c1c784c10eca 0x9fc22f85dd0bb2)))) (q (q (q (w 0x20542f080050efe 0x9dc20887f5078e 0x1dfa007c8130692 0x3c3a48005051e) (w 0xb52007c0270fd2 0xbbc3fd88df058a 0xb3c4ac87648083 0x1d2402087bf08a6)) (q (w 0x1eb42e0889304fe 0x10443fa83c7001e 0x204c3f4834904ee 0x7141f5400f804e) (w 0x5340608989000e 0x72c3b2879700a2 0x214c15a82cf059a 0x1f34229813513b6))) (q (q (w 0x1d2412981490fea 0x14138824b1126 0x3c54c85bb0fd2 0x1d22003c0271026) (w 0x299c13f8041851e 0x1263d680050efe 0x1f340a483870e91 0x16ec54c80070092)) (q (w 0x9c40987e9001e 0x3e002807a800f 0x8cc0fc821305d9 0x19ec36f88630636) (w 0x1cac39487f50d26 0xb4c084829f03c2 0x7d408389890316 0x5243a480050efe)))))) (q (q (q (q (q (w 0x1f343b2813f04d2 0x14341784049900e 0x179c00087db0232 0x12e22d80050efe) (w 0x291c47d89d70545 0x1b9c38f85e70fea 0x1dfc28683c90e4a 0x12c2a781b5000a)) (q (w 0x43ed84370232 0x1e5c16487bf0bce 0x143bf88070092 0x5243a487d30496) (w 0x1f343b2881308a6 0xa7c03c82d28093 0x9640bf80868097 0x3dc2fb81a90012))) (q (q (w 0x51c056804b0f7e 0x1d241258049017e 0x1f3400784530292 0x9c40980070b76) (w 0x185c14140498fd2 0x2bc1b283eb062a 0x51c42b80ad026e 0x12e12585bb000a)) (q (w 0x407581190fb5 0x1efc2f3804b100e 0x3e436089e513f6 0x3c3e984530092) (w 0x1dfc3e681490e92 0x204c00387e9000a 0x12943ed400f804e 0x143bf814f0312)))) (q (q (q (w 0x31c17340498a0e 0x1f6c12a84030fea 0x201c1f58529016e 0xad416687970092) (w 0x214c0d3809d05aa 0x1412582fb13b6 0x18ac2dd813508b6 0x12e43b850714ce)) (q (w 0x1bd40e886b31309 0x1fc4c240518dde 0x12d44b1820908e6 0x23c2a9805109da) (w 0x1adc38f82430c06 0x7419c8333014a 0x1fd41be83c706be 0x6b42db87e908b6))) (q (q (w 0x91c3ed80050efe 0x742118040803b 0xb343b287bf0f2e 0x16ec09a82cf058a) (w 0x18ac1f5850714ce 0x1fa4003804b0f5a 0x21dc29480050efe 0x27fc15a80271026)) (q (w 0xaec08d87be803b 0x117c3cb8049056a 0x21dc09a801d100e 0x204c2dd800f0c56) (w 0x1fa4003845b004e 0x17f40db84a4801f 0x1dfc06989890fb6 0x201c2f0845b000a))))) (q (q (q (q (w 0x1fd40a784fc803b 0x34c11682bb0fb6 0xd743df845f0f2e 0x178422d80050efe) (w 0x1f2020c8071026 0x1dfc00080d3057a 0x5ba000c5e1000a 0x1f6c20f87f515a6)) (q (w 0x646d89c30002 0x1efc000801d0055 0x201c02087ad06ba 0xfaa000c8130036) (w 0xc4405d831f05ee 0x1fd422989fb10ae 0x1efc3cb82bb0a72 0x1704125835d0cc2))) (q (q (w 0x760008813000a 0xa3c04e89b10e91 0x1840d6836704f2 0x16cc002877f139a) (w 0x11c433f82df048e 0x10638f872d0632 0xf2402085390fe9 0x29dc3b28361057a)) (q (w 0xd24000801d0f5a 0x1fa4003800f102a 0x1e5a000c0271026 0x7fc3cb400f859a) (w 0x1061018796803b 0x1e5a024c19f0f2d 0x7d4169404b840a 0x1560fa81a480a3)))) (q (q (q (w 0x1e5a02dc1f50ac5 0x5b43cb405d8cc2 0x18e384879680c3 0x1e5a033c1f51069) (w 0x9143cb40698256 0x19e033861480e3 0x1d61d483ad07d9 0x1cfa03cc03f152d)) (q (w 0x9dc1a4407b8f0a 0x9fc044407d8b9e 0x6c556827d0bb2 0x9f4000407f8b9e) (w 0x1f403f87cc8103 0x16ec040407d81c6 0x203ec07d1532 0x1244d0407f87b6))) (q (q (w 0x20e05c83ee8103 0x10ac1f7834d1341 0x240248234810b 0xadc425408784a2) (w 0x11f42658061151a 0x1cfc06686f680c3 0xfc13140899546 0x27c4030408d849e)) (q (w 0x23e551874880c3 0xdfc13180810005 0x234042808906f2 0xe2e7801b155a) (w 0x16841f7842f011d 0x20dc04740038006 0x2162e7801b155a 0xe03e80030172)))))))) (q (q (q (q (q (q (w 0xbca030c1a100c1 0x122a044c5d30c26 0x186c0fe408d9586 0x226404489c3011a) (w 0x168c2fa830901ea 0x8f420a8365002e 0xc22044c24b0626 0x1dc30e83570722)) (q (w 0x165c4e1828b0826 0xc2403b80a0811b 0xfcc1ac83910746 0x2242cb808d0172) (w 0x5ac01d80090626 0x1040538415085e 0x1c1c4d0811f003a 0x1844fd8049007e))) (q (q (w 0x92c00b8503047a 0x2ab4185807d0006 0xfea001c5cf0036 0x98c0d080490e8a) (w 0x16741f783f30856 0x5e001807d0172 0x114c18586f700f5 0x2ab400b8837041a)) (q (w 0x21200ec5cf0036 0xedc4b0403b802e 0x6841fd8393072a 0x278c01d89fb1386) (w 0x1674001807d003a 0x17d44254017802e 0xf442a08132803b 0xee52885a3072e)))) (q (q (q (w 0x20dc02589fb011d 0x1062e7801b155a 0x104031808104c9 0x7403e803b0552) (w 0x173c00d8aad002e 0x10621584d28077 0x49c00189c31126 0x684186404b810a)) (q (w 0x742d185f30096 0x173c00d8aad002e 0x1a44022403b8076 0x1a44d0404b8616) (w 0x1862cc811f00e2 0x21fc50a817704c5 0xf441ea8599106e 0x20dc01d804b011e))) (q (q (w 0x173c00d8aad0006 0x17dc03085a28007 0x12e02b87488077 0x268202bc4610ec9) (w 0x12a01fc049007e 0x7401d830b008a 0x173c00d8aad002e 0x211c03c83f4802f)) (q (w 0x2e400b842f04c6 0x20a001c07d0006 0x5e03e8837085e 0x168400b824b0a4d) (w 0xc2e7801b155a 0x407187cd0322 0x5e002877e8007 0x1428c807301f9))))) (q (q (q (q (w 0xee15d8002803b 0xaaa022c2c31339 0x1260c585570586 0xc94187802300a9) (w 0x114c4fd84f5063e 0x17640b980030496 0xcac27940238982 0x27c415683eb081e)) (q (w 0x135c2ed404b8982 0x16ec13640619192 0x1c615f828880d3 0x5e2017c04f005d) (w 0x8744fd404f8a2e 0x10b4466816680e7 0x93c54340778696 0x1f6150876480f7))) (q (q (w 0x30c0868327124d 0xe4026806d00ca 0x4c2c988710706 0x296406f83ef115e) (w 0x1144525805702b2 0x194407d89068027 0x44c1d98883079a 0x1ccc00f8497092a)) (q (w 0x213441c86a50db2 0x178436286c90d86 0x15ac1af85b108f2 0x7e28986f10ad2) (w 0x7c1f483c507e1 0xd8a01cc01708f2 0x1d41c2838900de 0x19ac1da85290b26)))) (q (q (q (w 0xab401c87db028e 0x40404e80da8073 0xd2c3ed835f003e 0x29dc3b2803906aa) (w 0x5c40382ad06d2 0x9400988150fea 0x17ec12c401f877e 0x54400487bf068e)) (q (w 0x1eb450b80b105be 0x2b042d7800b06ce 0x149440382ad139a 0x16fc2e780c5102a) (w 0xc9455b400b87a2 0x2c00f4039828a 0x13fc131400b877e 0x36401185a10186))) (q (q (w 0x51401c832501be 0x170443884d3047a 0x7e26283bf004a 0x1efc011c2c50289) (w 0x7c01cc7ad05be 0xa00fc3bf102a 0x8c3df803b029e 0x5c292801f047a)) (q (w 0x31401280130016 0xefc40a85e10b9e 0xe4292400b8fd2 0x2c3f48a4f0f9a) (w 0x20542e7801b018a 0x149452780388017 0x3143f487cd1222 0x205400585cf0036)))))) (q (q (q (q (q (w 0x2c21787e88017 0x10dc533400b80fe 0xd7c0f940138016 0x92c01784f4803f) (w 0xa0c0e081228047 0xfc1f840258502 0x10b4011402f80f2 0xe61438a1a8047)) (q (w 0xee25d81931185 0x7e201fc10f0ec9 0x9240c38175039a 0x15e0c584b103d2) (w 0x92c1dd82d50505 0x1be52a800a80cb 0x2a03ac0031025 0x27c4170400b80d2))) (q (q (w 0x1e600283d680d3 0x92025c4cb0095 0x16d400f4025896e 0x1fe2f98814803f) (w 0x2052040c5f51029 0x184c40a40838992 0x2261818814810b 0x2052046c2fb1029)) (q (w 0x137440a408f860a 0x25e12d88148127 0x15da04cc6271029 0x181c1a3409b8c0e) (w 0x29623587648143 0x1d92053c1590ec9 0x4343b240a982ae 0x2b608587648157)))) (q (q (q (w 0x3ca058c0f901e9 0x3e402840b581f2 0x26c2a080ce80a3 0x119c22484f7044e) (w 0x2de4f884cb0982 0x282014c02901bd 0x262050c40d0262 0xd8a04cc1970112)) (q (w 0xc61c483850062 0x10c205cc35f06ed 0x169c0b840bb93e2 0x20403f8396817b) (w 0x247c047830e8183 0xa601480df00aa 0x2a4029808f0049 0x2340238064804b))) (q (q (w 0x23e005881280cb 0x2ab413e40a9804e 0x52405487488187 0x23a054c7cd0fd2) (w 0x30a047c7cd006e 0x23c04a80c38362 0x23e00b87cd0152 0x203ec07d07dd)) (q (w 0xa4404ac8130186 0x2343d640a9802e 0x9a061c0a9011e 0x2cc029806d03de) (w 0x92c1dd82830436 0x30c3d68047065a 0x5940548095012e 0x1eb2029c749011e))))) (w 0xa6c029406d8522 0x4b2029c017012a 0x22404c82b301e2 0x23e1258047032e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,212),(1,2039852),(2,169),(3,1736800),(5,16711360608),(7,12953559084),(9,136902688120985),(11,40),(12,572023679639806007),(13,8523808833),(14,77380439906779605528412259),(15,124825428261896389149376534),(17,7859218305040524714086),(18,453139857517985276208050126876),(19,1736825),(20,2743302032831131645947469850354932437557952557),(21,12953509932),(22,12953509916),(23,972894628574543916),(24,574469467749852551992032174177),(25,991257),(26,75264081839173659937538200),(27,991297),(28,1031441423663308896),(29,1044961021927170211),(31,990895282853085212),(32,75264229480689041124163687),(33,2048763548169756307540695362773012),(34,36876074875930962869690397),(35,16577388670),(36,126034354072506565969387549),(37,9187509981886629052518),(39,4464643546123105312809),(40,864795044786577437),(41,1032288),(42,8412471993069535789101),(43,68628616563011850228200275941207121955),(44,302087898578554266211039158313),(45,130307833036845),(46,125907034849324),(47,1491065),(48,136904768544871),(49,12617801772),(50,1153027620096893054),(51,125355601059885),(52,125907571351654),(53,742796666782232786991896141860),(54,12214804521),(55,136903493427353),(56,1711423389912539181),(57,1031443076219437239),(58,983084),(59,125908377215129),(60,1491096),(61,1126035162142490787),(62,972894631594033180),(63,16846250110),(64,16846119038),(65,16576921702),(66,141304090452094),(67,98417162682396),(68,105015911309438),(69,703177749821822151431014260755),(70,106115691372670),(71,71937986173606203833172065),(73,131407411134566),(77,131407344418943),(79,103367511400510442147356691),(80,4990024949650259334720143267717217),(81,968391030155395225),(82,121510330736668),(83,106113677860892),(85,990879889287643164),(86,846764701211787292),(88,981886983952621597),(90,981871590588432413),(91,75264081771609218152915046),(92,99135754595085519187116040),(93,1126025815018365030),(94,572023680109609020),(95,15369429125),(96,16845996158),(100,945881095376780154737839562781),(113,1581100),(117,4501469480276449402921),(119,1044961022195704019),(120,118210252169369),(146,824251101457096769),(190,4538444037068069576740),(192,141303955857534),(195,13134568226422339739683),(203,16845856894),(208,15369281580),(223,4464575984432985718806),(224,100617059360870),(225,609136625364764877852272533606),(237,1603338098971090985),(243,7221280614359363798183568682098724),(248,1585320400316342304),(268,1153058409375408224),(273,119311307448416),(274,1153058408100192352),(281,742796666782169733297973993489),(283,7859258841833808273554),(285,136903762026592),(286,136903493492838),(311,32040260867454665727688722),(315,141303955857504),(318,1153058410315030624),(322,1062975417483559014),(323,119311307055200),(340,130306423800013),(344,12214345769),(348,32040223973972566092587012),(364,12885942392),(378,959372833770881120),(407,208914457518125),(417,117108324352147),(429,12617850924),(432,1581114),(435,13423403111),(444,1121531562515144857),(445,12685107228),(447,120960709206169),(454,13134568225872583958569),(462,36876702141792315081564220),(463,136904768659655),(466,8560284664479895593158),(477,135252682399910),(485,12214149145),(487,3911101602428839280644),(501,140754200338534),(516,131406874599526),(524,1062975420436652134),(531,1108009767845380251),(536,1126024165750923366),(545,9076793500193768792262),(548,9076870068534930620518),(553,1540279),(554,1126035161941205139),(555,12986944727088997072925),(563,9076843043636752203878),(574,1121522214451314790),(591,128108474212454),(592,959382731590189211),(603,16577388646),(607,128108473950310),(608,16712130662),(609,9224389968582357172326),(613,136904835899494),(620,886468435086361993005005873190),(624,9445854487405328400552),(631,1031441426146426982),(633,1121526064956604518),(634,7121267469050499432550),(637,1153058408100339814),(653,109959283810345),(676,11945738268),(706,1540283),(764,3984933613069609967641),(778,1343635),(795,216056316706820),(798,12986944727637813633041),(805,215507366297616),(820,3547421),(828,36875964010791448099495948),(829,3547437),(837,3383611),(856,136352328237097),(865,3383639),(879,3514721),(883,3449189),(886,3383655),(909,14093884496543493054526),(912,7140254967139149950700523096711237),(918,3383679),(1001,532541),(1068,12987079838376689066016),(1070,1466500),(1075,1540243),(1091,140754200223957),(1106,11342749740),(1127,1711437684167639085),(1130,125357748199465),(1133,136904768684215),(1157,8560320698775009304709),(1171,119859250946199),(1189,36574359961389869262741540),(1208,1112510068736827588),(1223,36876074875930964211900457),(1232,117112149655684),(1237,196270074069052),(1246,107598382910851810972770345),(1249,140754200363191),(1250,3345258796717459880927393157022775789674954756),(1266,12683935772),(1268,12953559068),(1271,13134563722822712401961),(1272,15369789542),(1277,1499300),(1279,1876156),(1308,544994935519862876),(1316,1121531561441304745),(1337,100609542119447),(1350,1053968221517553861),(1355,108312969625746),(1366,16712130686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478386 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x279403180870a91 0x21e15887cc80c7 0xacc20484270169 0x7e41c681e5011e) (w 0x1cac392867b0dce 0xdec140846100e2 0x92c02381970112 0x2712038c5570462)) (q (w 0x2263fa87210c7a 0x23e1f984a10155 0xa6023842d0051 0x23c3ed84510111) (w 0x13442bd8331001a 0xa446a898f03ce 0x1b0c33d86e70dbe 0x1c943948025007a))) (q (q (w 0x3ac33c871f0e56 0x1efc02885e7065e 0x8c42ab806700e2 0x494029880700ea) (w 0x28c3e687d308a6 0x44fd81830496 0x1d243e68037010e 0xa543e6400d802e)) (q (w 0x36002877f001a 0x9628485a91295 0xb0c23089ab03b5 0x155c01240298aae) (w 0x1042ec40258316 0x44098aad0bae 0x204a01ec0170392 0xf6006803d0302)))) (q (q (q (w 0x201c01e8025002d 0xf60378000804b 0x19e00680419026 0x1be4f480650795) (w 0xdb41e7857b013d 0x61c4de833b04de 0x115c37384d113de 0x1b1436d83b30e4a)) (q (w 0x4ec02485f90c0a 0x1fd403782c308c2 0x13ec44385070fb6 0x204c00081810bae) (w 0x14c03387490aae 0x62c0128083001a 0x1b2024c807002e 0x5c012800d0046))) (q (q (w 0x1d22012c049004e 0x5c01280678536 0x114c03640258092 0x28e402c406d93d2) (w 0x62c0be82c308c2 0x1b402cc5170aae 0x14c02480250fb6 0x964038017001a)) (q (w 0xfc0568447124d 0x154008801501ae 0x9842c28267049e 0x32008c9e9014e) (w 0xe5a006c02501c6 0x1043e64015814a 0x192a012c00d0036 0x10c048863700d6))))) (q (q (q (q (w 0x4ec02b80c90116 0x1c7c396868b08c2 0x8cc39286e70cd2 0x1cac33d85570316) (w 0x201c00682c3119e 0x27a422983ca807f 0x1f3400b80250e92 0xd82020c00d0036)) (q (w 0x1d2400b8041007e 0x3400d87cd004a 0x1f6c01187ac804b 0x4401480590522) (w 0x1f344038027002e 0x19c0128005006e 0x1f2011c025002e 0x164c00e8507008a))) (q (q (w 0x8ec13e84e10bba 0x1f34409800b04ee 0x1400685e10036 0x201c00b8023000e) (w 0x5c00880668017 0x2c00280370f9a 0x14161804e800b 0x201c00b800b0b4e)) (q (w 0x2e03a8005801a 0x4622180a1080d 0x1cfa00dc0af05e9 0x5c00ec29b0522) (w 0x892011c0050056 0x8c005402584ee 0x219c01782668053 0x140148287001e)))) (q (q (q (w 0x5c14b87cd001f 0x1c006800f05b2 0xf6c013800a801f 0x9e00280628017) (w 0x38a011c0230f99 0x8dc3e04029800a 0x1854131839d049e 0xd6c45285e1056a)) (q (w 0x169c00288070ee2 0xdfc22886b1001a 0x1e7c00c87c507a2 0x3c00685cf0052) (w 0x145c05e40198046 0x114c00b82b508c2 0x9c007800d100e 0xdc00587e90032))) (q (q (w 0x1314002c00500ea 0x5c062801c8017 0x3e06084c2801b 0x11241a8809300b5) (w 0x12fc0cd828509b6 0x66002808313e2 0x13bc1b28351001d 0x12fc0cd801909b6)) (q (w 0x204a007c00513e2 0x27a44ff401980be 0x2174007401d800a 0x144f884bf1216) (w 0x8e2948004801f 0x12013c34b0009 0xd5400240298336 0xbe26a80048057)))))) (q (q (q (q (q (w 0x1201fc3510009 0x68c00240418326 0x11626d80048087 0x12024ca8d0009) (w 0x11f40024035806a 0x14e1f58004809f 0x1202ac4cb0009 0x13bc002405789e6)) (q (w 0x17e24f800480b3 0x12031c3790009 0x2fc002406793e2 0x1b6077800480d7) (w 0x12005c00b0571 0x1a4002406f8832 0x17602e800480d3 0x12038c1a10009))) (q (q (w 0x1dc002407580f6 0x1ce039800480ef 0x12025c04b0009 0x2dc002403b8076) (w 0xe601c800480f7 0x1d22002c0bb0009 0x151c04d40338066 0x19c23384490382)) (q (w 0xcc409407d896e 0x2405783428107 0x226035844f010f 0x1404480b1010d) (w 0xb1402680411342 0x1ac13084f513f6 0x64016824b0106 0xac0218044805b)))) (q (q (q (w 0xce01982d88057 0x14154854300b5 0xec03480711342 0xee037805900be) (w 0xbc1f984510179 0x1044d0800500fa 0x27ec15a83650a36 0x1ac13080a3002e)) (q (w 0x92c16c803b0066 0xfcc03f8048805f 0xf4c2184033800a 0x5201dc0670102) (w 0xcc0cb807f00a2 0x1c402089a1000a 0xec035826113f6 0x64016824b005e))) (q (q (w 0x12c014807a800b 0x154029839f0302 0x115403a8008802b 0x304224836507a2) (w 0x15c01f805b0a82 0x8f4033802b009e 0x5400185cf05b2 0x70a004c4c100aa)) (q (w 0xb640078009073e 0x19c00185cf002a 0x212001c4c100aa 0xe7c2d1844900fa) (w 0x236c12589c300da 0x1402a84c10006 0x146c00b400380ce 0xe0018000800b))))) (q (q (q (q (w 0x175a002c0050179 0x862004caad0302 0x1dc000400f84ee 0x25c2014c083002b) (w 0x8c0188a49074a 0x401a842b004e 0xc014802300c2 0x32009c0290026)) (q (w 0x204c3a4802700e6 0x5400080130446 0x34011800e801b 0x441f7400d8026) (w 0x3e2e083d1082a 0x13641ff8a730e35 0x11e436186ed0e5a 0x1f6a008c00306be))) (q (q (w 0xf400c4013801a 0x1184002401580f2 0x174006801d0586 0x1b62002c0150496) (w 0x204a008c8590022 0x443fa4005800a 0x17842d7813b002e 0xc00e8461002a)) (q (w 0x400780130e92 0x1400a800d06ce 0xf4002400d8006 0x154c0054005801a) (w 0x7c422b86050122 0x1b6438f80d10172 0x1fd400f865f0d46 0x4ec01083db110e)))) (q (q (q (w 0x69c02e87490002 0x234141809d0776 0x2428380470496 0x27a423082b5002e) (w 0x14041818100ca 0x260018013002a 0x204c00181bf0fe9 0x2741dd81a70026)) (q (w 0x23407880470506 0x541258009000a 0x1a001c009007a 0xc00a8083004a) (w 0x1cc0208a96800b 0x5401c82870036 0xc00280070006 0xdc002c7cd0007))) (w 0x1414a8016800f 0x2ab403140058e92 0xc00285cf05b2 0x80071026)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h56 h58 h64 h74 h90 h92 h120 h122 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2478386 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4150,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1117,Z2200,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨(R u65 Z424 65),(R Z1389 u92 92),Z2401,Z3575⟩,⟨Z681,Z1590,Z2644,Z3825⟩,⟨(R u65 Z851 65),Z1859,(R u57 Z2923 57),Z3996⟩⟩,⟨⟨Z161,(R u71 Z1169 71),Z2258,Z3260⟩,⟨Z500,Z1450,Z2477,Z3649⟩,⟨(R u71 Z733 71),Z1646,Z2677,Z3874⟩,⟨(R u90 Z908 90),Z1931,(R u121 Z2944 121),Z4038⟩⟩,⟨⟨Z262,Z1225,(R u101 Z2304 101),Z3331⟩,⟨(R Z541 u67 67),(R u62 Z1516 62),(R u121 Z2532 121),Z3715⟩,⟨Z776,Z1732,(R u101 Z2729 101),Z3944⟩,⟨Z961,(R (R Z2060 u103 103) u120 120),(R u121 Z3029 121),Z4067⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u122 122),(R u62 Z2345 62),Z3439⟩,⟨Z599,Z1568,Z2594,Z3763⟩,⟨Z801,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2801 u120 120) u126 126),Z3974⟩,⟨(R Z1021 u92 92),(R (R Z2140 u44 44) u58 58),(R u62 (R u57 Z3106 57) 62),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4155,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1128,Z2218,(R Z3232 u64 64)⟩,⟨(R Z436 u74 74),(R u28 Z1399 28),Z2420,Z3586⟩,⟨Z694,Z1603,Z2649,Z3837⟩,⟨Z871,Z1868,(R u57 Z2927 57),Z4002⟩⟩,⟨⟨Z182,(R u71 Z1175 71),Z2262,Z3296⟩,⟨(R Z515 u3 3),Z1494,Z2485,Z3661⟩,⟨(R u71 Z742 71),(R Z1654 u92 92),Z2687,Z3878⟩,⟨Z921,(R u101 Z1937 101),(R u57 Z3001 57),Z4044⟩⟩,⟨⟨Z288,(R u57 Z1253 57),(R u101 Z2316 101),Z3382⟩,⟨(R u28 Z549 28),(R u90 Z1531 90),(R Z2562 u58 58),Z3721⟩,⟨Z780,Z1750,(R u101 Z2742 101),(R (R Z3956 u56 56) u120 120)⟩,⟨Z970,(R u57 Z2070 57),(R u121 Z3039 121),Z4073⟩⟩,⟨⟨(R u71 Z363 71),Z1341,Z2368,Z3458⟩,⟨(R Z621 u5 5),Z1574,Z2615,Z3780⟩,⟨Z806,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2817,Z3979⟩,⟨Z1028,Z2145,(R u57 Z3116 57),(R (R Z4136 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1141 7),Z2222,(R Z3236 u64 64)⟩,⟨Z451,(R u28 Z1403 28),(R Z2434 u103 103),Z3613⟩,⟨(R u7 Z710 7),(R u28 Z1611 28),Z2656,Z3859⟩,⟨(R u90 Z895 90),(R u101 Z1891 101),(R u121 Z2936 121),Z4010⟩⟩,⟨⟨Z186,Z1193,Z2266,(R (R Z3314 u120 120) u126 126)⟩,⟨Z523,Z1498,(R u57 Z2497 57),Z3670⟩,⟨(R u71 Z749 71),Z1712,(R Z2695 u120 120),Z3882⟩,⟨(R Z938 u3 3),Z2011,(R u57 Z3011 57),Z4049⟩⟩,⟨⟨(R u71 Z330 71),(R u121 (R u90 Z1271 90) 121),Z2329,Z3388⟩,⟨(R Z568 u44 44),(R u90 Z1543 90),(R Z2567 u58 58),Z3752⟩,⟨Z790,Z1755,Z2760,Z3961⟩,⟨Z997,(R u121 Z2093 121),(R (R (R Z3073 u44 44) u58 58) u64 64),Z4078⟩⟩,⟨⟨(R u71 Z368 71),(R u28 Z1347 28),Z2382,Z3479⟩,⟨Z637,Z1581,Z2620,Z3787⟩,⟨Z810,Z1830,Z2843,Z3984⟩,⟨(R Z1070 u69 69),(R (R Z2167 u74 74) u122 122),(R u57 Z3124 57),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u7 Z1149 7),Z2254,Z3247⟩,⟨(R Z461 u26 26),(R u28 Z1413 28),(R (R Z2460 u44 44) u64 64),Z3633⟩,⟨(R u7 Z720 7),(R u28 Z1623 28),Z2663,Z3864⟩,⟨(R u90 Z904 90),(R u37 Z1906 37),(R u121 Z2940 121),Z4014⟩⟩,⟨⟨(R Z190 u67 67),Z1213,Z2270,Z3321⟩,⟨Z531,Z1508,(R u121 Z2519 121),Z3708⟩,⟨Z768,Z1727,(R u37 Z2710 37),Z3886⟩,⟨Z948,(R (R Z2034 u39 39) u56 56),(R u57 Z3015 57),Z4057⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z1279 121),(R u62 Z2335 62),Z3424⟩,⟨(R (R Z595 u74 74) u92 92),Z1560,(R Z2589 u122 122),Z3758⟩,⟨Z796,(R Z1761 u97 97),Z2772,Z3968⟩,⟨Z1006,(R Z2112 u97 97),(R (R Z3101 u92 92) u122 122),Z4109⟩⟩,⟨⟨Z387,Z1367,Z2388,Z3531⟩,⟨Z652,Z1585,Z2633,Z3811⟩,⟨(R u65 Z843 65),(R Z1843 u44 44),(R u57 Z2919 57),Z3992⟩,⟨Z1098,(R Z2191 u44 44),(R u121 Z3149 121),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1119,Z2203,(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u65 Z427 65),(R Z1390 u92 92),(R Z2404 u39 39),Z3579⟩,⟨Z686,Z1592,Z2645,Z3830⟩,⟨Z864,Z1860,(R u57 Z2924 57),Z3998⟩⟩,⟨⟨Z178,(R u71 Z1171 71),Z2259,Z3261⟩,⟨Z503,Z1469,Z2481,Z3652⟩,⟨(R u71 Z736 71),Z1647,Z2681,Z3875⟩,⟨(R u90 Z910 90),(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),Z4041⟩⟩,⟨⟨Z264,(R Z1231 u120 120),(R u101 Z2307 101),Z3333⟩,⟨(R Z545 u67 67),(R u62 Z1520 62),(R Z2537 u97 97),Z3716⟩,⟨Z777,(R Z1735 u33 33),(R u101 Z2734 101),Z3945⟩,⟨(R Z964 u67 67),(R (R Z2061 u103 103) u120 120),(R u121 Z3036 121),Z4070⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R u90 (R Z1338 u74 74) 90) u92 92) u122 122),(R u62 Z2346 62),Z3443⟩,⟨Z602,Z1569,Z2597,Z3775⟩,⟨Z802,Z1799,(R (R Z2803 u120 120) u126 126),Z3975⟩,⟨(R Z1022 u92 92),(R (R Z2141 u44 44) u58 58),(R u62 (R u57 Z3110 57) 62),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4157,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1129,Z2219,(R Z3233 u64 64)⟩,⟨Z441,(R u28 Z1400 28),Z2427,Z3589⟩,⟨(R Z699 u74 74),Z1606,Z2650,Z3840⟩,⟨Z877,Z1869,(R u57 Z2928 57),Z4005⟩⟩,⟨⟨Z183,Z1182,Z2263,Z3297⟩,⟨(R Z519 u3 3),Z1495,Z2486,Z3663⟩,⟨(R u71 Z745 71),(R Z1655 u92 92),Z2688,Z3879⟩,⟨Z924,(R u101 Z1938 101),(R u57 Z3002 57),Z4045⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 (R u90 Z1265 90) 121),(R u101 Z2317 101),Z3384⟩,⟨(R u28 Z552 28),(R u90 Z1532 90),(R Z2563 u58 58),Z3722⟩,⟨Z785,Z1752,Z2748,Z3957⟩,⟨Z973,(R u57 Z2074 57),(R u121 Z3040 121),Z4074⟩⟩,⟨⟨(R u71 Z365 71),(R u28 Z1342 28),Z2373,Z3469⟩,⟨Z626,Z1577,Z2616,Z3782⟩,⟨Z807,Z1818,Z2824,Z3980⟩,⟨Z1032,Z2154,(R u57 Z3117 57),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4162 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1143 7),Z2251,Z3239⟩,⟨Z453,(R u28 Z1404 28),Z2435,Z3619⟩,⟨(R u7 Z713 7),(R u28 Z1612 28),Z2657,Z3860⟩,⟨(R u90 Z899 90),(R u101 Z1892 101),(R u121 Z2937 121),Z4011⟩⟩,⟨⟨Z187,Z1194,Z2267,(R (R Z3316 u120 120) u126 126)⟩,⟨Z525,Z1499,(R u57 Z2499 57),Z3675⟩,⟨(R u71 Z751 71),Z1723,(R Z2696 u120 120),Z3883⟩,⟨(R Z940 u3 3),Z2022,(R u57 Z3012 57),Z4050⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1274 121),Z2330,Z3390⟩,⟨Z579,(R Z1550 u126 126),Z2577,Z3753⟩,⟨Z791,Z1757,(R u62 Z2762 62),Z3963⟩,⟨Z999,(R u121 Z2096 121),Z3095,Z4105⟩⟩,⟨⟨(R u71 Z369 71),(R u28 Z1349 28),Z2383,Z3501⟩,⟨(R Z647 u69 69),Z1582,Z2621,Z3789⟩,⟨(R u1 Z823 1),Z1831,Z2850,Z3987⟩,⟨(R Z1072 u69 69),(R (R Z2168 u74 74) u122 122),(R u121 Z3142 121),Z4142⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1161 71),Z2255,Z3252⟩,⟨(R Z464 u26 26),(R u28 Z1414 28),(R (R Z2461 u44 44) u64 64),Z3635⟩,⟨(R u7 Z722 7),(R Z1630 u64 64),Z2667,Z3866⟩,⟨(R u90 Z905 90),(R u37 Z1908 37),(R u121 Z2941 121),Z4016⟩⟩,⟨⟨(R Z191 u67 67),Z1219,Z2271,Z3322⟩,⟨Z535,(R u62 Z1509 62),(R u121 Z2523 121),Z3710⟩,⟨Z771,Z1728,(R u37 Z2712 37),Z3939⟩,⟨Z950,(R (R Z2035 u39 39) u56 56),(R u121 Z3026 121),Z4059⟩⟩,⟨⟨(R u7 Z338 7),(R u121 Z1280 121),(R u62 Z2341 62),Z3425⟩,⟨(R (R Z596 u74 74) u92 92),Z1562,(R Z2591 u122 122),Z3759⟩,⟨Z797,(R Z1763 u97 97),(R u62 Z2773 62),Z3971⟩,⟨(R Z1017 u92 92),Z2117,(R (R Z3102 u92 92) u122 122),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z1384,Z2389,Z3534⟩,⟨Z655,Z1586,Z2641,Z3820⟩,⟨(R u65 Z845 65),Z1853,(R u57 Z2920 57),Z3993⟩,⟨Z1102,(R Z2193 u44 44),(R u121 Z3150 121),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4153,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1120,Z2205,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R u65 Z428 65),(R Z1391 u92 92),Z2414,Z3582⟩,⟨Z688,Z1597,Z2646,Z3833⟩,⟨Z865,Z1865,(R u57 Z2925 57),Z4000⟩⟩,⟨⟨Z179,(R u71 Z1172 71),Z2260,Z3262⟩,⟨Z509,Z1470,Z2483,Z3656⟩,⟨(R u71 Z739 71),Z1648,Z2682,Z3876⟩,⟨Z913,(R u101 Z1933 101),Z2999,Z4042⟩⟩,⟨⟨(R Z269 u5 5),Z1235,(R u101 Z2310 101),Z3339⟩,⟨Z546,(R u90 Z1527 90),Z2541,Z3718⟩,⟨Z778,(R Z1737 u33 33),(R u101 Z2738 101),Z3952⟩,⟨(R Z966 u67 67),Z2064,(R u121 Z3037 121),Z4071⟩⟩,⟨⟨(R u71 Z361 71),(R (R u90 (R Z1339 u74 74) 90) u122 122),(R u62 Z2348 62),Z3446⟩,⟨Z605,Z1571,Z2600,Z3776⟩,⟨Z803,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2805 u120 120) u126 126),(R (R Z3976 u56 56) u120 120)⟩,⟨Z1023,(R (R Z2143 u44 44) u58 58),(R u62 (R u57 Z3111 57) 62),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4158 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1137 7),Z2220,(R Z3234 u64 64)⟩,⟨Z444,(R u28 Z1401 28),(R Z2430 u103 103),Z3596⟩,⟨(R Z700 u74 74),(R u28 Z1607 28),Z2651,Z3854⟩,⟨Z880,Z1870,(R (R u57 Z2929 57) u58 58),Z4008⟩⟩,⟨⟨Z184,Z1183,Z2264,Z3300⟩,⟨Z520,Z1496,(R u57 Z2490 57),Z3665⟩,⟨(R u71 Z746 71),(R Z1657 u92 92),Z2689,Z3880⟩,⟨Z926,(R u101 Z1939 101),(R u57 Z3003 57),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u90 Z1268 90) 121),(R u101 Z2320 101),Z3385⟩,⟨(R u28 Z558 28),(R u90 Z1537 90),(R Z2565 u58 58),Z3733⟩,⟨Z787,Z1753,Z2753,Z3959⟩,⟨Z977,(R u57 Z2076 57),(R u121 Z3041 121),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R u28 Z1344 28),(R Z2379 u126 126),Z3470⟩,⟨Z628,Z1579,Z2618,Z3784⟩,⟨Z808,Z1819,(R (R Z2829 u39 39) u56 56),Z3982⟩,⟨(R Z1046 u5 5),(R Z2164 u122 122),(R u57 Z3118 57),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z4164 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1145 7),Z2252,Z3241⟩,⟨Z455,(R u28 Z1411 28),(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨(R u7 Z714 7),(R u28 Z1617 28),Z2661,Z3861⟩,⟨(R u90 Z901 90),(R u101 Z1901 101),(R u121 Z2938 121),Z4012⟩⟩,⟨⟨(R Z188 u67 67),Z1196,Z2268,Z3318⟩,⟨Z526,Z1500,(R u57 Z2503 57),Z3689⟩,⟨Z758,Z1724,(R u37 Z2703 37),Z3884⟩,⟨Z945,Z2026,(R u57 Z3013 57),Z4053⟩⟩,⟨⟨Z334,(R u121 Z1276 121),(R u62 Z2332 62),Z3413⟩,⟨Z581,Z1553,Z2583,Z3754⟩,⟨Z794,Z1758,(R u62 Z2770 62),Z3964⟩,⟨Z1000,(R u121 Z2100 121),(R Z3099 u122 122),Z4106⟩⟩,⟨⟨(R u71 Z370 71),Z1355,Z2385,Z3515⟩,⟨(R Z649 u69 69),Z1583,Z2627,Z3791⟩,⟨Z833,(R Z1839 u44 44),(R (R Z2855 u103 103) u120 120),Z3990⟩,⟨Z1076,(R (R Z2169 u74 74) u122 122),(R u121 Z3143 121),(R (R Z4143 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z157,(R u71 Z1163 71),Z2256,Z3258⟩,⟨Z493,(R u28 (R Z1418 u26 26) 28),Z2468,Z3642⟩,⟨(R u7 Z723 7),Z1634,Z2675,Z3868⟩,⟨Z906,(R u37 Z1912 37),(R u121 Z2942 121),Z4034⟩⟩,⟨⟨Z247,Z1220,Z2274,Z3327⟩,⟨Z538,(R u62 Z1510 62),(R u121 Z2525 121),Z3712⟩,⟨Z773,Z1729,(R u37 Z2716 37),Z3940⟩,⟨Z952,Z2055,(R u121 Z3027 121),Z4060⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1319 90),Z2342,Z3427⟩,⟨(R Z597 u92 92),Z1563,(R Z2592 u122 122),Z3760⟩,⟨Z798,Z1765,(R Z2776 u56 56),Z3972⟩,⟨(R Z1018 u92 92),Z2126,(R (R Z3104 u92 92) u122 122),Z4111⟩⟩,⟨⟨(R u1 Z392 1),Z1385,Z2392,Z3550⟩,⟨Z675,Z1588,Z2642,Z3823⟩,⟨(R u65 Z847 65),Z1855,(R u57 Z2921 57),Z3994⟩,⟨Z1103,(R Z2194 u44 44),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4154 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1124,Z2217,Z3211⟩,⟨(R u65 Z431 65),(R Z1392 u92 92),Z2418,Z3585⟩,⟨Z692,Z1598,Z2647,Z3835⟩,⟨Z868,Z1866,(R u57 Z2926 57),Z4001⟩⟩,⟨⟨Z181,(R u71 Z1174 71),Z2261,Z3263⟩,⟨(R Z514 u3 3),Z1477,Z2484,Z3658⟩,⟨(R u71 Z740 71),(R Z1653 u92 92),Z2683,Z3877⟩,⟨Z917,(R u101 Z1936 101),(R u57 Z3000 57),Z4043⟩⟩,⟨⟨Z287,(R u57 Z1248 57),(R u101 Z2311 101),Z3372⟩,⟨Z547,Z1529,Z2544,Z3719⟩,⟨Z779,Z1749,(R u101 Z2740 101),Z3955⟩,⟨(R Z969 u67 67),(R u57 Z2067 57),(R u121 Z3038 121),Z4072⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u122 122),Z2362,Z3449⟩,⟨Z609,Z1572,Z2604,Z3778⟩,⟨Z804,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2806,Z3977⟩,⟨Z1025,Z2144,(R u62 (R u57 Z3112 57) 62),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4159,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1139 7),Z2221,(R Z3235 u64 64)⟩,⟨Z447,(R u28 Z1402 28),(R Z2432 u103 103),Z3610⟩,⟨(R Z704 u74 74),Z1609,Z2655,Z3858⟩,⟨(R u90 Z892 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2935 121),Z4009⟩⟩,⟨⟨Z185,Z1184,Z2265,Z3309⟩,⟨Z522,Z1497,(R u57 Z2493 57),Z3668⟩,⟨(R u71 Z748 71),(R Z1658 u92 92),Z2693,Z3881⟩,⟨Z932,Z1957,(R u57 Z3010 57),Z4047⟩⟩,⟨⟨(R u71 Z321 71),(R u121 (R u90 Z1270 90) 121),(R u101 Z2322 101),Z3386⟩,⟨(R u28 Z560 28),(R u90 Z1538 90),(R Z2566 u58 58),Z3735⟩,⟨Z788,Z1754,(R u62 Z2758 62),Z3960⟩,⟨Z993,(R u57 Z2080 57),Z3052,Z4076⟩⟩,⟨⟨(R u71 Z367 71),(R u28 Z1346 28),(R Z2380 u126 126),Z3477⟩,⟨Z631,Z1580,Z2619,Z3786⟩,⟨Z809,Z1824,(R (R Z2830 u39 39) u56 56),Z3983⟩,⟨Z1054,(R (R Z2166 u74 74) u122 122),(R u57 Z3123 57),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4166,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1148 7),Z2253,Z3246⟩,⟨Z458,(R u28 Z1412 28),(R (R Z2458 u44 44) u64 64),Z3632⟩,⟨(R u7 Z716 7),(R u28 Z1618 28),Z2662,Z3863⟩,⟨Z902,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2939 121),(R (R Z4013 u56 56) u120 120)⟩⟩,⟨⟨(R Z189 u67 67),(R Z1205 u56 56),Z2269,Z3319⟩,⟨Z529,(R u62 Z1504 62),(R u121 Z2516 121),Z3707⟩,⟨Z765,Z1726,(R u37 Z2706 37),Z3885⟩,⟨Z947,Z2029,(R u57 Z3014 57),Z4056⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z1277 121),Z2333,Z3420⟩,⟨(R (R Z593 u74 74) u92 92),Z1557,(R Z2588 u122 122),Z3756⟩,⟨Z795,(R Z1760 u97 97),(R u62 Z2771 62),Z3965⟩,⟨Z1003,(R u121 Z2106 121),(R (R Z3100 u92 92) u122 122),Z4108⟩⟩,⟨⟨Z386,Z1358,Z2386,Z3519⟩,⟨(R Z651 u69 69),Z1584,Z2630,Z3801⟩,⟨(R u65 Z840 65),(R Z1842 u44 44),(R (R Z2856 u103 103) u120 120),Z3991⟩,⟨Z1091,Z2170,(R u121 Z3144 121),Z4144⟩⟩⟩,⟨⟨⟨Z160,(R u71 Z1165 71),Z2257,Z3259⟩,⟨Z497,Z1447,Z2471,Z3645⟩,⟨(R u7 Z725 7),Z1636,Z2676,Z3873⟩,⟨(R u90 Z907 90),(R u37 Z1913 37),(R u121 Z2943 121),Z4035⟩⟩,⟨⟨Z261,Z1222,Z2299,Z3328⟩,⟨(R Z540 u67 67),(R u62 Z1515 62),(R u121 Z2529 121),Z3713⟩,⟨Z774,Z1730,Z2722,Z3943⟩,⟨Z958,(R (R Z2058 u103 103) u120 120),(R u121 Z3028 121),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R u90 Z1336 90) u92 92) u122 122),(R u62 Z2343 62),Z3432⟩,⟨(R (R Z598 u74 74) u92 92),Z1566,(R Z2593 u122 122),Z3762⟩,⟨Z799,Z1773,Z2786,Z3973⟩,⟨(R Z1020 u92 92),(R (R Z2138 u44 44) u58 58),Z3105,Z4113⟩⟩,⟨⟨(R u1 Z398 1),(R Z1388 u92 92),Z2394,Z3572⟩,⟨Z678,Z1589,Z2643,Z3824⟩,⟨(R u65 Z849 65),Z1858,(R u57 Z2922 57),(R (R Z3995 u56 56) u120 120)⟩,⟨Z1113,(R Z2195 u44 44),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R Z4149 u56 56) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
