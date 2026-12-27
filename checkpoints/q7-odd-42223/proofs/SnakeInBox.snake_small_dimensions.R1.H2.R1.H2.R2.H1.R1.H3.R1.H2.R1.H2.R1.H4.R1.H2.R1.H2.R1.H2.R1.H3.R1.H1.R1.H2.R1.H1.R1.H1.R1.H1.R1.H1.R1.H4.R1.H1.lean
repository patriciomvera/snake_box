import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2292858 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751733905) (lf 69825498701855) (lf 3195245)) (node (lf 29139004497941) (lf 17114341567) (lf 110016382146554406048989228) (lf 10201366552)) (node (lf 4228128799) (lf 745539) (lf 208915598770268) (lf 16107044916)) (node (lf 1333091880732491784) (lf 14765695124) (lf 3195163) (lf 123159530176596))) (node (node (lf 22541129293829) (lf 12752191638) (lf 53332690051105) (lf 3424633)) (node (lf 14429708439) (lf 175926222913568) (lf 110621361574202983892762670) (lf 123155772080156)) (node (lf 1318945) (lf 14027432133) (lf 141304358756543) (lf 12885450816)) (node (lf 130304812884109) (lf 696393) (lf 3178801) (lf 139653010145376))) (node (node (lf 385041) (lf 12617998490) (lf 195720318328900) (lf 3441023)) (node (lf 828750302635262088) (lf 9445602264933327044768) (lf 141303419314353) (lf 123156577386536)) (node (lf 106113677910169) (lf 1958095) (lf 141303419248833) (lf 819267)) (node (lf 12819243183) (lf 68725718605853) (lf 3522881) (lf 12819243183))) (node (node (lf 11879456909) (lf 1564735) (lf 13355992209000642732074) (lf 16107044871)) (node (lf 18143888187405) (lf 98530627489893313900199942) (lf 8523800663) (lf 11543543852)) (node (lf 29139809902597) (lf 8855446076609906966728) (lf 3547567) (lf 14228774996)) (node (lf 62126769446929) (lf 139103322218709) (lf 3178845) (lf 62126769446929)))) (node (node (node (lf 1409359877) (lf 8855234388183685070992) (lf 123710025195735) (lf 3244399)) (node (lf 29139004465157) (lf 12819325087) (lf 132507057627309) (lf 139648178307096)) (node (lf 4228112407) (lf 1695949) (lf 140754468831420) (lf 12482797626)) (node (lf 127555698237576) (lf 6376054855) (lf 3277089) (lf 138552693194836))) (node (node (lf 92919001391241) (lf 12953526441) (lf 12986944728738600452128) (lf 3539321)) (node (lf 2214797333) (lf 141300197744825) (lf 1974385) (lf 138548935098396)) (node (lf 18143888220177) (lf 15906480325) (lf 140754602934462) (lf 117660629778496)) (node (lf 1062952877965025420) (lf 598041) (lf 3326257) (lf 17046683748))) (node (node (lf 1433745) (lf 139101174472891) (lf 1603340847750348836) (lf 11274616839)) (node (lf 50031738724379) (lf 680003) (lf 9445818464107209818288) (lf 138549740404776)) (node (lf 106113677893785) (lf 62128917192777) (lf 1157563658807279808) (lf 17046683715)) (node (lf 1450033) (lf 68725987057693) (lf 3342661) (lf 1450033))) (node (node (lf 14026940553) (lf 69823350956079) (lf 62129722712109) (lf 92369177608216)) (node (lf 10478164982626875768844) (lf 4899528773) (lf 8389615707) (lf 139649520484396)) (node (lf 55528894341157) (lf 1744981) (lf 3326221) (lf 15034081376)) (node (lf 97318524526761) (lf 139103322218653) (lf 3342687) (lf 97318524526761)))) (node (node (node (lf 2483200005) (lf 169328347856932) (lf 123710025162911) (lf 3441009)) (node (lf 117108525703317) (lf 17114325167) (lf 138554371571884) (lf 102265050841116)) (node (lf 12819112095) (lf 1679437) (lf 2089087) (lf 116560715481146)) (node (lf 58827831877675) (lf 14430027926) (lf 3326247) (lf 14362132566))) (node (node (lf 109962438246537) (lf 105565532782744) (lf 141302345474209) (lf 3391869)) (node (lf 84122774184073) (lf 106115557171361) (lf 1657386792661942320) (lf 102265856147496)) (node (lf 53330676293661) (lf 1695823) (lf 141304359002337) (lf 131954281152576)) (node (lf 3288719399) (lf 6241869851) (lf 3473717) (lf 138554572243056))) (node (node (lf 1187857) (lf 106115557073053) (lf 1612353544697462822) (lf 12885426183)) (node (lf 120409073885339) (lf 55530236715013) (lf 974899) (lf 105564659515436)) (node (lf 123708011454621) (lf 123709085556937) (lf 3252619) (lf 117661166649416)) (node (lf 62126769446959) (lf 105180088500219139439820828) (lf 3244363) (lf 62126769446959))) (node (node (lf 7674638256168252833928) (lf 11732417495893935505438) (lf 62129722662989) (lf 105563317338136)) (node (lf 103914654638229) (lf 128107132035269) (lf 8523833403) (lf 13422362676)) (node (lf 1324083581899038726) (lf 6241820741) (lf 3260687) (lf 1695846)) (node (lf 132503030849705) (lf 139103053652125) (lf 3391845) (lf 132503030849705)))) (node (node (node (lf 188423) (lf 169328347742228) (lf 140202699579551) (lf 3391859)) (node (lf 1237015) (lf 35738356162593) (lf 69826572574767) (lf 10469629980)) (node (lf 14966579355) (lf 6241755205) (lf 14093884496544902529086) (lf 12483084346)) (node (lf 1417261) (lf 794711) (lf 3195179) (lf 15033204832))) (node (node (lf 112161729937549) (lf 11585104749883086422042) (lf 9445746397716005126304) (lf 3539325)) (node (lf 720660063086346376) (lf 7121298999747529801888) (lf 132507192107217) (lf 11274936360)) (node (lf 87046200935750735069642768) (lf 909391) (lf 141304358772929) (lf 1695811)) (node (lf 7449468971) (lf 122060556427418) (lf 3350935) (lf 7449468971))) (node (node (lf 5435957257) (lf 864795044787617948) (lf 15638003880) (lf 14362001415)) (node (lf 119859250970779) (lf 117111747322053) (lf 1040503) (lf 13892943916)) (node (lf 123708011454609) (lf 132506252353737) (lf 3350935) (lf 131954818023496)) (node (lf 62126769446957) (lf 139103053766869) (lf 3539277) (lf 62126769446957))) (node (node (lf 1220629) (lf 106115691405471) (lf 62129722466349) (lf 13892780056)) (node (lf 8117414157133615939732) (lf 1044949476249747592) (lf 1711436586065690716) (lf 14362001460)) (node (lf 10920688686960707141640) (lf 12544200348022960848916) (lf 3326229) (lf 16913129596)) (node (lf 132503030833321) (lf 9298167940976408625308) (lf 3359079) (lf 132503030833321))))) (node (node (node (node (lf 548869) (lf 132504104607913) (lf 69825364451415) (lf 3244397)) (node (lf 46731190542357) (lf 140200686117039) (lf 110016824868412175078228012) (lf 10201382936)) (node (lf 6375612447) (lf 876611) (lf 141304224653533) (lf 16912449588)) (node (lf 101166882300040) (lf 14295793812) (lf 3244315) (lf 14227898452))) (node (node (lf 22541666164741) (lf 1507478) (lf 6510338129) (lf 3449251)) (node (lf 117658348617879) (lf 106115691421873) (lf 140203907735727) (lf 10469802012)) (node (lf 35736342749213) (lf 14832771277) (lf 140203773386943) (lf 109964048269376)) (node (lf 103365905588364) (lf 696345) (lf 3211569) (lf 835684))) (node (node (lf 385055) (lf 12752216218) (lf 195720318328868) (lf 3539327)) (node (lf 1269787) (lf 9445602263833815416992) (lf 141303419117745) (lf 11275108392)) (node (lf 123705863954585) (lf 1712209) (lf 1157564759124345056) (lf 835651)) (node (lf 16040468655) (lf 68725987057749) (lf 3547567) (lf 16040468655))) (node (node (lf 14026940557) (lf 35738356244527) (lf 1941613) (lf 16912449543)) (node (lf 10477894764999764770828) (lf 13826064583) (lf 3080310) (lf 11543560236)) (node (lf 55528894308389) (lf 5839167571) (lf 3383707) (lf 14362001487)) (node (lf 91880723694654925561987088) (lf 123709890928797) (lf 3277149) (lf 91880723694654925561987088)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 140202833862875) (lf 3285391)) (node (lf 46732801187861) (lf 17114325179) (lf 139104127393965) (lf 92369446043676)) (node (lf 6375858207) (lf 1794253) (lf 140754468700348) (lf 109963645616186)) (node (lf 1044936280432255112) (lf 14899929286) (lf 3178789) (lf 139652204838996))) (node (node (lf 110511187435657) (lf 12953526425) (lf 123710025212113) (lf 3187075)) (node (lf 2214797321) (lf 106115691323553) (lf 62129856946225) (lf 139648446742556)) (node (lf 35736342732825) (lf 13758931085) (lf 1153061708313116862) (lf 123158187999296)) (node (lf 129754989961356) (lf 1794139) (lf 3375413) (lf 16107044966))) (node (node (lf 1433759) (lf 103916399599773) (lf 1603340847750348836) (lf 11543085063)) (node (lf 10404368998033204142098) (lf 1613893) (lf 9445818464106941382832) (lf 139649252048936)) (node (lf 123705863938201) (lf 62127843385361) (lf 3162371) (lf 13422420040)) (node (lf 35737416622125) (lf 68725718556749) (lf 3211591) (lf 35737416622125))) (node (node (lf 11879587985) (lf 69823350956063) (lf 68726792478821) (lf 94568200896536)) (node (lf 103914654638235) (lf 44535120437257) (lf 8389615675) (lf 12482723892)) (node (lf 55528894275589) (lf 6241820755) (lf 3162383) (lf 819279)) (node (lf 106114751783085) (lf 139103053717709) (lf 3490145) (lf 106114751783085)))) (node (node (node (lf 4630683653) (lf 169328347856916) (lf 140202833862815) (lf 3457393)) (node (lf 10470228117) (lf 17114325151) (lf 1957999) (lf 105563585773596)) (node (lf 14966595743) (lf 5436448837) (lf 69827243663455) (lf 117660227125306)) (node (lf 1342104577880981547) (lf 6510272597) (lf 3408169) (lf 131955757547606))) (node (node (lf 9887797121270329483268) (lf 1531963) (lf 1153045214564942032) (lf 3416479)) (node (lf 101715094462613) (lf 106115557105825) (lf 1657386792527724592) (lf 105564391079976)) (node (lf 35736342700049) (lf 663631) (lf 141304359002305) (lf 138551351017536)) (node (lf 4228259887) (lf 14967087323) (lf 3522869) (lf 139654083887216))) (node (node (lf 3288473613) (lf 139101174472877) (lf 132506789159081) (lf 13422362631)) (node (lf 120409073901723) (lf 55531042086981) (lf 1007667) (lf 11543273516)) (node (lf 106113677861009) (lf 132505178579145) (lf 3285391) (lf 123158724870216)) (node (lf 35737416605737) (lf 123709890978005) (lf 3260747) (lf 35737416605737))) (node (node (lf 1812111379) (lf 11732696719070832476190) (lf 62129722662957) (lf 10201096216)) (node (lf 121508719730837) (lf 114912455598217) (lf 8255135803) (lf 647220)) (node (lf 1324114368627269638) (lf 6241820693) (lf 3326223) (lf 16107044943)) (node (lf 132504104607919) (lf 9298167940976811344076) (lf 3424613) (lf 132504104607919)))) (node (node (node (lf 319495) (lf 12819308695) (lf 9371954918371161129118) (lf 3252619)) (node (lf 10256777031044682629126) (lf 175926223028272) (lf 69826438291503) (lf 13892812828)) (node (lf 12819095703) (lf 7315497029) (lf 14093884496544902398014) (lf 131953878499386)) (node (lf 59926403964965) (lf 712777) (lf 3309867) (lf 15033221216))) (node (node (lf 112161730035853) (lf 12752224443) (lf 1153045214564843680) (lf 3359103)) (node (lf 828750302635278484) (lf 9445602264933595545776) (lf 132507192107185) (lf 13892911144)) (node (lf 88521357631641) (lf 1712335) (lf 141304224686305) (lf 14227767363)) (node (lf 4228243495) (lf 1810525) (lf 3375425) (lf 4228243495))) (node (node (lf 3288604689) (lf 1135012671898730652) (lf 7449976939) (lf 15033171975)) (node (lf 1286173) (lf 13691846853) (lf 974951) (lf 116559775957036)) (node (lf 7084274890716363292816) (lf 123709085524113) (lf 3416479) (lf 138551887888456)) (node (lf 35737416572945) (lf 121510733455517) (lf 3244369) (lf 35737416572945))) (node (node (lf 29138736029715) (lf 140200686117051) (lf 68726792429645) (lf 116558433779736)) (node (lf 8117414157133615939724) (lf 1044949476249731208) (lf 208915598884972) (lf 15033172020)) (node (lf 1333091880732508196) (lf 121510330671253) (lf 3211543) (lf 17046683727)) (node (lf 106114751766673) (lf 1826911) (lf 3424615) (lf 106114751766673))))) (node (node (node (node (lf 1161964988953313284) (lf 132503030800529) (lf 69825364418591) (lf 3309933)) (node (lf 29138736029701) (lf 140200686117023) (lf 139104396091597) (lf 131951596797976)) (node (lf 4228112411) (lf 876635) (lf 141304224653501) (lf 17046683700)) (node (lf 127555698294953) (lf 120960574849172) (lf 3522845) (lf 14227914836))) (node (node (lf 79791760533807327459983364) (lf 12752191638) (lf 6510321697) (lf 3473785)) (node (lf 1253401) (lf 141300197744829) (lf 131957436039342) (lf 10469818396)) (node (lf 35736342749209) (lf 15906513101) (lf 140754603065566) (lf 13893107776)) (node (lf 129754989985965) (lf 794697) (lf 3244337) (lf 16107044964))) (node (node (lf 9961593105864873607174) (lf 106115557187757) (lf 1603340847750348836) (lf 10200743943)) (node (lf 32437673631771) (lf 565315) (lf 9445818464107210014896) (lf 11275124776)) (node (lf 123708011454623) (lf 62127843418185) (lf 1157564759124345024) (lf 16107044931)) (node (lf 16040583343) (lf 68725987057741) (lf 3178821) (lf 16040583343))) (node (node (lf 10805715081) (lf 35738356244511) (lf 62129722712165) (lf 17046683655)) (node (lf 10478164982626875818004) (lf 14362984647) (lf 8523849851) (lf 131952938975276)) (node (lf 55528088969221) (lf 6107619411) (lf 3211529) (lf 14362992726)) (node (lf 91882494582086001678942224) (lf 139103322218701) (lf 3211615) (lf 91882494582086001678942224)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 123710025195679) (lf 3375473)) (node (lf 46732801122309) (lf 140200551866543) (lf 138554573168844) (lf 94568469331996)) (node (lf 10805829787) (lf 1794255) (lf 1153060608667254972) (lf 12482895930)) (node (lf 1044936280432255112) (lf 122060220711062) (lf 3211559) (lf 123159664394326))) (node (node (lf 110512261177481) (lf 12416524441) (lf 123710025212065) (lf 3219847)) (node (lf 10330320810210796666888) (lf 141300197744817) (lf 1657386792662171728) (lf 94569274638376)) (node (lf 35736342732817) (lf 15906611405) (lf 140203706269886) (lf 12885721152)) (node (lf 1062952877965025420) (lf 6376104027) (lf 3391797) (lf 16912449638))) (node (node (lf 1695903) (lf 139100906021037) (lf 1612353545167495238) (lf 425991)) (node (lf 10404369013426501148690) (lf 55530505183301) (lf 9445818463007429755056) (lf 11543150636)) (node (lf 106113677893777) (lf 62128917192721) (lf 3195139) (lf 13893173320)) (node (lf 35737416622121) (lf 68725718556701) (lf 3342663) (lf 35737416622121))) (node (node (lf 14027071633) (lf 69823216705583) (lf 68726792478765) (lf 10200973336)) (node (lf 121506572230797) (lf 114912455614661) (lf 8523833451) (lf 12885426228)) (node (lf 10773348923201055662084) (lf 5704933445) (lf 3211535) (lf 1695844)) (node (lf 132503030849709) (lf 121510330736797) (lf 3514795) (lf 132503030849709)))) (node (node (node (lf 4630814725) (lf 1387137825643986964) (lf 140202699612375) (lf 3482023)) (node (lf 14228324501) (lf 9371810785588751483038) (lf 69826572574827) (lf 10469531676)) (node (lf 10671579287) (lf 6241787981) (lf 69826438225983) (lf 123157785346106)) (node (lf 1342130966160048171) (lf 5839167561) (lf 3457321) (lf 138552827412566))) (node (node (lf 95118293082253) (lf 11585104751532957909034) (lf 1013431976714698912) (lf 3441021)) (node (lf 88520954929289) (lf 141300197695665) (lf 132507192107241) (lf 11274838056)) (node (lf 53330676293657) (lf 647239) (lf 141304358904033) (lf 139650862661696)) (node (lf 7449485359) (lf 14832853147) (lf 3359035) (lf 139654889193596))) (node (node (lf 2214731785) (lf 139101174472861) (lf 16108036296) (lf 1695751)) (node (lf 102265185861787) (lf 55531042021381) (lf 679987) (lf 109962706092076)) (node (lf 123705863905425) (lf 132506252353741) (lf 3293443) (lf 13422592072)) (node (lf 62125695672361) (lf 139103322218715) (lf 3293515) (lf 62125695672361))) (node (node (lf 3422724115) (lf 12953575611) (lf 68727060930637) (lf 109961363914776)) (node (lf 6936696433977169445004) (lf 1044949476249747652) (lf 2072701) (lf 1695796)) (node (lf 1384489) (lf 5704818709) (lf 3178773) (lf 16107823216)) (node (lf 106114751766697) (lf 9298167940976811344028) (lf 3457381) (lf 106114751766697)))) (node (node (node (lf 581639) (lf 12752191638) (lf 9371950412022486253726) (lf 3375481)) (node (lf 10671562903) (lf 175926223028256) (lf 110620845065368920025317422) (lf 116558702215196)) (node (lf 14966579351) (lf 7315628109) (lf 14093884496544365527102) (lf 138550948364346)) (node (lf 11068262641749675245580) (lf 712729) (lf 3457325) (lf 131956428636256))) (node (node (lf 139271) (lf 104466222637210) (lf 1153045214430625952) (lf 3383707)) (node (lf 828746454143238280) (lf 9445602264933595545760) (lf 132507191877809) (lf 116559507521576)) (node (lf 106113677910173) (lf 1695943) (lf 141304224686273) (lf 14362001475)) (node (lf 7449468967) (lf 68725987057755) (lf 3408193) (lf 7449468967))) (node (node (lf 5436088337) (lf 1135011022429847708) (lf 7315742763) (lf 819207)) (node (lf 18143888236565) (lf 1630279) (lf 974935) (lf 117659287601196)) (node (lf 29140078370853) (lf 132505178546321) (lf 3449251) (lf 139651399532616)) (node (lf 62126769446953) (lf 139103053766813) (lf 3342673) (lf 62126769446953))) (node (node (lf 29139004465171) (lf 12953575599) (lf 68726792429613) (lf 117657945423896)) (node (lf 8117414157133615890572) (lf 630851) (lf 208915598884956) (lf 819252)) (node (lf 1333088032240467976) (lf 14765695172) (lf 3408153) (lf 17047347326)) (node (lf 132504104607917) (lf 69825498701915) (lf 3359083) (lf 132504104607917))))) (node (node (node (node (lf 872488965) (lf 132504104607889) (lf 105784551419033653416149022) (lf 3211631)) (node (lf 46732801155093) (lf 12819325103) (lf 139104396091565) (lf 138548666662936)) (node (lf 6375596059) (lf 12175328519692063703106) (lf 140754468831452) (lf 105565599039546)) (node (lf 127555161366664) (lf 1761367) (lf 3178785) (lf 131955623329876))) (node (node (lf 79791760605864921497911300) (lf 1556630) (lf 53332555735073) (lf 3506553)) (node (lf 18143619751945) (lf 106115691389105) (lf 139654017433774) (lf 131951865233436)) (node (lf 53330676293663) (lf 14832738501) (lf 140754603065534) (lf 116561118134336)) (node (lf 129754184654988) (lf 794649) (lf 3260721) (lf 16912449636))) (node (node (lf 1302673) (lf 106115557187741) (lf 195719848296484) (lf 10469212167)) (node (lf 32437539397651) (lf 581699) (lf 8892402629997261095088) (lf 131952670539816)) (node (lf 88521223381137) (lf 62128917192781) (lf 1157564758318907584) (lf 16912449603)) (node (lf 130854635831471) (lf 53332555702301) (lf 3227973) (lf 130854635831471))) (node (node (lf 11879456905) (lf 69823350956091) (lf 68727060930667) (lf 85772107743256)) (node (lf 10478164982626875817996) (lf 1646665) (lf 8389615723) (lf 138550008840236)) (node (lf 29140078338053) (lf 5839151123) (lf 3227913) (lf 15033172047)) (node (lf 91882494649641645491191824) (lf 123709890863261) (lf 3318163) (lf 91882494649641645491191824)))) (node (node (node (lf 1409392645) (lf 29140480991253) (lf 140202833862871) (lf 3408241)) (node (lf 83418980732527781374738436) (lf 140200551866527) (lf 131957301805228) (lf 10469408796)) (node (lf 10805829783) (lf 14631420108) (lf 139104060407996) (lf 13893058618)) (node (lf 32438747504683) (lf 14899929238) (lf 3227943) (lf 14362116182))) (node (node (lf 110512261243017) (lf 106115288604825) (lf 123710025113761) (lf 3375485)) (node (lf 88520954929301) (lf 141300197744801) (lf 1657386792662171696) (lf 11274715176)) (node (lf 53328528777233) (lf 14832738445) (lf 141304359002353) (lf 12885737536)) (node (lf 3288719403) (lf 6241869907) (lf 3424565) (lf 17046683750))) (node (node (lf 113261375897744) (lf 139100906021021) (lf 1612353545167495206) (lf 12482723847)) (node (lf 102815008792731) (lf 55531042054213) (lf 1007735) (lf 102266124582956)) (node (lf 123705863938193) (lf 101553310987325458780586000) (lf 3227907) (lf 116561655005256)) (node (lf 62125695688745) (lf 68725718491165) (lf 3195211) (lf 62125695688745))) (node (node (lf 14027202705) (lf 69823216705567) (lf 68727060930661) (lf 102264782405656)) (node (lf 121508719730843) (lf 110514274869385) (lf 8523833435) (lf 548916)) (node (lf 56628003282983) (lf 46734814781461) (lf 3244303) (lf 835663)) (node (lf 106114751783081) (lf 139103053717661) (lf 3375461) (lf 106114751783081)))) (node (node (node (lf 73735) (lf 1387137825643986964) (lf 140202699612319) (lf 3359091)) (node (lf 14228357269) (lf 1581121) (lf 69826572574823) (lf 109961632350236)) (node (lf 12819095707) (lf 7315529805) (lf 14093884496544902529118) (lf 12483067962)) (node (lf 1342130966965370923) (lf 712789) (lf 3522857) (lf 139652339056726))) (node (node (lf 112711552966797) (lf 11585104751532957909018) (lf 1153045214564941984) (lf 3473789)) (node (lf 101715631349909) (lf 141300197695649) (lf 141303419363565) (lf 109962437656616)) (node (lf 53330676293649) (lf 778319) (lf 141304358904001) (lf 13422362691)) (node (lf 4228243499) (lf 14967070875) (lf 3277119) (lf 4228243499))) (node (node (lf 3288473609) (lf 139100905906333) (lf 16108036264) (lf 14227767303)) (node (lf 119857371906203) (lf 97926090784102505085681668) (lf 1666398940255895602) (lf 11543371820)) (node (lf 123708011454617) (lf 132505178579089) (lf 3326211) (lf 13422608456)) (node (lf 35737416605713) (lf 123709890977949) (lf 3342667) (lf 35737416605713))) (node (node (lf 5570207763) (lf 106115691405487) (lf 68727060930605) (lf 10201194520)) (node (lf 8117288054694580748428) (lf 936859236700815496) (lf 68727732019293) (lf 14227767348)) (node (lf 26940786663461) (lf 51132995510293) (lf 3227925) (lf 16912449615)) (node (lf 97318390276241) (lf 9298154428528259072156) (lf 3539301) (lf 97318390276241)))) (node (node (node (lf 1122313) (lf 1556664) (lf 1843297) (lf 3408249)) (node (lf 14429659287) (lf 1441187619047604256) (lf 110621361578709332567638062) (lf 117658213859356)) (node (lf 14966841503) (lf 100344827939109294114897932) (lf 14093884494345342271550) (lf 139650460008506)) (node (lf 11068532859376786243596) (lf 794709) (lf 3522861) (lf 138553498501216))) (node (node (lf 253969) (lf 104466222637210) (lf 59930162274341) (lf 3408255)) (node (lf 828750302635278472) (lf 9445602264933595480224) (lf 132507057856721) (lf 117659019165736)) (node (lf 123705863954589) (lf 1827023) (lf 141304224555201) (lf 15033172035)) (node (lf 7449600047) (lf 68725718605909) (lf 3440961) (lf 7449600047))) (node (node (lf 5436219409) (lf 1135012671898615964) (lf 7449960491) (lf 835591)) (node (lf 15944730714125) (lf 56630687899719) (lf 8523800679) (lf 123156845821996)) (node (lf 55528357437477) (lf 132506252353681) (lf 3482023) (lf 14227767375)) (node (lf 62125695639569) (lf 123709890928845) (lf 3424597) (lf 62125695639569))) (node (node (lf 46732801122323) (lf 12953575583) (lf 68726792233005) (lf 123155503644696)) (node (lf 2214846491) (lf 745549) (lf 1711436586065690716) (lf 835636)) (node (lf 1333091880732508168) (lf 120960574849172) (lf 3522841) (lf 117661971955796)) (node (lf 132503030833297) (lf 69825498701911) (lf 3178861) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e023dbc1d90535 0x19f23dcc77f0732 0x1d4a3ddc399074e 0x1d423dec78d0736) (w 0x1ef63de8399074a 0x1efe1ee83f1061d 0x13a3e0c4a30a4d 0x6a23e1c14f027e)) (q (w 0x18ac2d047c58496 0x18cc2d645a18ad6 0x187a3e4c61f0f8f 0x1f3631887cb8c66) (w 0x1f4627d87cf89c6 0x16ba3e9c4eb09f5 0xf84283455d8aba 0x153c30d85d08fab))) (q (q (w 0xc3a3ebc005060e 0xc3a3ecc3d507ca 0x17023edc3d907d6 0x82c10847dd8ac2) (w 0x1f8630a85f48fbf 0x1f9622187e38b62 0x142a7c5510a9d 0x1534316856c8aa3)) (q (w 0x16fa3f3c005008a 0xa743f4c6210c46 0x1fb631e85f88fd7 0x60a3f7c0290319) (w 0x18cc31847f18052 0x13f43fac5bd0fe7 0x1fe63fa829c8fef 0x1fee1e983df061d)))) (q (q (q (w 0x18d23fec20b0425 0x58c10847ff8aba 0x18a2401c20b1003 0x56402748058ac2) (w 0x5a41084807828a 0x202e01a80709013 0x15ca406c15d0421 0x8f22acc0450ab2)) (q (w 0x5041604573819e 0x185c26b480f8406 0x204e0aa804e9023 0x18ba40ac3cd09f9) (w 0x135c27e86170c7a 0x16b4319857c8c2f 0x205e2b085b28afb 0xc3a40cc39d0ea1))) (q (q (w 0x16ea40dc3e707ae 0xfbc287481d8c7a 0x208609582a0903f 0x18822fcc5f9089d) (w 0x98410f48238c46 0x209e31e863a904b 0x18ea2fdc6230bf5 0x209c306481d903a)) (q (w 0x20ae3f9860e9053 0x17aa416c5bd0541 0x1fd415045eb8bda 0x20be1f083808bdb) (w 0xe02418c3ef0a15 0x18b42e7483387c6 0x20d602283070ada 0x132a41bc11901ad))))) (q (q (q (q (w 0x80c0c548398406 0x1acc0ab86c09077 0x20fe0ab80be907b 0x210639681570f31) (w 0x17ca421c5310e55 0xd6421e48458c46 0x21261ac82f8908f 0x16f2425c62d0b31)) (q (w 0x80c372484d8f8e 0x7e4398484f8da2 0x1602427c84f03ea 0x1606066857b0c5a) (w 0x17062e0880509c5 0x201627187e9053d 0x183c428c6330be1 0x21560f7804e90a7))) (q (q (w 0x16723e5c7cb0be1 0x15842c2459d8c2a 0xcec19e82f88b0b 0x21662af85b090af) (w 0x13a42dc27d0439 0x13a088c1c10222 0x1f8c223485d84f2 0x149a430c21510bf)) (q (w 0x8b411148638502 0x219e29f82c290cb 0x13f2434c6150c6d 0x1704150486b89d6) (w 0x139423e84fa90db 0x21c6116818890df 0x138c439c55f0c49 0x156c41648758bea)))) (q (q (q (w 0x1a0a2d6c2190b5a 0xc9c283482d89b6 0x7e40c643278652 0x10f4089815a90ef) (w 0x121c26648798866 0x118c263487b83f2 0x21fe129850a90fb 0x14f424382530a11)) (q (w 0x220e3e484e29103 0x872442c14b017d 0xa14027488784ea 0x209c31748898506) (w 0x21d643a84469117 0x22361f4814b108d 0x142a447c3ef0701 0x60a448c3ef04aa))) (q (q (w 0x11740cb48938382 0x8720cbc19d033e 0x18ec28d419f850e 0xa3411d45638ac6) (w 0x225e127850a912b 0x146a44cc1e9009d 0x9dc42e489b87fe 0x2176144822084ef)) (q (w 0x223a44ec0d1061d 0x103c294489f8122 0x13a451c5311143 0x902452c28d051e) (w 0x118c28348a781a2 0x22ae143823a9153 0x22b612080cf009e 0x12ca457c5cf060d)))))) (q (q (q (q (q (w 0xa2411e48b190a6 0x104402748b3819e 0x22de26984fc916b 0x177a433c15710cd) (w 0x52c39545df8c46 0x7c426548b98292 0x14ec3c048bb8946 0x1f8c10848bd8f0e)) (q (w 0x146a460c447117f 0x8d2461c4d109a6 0x133c28e48c589e2 0xedc20d451d8a3e) (w 0x188c31a451f8232 0x232627284fa918f 0x13a465c62d0a99 0x138a466c06b0386))) (q (q (w 0xd7c21d48cf89b2 0x234e242830e91a3 0x235610381f3009d 0x235e27184db0d49) (w 0xa720f8c1f1009d 0x55c21e48d98242 0x18ac2ba48db8a82 0x15d6002808f0a96)) (q (w 0x13ea46ec06b009d 0x182c2db48df8f9a 0x11413985718ae2 0x80411782c084e7) (w 0xed406b45b782a6 0x238e13a823c91c3 0xe12472c0870431 0x1f2410848e787b2)))) (q (q (q (w 0x17c62f8844291d3 0x204a475c09f0445 0x82c40648138286 0x23be01b81ac91db) (w 0x178c18385530ba5 0x174e26d87ae8aa7 0x88205ac0b50305 0x8822f1c09f045a)) (q (w 0x7c0c048f1813e 0x23d604f839091e7 0xc1a47bc12b0539 0x1f2c22145d18ba2) (w 0x156e2ad85f08f97 0x16522f8c48b11dd 0x156c2de455f8abe 0x21ce439859491df))) (q (q (w 0x36247cc0370355 0x15b402248fb8232 0x23fe2de829c91fb 0x13ea2b0c5610afd) (w 0x21a42fa457f88de 0x112434c4f90beb 0x78e0f185a18b42 0x24060fd81eb009d)) (q (w 0x13ec481c82b0965 0x241e0b187a8920b 0x11022cac8590b29 0x17d42214859859e) (w 0x242e26984ff1213 0xdfa486c261044d 0xf641dc490f87c6 0x244e087821c9223))))) (q (q (q (q (w 0x60248ac4630a1d 0x15f4056491782c6 0x175c183457d8426 0x24661e484fc8baf) (w 0x22c3c5491b89d6 0x247e23e87a8923b 0x159a42dc22910b5 0x188c30845678c36)) (q (w 0x186c2e349218c42 0x18ac2a580048b8f 0xd40a380fc8a97 0x2496272851a9247) (w 0x62a493c20b042d 0x24ae1028929805a 0x13f2496c3fb071d 0x24be2d788c7918e))) (q (q (w 0x24c627f847d0e59 0x85a497c92f0425 0x112c485821786ea 0x170c2d9879902d2) (w 0x18d431185f30c72 0x14dc3ce84770a02 0xa0410f45f38776 0xfd249ac22f1267)) (q (w 0x1e621fac3f90616 0x188c31a84ff08fa 0x1c5427588ed0b5e 0x5242f982bd048e) (w 0xa0427a836907ea 0x8ac1dd89350d82 0xfe61d1872b0cfe 0x8922f9c3490965)))) (q (q (q (w 0x11dc3d24225813a 0x5a4340493588fa 0xfe61cf83f8926f 0x24e61a0833b0995) (w 0x13a49dc02900e1 0x24f621d833f0826 0x1cba49fc8890a51 0x27c05f494189b6)) (q (w 0x1c8c394802f1287 0x19c411683a1072e 0xe3a218c5390862 0x251e2078945813e) (w 0x10ea4a4c3970e52 0xa4c027494b86b6 0x10ac49e494d8522 0x16dc16081ef0a52))) (q (q (w 0x8b44a481570502 0x215610088549293 0x14a421684130582 0x19c433c82810452) (w 0xfe41d184311292 0x103c1cb867c8863 0x19c429c82810a52 0x25a4a4c3f90746)) (q (w 0x24f403380c101e6 0x14a4293842b0386 0x14e40ab82bd0582 0xda4033c2810456) (w 0x103c1cb87288387 0xfe44a481c30a52 0x188c31a89308857 0x1c1c27588ed0b5e))))))) (q (q (q (q (q (q (w 0x1acc1dd842b0516 0x10c41fc89490386 0x138c268880c8857 0x18cc2e1861f0b66) (w 0x11dc28086310c72 0x1acc21585350e62 0xfe41dd89490386 0x103c1c541c38862)) (q (w 0x5a40ae86c287f3 0x10c63f282108857 0xd6c49f45af9216 0x24c629c840f0876) (w 0x24f613f827d009d 0x2fa49fc8cf0ef9 0x13642e94949805e 0x253e30f84e28ba7))) (q (q (w 0x13644a8c7cf09f9 0x55c1fa495389ca 0xcb418749558292 0x23ac35f4957899a) (w 0x114c017883a92b3 0x1404272891e9077 0x1884311863509fa 0x70c2e984e30776)) (q (w 0x247e30f88ce8387 0x111a4adc3bb12a5 0x18f42fc495d86de 0x257e13d82be8bf3) (w 0x1c4197803507ed 0x202e1ae880a92c3 0xfce184830d07e5 0x6a24b1c3b50479)))) (q (q (q (w 0xe5c3c64965865e 0x58c3704967873e 0xe7c1d1867e92d3 0x15c62b8804492d7) (w 0x3024b6c01f0171 0xecc21d82a9012e 0xac0388961006a 0xfda04bc95506b6)) (q (w 0x13f2154c309061a 0x21ac38f896189ca 0x24c4389496f8776 0x25c604587fc9263) (w 0x170c30f85b311ae 0x21ac31886390c66 0xcfc19d843a92e7 0x24be045892e92eb))) (q (q (w 0x15ca4bbc4970e31 0x7ac128804f04ee 0x18ac2c3497983f6 0xe7c3a945878ad6) (w 0x161c022497b8742 0x91c2b988d48b0f 0x100c41a457384f6 0x15cc4af4403880a)) (q (w 0xa2c11d4405848e 0x1f1601a87c48ae7 0x22b24afc0350345 0xe7c39548ad8496) (w 0x25fe0b187a492fb 0x24f24afc95f1279 0x8ac15c80bf0056 0x25ac4bd809f1172))))) (q (q (q (q (w 0xfcc4c0c39f12ce 0x25f412884f506d2 0x261622981849307 0x261e33481630d01) (w 0x25ac4c4c22b0449 0xda41f9804f127a 0x260c0fd81eb09ea 0x1f3427c43f392fa)) (q (w 0x22124bec4e5119e 0x3024c1c02f013e 0x1c9440d498b805e 0x1c3c4af498d87e6) (w 0x1d924afc27504a2 0x2ec04f893d072e 0x19e449e498f8456 0x21c07a8035131e))) (q (q (w 0x8dc3fe80c300f2 0x18f42e185b50b66 0x13ac435862f0c72 0x5441dd895f0416) (w 0x19e24afc26104a2 0x8ac40d898f8746 0x9440a8895f0572 0xab44ba893c92bf)) (q (w 0xe3604f838c9323 0xaf429c89530ef9 0x206c4c783bb0456 0x257c0fd899104a2) (w 0xfce1f9898d02a2 0x1cd240dc4630349 0x1c1c145895f92a6 0x26361f983bb12e6)))) (q (q (q (w 0x89a4c9c22d043d 0xe5c3948995813e 0x19c24c6c98d132f 0x26364c689998746) (w 0x25c4b983a10e15 0xfd41dd8275127a 0x25e1b484f50552 0x233c4cdc9730e3d)) (q (w 0x25bc31886330c3e 0xae416082450a72 0xeec4aa822b012e 0x25e27a836907ea) (w 0x23460ac854111a1 0xe8c34284970d05 0x24941fd893d11a2 0x266c27284d90a32))) (q (q (w 0x25bc317863d0c76 0xda415483f50776 0x9d4140826109ea 0xfdc196896491a3) (w 0x13d41b4824512c6 0x19ba468c09711a2 0x25be4b989658746 0x25ba4cdc7ff0431)) (q (w 0x25e04b83bb11a2 0x882468c3b30a51 0x894027499d8456 0x7ec4c882a90456) (w 0xfd404b81eb12aa 0x26424cfc36909ea 0x22d433e42ab8556 0xc8c1cb83a30876)))))) (q (q (q (q (q (w 0x914155896307ee 0x25c0f581fb133e 0x13d41b483f50552 0x88605082208647) (w 0xfde1cb83a30cf9 0xfda45ac145009d 0xc8c15a804f0442 0x7ec15582a9116a)) (q (w 0x13d41b483f503d6 0x267c4b78097133e 0x25e1dd83f3131a 0x15b431685990329) (w 0x117c0dc8107008a 0x231411b8519124a 0x18bc31e85b50c76 0x139426c820b10d6))) (q (q (w 0x24f437486cf00a2 0x192c130828104ea 0x1b7a083c6d90dae 0x19c3744221873e) (w 0x18cc30f8221119e 0xda41dd886b0c62 0x8ac15e82470d9e 0x41c1b484f512aa)) (q (w 0xe8c33540678776 0x13a033c0670443 0x7bc15e82a9827a 0xe5c36e42ab8402) (w 0xae407980bb013e 0xda427a89550456 0xe2a079c3bb020e 0x3cc110432387f6)))) (q (q (q (w 0x19c15a821e81e7 0x19e1dd810701e6 0x3ce49d832f0075 0x41e13a89730d9d) (w 0xad631084e5118d 0x1b44197c22b043d 0x25c3688067020e 0xe8c33583bb0386)) (q (w 0x1622033c1c3012e 0x187204bc5a70c16 0xd6421a4107904e 0x173c31686068387) (w 0x10d21f9c307093a 0x153c2c143f586b6 0x202a065c0cb000a 0x92c0d2449d8056))) (q (q (w 0x15b6068823e8a9f 0x16261258489061e 0x1f9a2ccc24b0475 0xd6c39145a780fe) (w 0x21aa2e7c3a1087a 0x153a305c7fd06e6 0x7b402745898b12 0x18f4408463183fe)) (q (w 0x202e1ac84328c77 0x122444e4811881e 0x13c01a87c501f6 0x92c2c482870512) (w 0x70c207895e8b13 0xe5c391872b0e52 0x70e03383a1073e 0x19c2c48693079a))))) (q (q (q (q (w 0x173c02745898e4a 0xa2c14382890a8a 0x1f161cf872b0e4a 0xe5c394809f044e) (w 0x162444ec06709ea 0x27c14382268b13 0xe5c39587291026 0x16262c48725073e)) (q (w 0x187245ac287043d 0xfec2b148c78c76 0x1c8c29083f48ac7 0x11c14a83a10b9e) (w 0x18ec2d545cf8092 0x82c1b9836b0ffa 0x1f3c435436b89d6 0x1c1c4a0895586d6))) (q (q (w 0x14a22c4c5891283 0x16244cc495f8816 0xa2431887c48b13 0x1624392806709ea) (w 0x1c942e7894c8f8b 0x10d426185448b9f 0x13d414a811f086e 0x19c2e781c100ce)) (q (w 0xe7c39587c50b12 0xdac4a842958b32 0xa5614a894086d7 0x25cc0e1889d0e0d) (w 0x1a4c1d18671079a 0x1ac08841c3852a 0x19c4392899700d7 0x4462c481c30746)))) (q (q (q (w 0x16ac0e1c63d0b69 0x130e249844e852b 0x170c31a85b30c15 0x162631086290c46) (w 0x16d608882511301 0x6b42da85410919 0xd407d80d90616 0xae413a827f127a)) (q (w 0x19c27a822b0586 0x1da20d6c11104a2 0xcec1cf848d886a 0x6b603381ad067e) (w 0x122e7c2750571 0x9d42cc454d8a9a 0x25407e45998222 0x256128893d006a))) (q (q (w 0x1542138c57104e1 0x182e106857182c2 0x1a2433784d912a9 0x25415f85390746) (w 0x19c1b485990b6a 0x2560d6811104a2 0x16663be82810a59 0x2560d6898f0129)) (q (w 0x15ea0d6c3cd125d 0x173a2bdc0051196 0x16d608882450456 0x1a222e7c1630d45) (w 0x199c29c83cd12a6 0x9d415f83a312d6 0x44412280950b6a 0xdcc2d987fc8b6b)))))))) (q (q (q (q (q (q (q (w 0x1a4431489730b86 0x103c21b45b391ae 0x1c7a311c5390c43 0x1c54389862312a6) (w 0xe5c2d983cd12e6 0x14e416045b3873e 0x125c22747c58502 0x232e1ad804e913b)) (q (w 0x19c04a85b50b65 0xcec24640958222 0xcfc28f4111867e 0x129e1a084a6891b) (w 0x106a20ec33f0839 0x259c3dc441b867e 0x12961a084a48a3f 0x23321b0c33b06c1))) (q (q (w 0xa2c29645b38682 0x26e00c809a8b6b 0xb821a7c333069d 0x5c01242e1803a) (w 0x9e00b8026804b 0x101a16bc2c505ad 0xce42504407866e 0x127e19c849e8943)) (q (w 0x5ca0b8c01b02e1 0x114c49541738036 0x203e117880e8f73 0xfca466c4db09c5) (w 0x24e44ab43f38672 0x155e2ab80049257 0x112002c5550009 0x15ac02245558ade)))) (q (q (q (w 0xc1e2ea8306808b 0x118218fc5d9063d 0x186426b44618bfa 0x118631e846089af) (w 0x135a2b5c6150c25 0x170c2cf44d78c66 0x165e2e185968adf 0x1802022c62b0089)) (q (w 0x18b42a6459f8c5a 0x170e31688ae8a9b 0x163a2bbc61b0aed 0x179c002458f8c36) (w 0xc1e2f38306800b 0x15e22b4c5b90ad1 0x16e42c845798b72 0x16a62dc85a88b23))) (q (q (w 0xb822abc5b90aad 0xb8a170c335058e 0xcf417242e3867a 0x101629b840485cb) (w 0x5b22dcc70f1261 0x15442c585d108f6 0x173c345416d8a96 0xf3c27385d08b17)) (q (w 0x173e28084fb0782 0x1756361846f0d8d 0x15422ecc0d311c5 0xd7403845e7841a) (w 0xa2c12145fd8056 0x184e1d286748c03 0xea43a94615874e 0x185630a867f0c33))))) (q (q (q (q (w 0x186e1cd83a90cf9 0x186e30d88190ce9 0x18ae34483a90eb9 0x1e5a316c3990ec9) (w 0x19fa319c7a10732 0x18f63dd878d073a 0x20663a683a50ed1 0x19e2316c62d0ed1)) (q (w 0xae2457c769074e 0x2402497c1f5045e 0x91411582b9044a 0x7dc0c1493184ea) (w 0x274143804f0052 0x226249cc223043e 0x15642f4489983ee 0x40c1d6840700b6))) (q (q (w 0x249414e829b09fa 0x187c41387dd0fe6 0x17a6272861d0c52 0x25060e884671069) (w 0x1cfc3b3865b0fcd 0x1ae435a87e692a3 0xf2409880e492a7 0x826023820881cb)) (q (w 0x12ca4aac1d90965 0x57c221495783aa 0x259e0e9829a92c7 0x25be002859b0329) (w 0x1b924b9c0870425 0x20d24c0c6d911a6 0x14324c6c3fd0802 0x265e1298991890e)))) (q (q (q (w 0x14624cfc2cf088d 0x226a4d0c4df092e 0x12542e144e189c2 0x268e1a184389137) (w 0x169e09b81610b4d 0x99c14d881d1341 0x22a4221481d89e2 0x269616584469153)) (q (w 0x12ba4d3c4f11341 0x1bd4187485390a6 0x13c413384e09353 0x26ae428844689c3) (w 0x26b6134826b0aa9 0x25a24d7c84d0539 0x99c4d7496982ba 0x2ac0c049af8ffa))) (q (q (w 0x26ce392830e9363 0xb0c15e827f1201 0x9842498526936b 0x99c47b49b7895e) (w 0x26ee42682109373 0x146a4dec829095d 0x1f9410a426f84de 0x125423284ae937f)) (q (w 0x119623284429383 0x270e24b84df0a2d 0x26d24e2c163133d 0x5ac22349b584a6) (w 0x272613389a6938f 0xc3a4e5c2670a35 0x126428c49cd8d76 0x226a4e7c4f104da)))))) (q (q (q (q (q (w 0xd1e25984af068e 0x9be278840104dd 0x226e19c83370a2d 0x274608081030a35) (w 0x101a2bdc57b0135 0x14f43d949d38bca 0x14bc39849d58a66 0xa6a4eac9d50e6a)) (q (w 0xa724ebc1cd04c6 0x1e724ecc12504ca 0x12ba4edc53f0a7a 0x6ec0df817b087e) (w 0xce425849dd839e 0x14bc3ce49df8666 0x14ec3d049e18a62 0x1cd24f0c9e10f66))) (q (q (w 0x14fc3d048439086 0x29c0c049e38a66 0x27961338966814f 0x279e344853112d5) (w 0x187441389c90d05 0x279e4f384d909c6 0x8da4f4c1310539 0x14ec4b549eb8416)) (q (w 0x23f24f3c9e70d0a 0xd1e2598347069a 0x279c338853f12d5 0x5cc0bf49e78746) (w 0x27be2a889ac93db 0x27ba4f8c1630431 0x110a4f7c20d02c2 0x279c4b249f382c6)))) (q (q (q (w 0x7540ee86d092cb 0x1b3424589a893cf 0x27de24387a493eb 0x234e3d2876d11a5) (w 0x121c2458775061d 0x25ac31083f693f3 0x95c33346218d12 0x23b4109866b0116)) (q (w 0x18a440b866d0416 0x188428584d909c6 0x18864b283a30cde 0x14c44b2c3a70f01) (w 0x27f63b0830e93f7 0x214423189f30f05 0x1e2c26c84e30c3e 0x28060ee829a93ff))) (q (q (w 0x27fc2874a0384ce 0x1b6a4ffc9fb0dee 0x280c476872704a6 0x138c31487dd102e) (w 0x1e2c502c4d90dee 0xe9c45e49fb93f6 0x27ee38889ff13f6 0xe7421b840f0efd)) (q (w 0x27fe3c583a70f02 0x27fa503c3fb0a35 0x211c3c049ff940a 0x1e1c1d483a70e9e) (w 0x19ec28589ff140b 0x1884388867b13f6 0x27ee3bc830e8c43 0x1e22250c6070941))))) (q (q (q (q (w 0x18844ffc6870746 0x8c0b281808c43 0x282609985548047 0x19a2505c1250539) (w 0xa6a506c6bd0746 0xa0445047e98fd2 0x28363108a0c941f 0x1dac3a0865d1069)) (q (w 0x192c36988349423 0x11bc3c14a138dae 0x10d41a18905142b 0xe8c1ce877f081e) (w 0xa5c0ee85490a8a 0x285e25484eb09ea 0x28661e5847509f1 0x1d3a2a9c55307a1))) (q (q (w 0x14e43c04a1b8752 0x287646783a70f16 0x187c3f98a1509f5 0x285c1d18727143a) (w 0x146250aca0d09d6 0x1ea250bc4d904ce 0x28763d287990a6a 0x287e0ed81330541)) (q (w 0xc1e24083070c09 0x13643c085350f15 0x1e0a302c4e3074e 0x187c3f984fb08d6) (w 0x2492510c4eb0c0a 0x1e2c26c8a2384ce 0xef41d687810a6a 0x156418e8a210bae)))) (q (q (q (w 0x276450f84fb09fa 0x195c275872713ae 0x1874413875f0e76 0x187c3f986290fba) (w 0x15044b246058c0a 0x28541d187870c0a 0x2142a64605941a 0x287c3fe88fd00f6)) (q (w 0x1f7440b89d713b2 0x8dc0db819492cb 0x166c2e883b10472 0x21418e80050aa2) (w 0x1ff443584fb00f6 0x70c40b87f311da 0x13ac30e86290c3e 0x11bc34040058416))) (q (q (w 0x13ac30f87f309f6 0x27440ed8834832b 0x285c14e829b08b6 0x14d434484d904ce) (w 0xefc33f81950d0a 0x13ec27e83c3063a 0x209c3ee87f313ae 0x13ac30e86290c3e)) (q (w 0x19c433b86450ce6 0x20b641684e28b37 0x15044b5459b8b36 0x111a0cac1950d0a) (w 0x20b20b2c2d502ca 0x181433d859b032a 0x9a414d4195941a 0x4d4150459b839a))))))) (q (q (q (q (q (q (w 0x19bc1d187108c0b 0x2520cac195142b 0x6d41f94a1783fa 0x3fe07f82369443) (w 0x5ea512c4eb1029 0xc1a513c1bd036a 0x3fc14e4a298ed6 0x103c3c540ff84ca)) (q (w 0xe7426c84370efe 0x25943c0862909c6 0x1d7c37b8727074e 0x25961d186570e76) (w 0x143f9846709f5 0x1dfa002c4eb0c3e 0xe743c587810c46 0x195c00288cf074e))) (q (q (w 0x1bdc502875f0e76 0x28340ca89650746 0x19b42c4882c800b 0x285450680050cf6) (w 0x6562498516800b 0x258a311c1dd1041 0x1ffc108482188fa 0x20b6237816309f6)) (q (w 0x259627d882b0959 0x11f43f0863709f5 0x20ac2574a059042 0xb0a506c8c91057) (w 0x17b42804a1584a2 0xac49e82c08bdb 0x1f5a515c22b02ae 0x84a516c36506ce)))) (q (q (q (w 0x102c21b4a2f8102 0x104c4654a3187a6 0x20fa465c437087a 0x28ae115809f1456) (w 0x28ce1ef83550879 0x84a51ac2db06f9 0x8140f84a379106 0x28e6093829c83e3)) (q (w 0x1f6a193c32705b5 0x21fa3edc50b0e1e 0x111a3ecc70f0fb2 0x8041614a3b82c6) (w 0xf642854a3d829a 0x290623984ae947f 0x10a2521c84d0425 0x118c4f94a458262))) (q (q (w 0x292647a866e948f 0x20d2525c3d90701 0x25dc25844ef89de 0x9a40e8829e92ef) (w 0x13b627684ee949b 0xdf2277c1e10541 0x240415d4327864e 0x29461658440949f)) (q (w 0xe02529c0130ae9 0x7741504a5580f2 0x296617188f494af 0x296e26f84970899) (w 0x145a445c88b1191 0x182c1094a5d904e 0x125441a460b8432 0x139c27d4a5f8932))))) (q (q (q (q (w 0x7444a0883514c3 0x29862338a6094c7 0x20d2532c2cb0709 0x5ea533c26904d6) (w 0x11ac2e84a6982c6 0x240e481850094d7 0x53409e893d149d 0x29b623789f2949f)) (q (w 0x15342f3807b0425 0x179a537c8fd0aaa 0x29c610c8211010a 0xa82539c2e30715) (w 0x174253ac1db026e 0x13f427d831d077a 0x29e627484fc94ef 0x2441bf4a7b877a))) (q (q (w 0x268424b89bc94fb 0x29fe4288440937b 0x2992540c2cb06f9 0xf142e14a838776) (w 0x11d44a04a85877a 0x17d4464494183c2 0x139c23684fa8beb 0x2a264288820950f)) (q (w 0x16340b84a8b8c3e 0x14d42924a8d8a9a 0x233438c4a8f881e 0xaec48985b29523) (w 0x12ca2d9c281057a 0x1c62489c05700b2 0x5341544a9389b6 0x112e0b1844a8553)))) (q (q (q (w 0x79254ac48704b1 0x84a54bc16302d2 0x179c2a68a9980fa 0x14ec43d4a9b82d6) (w 0x23a647484e290f7 0x2a760da81b1089d 0x154454fc5e71531 0x48c0968a9d0aaa)) (q (w 0x1fb43ee8817053a 0x136c271861d0c52 0x3a41d880cc9543 0xfc096805301c6) (w 0xea45248712819b 0x1f42a84a498736 0x1c2c1718a489547 0xf8445b871c9493))) (q (q (w 0x862552c37f0776 0xdf403c82cb10be 0xf84553c38110bf 0x2a4e54988829553) (w 0xb5a552c2cb1549 0x111c2218aab8636 0xda4271861f10a2 0x2242a585c509a2)) (q (w 0x1c241088219041a 0x2ab652482e70c9e 0x43e060810f0179 0x2abe116809d017d) (w 0x60a549ca931559 0x4c415081c9045a 0x1f741d3866f005e 0x1ac452488cd0c52)))))) (q (q (q (q (q (w 0x2aba556ca9302c6 0x60c0f488991026 0x7a6017870f045a 0x18a43ee8aa10535) (w 0x2b2550c4db09c6 0x3340138a6f0212 0x2a742a685830aca 0x84c150820d0bce)) (q (w 0x7a433780810256 0x205c2b085851542 0x187431487ed0fba 0x136c556871509c6) (w 0xb9c32787090e1a 0x58c358816b1492 0x1c6454981690d9e 0x1c4c2f1866e804f))) (q (q (w 0x2a8413083970746 0x8640b1816b0d62 0x1c342718629102e 0x136c045864f0e12) (w 0x9e01387110e32 0x110c4da84730d9d 0x8642d887e10456 0x22c2066c1630e1e)) (q (w 0x118c367844703aa 0xdfc283887f0596 0x33403c808b0e22 0x55c21e834302c6) (w 0x2a42066c0270e0e 0x33438e846f0f96 0x55c0b188470e36 0x842066c0270e0e)))) (q (q (q (w 0x205c3f98109916e 0x7a654886290c3e 0x7c27188730301 0x8ac0e4883f09b2) (w 0x16e4515809f0e3e 0xf8438883970e26 0x3341dd81e90e3a 0x1c1c0ab81630e1e)) (q (w 0x1f3446440cd804e 0x16e62378583919e 0x14e438d871d0e3e 0x1c1c06685410a7e) (w 0xf240f440cd804e 0x152c2e282d683d3 0x1f4044831b0a97 0xe7c10c8443088e))) (q (q (w 0x18a430f881710a2 0x1c54173864f0e12 0xdf2066c163019a 0x33454845c5934a) (w 0x1f360b18aa8819b 0x1c443e683a50e29 0x1f36066870b0742 0x86422380791549)) (q (w 0x205c42887f30422 0x7a4314861f0e2a 0x1c443e6871d1522 0x58c066870b0742) (w 0x205c10c40cd8d62 0x58c54881e98c52 0x33433780810d62 0x5a43ec86ce819b))))) (q (q (q (q (w 0x1c1c29f808103d2 0x7d443347cd804e 0x1f523ecc22f04a6 0x22c221871108c6) (w 0x1f6436781690432 0x21443148817019a 0x9c383853f0c3e 0x20fc3e6866e907f)) (q (w 0x84426984fa8f9b 0x29aa41fc16908fa 0x219e27d83c1079e 0x22426988b70aa2) (w 0x21ce10c821100fa 0x134c45b85e710cd 0x21fe1e08a7890cf 0x173c23d846b0ba2))) (q (q (w 0x219c109807d0aa2 0x1f3438e887302d6 0x18a430f88170fe6 0x2a4432787090e1a) (w 0x219e484886e8f9b 0x178c05f81531279 0xe9404f870b005e 0x8bc38783990e26)) (q (w 0x1f3438a83a70cde 0x9e06680270e0e 0x110a066c1690b5d 0x14a23e6c47302d2) (w 0xe9c33748b18a66 0x292603c8a649457 0x13ea535c53d0a0d 0x85253cc4e708d6)))) (q (q (q (w 0x2a460b1820d00f6 0xc3a086c10d11b9 0x134c27f48dd8d36 0x2a4e3e387f30422) (w 0x19ea550c4e51231 0x110a552c08b0102 0xc405f4aa9908a 0x28e08a80a2955b)) (q (w 0xa6411a81af0fcd 0xcfc2924299826e 0x137c44e4ab18682 0x11241b786169567) (w 0xdbe27c8635108a 0x1f0230bc46f0885 0x9d415d4ab58506 0x11bc2fa8616956f))) (q (q (w 0x1c9c0ec86da9573 0x2af6145821e9577 0x26f2506c46f1419 0x146255fc4e508de) (w 0x126e26f82690936 0x2322560c275043d 0xa4410f4ac388ee 0x11cc0b489be958b)) (q (w 0x2b2614884a4958f 0x132a565c28b0a4d 0x46c10f4acd894e 0xb443eb411b8446) (w 0x29e453b42cd859a 0xaae15582ba959f 0x1bfa568c3f10a19 0x150a569c2dd14b6))))))))) (q (q (q (q (q (q (q (q (w 0x2b5615c82c10492 0x271a56bc77d061d 0x242ba42d185a2 0x16562ca8210938f) (w 0x155256cc3b30839 0xa6c1508263026e 0x3b607681a895b7 0xc3a56ec70f061d)) (q (w 0x14f44cb4adf8db2 0x27de4fb86e0932f 0x2602421c9e31085 0x14dc55a498193f2) (w 0x28be1058a2e93c7 0x24e24a9c64912a5 0xb245164939845a 0x152e162854a8593))) (q (q (w 0x2632516c2291581 0x25d4465498d866e 0x100e19b84029197 0x293a52fc33914bd) (w 0xb141664a4f84a2 0x298e0f08a62859b 0x141a499c2291265 0x3441dc4ab587b2)) (q (w 0x2b8e24489fa95c3 0x23ca572c4a30989 0xb2c26682fb0392 0x1f844f9844708c6) (w 0x4e2479c1630abe 0xef441a45878b0e 0x29e446484fd08f6 0xf142804ae789ca)))) (q (q (q (w 0x13fa575c47b15d3 0x5a427589270ffe 0x81c44444ff88fa 0x145a576c2c3057a) (w 0x3ea577c51b037e 0xf0c27f4af181a2 0x2bce2a88a7689ff 0x214a57ac611095d)) (q (w 0x9ec11d4af7892e 0x2bee12588a695f3 0x26b457ec0890bcd 0x86410881db15ff) (w 0x84a580c2a1053a 0x2c0e3e387f3116e 0x142a582c4cf09f5 0x16b2583c509065a))) (q (q (w 0x2a4a2d6c0810256 0xfb41be4b098776 0xca447c4b0b85b2 0xc3a47cc24b05b6) (w 0x2bec47c837d07da 0x1c044d086fe91f3 0x23e4585830e961b 0x122c18748f995f6)) (q (w 0x2bec01b830e961f 0x1b040ee879c9623 0x1c040ee86ae9627 0x1ea427289a0962b) (w 0x16f4413885114da 0x1b12536ca010b76 0x1b0c36386cb157e 0x1b1c55c86ca962f))))) (q (q (q (q (w 0x1cb255cc6c30d92 0x18fc0ee88510c2e 0x18fe27289a1137a 0x18fc39a8a6d0e09) (w 0x1f2e3e584e28c7f 0x25fe363897f0e01 0x68a58cc5c10535 0x11bc4be4b1b9132)) (q (w 0x13943fb829a963b 0x23bc50047f78f66 0x2c444bc81a291df 0x125c3d64b1f8496) (w 0x138c312856b095e 0x118c58787b509b2 0x92c57d8b110356 0x92c58881a30392))) (q (q (w 0x6aa590c24b0ae6 0x1ec20d5c24b1622 0x2c840d58b0f15c6 0xb7419141ab95f6) (w 0x209c52d89c30647 0x98411d4b218fda 0x2c9657b89f29647 0x1282593c0670e4d)) (q (w 0x12bc2a68465144e 0x18fc47787a288cb 0x58c37f44a1852e 0x2afc38248ef8f46) (w 0x289e4778a6d0dfa 0x25e439681630dd9 0xc3a594c24b0346 0x11bc3d14afb95f6)))) (q (q (q (w 0x29b653684a11657 0x2c5e0e48631162d 0x18fe397863f0e61 0x1ecc38085f513e5) (w 0x2ae431f84a10f4a 0x289c59444a189ea 0x25fc0d181c9162e 0x29b437e41a38496)) (q (w 0x2342f345f588de 0x16f43e382110432 0x11ac1df85d10536 0x1e943c387010fee) (w 0x17d43b986610e8a 0x1cd455f87308beb 0x7242fa872d0e5e 0x2ae425084630352))) (q (q (w 0x2c7c27a824b0346 0x2bec18881ab11f2 0x2c444598b1b0ae6 0x12240d441a38496) (w 0x2c8c0d141a98c62 0x2c4457d88b30352 0x2bdc22141a38496 0x6ae46787ae8353)) (q (w 0x21ba250c921095d 0xaaa2fac29b0fea 0x18fe1238a3d04ee 0x76423988530f99) (w 0x1fde1ee8ae08feb 0x27ca429c8df1199 0x1f7a459c163117e 0xf2446e48bf8fc6)))))) (q (q (q (q (q (w 0x55c0a488df8ed2 0x1f2a490c30d0612 0xd042da877d09be 0x118c37a8169067e) (w 0x82c0b48430944f 0x118c38786f514db 0x2ac62978ab09573 0xc344698a271571)) (q (w 0x1b6418484910ee2 0x289e01788568923 0x1df255cc38b0ec9 0x139456e8abf8b6a) (w 0xcfc184834109d6 0x214c3b84af7861a 0x2c462318af715f7 0x2b8a551caa30ba1))) (q (q (w 0x124418689f91622 0x99c14e44918eea 0x2c5e0ab89749623 0x10ca316c38d0c59) (w 0x136c3e54b1b87c2 0x1364558877c963f 0x2ca626d87709563 0x18b2596c2750579)) (q (w 0xe32316c33d067e 0x2c5a597c33d067e 0x2cc63ba862d0a82 0xcf419f839d1571) (w 0x2cce0d8817c9573 0x19e259ac2490a11 0x1c945988b379572 0x18b631688ae9663)))) (q (q (q (w 0xa6a40cc4531031 0x132429581c904c2 0xcec19f83410a6a 0x10e2457c4910eea) (w 0x72426082a10242 0x1db2260c33b067e 0x11f43e84b3988d6 0x1fcc57b84fc9677)) (q (w 0x2cf659484e30c3e 0x86422380130bcd 0x1db456781630422 0x205c39c86550662) (w 0x187c3f988510c52 0x1bd43b48b2909c6 0x2cfc40c86ba967f 0x154a40ccaf70eea))) (q (q (w 0x2a8c2a94b3f9672 0x1ce432a83311672 0x17425a0c369063a 0x153c56e4b439672) (w 0xeb446e892504ce 0xc341848b4110fe 0xeec260841f0922 0x1df446488270eea)) (q (w 0x1f5a5a0c7f3115e 0x1d8403f83bf1672 0x1ce432a83311682 0x22bc3be88c9063a) (w 0xcc45a14b398fe6 0x153c46e4b418e72 0x2b742f38b4110fe 0xc2459c87fd0426))))) (q (q (q (q (w 0x124439c8655061a 0xc743ba83bb0982 0x1fcc457877d1192 0xcf419f838a8983) (w 0x10d40a58b368a9f 0xcfc184887f11ba 0x2ce61dd830d0676 0x2cfa5a0c16b0ed9)) (q (w 0x2d0410c808d0112 0x232418e84c11672 0x205c3f988af0efa 0x1874314861f0fba) (w 0x206420f8b2909c6 0x1bd439c8331167a 0x20fc3b644c19662 0x18a430f88170fe6))) (q (q (w 0x130436c8b2909c6 0x93c28644c18dea 0x4844ba481987d2 0x138c31487dd0542) (w 0x14ec26481c91562 0xcec24883410eea 0x2cc426087790c5a 0x22be0ae82188983)) (q (w 0x165c0c081630de9 0x7c3b684e30c52 0x1d941cd874d10ae 0x72419e833f0716) (w 0x12443ba8b29098e 0x138a19ec3410676 0x153c3b244919046 0x1aec513874d0736)))) (q (q (q (w 0xcf659b84c1067a 0x130619f83410b69 0x17422a7c3bb12c1 0x1d3643f807d0ae2) (w 0x1db23bac24f0475 0x143a42bc20b105a 0x11bc3b6497584ae 0x14b2513c7f31192)) (q (w 0x2012558c33f0682 0x1d841f084350242 0x2cbc3b284dd072e 0xcec19f8ab90cf2) (w 0x1de4316833d03ba 0x20340968afe900b 0x1f7440b82a10432 0x1b640ae84e30c52))) (q (q (w 0x93c12686f511ba 0x77439c86550662 0x99c56e84d9067a 0x86257fc30d0612) (w 0x2bfc11d4afd95fa 0x2ac43be826715ba 0xc34184880504c2 0x52415c48058ef2)) (q (w 0x92411d4aff8456 0x14fc58b4b3184ea 0x18b440287250ef2 0x2afa402cab90cf2) (w 0x201419f83410b06 0x2c5e13a823a9573 0xc34026823301b1 0xd0426c8abe809b))))))) (q (q (q (q (q (q (w 0x289c30f4abf867e 0x2afc402833d09c6 0xcfc1a085b50efa 0xc34184804d15ba) (w 0x11d41e78500809b 0x2cde5978764944f 0x1c3c31c881711d9 0x201423b8ab909f6)) (q (w 0x2bec4024ab9867a 0x1ff43a6821095f7 0x18a430f88170fe6 0x11d42338b2909c6) (w 0x1c3c46e820b15f6 0xc34184824504a2 0x201439c86550662 0x1d3655c86d9067a))) (q (q (w 0x1954198887f1545 0x2bca551c8050e72 0x54433c876900f6 0x2a8c46e80f91242) (w 0x21ac03c81610776 0x205c3f987fd0422 0x18a430f847508ce 0xc3418484e30fa2)) (q (w 0x201439c86550662 0x2486105804d067a 0x1c3c49084d90b31 0xd0437a874d11c6) (w 0x201457b804d067e 0x2bdc42b833c8b33 0x92c46f474d900a 0x4841dd823d0872)))) (q (q (q (w 0x280415084fd04c2 0x18a430f87dd0fe6 0x2afc2da84e30a8a 0x2ae436c874d15ba) (w 0xcec19f83090682 0x13427a84a9061a 0x1c940ee880515ee 0x13637a833d0b32)) (q (w 0x1db2186c4750a01 0x13043be833d0b72 0x18d441188cc8983 0xcf423788528b33) (w 0x1db4260870f09d6 0xec453144c18ee2 0x8dc14d80ff09fa 0xec60e187dd0fe6))) (q (q (w 0x19e235dc04d0d75 0x7d404a474d965e 0x215e114821e900b 0x269c3b848df8d76) (w 0x187441382750e1e 0x248619e88df04c2 0x237c49082810ef9 0xcc409387e691bf)) (q (w 0x7440f087390caa 0x13c411b4921867a 0x3e429880c30efa 0x24843b483e90872) (w 0xcfc14d829d0242 0x70c26087790676 0x1a6c31487dd0c3a 0x2a8e558877c9243))))) (q (q (q (q (w 0x24841308ab984ce 0x4403c808b00fe 0x205c3ef820b0ffa 0x248646f87250c52) (w 0x1df209bc13709dd 0x16d42a8855513a2 0x83400a81e103a2 0x86414d829d09a6)) (q (w 0xcc419f83410426 0x187441387390caa 0xcf431488170fba 0x1102277c8df0e4a) (w 0xe5c3b04abf88c6 0x1464255844095bb 0x209c10984ef09a6 0x187c42888170c3a))) (q (q (w 0x1c9431487dd0536 0xcfc2da877d11be 0x1d321a0c33d0682 0x1c3c3b68341010e) (w 0x2b743b287611242 0x1d84490870f1646 0x8340b387e68683 0xa841098219025a)) (q (w 0x1b6434d81d90116 0x9ac387824d049e 0x1954198826704d2 0x13043bc833d0e72) (w 0x98455188170fba 0x1c3c4b8869a89df 0x1edc36c824d04ae 0x1de43b0834109de)))) (q (q (q (w 0x18a440b87dd0982 0xd0646f8725067a 0x4c43b483e10221 0x13043bc829d0242) (w 0xdfc01782da89df 0x24435d83090182 0x1a6c1f786bb045a 0xd04260877909de)) (q (w 0x18a43ee829d0242 0x4422dac8df0e4a 0x4842da8679026a 0x13bc34d83ef053a) (w 0x18a43ee88df0e4a 0x13be1a084c10ef2 0x151a2dac0910701 0x2ae439246799562))) (q (q (w 0x1aee277826111be 0x78439cc58f1359 0x125c22784af02e2 0x14c43be82690ee2) (w 0xcc419d833f0866 0x13043bc804d0caa 0x18942b5861d0fda 0x13bc46f8725067a)) (q (w 0x93433c850a809b 0x1de42548309091e 0x237c130833d0982 0x13435d870f09de) (w 0x4c4088404d88c6 0x1b640ec82a10242 0x143c127824d0d36 0xcf431487dd009a)))))) (q (q (q (q (q (w 0x237c39284c10ef2 0x8ea026c6bb0e1e 0x76436c8111849a 0x1a6c3b481310542) (w 0x1c3c02683ef07c2 0xd0427782610d76 0x18a43ee84c10ef2 0x1bd419e88df0e4a)) (q (w 0xc26126850e809b 0x2c6a198c24f0a11 0x13043bc833b067e 0xcec298893e8677) (w 0x13426087790c5a 0x1d841cb8b36809b 0x1343b0898f009a 0xfac46e404d9652))) (q (q (w 0x27ea19dc3ef07b2 0x1e2435483ed07b6 0xcfe1c08784867b 0xd0626784d11059) (w 0x130626889bb0541 0x13440408a430c45 0x13442ca818089df 0xd061a087a28b2b)) (q (w 0x2182311c47312c5 0xe041be80790596 0x1bc0c5462d89a2 0x93c418406980d2) (w 0x19e653284488cab 0x237234dc3dd15ad 0xed406c46bb87aa 0x68a36cc0f501fa)))) (q (q (q (w 0x1343e141a3809a 0x13e026804e8deb 0x22b213bc04d04ed 0x134403470f809a) (w 0x1d3602688128e4b 0x18c23b0c04d11a9 0x1342024631809a 0x1d960268888880b)) (q (w 0x25323b4c04d1149 0x134035476d809a 0x1dc6026893c80d7 0xc3a3bcc04d1261) (w 0x1344bc430f809a 0x1f0e02689388efb 0x2402403c04d1131 0x1344da4813809a))) (q (q (w 0x7c602681f0905b 0x293a154c04d0551 0x1341554861809a 0x436026810c8557) (w 0x1fea444c04d11f1 0x13457647fb809a 0x22960268b0e9133 0x18fa42ac04d10a9)) (q (w 0x1343df463f809a 0x1efe2678918809b 0x22b621589690d59 0xc3a46ac2571061) (w 0x141c55a88df87d6 0x24060b1879891f3 0x26ca48cc3d9064d 0x74c2ca492187d6))))) (q (q (q (q (w 0x68c368459582ba 0x24e61ee89cc9263 0x24f628583dd13f9 0x24fe3c083e90d39) (w 0x232a2d9c5b310c5 0x133c2bf46f58dea 0x136c26e879090c7 0x136c1d3879a9197)) (q (w 0x14c429a87b0929b 0x25c6078809292d3 0xf84417850b086e 0x232c3c28979881e) (w 0x25a426d87ad09b6 0x25e6298897892d3 0x5742ca80ab0981 0x1dfc34f88d50dba))) (q (q (w 0x2ac4bc87848157 0x77427787ad0a62 0x137426d80a512d2 0xf8c3c240ab8746) (w 0x208c109808111ae 0x13f431c8635102e 0x14d41ac84330776 0x232c20783410f56)) (q (w 0xe8c26d84cf09a2 0x1d5c2e9894d0156 0x136c39783a909b6 0x2242055c4db0d8a) (w 0x283c46543418a66 0x253405585d30a72 0x13061ec8ad68157 0xb2c47344ef87d6)))) (q (q (q (w 0xda419d833c8b2b 0x25a61458226867b 0x16ca4c7c52f0a15 0xe8c50d45b38a66) (w 0x26ee2988524936b 0x204165890f0d49 0x2114109844100f2 0x11bc31c8635102e)) (q (w 0x1e8c26887ab10c6 0x136c05289790f5a 0x218e4a685d31196 0x10cc487c3d31255) (w 0x14d4229835903e2 0xe3c17180a110c6 0x232c20780ab0716 0x1e12055c94d0ba6))) (q (q (w 0x136c05588638746 0x253620a85288157 0x25e624583f10a1d 0x19ba507c1630f1d) (w 0x286e333866b0346 0x13ea510c45b1441 0x51c060482b9056 0x293e015804e9487)) (q (w 0x290a14cc1270531 0x13444604a438056 0x2a8e3b689929183 0x1272558c3dd061d) (w 0x29f20ffc1ff028e 0x24e4345449d87de 0x2ae612685089273 0x1f9a56ec147009d)))))))) (q (q (q (q (q (q (q (w 0x1d2e32987370e96 0xa723f3c029009d 0x27c4434aed84c2 0x54c0a0804e95e7) (w 0xa0411588f095ef 0x106620c804e95f7 0x2e2587c0350db1 0x8ac2d94b1b828e)) (q (w 0x1b9c12886a89653 0xa660398298965f 0x18b220cc4190a51 0x27c1c7841511be) (w 0x174c05584db0d06 0xeec53e462d9196 0x18d43df84fd0d4a 0x844460855d0596))) (q (q (w 0x133c268862d0f5a 0x1e8c47780ab0d06 0x1e12268c4db0d8a 0x136c268862d873e) (w 0x230611688ea89a3 0x232c055868309a2 0x251c46544d189b6 0x1e6c2e980ab0d06)) (q (w 0x2792055c4db09a2 0x13460ae87df109a 0x145a426c84d0fbd 0x1ff21f9caef07e6) (w 0x214451d45a78b4e 0x23410c4947859e 0x143c243854693cb 0xa6c0b0829894fb)))) (q (q (q (w 0x2c443ef87fd046e 0x1c4410584f104ce 0x2bbe3af873b0cae 0x1af2000c001011d) (w 0x138438e4aef95de 0x10844924b378f2a 0x142a59cc2671622 0x13843484a7d94fa)) (q (w 0x2bf410844e18d3e 0x2cf61358a3895fb 0x155259fc57115f9 0x26b25a0c123025a) (w 0x9c38b4b4383b6 0x2d1e0e982a0968b 0x29f25a4c4851351 0x4c45a34a7d84ae))) (q (q (w 0x1a5a5a5c69f0dba 0x16c14d42df85be 0x275c07f858704ce 0x2d36278820b1622) (w 0x6045a7c0550b0d 0x5745a3859b04d6 0x1f7a5a8c1d312ce 0x1ba40d1871f120e)) (q (w 0x2d4e0d186de920f 0x2d56278820b0c75 0x161a5abc1a30dcd 0x2d6614d829d03b6) (w 0x13825adc1a30dc5 0x272a083c8d7020e 0x144c22744e189e2 0x62e0f8818a8a27))))) (q (q (q (q (w 0x2b724e5c02f08a6 0x9842f14add8276 0x2c4414c829a96bb 0x18a40e187dd046e) (w 0x82c13384f10c3a 0xa2402742998022 0x1edc3dc879c96bf 0x98414486df009e)) (q (w 0x8b40cf821d0f86 0x2d860f881828f73 0xa6c02d81cb0b0d 0x100c4e14b63853a) (w 0x201e40381828807 0xa72426c84d1621 0x169c3ef4b65921a 0x205c588859b167a))) (q (q (w 0x293c58d45a78fba 0x2c6e1448287009e 0x89a5b3c92d0a35 0x25b258dca591636) (w 0x5745a381810242 0x222436e496d83a6 0xe6458d851f1113 0x18a43ee859712da)) (q (w 0x22b45804b69919a 0x192c36b86d30262 0x236405c46d78d1a 0xa241c882e3149e) (w 0x934455822704c2 0xcec34e46d78dae 0x4c45078b0091b3 0x1d8c32c873d141f)))) (q (q (q (w 0x205c36b83990d3e 0x18a43ee859712da 0x1aa236bcb69119a 0x209c492829d0262) (w 0x243431487dd0c3a 0x25b6466838f07f6 0x26b40b08a9f167d 0x1ddc3a386631602)) (q (w 0xa7415081db1542 0xe6434f4a9f8262 0x1b5c54f896d1603 0x18a440b87dd16d2) (w 0x1b5e466861f0fe6 0x8641068017138d 0x74c0ae880d0302 0x147c39e888912db))) (q (q (w 0x205c05280db0732 0x222646686290b2e 0x1f741cc81111695 0x2c024e3c8cd0c52) (w 0x86c44489c7153e 0x1f741cf86d7013e 0x187c3f98629102e 0x25b436d421b919a)) (q (w 0x36c048873b0346 0x4c45b246d7814a 0x1e410c858b1113 0x205c2cb86d70fba) (w 0x86c05988cd0c52 0xecc4e6421b873e 0xe041c7838305b2 0x1afc04f839105c6)))))) (q (q (q (q (q (w 0xe7c10d86bd0732 0x233413087ea8daf 0x1a2c3f5c131044e 0x1af436b80b30122) (w 0x26a210dc39f0436 0xe041d986d787d6 0xe6437c49c7871e 0xe7c37b89c71603)) (q (w 0x243449249c78436 0x209c580838f07f6 0x271c38188cd0c3a 0x27c58049c78436) (w 0x1a3a4e3c21b138e 0x271c05980910fd6 0x86e1cf821b0dee 0x1f7430e81c315dd))) (q (q (w 0x2e23f5c629102e 0xecc177841b0226 0xb8c1c783810706 0xe6438940b98722) (w 0x41c0988b1105df 0x1fac44f80b9138f 0xe7c46686290fba 0xe6435f4aef8436)) (q (w 0x1f7444f89c69697 0x271e46686290fd6 0x86c1cf8aef013e 0x258459c82ee95df) (w 0x187441382ef966e 0x187c3f986290fba 0x2e604f80b8966f 0x2cde46687eb166e)))) (q (q (q (w 0x2bbe10d839f15de 0x1bdc1cc80b90df1 0x1a42577c39f15de 0x2443fe8b39968a) (w 0x233431487eb102e 0x158c1c74b6580f2 0x1a3c37c89e90b76 0x24427882670732)) (q (w 0x2cc5b286f70dd6 0x2ce1cf821b15de 0x1ca210dc31b0a95 0x1c9c05c831b8732) (w 0x25d22b1c0b3073e 0x27c4396497587de 0x1e44668629102e 0x2cc37686b30ac6))) (q (q (w 0x2cc475851e8167 0x2bbe0d186ac8ac7 0xb2c3c784630895 0x93c24e83ef0a1e) (w 0x1274507869e893b 0x187c3ee881710a2 0x1cf437c88cd0c52 0x158c1cc87630cb2)) (q (w 0x23ac5a580b311d6 0x1c3c36e449d8166 0x1cf437c8a4312da 0x29406d83990f7a) (w 0x165c40b88eb06d2 0x1a7a3b1c8cd0c52 0x1d8c1cc86f9153e 0x187c3ee88170fe6))))) (q (q (q (q (w 0x1d8e47588cd0c52 0x25b63ca8aa10d3d 0x158c24e87631695 0x25b23b1c0b311d6) (w 0x23ac1cc85998b32 0x1d8c04880b3093a 0x271c580449d8ac6 0x12742b183690172)) (q (w 0x2e459b8b008ec7 0x12742b183690ec6 0x1c4c4d786f88ec7 0x23ac08381310732) (w 0x2cc3b180790122 0xc6a083c49d0ac6 0x2ce08380b311d6 0x2d0414e8b430541))) (q (q (w 0x83454c41078b36 0x158e083849d967e 0x2d4a3b1c1a30e29 0x165c2b186a116a2) (w 0x233431487dd102e 0x196c39f8767014a 0x2d324b6c6c10df6 0x70c3ee88170ac6)) (q (w 0x271e466861d0c52 0x2944b687150df6 0x1b0432d873f0ece 0x2c6a059c0b30e56) (w 0x1a940598791013e 0x158a4b6c3990166 0x1f7432f87430ede 0x1cec2b14a0f902e)))) (q (q (q (w 0x205c3ee875f0cae 0x18a450786fe9487 0x25b6059896d09c6 0x1d0c3b785a70e31) (w 0x18a44b680b30cbe 0x1bda2d3c0b30dfe 0x169e4b685a70fd6 0xa663fe82990fbd)) (q (w 0x1a4434a86470d32 0x1a6631488170d1e 0x1c622d3c89f0b4d 0xe3c1fd87ad1446) (w 0x169c30e8827013e 0xbba3f5c96d0166 0x25b434c87eb0b4e 0x18a43ee861d104e))) (q (q (w 0x1552177c61f0fe6 0x193c38486eb093a 0x166c13381db0e1a 0x4c44f482a1167a) (w 0x205c3ee896d05de 0xa62177c4e30c52 0x1b1214cc629102e 0x18b2177c0b305de)) (q (w 0x18a427145a78166 0x1bfc3528a0f0d33 0xbbc05985a70122 0x169e1cc879085df) (w 0x1b12384c39f0ded 0x158a177c0b305de 0x24823f5c7dd102e 0xbbc397492187b2))))))) (q (q (q (q (q (q (w 0x2ce059879b0166 0x1b32177c35d05f1 0x24b44e1496d849a 0xb7452d85fb0c82) (w 0x24b6490850e8bf7 0x147a218c4d30861 0x283e05988c1113e 0xa72511c8c10165)) (q (w 0xe6434f8131104a 0x8b446686290fba 0x114c17745a78b4e 0x283c51185a685df) (w 0x125c3fa45a78166 0x2cc460831a8feb 0x11bc3e8431b8b4e 0x1e3c4e587930b4f))) (q (q (w 0x24401784e5021e 0xe6428f87bd0f2a 0xc6c51180b3045a 0xe642cc8790941f) (w 0xc6e18d8a23141e 0x1e43fe87b90e29 0x1666017822d017a 0x1ee628583d9061d)) (q (w 0x283e55c824d0916 0x27243e687150dbe 0x2744e585470f3a 0x170414e45998b32) (w 0x4842f182611397 0x25ec04f802f017e 0x288e11687810a3e 0x1f7440b88510b31)))) (q (q (q (w 0x1874314861f104e 0x23043de879909c6 0x1cac059822d1446 0x166618d879b0df6) (w 0x1b7c3ce845310ed 0x1e643e8847d08de 0x139446087bd005e 0x2cc11685990f3e)) (q (w 0x2740c540b38636 0x68c38f418b90ca 0x2cc1cf87a08637 0x288e0b482188b33) (w 0x1c7c0d188af0dd1 0x16643c54a998ffa 0x24405c45998166 0x994121871e8173))) (q (q (w 0x76c0e682610aaa 0x4c4150829d093a 0xe3c24680b90d56 0x205c3ee8749013e) (w 0x1dec3d788cd0c52 0x2e636587a10cca 0x18ca246c20d14a5 0x2cc39a85990172)) (q (w 0x166610685748173 0x1c123bdc21905a2 0x23f205cc0b30172 0x23043194a53950a) (w 0x1b52059c0b30172 0x161a05cc6e1059e 0x1fe44b0463380ba 0x2a161ec88de8ff3))))) (q (q (q (q (w 0x264254fc11701ad 0x125c2fc4b1b84ae 0x8ec54f82408bf3 0xce419b851c953f) (w 0x11cc1a48954866f 0x18d4422844892ab 0x155454d8afc966f 0x1ffc4374a9b91fa)) (q (w 0x22c2c347ff9012 0x2d0e0ec881c967f 0x161a5a6c1231535 0xa7402d81b513a2) (w 0xe9c4b5867a96a7 0x2da62f3821096cb 0x142a5b5c48b0a1d 0x24dc3354ab19562))) (q (q (w 0x16862d081e4926f 0x1a82578c3dd15e1 0x125c3c24b6d8346 0x2dc62e382d696df) (w 0xc1a5b9c8a713f9 0x23925bac16302ba 0x26ca5bbc629102e 0x6ec2274b798916)) (q (w 0x2df6469850896f7 0x1b92577caef0d15 0x46c5b04b7f8346 0x2d86059896a8237) (w 0x199a5c0c1a30cd5 0x124c43e4b838346 0x2e160d186e090fb 0x2d86288829716c1)))) (q (q (q (w 0x57c0d4c4730351 0x2e2624b8a0c970f 0x6125c5c3bf09f9 0xb1c226418583e2) (w 0xbc229818a858f 0xb8c1c687508317 0x21262298848971b 0x110a5c7c3970f29)) (q (w 0x7645204b9188c6 0x2e4e17288489483 0x212405e809f05c9 0xf9428340bd805e) (w 0x7c4494804e972b 0x114c0c2492988a6 0x1fac31c8814830b 0xddc10c4b9789ca))) (q (q (w 0x1ce639c81709733 0x166c14e810316b1 0x226c41489de96b3 0x25cc4f788e49053) (w 0x11824f7c817143e 0x297c4e0860d0326 0x212c13381dd14ce 0x64e134826b11fa)) (q (w 0xde40e8801512a5 0x205c2ef829b0432 0x18d409681230b7a 0x2c0c26a820d0c72) (w 0xf340d688150ff2 0x161a0d6c4e50116 0xa7424c810303c2 0x1f7428c89250536)))))) (q (q (q (q (q (w 0x13943178639104e 0x1186162844086f3 0x1a9a24cc4ab0535 0x1f744f744d58346) (w 0x18360928a088bbf 0x1a923fcc1030b0d 0xf544d449ef96b6 0x297e1f488969413)) (q (w 0x2e6e1f482570a19 0x14325cec3d5061d 0x123a5cfc3e50916 0x21444b14ba18332) (w 0x2e961ea89cc9747 0x2e9e2848b07091d 0x1ce25d4c58f02e1 0x209c44e85190036))) (q (q (w 0x7840e883330fda 0x23245c489650c5e 0x1ce624b846f09ca 0xa740f081d11699) (w 0x25963ee88170536 0x1ce25a6c4871571 0x1bf424b8a0d03ba 0x1902506c7030e02)) (q (w 0x11ec27c44918922 0x68c38d4bab8796 0x5c02c8192975b 0x175c2c8817302fe) (w 0x25f423084b3077e 0x9a40ee84e508de 0x64e0ee87a31382 0x25f425983bb1345)))) (q (q (q (w 0xa7c1fd81211656 0x15145b081930a36 0x7744148511052e 0x165c3ee861d104e) (w 0x18942b588510c52 0x187c3f98a191586 0x64e50684e509c6 0x1b1214fc017169d)) (q (w 0x1ac20c9ca0d0326 0x2d6428d49a395de 0x187431488270fba 0x28340c987aa9383) (w 0x64c50687ac8327 0x16343a185c28327 0x18cc258849713da 0xa7c1df817f0036))) (q (q (w 0x15ac150881512c2 0x11d43ee85970fe6 0x187c312882908ce 0x107c27185830c52) (w 0x9ac13484e516c2 0x12c2414c3a303ba 0x15ac15088150c66 0x187c31287dd0fe6)) (q (w 0x107c24b84e30c52 0x9a436284e516c2 0x20a435c864904d6 0x1fcc1df896093db) (w 0x138c3e8861f1282 0x192413589ed09ca 0xe8c41486b90d6a 0x27b62e08a009053))))) (q (q (q (q (w 0xa74531849113a1 0x28641df85c10536 0xde2506c4e512c2 0x1ae40d68a0d0746) (w 0x20a44f686490d6a 0x2dfa0d6cb61083e 0x18a43ee859716a2 0x1a9c3b9866109c6)) (q (w 0x19845cb8b61083e 0x6b43b987450d8e 0x99c38d83a30326 0x138a1bcc193035a) (w 0x13945b0841f1382 0x1dcc3638661172e 0xde40c981ad0e8a 0x2d445ab41ad8746))) (q (q (w 0x1aa43bb8663083e 0x1fac2cb87dd0bbe 0xde633187770e8e 0x280c38e8b611402) (w 0x1b2427186290fba 0x64e0c981ad0f62 0x1b320d6c9930d05 0x12643e845df8f86)) (q (w 0x146427186290fba 0x1394271861d104e 0x1a3c0d186cc8933 0x17941cb84068d73) (w 0xb1c44d89c30b86 0x138c30e87ed104e 0x28645b0841f092e 0x25841df8a6109ca)))) (q (q (q (w 0x9843e7826b035a 0x6b624c83a30326 0x1a12203c3970f25 0x6d42f445e58746) (w 0x2d8420f83970536 0x209c28c86290fba 0x101a2f4c4e50c3a 0x6b4342819316ba)) (q (w 0x2836116818c9053 0x20a450cc5e909c5 0xe8c0d687730cc2 0x20a62f18b8e835b) (w 0x84a561c68704c2 0x40c0f081d1167e 0x147414d829d09a6 0x209c3ee88170a32))) (q (q (w 0x125c271861d0c52 0x1eb4577cb61083e 0x1c0c56187770cc6 0x64e0d687b10326) (w 0xedc1fa41ad8746 0x2abc06b804f11c2 0x934455823d0e9a 0x4b415043f5805e)) (w 0x595c1e11587 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,83418980732527781374738439),(2,66498742336053757865033769),(17,10920927381589449711621),(18,9740205143287027277828),(19,837725059920863261),(34,14351918195407746891782),(38,16980353181),(39,11678236816),(51,995364242830393397),(52,1044950024864473233),(53,12819243169),(74,53199119357137852752724021),(75,2498849),(77,1252047977422446610),(81,117658147291287),(83,89462281723581013191499797),(85,974901),(89,1144037463540572278),(90,6789194545579070529687),(92,900814489178906668),(94,72846082571939268588150932),(101,222849155454322850919979466756),(102,4612172462718655569965),(114,85838345315541998721253396),(118,71334777664917199509495963),(121,4482927558662444386088048768786577),(127,96725650673923516201844767),(131,980545229865414659284123492358),(132,14020912673430140526628),(134,97318457319579),(135,828749752879448200),(136,139100973129901),(141,132503500562568),(155,1441214009675620369),(178,1603336998385688581),(182,1393944955634238029669111417719568725748793348),(184,161631296618535),(185,161635054764071),(194,1085478023464296606),(197,1085478023464296601),(201,76171181644899048158142488),(202,14094388902452215595102),(203,742854090684827965437199548428),(207,102816686661782),(209,12550774941),(212,38387564200851424833544228),(213,25235013734),(214,9298239946887090839617),(225,3383611),(241,1582186420220897410657437207363590),(244,207261498900500),(248,132503030800542),(255,8892235962171398496401),(260,8855234388183685071007),(267,11363577193310118625316),(269,32946327961800135745257476),(272,94568201232428),(274,104465953972377),(311,14093884494344469569567),(312,193137991266184144307630505990),(313,311984466277949301900057903110),(315,106115691405456),(330,2580789),(332,7646782886665987351421507783270406),(335,237708063293524588113074257929),(340,106114550341789),(341,77378373754336014710939805),(346,207266465685596),(355,1612353545167495235),(356,32039744327098153717252100),(358,262473817026211141840734928902),(360,1603336997580480517),(363,11953868503918762827780),(367,7379400247656378327068),(368,179226167279687),(369,1638599),(370,1753287),(375,8892235975916099084424),(387,2271899778577775274351287710793772),(388,1139540462862295213),(390,1711436585461579853),(391,1786060),(397,1144009423645032506),(399,130567973429475023482552332),(401,14429184071),(403,1153060607593455816),(407,12953567385),(408,1153060608666984605),(411,210015244378174),(413,139103053717532),(414,121510330073116),(415,120956212002900),(416,1148557007496159389),(419,4103509998749566675668713971934376837274386438),(423,12396644407632368042000),(432,1080987069898653896),(437,4612235522458817880117),(439,20771662180297450013049727533095092245),(444,589410934752937832352849815741628133318697),(454,122060220711065),(472,324047161981408834964442985315477113953394280393752582),(505,519972560624373217060128007931353023217730),(506,5132006763497084079033734256623769),(507,14362542165),(508,140202833797318),(513,4259615216634763967252362663348849758540267526),(514,9408924951217490362525),(515,131955757547605),(524,9445881501854521999504),(525,1144037465621479582),(526,1144036915530088606),(533,92362533871653),(536,554002134572900388),(549,13134568224770857803817),(560,195720318328899),(562,2256099854020213369234981557296315395310405176857274138628),(582,1703893262381393306301675551760390),(584,3137654),(588,4686036009554417295422),(589,14093884496543895527471),(590,119997251088368065889673222),(591,13503584177088541573166),(592,1697919189308506160),(594,16108085422),(595,17047609518),(608,9372085521660507684990),(609,1612420066157846566),(616,4685765761137155350569),(618,1080966726516867100),(619,1878068122742308914),(624,14093884494344268292155),(630,2576170576490284032236265043787782),(631,1144053408405823614),(639,309515538777341526818572050452),(649,108203546882511665627914278),(654,1720444884026638398),(655,15034138836),(677,25390246441303524050518020),(678,1769950938648330244),(679,208922041376893),(680,1787965337157812228),(681,2150173130585465956269840052797468),(682,14610172612439680614406),(683,1842008532686258180),(684,15089787958356128956422),(685,229255422976036),(686,3449141),(687,3481897),(688,3547417),(689,53175367128014906097874914103143931910),(691,3252489),(692,3350797),(693,3481969),(694,986392784616775837),(695,3547437),(696,119988322805682997972582406),(697,17114300603),(698,207993874909093293629307404292),(699,3252501),(700,3350805),(701,25994340227052891329839108),(702,16020111928430140967780360),(703,1711436586065731685),(704,10293688548984243838994),(705,8523849836),(706,3547421),(707,1947304454500553425822304321011718),(708,1697925784700149813),(709,756690502862282780),(711,3252519),(712,3350823),(714,1139531116543377477),(715,3547433),(716,1703885830812074789711195846787076),(717,1441221704109383721),(718,3481901),(719,3219821),(720,2271823009066154195719340926566406),(723,563017031550378085),(724,3350833),(726,2398315446753187569689),(727,4612172462718655569956),(729,1148557006153941176),(730,120960574529689),(731,9445602264932320223377),(732,69827377897573),(736,2629750),(737,14499618272979467206722),(738,1603402427917967396),(739,3252549),(743,119697676230353639839383581),(744,14610298737421724516418),(745,2080887),(746,1080956277935153192),(747,15053020595190753755202),(748,986394433884217503),(751,842266049318912044),(753,118210252054681),(754,131951596798037),(755,14647012061241271173124),(756,7646782895129943913825348918689798),(757,3514721),(758,4612172457769041264672),(760,9334975842586549657757),(761,13577312604388260913200),(762,38388006913682204338290733),(764,15237582626915535872038),(765,64987105284037425824145511),(766,72845197015620544632070284),(768,17114292378),(770,1441205211434975257),(773,119997251088368065889599494),(774,119686534126683053747281926),(777,109961364119576),(778,15034024088),(779,1603350194404761636),(780,123158724870169),(781,14362935448),(784,66498742336049359281422377),(785,1603343596529229865),(789,139651399745662),(790,14227914849),(792,132503030833310),(793,1947311891812675323878802223988742),(797,1860053724232826930),(798,15034138776),(799,9445602263284059545757),(810,1153060607123480733),(828,107602515472442520490516516),(844,3539062),(845,9372085521659903320190),(860,102807827218460),(861,9335065932722917834780),(875,1139532216391082036),(876,56826376431345803499569292),(890,77380661308244734980243613),(900,14227873844),(903,102815948316816),(914,123708011561121),(924,314474553264290111771061526568),(933,60448947519060149652291588),(934,123706736386201),(944,132504104607902),(945,1008901434823671866),(946,140200686117008),(948,140200551866512),(950,17114325136),(952,12953575568),(954,139100973129885),(956,869297544030847129),(957,3969951889997704865330809333047676695600103430),(958,869297544299389085),(987,1441214007528112173),(988,1153060607123620028),(989,14362542177),(990,15034138824),(991,1711436585864273949),(992,1153061708514181295),(993,102815948415129),(994,9408852893623251239072),(995,3416373),(996,3088693),(997,64878434623524),(998,1603343596529295405),(999,3121270),(1000,68727664984172),(1001,208915598770235),(1002,1153060608667295957),(1003,262470492037476332790507159556),(1004,9335065917327674777753),(1005,9445872493555621511226),(1006,3547457),(1007,169328750534692),(1008,3481957),(1009,2924853),(1010,169881795076132),(1011,783719254499467401),(1012,207262304419888),(1013,8782597818727640525625098340900870),(1014,3383655),(1015,8560118009301034016913),(1016,828759099802067089),(1017,3416445),(1018,38387564200851425974460461),(1019,1139532766213791901),(1020,1947346554133775314525399619338246),(1021,15101305045),(1022,169328750534676),(1023,4686036000204541804589),(1024,1387164214124494889),(1025,1387164214527172649),(1026,477897147441575260402257231925),(1027,828757450534666376),(1028,1387164214124494893),(1029,9445818456959444811977),(1030,1387137825644060713),(1031,77380144655278988214919321),(1032,77380661380305079072645321),(1033,106114751766686),(1034,1711436586065502237),(1035,3547445),(1036,9445872506202488266909),(1037,103365905588333),(1038,4685981958109330366512),(1039,1139540462392541341),(1040,1603350193598996521),(1041,3449209),(1042,1507391),(1043,3383679),(1044,9298014789997815627861),(1045,4612235519711716933680),(1046,9445872482560236691616),(1047,139103322153108),(1048,1153060607123488925),(1049,123709353599124),(1050,2150158270771006118235229424582662),(1051,122610177507483),(1052,77380144857964063808299177),(1053,8892235973168326844569),(1054,6198831172425498492968),(1055,14020912673430744506413),(1056,725163659357847616),(1057,1157564200911634496),(1058,3449189),(1059,9445818456959310438560),(1060,8892344063958369771656),(1061,3219755),(1062,4685765761137155276832),(1063,797230050293841964),(1064,3416421),(1065,68727664902247),(1066,106114751733918),(1067,12953567401),(1068,1603340847750488137),(1069,106114617516182),(1070,102816686530710),(1071,8117526741073227325476),(1072,9445602261634053841053),(1073,14227914777),(1074,11342651542),(1075,4686036004056053686308),(1076,1607853794636169308),(1077,208915598639163),(1078,64875548508192),(1079,1711437685778587693),(1080,127554691473544),(1081,63144577091456966753701091441725644806),(1082,64877964591140),(1083,8892375579808234807432),(1084,633893310308972270357711093904),(1085,76473450466227645872185513),(1086,8892375593002575192173),(1087,208915598630941),(1088,139104395731117),(1089,2531446),(1090,8301863581822666064008),(1091,106115422945430),(1092,1441234350640734237),(1093,210565000568940),(1094,77380587593328782958895257),(1095,139102516387988),(1096,1153060607123529885),(1097,860288695642955912),(1098,140200350539951),(1099,1153060607593242781),(1100,77380661380287484738863264),(1101,1720444884832141391),(1102,13208440778807485194278),(1103,139102516387993),(1104,1153061707440644286),(1105,1148557008301646014),(1106,139104127500461),(1107,120409141239965),(1108,13135234841088793288740),(1109,12617998511),(1110,94569274712101),(1111,1387137825308483604),(1112,1148557008100139198),(1113,486444288650395689),(1114,12550865071),(1115,208915598639155),(1116,725165861937872960),(1117,77380661380308926557708457),(1118,9482765981148183789652),(1119,196266785415204),(1120,14429790361),(1121,1720444882952634419),(1122,11585127269531094761514),(1123,1697924137647489074),(1124,208915733127276),(1125,1753207),(1126,3080295),(1127,3080319),(1128,1153061707172241598),(1129,1139541012483276900),(1130,1153060607123366045),(1131,25234210844),(1132,1139532212229275676),(1133,8892344074404401520793),(1134,119860458913820),(1135,139103053758677),(1136,121506639347867),(1137,106115490078874),(1138,1387155418031357977),(1139,1139531116543770772),(1140,64874743218212),(1141,14429913241),(1142,1387141124380270633),(1143,6845440037),(1144,118210252177561),(1145,8620657979698414902769169346240553),(1146,14430027929),(1147,1441187619047448601),(1148,140754468831445),(1149,122610177753243),(1150,14462598659850004201478),(1151,228702781161504),(1152,1008859096646230053),(1153,4612194984565083340848),(1154,4612235519711582486576),(1155,93096659763450305191444521),(1156,209464213676068),(1157,4612172462718655553572),(1158,1228863),(1159,633898146455049163783848722608),(1160,1139532766214004890),(1161,1657386792527208457),(1162,139102986403949),(1163,10920927384338698674184),(1164,1153060607526346952),(1165,1711436584387567645),(1166,9371900821838244323349),(1167,3407999),(1168,1139532216055365696),(1169,66497856833785376866992273),(1170,14093884498194169839678),(1171,1387141124380196884),(1172,8892235968219853430942),(1173,77380144830936419401334960),(1174,9335115467919967354944),(1175,58337681405925716353351833),(1176,864793943328948268),(1177,17114341545),(1178,131949784834093),(1179,774702702348509208),(1180,9335047908976142647324),(1181,62870636635070971071570060),(1182,77380587462712848020643924),(1183,9335047913369357680668),(1184,20771479616322655426023469252228661254),(1185,968375085693083784),(1186,14899929241),(1187,15385039467770274029609),(1188,7416419872882147139734),(1189,9445746397714729664657),(1190,1153061707037991102),(1191,3407990),(1192,67703387880463462759006212),(1193,50776581704429685593735172),(1194,111225344823623436009480237),(1195,13577312604387119833129),(1196,828754700681265192),(1197,14832099453),(1198,13134536690778379681813),(1199,1153061707440677054),(1200,208915733127260),(1201,1603340847750160425),(1202,71946757434231248684068749769456197638),(1203,1441187619047579689),(1204,17114292374),(1205,15033630805),(1206,1139514622123343916),(1207,262463237301822896465588043780),(1208,103914654597269),(1209,1387155418031472665),(1210,1139540462392418461),(1211,111228038165360584478375984),(1212,1139523418284466333),(1213,15034024021),(1214,69827377856604),(1215,131952670539813),(1216,1139541012483276844),(1217,68010010358599277698326681),(1218,1085478023464353961),(1219,756688303839027224),(1220,106115624067225),(1221,7416419872882147139732),(1222,2576128492272046993798200480104454),(1223,1148557009375428796),(1224,9445872508950931800237),(1225,12752068761),(1226,14429962393),(1227,1139543211641413805),(1228,105563317510208),(1229,209460522156052),(1230,106115624018070),(1231,1603336998385950756),(1232,14093884496544566927422),(1233,756636626188566556),(1234,195726291017764),(1235,14093884491596093177915),(1236,14631403572),(1237,229254952943652),(1238,119688341966159519812812806),(1239,4685765761137155244052),(1240,10920688686960572899353),(1241,119860459208768),(1242,14228717593),(1243,111230621285991657998114864),(1244,11806488200064876650521),(1245,1148557009174143198),(1246,38387896287284599861002288),(1247,3984951612624041443348),(1248,4203863353638538796680184242219348277600649222),(1249,14093884496544566927454),(1250,13134536690777708732457),(1251,172880558153586930777621183225541196709894),(1252,14093884491596093202491),(1253,64875548622880),(1254,119860459012136),(1255,14093884494345543311407),(1256,14093884496544901898271),(1257,14462679751585358856222),(1258,1157564200911765568),(1259,1441187618846269481),(1260,1441187618846138393),(1261,1157564205408059488),(1262,911213333594110427042786172969),(1263,202317723459632),(1264,1157564200911765600),(1265,140203907358895),(1266,1387155418031357957),(1267,864785694038827049),(1268,1441205211435089949),(1269,11585104751532957933594),(1270,531486882799271977),(1271,102811182661660),(1272,1387164214124421140),(1273,1603340847750225961),(1274,1139541012482785324),(1275,1139541005369638956),(1276,1139541012483776624),(1277,138553096503420),(1278,119860996178004),(1279,138552693424252),(1280,1441214007528112169),(1281,11806488226453558616105),(1282,563017030408970281),(1283,14094316844858177667134),(1284,1139534415615590452),(1285,1441187619047464985),(1286,1044931881915850888),(1287,1153060607123480749),(1288,32040223973968166032490512),(1289,425883413369146834369548369936),(1290,77378373727307819138678941),(1291,596745435989643792528123101237),(1292,314474553264163997235183861766),(1293,684579032150540312),(1294,1157494380983779424),(1295,1441187617638129681),(1296,277332120513269112250800029745),(1297,1387164214124453908),(1298,1711436583582261277),(1299,1711436585461456925),(1300,277331515939669833294700625964),(1301,102264782725178),(1302,12953542825),(1303,1387141124380139545),(1304,9445881507354026614944),(1305,9445818456958840709280),(1306,120960574914760),(1307,64874743218196),(1308,1441205211435089951),(1309,1603336997244936233),(1310,77378373745326615426211985),(1311,1153060607526346940),(1312,13577312605488040910893),(1313,1072120151775430226237511245853),(1314,106389051217826614904102941),(1315,1603411766250217513),(1316,120960573808661),(1317,139102919499924),(1318,11806488226453558517792),(1319,905319193217540233),(1320,195726291075173),(1321,20771337609745775615846075549136060422),(1322,14765694997),(1323,1441214007527940128),(1324,14430044313),(1325,1612358493171146822),(1326,15237582629114894729310),(1327,1153060607928787101),(1328,208915598811243),(1329,517249969199395741771411336494911381028870),(1330,120960574455877),(1331,21103644591356310488466182758950109190),(1332,10920927384338698674214),(1333,1139543212715376833),(1334,486444289053073453),(1335,51176860029092451087105306344711831556),(1336,119997251088368065554096134),(1337,14899929288),(1338,1441205211434917905),(1339,980563363679120083354257047618),(1340,208915598762085),(1341,208915598680155),(1342,76776124606957525323325597),(1343,229255422976068),(1344,14765695045),(1345,117107921231941),(1346,16980353237),(1347,208915598762029),(1348,1878069770868596777),(1349,1697925785773776937),(1350,19948973304261589440970756),(1351,1148550412104376535),(1352,11363649242107258019859),(1353,15385147566806989709348),(1354,76473450488727500792217756),(1355,752701397534941437366261555216),(1356,93096659763450305191419924),(1357,51177326554227825285614408649511403526),(1358,1612353544697290799),(1359,119859385426076),(1360,1711437685778554909),(1361,140199075192976),(1362,954846687443263509),(1363,990909022788296740),(1364,231454446231588),(1365,11953981098307493601284),(1366,60453080139243292447654032),(1367,761196308627398792),(1368,1153060606519509149),(1369,1612358493171146790),(1370,1153060608667246805),(1371,9445602263834016809136),(1372,1153060608666984621),(1373,7822284272946888998961),(1374,17114292408),(1375,195728975372356),(1376,12953542840),(1377,1441187618107924497),(1378,17114267823),(1379,4169419053361137033236),(1380,140203840626879),(1381,140754603065531),(1382,77380624486820779138613422),(1383,980563363679120080605477978178),(1384,9445872506201146097821),(1385,1612398076529352756),(1386,5152326318253348467632984963809440),(1387,139652608131198),(1388,1144036915731415198),(1389,8032626513990533241755717719015430),(1390,95668317429913),(1391,119860459044908),(1392,999920078253678749),(1393,9298244510966569345148),(1394,77380661380311127191584943),(1395,517250301749810843667535316035428029693958),(1396,1711436585126076493),(1397,1711436584656314445),(1398,175934678769696),(1399,172883050800941893501802829626578850480134),(1400,76472638611309125105328268),(1401,968380035307602073),(1402,1891573973285437488),(1403,106114550341785),(1404,140200686092475),(1405,140202162528409),(1406,119997251088368065554128902),(1407,7121298999746992775321),(1408,14362091572),(1409,1878069770264682516),(1410,208915598860396),(1411,140754468577468),(1412,15385579921718139854884),(1413,117111747322013),(1414,14094393406051842506804),(1415,465521676205209175934534582417),(1416,1441221704109482016),(1417,8855446054062535483441),(1418,1080956273908154417),(1419,12953551035),(1420,64875548622896),(1421,9445872508950931677341),(1422,572025879736918108),(1423,59380540940324),(1424,15237978948631150862439),(1425,12617998399),(1426,314470926117851349310339678249),(1427,8154415749262129758261),(1428,1148557006153941145),(1429,1441214007527841809),(1430,9445602263834016809120),(1431,9298028311789867204636),(1432,16980123835),(1433,10920693193859070722056),(1434,1153060608667033787),(1435,1715930838434611236),(1436,102265050841141),(1437,563017031550279725),(1438,1441221706257014815),(1440,119686534126683053747314694),(1441,4685981958109330366509),(1442,102258474131485),(1443,1441187617906696224),(1444,1139543212782469172),(1445,117659019255848),(1446,1153060609002528941),(1448,3568522147190775831332238730513190019257270278),(1449,285875567684737331922430078477902516278066720272482310),(1450,15237582626913455136821),(1451,1135009920971669548),(1453,102814874124332),(1455,105015911235728),(1456,1008876143438897217),(1457,53171067135856878937199985573459329030),(1458,123159530635361),(1459,115460348548758552573820990),(1460,119997251088368065553940484),(1461,1139531665762648237),(1462,1008909132478808092),(1463,954832947575119956),(1464,14647093138680357363716),(1465,7822338324943477121108),(1466,18611402986106112290205841887171256357),(1467,1697903792319922201),(1468,9335119974268373672000),(1469,13208400242012120932399),(1470,9445872496304399974500),(1472,842259452181970968),(1473,842268248274862104),(1474,102814874107948),(1475,38387564200851424833544233),(1476,4686036006804967432240),(1477,1711436586065551445),(1478,999909078707388488),(1479,138552827412565),(1480,195728975372324),(1481,8892344071105396678792),(1482,1153060608667295949),(1483,21104029944759379108411043335368843270),(1484,11363613230904304377892),(1485,9445872506202488152221),(1486,139103322218700),(1487,9445872500153832145069),(1488,131957301805101),(1489,1878060425019760681),(1490,9335065932722917933096),(1491,1153060608935428268),(1492,218256145448999),(1493,14020088513049668526157),(1494,1080959028861730874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292858,get4 s2292858 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292858 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be259fc3e51739 0x9843368397132a 0x23c41cb8712969f 0x12c418b834e96b3) (w 0xe5c37c4b5d895e 0x2ebe3f5869896ff 0x18740b885f90d05 0x26b42fcc58f09c6)) (q (w 0x19cc33b8baf04d2 0x4b44364bb18c8a 0x28425d8cbb103c2 0x58c17e83010606) (w 0x2a6c36143018fd6 0x9ac13483010d6a 0xc0604588170432 0x6c32481dd02fd))) (q (q (w 0x2cac1804303802e 0x84c269889b0606 0x209c3ee88170b2e 0x22c271861d0c52) (w 0xe5c44e87908603 0x9a44d6858f02e2 0x134c44d87ed02ea 0x22c31488170426)) (q (w 0x2276271861d104e 0x2272508c3970cb1 0x18a43ee8a111656 0x98418085e309c6) (w 0x12ca180cb4f1762 0x1a3c1278633122a 0x1a3c15083e90de6 0x18943ee856b162a)))) (q (q (q (w 0x2d8420f84e30c52 0xc041358269035a 0x28461068212913b 0xbf42414b4f80fe) (w 0x5842c6854d0b3e 0x60424b849502e6 0x12c4259891702fe 0xa845a88633053e)) (q (w 0x1a2a0b0c1dd13be 0x13d420f81610eea 0x9ac134889d169e 0x18942b588170fba) (w 0x138c31485970606 0x2d840d682610602 0x2454592817282c3 0xfa41f286ba82e7))) (q (q (w 0x26b42c7817282ff 0x29a4327870d04d2 0x5ce13386eb03ba 0x245c0b9805912ed) (w 0x1bac35881dd0e2e 0x2d44367825704ce 0x1f742cb856b0dd6 0x1ac4314862507d2)) (q (w 0x1c3432784e30d22 0x6b45b0841f02c2 0x1bf202cc30104ce 0x1dd433341619482) (w 0xc040d682611326 0x9845ac417380b2 0x5cc133866f045a 0x17e42aa405980b2))))) (q (q (q (q (w 0xa740f081d10246 0x1f7433b86450536 0x5ce4f684e30c52 0x1b0a17ec1d91631) (w 0x77435a8b1512ca 0x165c19b829b0606 0x187431488270fba 0x11844b2430189c6)) (q (w 0x1464255865f0f46 0x22c10984d31342 0xcdc14d81d90bbe 0x209c3ee881710a2) (w 0x138c30e86290c3e 0x5ce02c81730602 0x2b8a180c32b05b5 0x107c5b2432b890e))) (q (q (w 0x177e05584e28b3f 0xbba2fcc22b15e5 0x93c57842ef805a 0x1c3612b89788d77) (w 0x226244ec1551295 0xcb449c48998a6e 0x144e2678512922b 0x18ca002c1750009)) (q (w 0x3bc07643338666 0x3be2378aa881db 0x1fe2319c1d5170d 0x1fe614e829b00b6) (w 0x13c458649398a36 0x187441384a90dd6 0x1ff45a2494b919e 0x18a440b894b0116)))) (q (q (q (w 0x12a40b98059119e 0x252e41188ce82e7 0x125c0b049778b7e 0x138c312856b0dfe) (w 0x1a320b0c1730d72 0x144a4bcc24f049a 0x2684577851d0036 0x209c19b87ed092e)) (q (w 0x12a402c84e30c3a 0x5843db89ef13bf 0x25dc254817300b2 0x24e6278893882c3) (w 0x74419b86eb0c9a 0x252c32049778536 0x107c254805912ee 0x252e0b0817316c2))) (q (q (w 0xcdc32f89390e31 0x277c271861d104e 0x5844a5829b03a2 0x1645b0841f02e6) (w 0xbda02cc5c10952 0x136402c4161949e 0x27c34340598746 0x11ec22041738f2a)) (q (w 0x7400d84509273 0x25de14f81809297 0x13644efc7cf1029 0x137c39c49ed89ca) (w 0x2296452850e8e73 0x27be37f87390e01 0x249e4938a49088d 0x2062554c4871735)))))) (q (q (q (q (q (w 0x178c5c94ae3890e 0x8b40c54aef805e 0x1fac4bb82a095e3 0x9a413587dd0b2e) (w 0x7c43f7804e92ef 0x1fbe1168289050e 0x872579c1db1585 0x2aba05bc0b7015e)) (q (w 0xca40d34b0d8286 0x219a58cc30105b6 0x744306486788fa 0x2d4623d8a66964b) (w 0x1b925acc0930701 0x68c34544d589aa 0x21fc106816c96cb 0x1fcc10988c914f2))) (q (q (w 0x2e1e0b581690f8e 0x18e42aa881714e1 0x182a5d8c86f03ae 0x2ece538857100f6) (w 0x2ed60958081135d 0x18325dbca5106f9 0x1f7440b82a114e2 0x21bc0b486391762)) (q (w 0x219a5dcc26904d6 0x1f74505486782d2 0x17d431c81cb1762 0x16822fac86f02d2) (w 0x2882505c9a10936 0x23244b0831d075a 0x2ec6126850a9443 0x2eee3a780590eb1)))) (q (q (q (w 0x2ef613582690b41 0x2efe347824b0d99 0x21e25e0c57f0f45 0xbbc43c490f921e) (w 0x2044cd42ef86b2 0x76436348799542 0x2f0e05586f69337 0xc3a5e2c4971481)) (q (w 0x2f261be8bc785b2 0x17d25e5ca850a15 0x139459d45f59772 0x2ee626c87891677) (w 0x111a5e6c3a10ce9 0x1c0c1678bcf82d2 0x21443f9886f0eb6 0x2f4626c84e30c3e))) (q (q (w 0x178c39e4bb99772 0xb440b1816d0d6a 0x26543a84bd3933e 0xfca4cac94b17a6) (w 0xfce44d85c313a6 0x226c20f89950e86 0x2d3c1cb84d909ca 0x20545d583bf0d72)) (q (w 0x139453c88c912c2 0x209c3f6805904d6 0x214431488170c3a 0x984271861f0fe6) (w 0xe843ad499589b2 0x1ac24cac99517a7 0xe5451d87130bc6 0xb3c271861f10a2))))) (q (q (q (q (w 0x2f344ca870b0dd6 0x2ee4133826109b2 0x1dee3bd8210932b 0x205c3ee81630ac6) (w 0x138c30f88510c52 0xe6c3bf4bb989b2 0x2ee65dc86bd0bc6 0x195c39d874f0dee)) (q (w 0x9844ca867b0ebe 0x1d541d08782932b 0xdd42244995932a 0x18d440b88450432) (w 0x11f443781690c72 0x19ac4f68b828893 0x99c337866d0892 0x21da5eac67b0d0e))) (q (q (w 0x136459d4877805e 0x2f5e4bb86989677 0x5a457786c903a6 0x1ddc3a386630e06) (w 0x64c20f82611676 0x277c35c4bd989b2 0x25da5edc4e509b2 0x192c35688ad03b6)) (q (w 0x18a4134826b1426 0x25de36984d909c6 0x284e0b18b991475 0x25841df897716ca) (w 0x205c42887f31136 0x187c23d846b104e 0x138c3e8861d0c52 0x2bbc272841f09b2)))) (q (q (q (w 0xefe5ed89ed04c2 0x1ac4389822d1305 0x1fcc4b08a13072e 0x18a430f881710a2) (w 0x9c34884d909c6 0xefe13383bf0dd6 0x1b2427183790c51 0xefc381871d15de)) (q (w 0x64c133826117b2 0x1234108437989b2 0x58c5218a3b0432 0x21443c38aef0d7a) (w 0x18a430f846f102e 0x1bdc27284e30fa2 0xde432b873b0f12 0x26545ea826109b2))) (q (q (w 0x74c26c8bd686f3 0x1d0432e841f0856 0x1a8c5c286c30ed6 0x2bbc36186fd172e) (w 0x1e9c3c187170326 0x1a0432e87410ed6 0x98426c899506f2 0x2d8433d437984ce)) (q (w 0x136428882970166 0x1e8a1bcc379077f 0x1214187448d919a 0x93c40c856d1137) (w 0x21ec33549778a76 0x864334816908a6 0x19cc32288170fd6 0xe8433a83590cee))))))) (q (q (q (q (q (q (w 0x1a6443dc0590d0a 0x19b44bb8667154a 0xefc340866f0d0a 0x1641bc826704c2) (w 0xe845dd497789b2 0x21440af84469307 0x265626c84e30c3e 0x2646366896d1321)) (q (w 0x9842f183950df1 0x26445cf8a0896cb 0x26544b6c6cd12da 0x1bc41678b650d5e) (w 0x264c35b49918a76 0x22c1d0821902c6 0x205c1df89831322 0x136413084e30c52))) (q (q (w 0x20642b68b489323 0x1c04347853b049e 0x118c40c86969413 0x58c51d8443059e) (w 0x26042b6868c96cb 0x25e64bc850d090e 0x2e1610c8375088d 0x2e140b4817f12f1)) (q (w 0x1641df89830a76 0x187c4288629102e 0x264450484d909c6 0x5fe02c8261077e) (w 0x74c16a80250301 0x2bcc2cb899502be 0x18a43ee81070ace 0x25b2083c4d909c6)))) (q (q (q (w 0x2bbc35781070a76 0x164379864d0e02 0x1b92083c2e704c2 0x864363816907ea) (w 0x138c31488170fd6 0x13643a286610ee6 0x2e9428642d581b6 0x22b41268487173e)) (q (w 0x8621fac53b02c6 0x2bbc1fa87739106 0x984083808b05aa 0x1a9a083c4d900b2) (w 0xb5602c82610eea 0x187c40b88511709 0x25b626c84e30c52 0x25b2446c53b1119))) (q (q (w 0x282416a8aef07ea 0x25dc02c817f020e 0x41e1df826106f2 0x93c2b688d31031) (w 0x18a4246417f8a76 0x1d5457786c30fd6 0x1bf40bf86a30742 0x19743a0876b0f4a)) (q (w 0xde44bb8059020e 0x21d2083c3bf04c2 0x1b3c3858169059e 0x1a441f48b1b111a) (w 0x1c6c375853b004e 0xefc4bb81070e2e 0x136402c837904ce 0x205c5958a9a820f))))) (q (q (q (q (w 0x136427186290fba 0x19ec5dc874e82ff 0xb3e39d86570ebe 0x138c35e8a430c51) (w 0x5fc3c382cf15de 0x9a413583bf09b2 0x1e0c39d86570ebe 0x41c130867b0dee)) (q (w 0xb3c3ba869c859f 0x99c1bc81070e22 0x13642f4410784c2 0x13640838a18859f) (w 0xb5634386770c8a 0x136438184e513bd 0xfd626c8bae86f3 0x1b2457784530fdd))) (q (q (w 0x1ddc3a3866307ea 0xde41d089ed0eb6 0x28921bcc4d90326 0x136438186eb0f9e) (w 0x1b2411689488bd3 0x4841cb83f502e6 0x1ddc3a386630eb6 0x22c4f683a1135e)) (q (w 0x5ce1bc85e9004e 0x1e3c413809f16cd 0x139440a83970c5e 0x41c1df81730f4e) (w 0x28620b9c2d509b2 0xde638186f30c9a 0x25822f4c4d9020e 0x2d5c35446f39426)))) (q (q (q (w 0x4e23bbc9670de6 0x16c4e881e5012e 0x146414d829d036a 0x1642728449012f) (w 0x20a4364413989b2 0x6342298bd08893 0xa449d80350dce 0xa1c144804f06be)) (q (w 0x52c26c81930892 0xa6c0e486c9045a 0x1fcc3bb81390d52 0x209c3ee881710a2) (w 0x138c30e86290c3e 0x41c1df841f0bd2 0x64e0b982d509b2 0x1c72144c4d906f1))) (q (q (w 0x146216ac8030de6 0x198c38e84f116a6 0xcdc14d82d50272 0x1f7440b88510fe6) (w 0x1874314861f104e 0x107c0c98289119e 0x5cc26c8107077e 0x1e9c167848c8273)) (q (w 0x41c09c865d0ed6 0x5ce22984ca8273 0x64e1df8aa510f5 0xa7410884d313a1) (w 0x19ac0b4828996c6 0x64c33383e91636 0x18a441387dd102e 0x14ec33684e30c3a)))))) (q (q (q (q (q (w 0x191433b86810d0a 0x16408383bf083e 0x1c6a0c9c13909b2 0x200c3f5896709aa) (w 0x19843a288170fba 0x134c50587aa859f 0x84c096812302d2 0x22c14d829d0432)) (q (w 0x1643808661066e 0x221404f840685ab 0x1b1c1168983005e 0xb541df80590d4e) (w 0x205c3ee8701059e 0x187441383370c52 0x136402c819309c6 0x130c26242cf820e))) (q (q (w 0x21644cf846302ee 0x260426442d58392 0xf541fd851d0926 0x72409088470876) (w 0xd6429d829b053a 0x5d422c82d486f3 0x136437887e90dfe 0x187430f88510fda)) (q (w 0x1644b383790a76 0x18a43ee861d104e 0xe8457886f085ab 0x86216ac2d50d5e) (w 0x2d9438544078116 0x259c29d805906f2 0x1a5c55486d48893 0x271422444c38a76)))) (q (q (q (w 0x11264018163080e 0xde428c81b50e95 0x5a4269812d0246 0xa745a783a102d6) (w 0x22c20382130536 0x2f2262c05909b2 0x1fe44a98653045a 0x23426988c313a2)) (q (w 0x72c10c821100f2 0x2d3c19b841f02d2 0x136414d829d00b6 0x2f41bc84c2817b) (w 0x112426283a100b2 0x205c42882cf05aa 0x18a430f88270fba 0x41c1df84e30c3a))) (q (q (w 0x2f60c9813909b2 0x1d0432e87eb0df9 0x259c37042cf8ed6 0xb3c35183e91636) (w 0x14ec24686290fba 0x1d52167c0590f4a 0x62e11683a10316 0x1b0a16ac3a10ea9)) (q (w 0x1e9408382cf0316 0x4e40c980bd00b2 0xfd437b4059877e 0x16439d86570ebe) (w 0x4e626c8498817b 0x62e3bf839b0e9d 0xbf20c9c45310ed 0x72c5a042cf89b2))))) (q (q (q (q (w 0x205c14d829d15fa 0x1bdc0b486990fba 0x1cec32b875f09b2 0x259434c42fd8f06) (w 0x144c3c2433789b2 0x6c40da85190a3a 0xa7409681230b42 0x1fb441387dd0536)) (q (w 0x1364271861d0c52 0x195c39d86f7066e 0x2f43c182fd0ebe 0x270205ec059020e) (w 0x41c20f878909ca 0xefc05e86570ebe 0x6c602c84d909c6 0x1e1c45e8ae30db5))) (q (q (w 0x13c40ee81d30e22 0xefc20f89c10536 0x1a7432b875f020e 0x138c31487dd017a) (w 0x6c60d8805909b2 0x24943fc804316c5 0x18bc31c88270fba 0xefc20f84d910de)) (q (w 0x1e0c32b875f020e 0x10e02c8789017a 0x18a441387dd012d 0x4e427184d90c3a) (w 0xefc20f84d90086 0x13940d880bd020e 0xa22021c0590f12 0x18a441387dd102e)))) (q (q (q (w 0x13640b484e30c3a 0x1d7c08383bf083e 0x2f437b87830cae 0x2dbc28e409780b2) (w 0x1f7414d81d10ff2 0x138c30e8629104e 0x1d7c083841f09b2 0x16405e83bf0cae)) (q (w 0x1e1c45e8b1a820f 0x107c04b86db020e 0x1a741df804307d2 0x862021c059017a) (w 0x25e2a8808d02ce 0x190c464887d0a31 0x1d4205ec4e50c72 0x2c6a083c3970742))) (q (q (w 0x2e2a09cc3e90a76 0xf2c18641b189d2 0x287445087988513 0x1f5a17ec78f0f52) (w 0x11fc280430d8362 0xedc41b43378796 0x112645584a486f3 0x28e11e80a312d1)) (q (w 0x1e7a246c4150fed 0x2e5224cc6a907ce 0x1c3418744a5890a 0x2344583830e8987) (w 0x184452044c58a16 0x13562978b1a8997 0xc3a289c7cd0f31 0xfc434d451d8622)))))))) (q (q (q (q (q (q (q (w 0x1c6438786e287e3 0x1a6e1d086f08bd3 0x14d41ac840f0875 0x1c3e29a88108de7) (w 0x26ea3a5c4170a51 0x1d7e205895f1592 0x93c3b5c28b0989 0x17b623785ec8eef)) (q (w 0x1f0602787690f81 0x15423f4c9f10f51 0xc6c37447ef82d6 0x1bd645d86f48637) (w 0x1fde109807b0aa1 0x1fda18ac3150aa5 0x22fc3e647f78bce 0xb94177481182d2))) (q (q (w 0xd641f186f485df 0x25bc11c46f588a6 0x20a612685729033 0x20de12b870d1279) (w 0x2ae428583d913f1 0x9343b54859849a 0x2ad41f589cc8ed7 0x11dc3e848778a0e)) (q (w 0x22161ce877e90f7 0xfe43fd870f05c5 0x1fdc0b38a70911b 0x228603b863a8fef) (w 0x187431483b10c3d 0x1c521d8c4eb09c6 0xe9c34148bf9456 0x23460e9899a9187)))) (q (q (q (w 0x1e52469c39d0e51 0x11f4221493d873a 0x21fc5a887d09293 0x18a43ee84e515e6) (w 0x1364271861f0fe6 0x188e422862292a7 0x1f424afc30b091d 0x1462218c0ab0862)) (q (w 0x6e613682350372 0x270a4b6c46f0861 0x209c3f68a5b0712 0x22842ba43898bde) (w 0x1ff448d816b0bdf 0x82c275839f0fbe 0x22842a849778156 0x1f45c148a1959e))) (q (q (w 0x1f5c0b68ae892f3 0x5ac45084e912f2 0x19dc108821302c6 0x19bc41f866b14f2) (w 0x1874314881712ee 0x1914339861f0fe6 0x22dc1e48b8282db 0x25dc335866f02da)) (q (w 0x19fc3398645107e 0x1fcc31488170c3a 0x2cdc437416d8c3e 0x4c415048a188fa) (w 0x260e105880892f3 0xa6c14e812314c5 0xa644e3499190fe 0x265646686770ce6))))) (q (q (q (q (w 0x1f7413089671701 0x233431487eb0cce 0x87c33986770036 0x19bc14b82310cd2) (w 0x19a400d8683132a 0x23242558a20932b 0x1fcc49285190536 0x18a430f88270fba)) (q (w 0x266e27284d90c3a 0x19e610c80790cf1 0x176a4cfc2671335 0x11ac27c49bb8b8e) (w 0x58c0be49c189ce 0x27163ef870682fb 0x1a4a4e3c15d02f5 0x82c0408707049e))) (q (q (w 0x20ca4e8c2110432 0x8b417740f181e2 0x10cc08981850452 0x14ec1f08359087a) (w 0x8643f1844a8227 0x1c140b481130d96 0x142c21e80f108c6 0x1ba43d4840900f2)) (q (w 0x121c1ac84330816 0xdf4165853b0faa 0x12941878a4b07c2 0x1f243fe40f18a76) (w 0xbbe055811389c6 0x352252c7050e3e 0x28c448880930286 0x93446a84a50816)))) (q (q (q (w 0x3c43ea850b091e 0x3c61f0830b00f2 0x5a43748abf0611 0x21443fe85c50e3e) (w 0x138c314861f102e 0x12961be82cb0156 0x138a419ca7f0c3d 0x129438249df8ba6)) (q (w 0xf8407885310f52 0x3c61f08bc900f2 0x1296394839d0ce1 0x27ca4f6cb790da1) (w 0x3c41c049f18fc6 0x298c56140f187c2 0x298443f8a27106a 0x117c039896e93f3))) (q (q (w 0x4446282370a32 0x2ac51b445f8372 0xb241668938918b 0x135c168836706ca) (w 0x11f443442c990a2 0xd9e3b882c086cb 0x21a604e827f1339 0x2fc04e87610581)) (q (w 0x9da018c0310ee2 0x24e616182bb02a6 0x2d521b2c3651041 0xedc47d496f8156) (w 0xcdc0d885d091f7 0xebc31d4337950e 0x29e427d831d0aa6 0x13ac10580ab10d6)))))) (q (q (q (q (q (w 0x267630f87f30c3a 0x18a440b820b12e6 0x28265bb84e292e7 0x24c44e24a0b8156) (w 0x187c40b87f3107e 0x2ac39984e30c52 0x134c3e8493182c6 0xc324e2c4770422)) (q (w 0x1ec508430d969e 0x2ac0ae89c49423 0x1bb4498872c938b 0xa74592829a9263) (w 0x1fbc5384a13935a 0x28860d187189433 0x2a0a515c3af09ad 0x86451d88b700f2))) (q (q (w 0x205c42887f30422 0x2ac27186290c3e 0x28c63d186ff11de 0x174440b849d0dfd) (w 0x133c271847b0c52 0x197c1e688150a02 0x21fc53c876f0e86 0x20545188784902b)) (q (w 0x2ac37f48158f46 0x18d44118a4389c6 0x6ec14f4815902a 0xa6c0bd81810202) (w 0xc5214fc5970fba 0x140425984e9084e 0x1fcc23b8a610fa2 0x138c312856b0c3e)))) (q (q (q (w 0x109e3e186c4862b 0x21441be8a510f45 0x118c05584e30c3e 0x16e43d54a638a1e) (w 0x1e6c05988c29507 0xf4c18745d38ba6 0x1fee3fd87849553 0x14ec4058409178d)) (q (w 0x2afe1d186829017 0x1bcc3d74ac38f0a 0xe8402187910eae 0x1bce1b483a3072e) (w 0x1fc611687f11545 0x7dc564c76d043d 0x1a92571c22d0fe2 0x14442e94815902a))) (q (q (w 0x2ba61ce87908ba7 0x2bbe1ce838f0f21 0x162578c3a90ead 0xe6c3c840598746) (w 0x3c4171875707f2 0xaf413f885481e3 0xf3458e43f98586 0x2c76297850695fb)) (q (w 0x1bfc592c0ab0b81 0x1e444787ac966f 0x86421288b70d4a 0x5745a3880d12f2) (w 0xe7c3c286ff03a6 0x17a44bb87a296a3 0x197c44781ff0f5a 0x1d5c30e86ff0e86))))) (q (q (q (q (w 0x1b145a886e3074a 0x1e141d386831182 0x1fcc1cc8791073e 0x290c31488170c3e) (w 0x222435241ff966e 0xe9c341809f03fe 0x7fe59b83990f22 0x1ff41bc86010e31)) (q (w 0xe3c0ff80790122 0x1a0c3c88785013e 0x1bfc1d38399073e 0x7fe5218629102e) (w 0x17a637181690f45 0x18062d08bb30aa9 0x107c2e981ff0f5d 0x82c11c41ff852e))) (q (q (w 0x91c13a8afe8ba7 0x25de1d287569113 0x16de29b85b71545 0x7fc39782291075) (w 0x114c566483b92ee 0x230a1aec35d0092 0x1874271483b9076 0x1062566c0ab12ef)) (q (w 0xf644c044198eca 0xe9c115868295ff 0xaec59bc1ff0e5e 0x2d460ff872f04f6) (w 0x2d4e0ff822b0e5d 0x2c1c18783b511c5 0x1cbc43c87ad0a16 0x20ec362816303fe)))) (q (q (q (w 0x2d4c34186ff0f46 0x1cbc5a887af156e 0x8fa1dac6a503fe 0x9e40f982bd021a) (w 0x2cdc0ff872f0ec2 0x2a4c4a7410d876a 0x20ec36281630156 0x11f41e486ff0f46)) (q (w 0x9143d686e30f46 0x1cbc352810d0492 0x81c13b410d83fe 0x5241158939057a) (w 0x7fc397810d048e 0x82c474410d9186 0x58c055810d0e32 0x1bfc3d1883b0d8a))) (q (q (w 0x1a943ef8a20821b 0x1fcc41f88730dc6 0x138c314861f102e 0x58c086853d0f5a) (w 0x1cbc3d1883b0d8a 0x1dbc3a1865f03fe 0x253a086c6ff0156 0x1bfc05583c91606)) (q (w 0x1eb41268a6283e7 0x1a9403c86ff03e6 0x215456a41f38346 0x9d410e809d015e) (w 0x7fe0558abd0166 0x1bfc055815d0ee5 0x1b1411681fe876b 0x43420f86ff076a))))))) (q (q (q (q (q (q (w 0x230c0f986e300f2 0x1e446286fe83e7 0x7cc0ffc7190416 0x17e43c841f38dfe) (w 0xaf40fd8276876b 0x7cc31647738586 0x20ee3f785d083e7 0x21e611680291591)) (q (w 0x21aa461c1dd12f1 0x238e132826314a6 0x253e1878a5111cd 0x1102528cb5b0e31) (w 0xe7c19f4a5394ca 0x23bc21841f383e6 0x21aa19fc6ff0d8a 0x1dc410f4a638786))) (q (q (w 0x1eac237833e9527 0x2ade3e78500867f 0xeec3d18ac988de 0x2ac08687ab03e6) (w 0xdec060410d8dfe 0x1eb454281f286f7 0x13c422f410d821a 0x436086862c83e7)) (q (w 0x94c3bc88ab15ed 0xae411288128c5b 0xa044584ad58456 0x250c42d8af69163) (w 0x142a4a1c02f013e 0x1e6c1298b9f173a 0x2a0c3d14b37821a 0x14e43d68a838f5e)))) (q (q (q (w 0x4343cd853f0a82 0x1bfc055887a96a3 0x1e6c45a872490f7 0x1bfc1058719021a) (w 0x1eac43d87ac96a7 0xb0415e82030492 0x82c38c827516a6 0x21ee5a886ff09a6)) (q (w 0x1e6c050841115dd 0x1a0c1ce8791021a 0x2bbe405837c8143 0x1bfc055887b146d) (w 0x104442a818c90f7 0x1e443ab82f105e6 0xea41bf843d086e 0x1a0c086879b073a))) (q (q (w 0x5441f18b511586 0x21ec03c80810d4a 0x1a0c086879b0dc6 0x2852178cac30dfe) (w 0x220c517487b82a2 0x7d443d86a50156 0x4343cd8b5105e2 0x9da43dc6ff0d06)) (q (w 0x91416182bb02b2 0xbc40fa887b0e32 0xbc65a8810d0f36 0x1a9243dc26703e5) (w 0x1bfc3418a2f11aa 0x2ec438c4b518dc6 0x21443e686e316a2 0x177c314861f102e))))) (q (q (q (q (w 0x1e6c1f086ff0f46 0x17a25a8c7ab021a 0x28bc3ef86a50272 0x1bfc341810d0f36) (w 0x1b8c51187a28273 0x142c352824d0102 0x205c09c871914be 0x1bfc5a88a430c52)) (q (w 0x4343cd83e10d06 0x4ac3ba86a48273 0x7643db82a104c2 0x1e6c29d87ab0d06) (w 0x290c31487dd021a 0x2b0c178872f0272 0xc3c12688a68bd3 0x1e6c1f083090916))) (q (q (w 0x9ac0bf4775821a 0x4ac4b28a4d02ff 0x1b8c3d187750d4a 0x1dbc3a1865f0bd2) (w 0x14c43d786830dfe 0x4343cd853b0f56 0x4e452186290fba 0x17a656182f10e5e)) (q (w 0x99c27887b708bd 0x1c6410587fd0fbe 0x209c3ee88170bd2 0x1eac30e86290386) (w 0x14c429d8a430f5e 0x2ac3a1865f0272 0x2b0c37f810d0f36 0x138a2f4c2f10e5e)))) (q (q (q (w 0x1bfc0558743133e 0x297e4468ae8933f 0x1e6c4cf87af0d06 0x17a43d68ac3021a) (w 0x2f02574c2f10e5e 0x2d4e275861f0fe6 0x2ac57487ab09c6 0x2ba62f487ad0dfe)) (q (w 0x1eb437f80ab0fa1 0x2c0c30f4b558bd2 0x1f5c27183c116c7 0x2ac508821902d6) (w 0x2d96040846b08f6 0x1c3c01f83f30f5d 0x1d5c2d1879103ca 0x6cc1dd85c3073a))) (q (q (w 0xa8427e887f0752 0x209c2df8635053a 0x4ac5b285ab0aba 0x11ac37181a30d4a) (w 0x197c5aa847b08fa 0x1a0c055876f0e86 0x1bfc086879b02ea 0xbc439785e90f5a)) (q (w 0xbc63d58ae90e32 0xbc42728a5f0f5d 0x2b0c086879b0d06 0x1e8c3d585e90f5a) (w 0x140418c87d685e3 0x13a42738a110882 0x1f4440b88510fe6 0x11bc314861f02d6)))))) (q (q (q (q (q (w 0xbc43d185df12da 0x1d0c32f85e90f5a 0x1bfc34180ab0ede 0x289c24e85d085e3) (w 0x1c640d186a510fe 0x271453086e316a6 0x18a430f88170fe6 0x1dbc3a1865f0bbe)) (q (w 0x14fc59b45a38dfe 0x1e8a2f4c10d0f36 0x1bfc2f486e30f9a 0x2d1c05382188bd3) (w 0x1c643ba86e302ba 0x1ebc2b18a030d4a 0x1cbc0ee8b510a62 0x205c2cb88510bd2))) (q (q (w 0x290c314861f0fba 0x197c25485a30f5a 0x4343cd876f0e86 0x1e42053c6ff0d06) (w 0xea43ab839d15de 0x1a0c086879b07c2 0x168e36280a70f56 0x1eb42f4ca310d89)) (q (w 0x218c17885a30e1f 0x8a436242f18d06 0x1e6c55f87fa8b47 0x211c57847fb821a) (w 0x1a0c086879b0a82 0x280e30f8a4290c7 0x1a0c51788ab0e31 0x1f1c5014a5f8dfe)))) (q (q (q (w 0xbc439282b114be 0x1fec43181510d4a 0x168a392c10d0f36 0xbc439287ab014e) (w 0x2f02053cabf0f0a 0x205c37f821309a6 0x290c30f87f30c52 0x20fc4ce8a508b47)) (q (w 0x168c04086a50f46 0x18a430f88170fe6 0x4343b787431486 0x168e37f8abf0d06) (w 0x1c960b4847d0861 0x1bd457847fb8dfe 0x1e6c4cf87af0a6a 0x2afc3c28683021a))) (q (q (w 0x29c39782f10462 0x1b8c51085a30f56 0x243a37ac7a30ff6 0x7c41ac845306ba) (w 0x22341d480a10eae 0x168c3d582f10462 0xe743c8810d0f36 0x1e1434180a70dea)) (q (w 0xde421a47fb957e 0x13c143824311c2 0x26b447f437982b6 0x284410c87ef170e) (w 0xa82431c12b0102 0x205c2df80bd177a 0xde402888630aba 0x1d5c0f8835908a6))))) (q (q (q (q (w 0x17d438c83a90142 0x1fec29a87af135e 0x1a94040812b0f46 0x197c2d187ab0dea) (w 0x1e6c055876f0e86 0x1cbc37f8683021a 0xbc4053823102ea 0x29340bf87a28143)) (q (w 0x1d0c32f812b053a 0x1ebc34186ff0ede 0x1e6c29d87ab0a62 0x290c31487dd021a) (w 0x1eb4053872f0272 0x29e55f87850142 0x1b8c3ba81ff105d 0x21443d586ff0f9a))) (q (q (w 0x29c3528a430c3e 0x1e1409c853b0f46 0x1eb4086879b157e 0x117c3ef40a18142) (w 0x18a40e18827102e 0x197c27182ef0c3a 0x13c410580ab0e86 0x2a3a053c6ff04ce)) (q (w 0xe5c3a687910946 0x284086879b0de6 0x7b60f68ae48273 0x1f5409cc1390f09) (w 0x4343cd8531090e 0x7fe05387af0dc6 0xbbc0458b9b0d49 0x1b8c37f87d50f0a)))) (q (q (q (w 0x1ebc086879b0a62 0x1d7c18742f1814e 0x1b8c0ff82f10916 0x1ebc086879b0a62) (w 0x220c4c140a7814e 0x7fe37f80ab0f46 0x1da2053c719014e 0x1e44451840f113a)) (q (w 0x2841d083970eae 0x29c086879b0a62 0x28405280430f5e 0x144407842f18f0a) (w 0x3c6178810d0f36 0xc9c017880b1725 0x197c1fa86c506fa 0xf84050876f0e86))) (q (q (w 0x1a94086879b0dfe 0x5fa193c0a70caa 0x1eac3d182cf04d2 0x1a9407887af064e) (w 0x1dbc3a1865f0caa 0x3c617880a70dfe 0x5fe30f88510f99 0x14ec3d587a30356)) (q (w 0x1e6c37f80f10a62 0xfd421340f1821a 0x142c35285310f5e 0x1d0c32f83e10eea) (w 0x4343cd86ff0ede 0x3c4371824d0142 0x138a053c2f1014e 0x2ac3a187af1336))))))))) (q (q (q (q (q (q (q (q (w 0xa2c05387ad0dfe 0x1e8a078c23b04c2 0x29c3d686ff0e4a 0x2c0c30f85de8357) (w 0x29c40a87ac85e3 0x3c412f80a1084e 0x4e2078c297014e 0x4e605387ad1462)) (q (w 0x205c3f9883f16b5 0x2ac27186290c3e 0x29c3d686ff01e2 0x5a445040f18f46) (w 0x13ac055836a84bf 0x21e45868806864f 0x4343cd80a1045a 0x1b1409c833e86d7))) (q (q (w 0x29402187af06d6 0x1b8c05387ad0142 0x29c38741398356 0x169c3d541ab8272) (w 0xbc46082e51092 0x13ac37f80ab0356 0x29c3d680f10e32 0x6ae050810d0f36)) (q (w 0x187c23582c90f21 0x197c27187d11182 0x82c05080ab0ede 0x3c438c84eb0dfe) (w 0x6ac3ab80a70f5a 0x29c3d681390bd2 0x8ac59640a78f46 0xaf4100827681e3)))) (q (q (q (w 0x4e611782491272 0xb020d5c3270dfd 0x1f244e242c98456 0xe5c1da433f8bbe) (w 0xdae053872f0142 0x204c362833f0dc5 0x29c39786ff10aa 0x6ac1b5871886f3)) (q (w 0x1dc44c441ab8f5a 0x11c05080a70e5e 0x8ac3e28a8286d7 0x284053872f02ae) (w 0xde4254810d0f36 0x2aa21b5c7ad06d6 0x6ac3c285411466 0x1cbc0ab836b0f56))) (q (q (w 0x4343cd80a1014e 0x8bc10183668357 0x15040d588db06be 0x1e6c053872f02ae) (w 0xdac3d580a1021a 0xde4115803086f3 0x6ac46d884706be 0x55c1b587ab0a82)) (q (w 0x1e6c05080a70e5e 0x23bc4744031821a 0x7fc37187d90d8a 0x28437f80ab0416) (w 0x1e6c053872f0062 0x23bc3e541ab821a 0x4e428686c508c6 0x1e8c0d587190492))))) (q (q (q (q (w 0x2840ab86ff0156 0x29c39780310a7e 0x1e6c59f810d0f36 0x892018c031021a) (w 0x14a2050c8550546 0x1f8c3e640a78a6e 0x642bd410d9012 0x6ae0b48b1e8273)) (q (w 0x7fe194832d06f9 0x24ea1b5c1a3153d 0x50440942018402 0x1e821bcc7731272) (w 0x1e7c0558b611052 0x2b740238b0e876b 0xfd61168ac51546 0xfd2213c09d009d))) (q (q (w 0x22c36086a104ae 0x1c54177880300f2 0x1e643e686df076a 0x205c3d083a30cfe) (w 0x138c30f88510c52 0x1e040558b6113c2 0x57414f43b58f3e 0x25ea1fac7dd0542)) (q (w 0x8bc3c0851f1286 0xab4112885488bf 0x117c3954225845e 0x2b0438a457b876a) (w 0x1b042bd896a8b47 0x7544e3457b8f02 0x17d659887148bd3 0x197e1da872b0f3e)))) (q (q (q (w 0xd428180ed01e9 0x2b5415687711246 0x22c33f86a11172 0x240410a8079010e) (w 0x82c47686df04a6 0x233c31488170cbe 0xed439588430af6 0x20b2076c7810f3e)) (q (w 0x22c11586a110c2 0x82c47682150dbe 0x205c07687810f3e 0x1e7c2fa88cf0c52) (w 0x2bec28f43b58cfe 0x240433f83b50f42 0x111c1b6896e876b 0xb0c10387708a07))) (q (q (w 0x17d6115857b857a 0x2bda2dbc2810b6d 0x197e2fa82bb04fa 0x8bc57b80b510b5) (w 0xed422f86c0816b 0xe8c3c043b58cfe 0x9dc11e43b5876a 0x24040f485de88bf)) (q (w 0xdd43f0844683d3 0x1e640b188030b62 0x15ac23246a58f02 0x187c312859710a2) (w 0x2c4c2718b1f0c52 0x5d432d873f0f3a 0xc3c246851e88cb 0xcc42318465090a)))))) (q (q (q (q (q (w 0x2d843d0879902c6 0x1c543c080ab0e56 0x22c03f86a10d4a 0xed43c081e9011a) (w 0x2ac203fc79f01da 0x29b20f4c2570916 0x7a436f433188c6 0x2c7c01841e98662)) (q (w 0x7a43bb87148663 0x1e843cf80ed0f32 0x2ac1da872b16c2 0x7a63c0808b0d42) (w 0x22c350804d0a0d 0x1e7c07681e90f02 0x1c5414585e2809b 0xe8c33f8a370416))) (q (q (w 0x1e040558b610f42 0x1fc360804d0a3e 0x12ba026c3b50e56 0x2b2c36f849303b2) (w 0x163c509407f8ed6 0x113c257817103c2 0x2cc24b849b0cfe 0x84c269807f0f42)) (q (w 0x196c3b382ef0e2a 0x187441387ed052e 0x15ac31488170fba 0x2ac3ce84e30c4a) (w 0x20432a86a080ff 0x2cc4e4867f0e2a 0x3b614b80ab0f42 0x7a60ec89b70f6d)))) (q (q (q (w 0x1b7c245894f0f31 0x1fc03c80ed03d2 0x18a43ee861d104e 0x18942b5861f10a2) (w 0x118c055879d09c6 0xbbc2b9871480ff 0x110416588e700f2 0x21442458799061e)) (q (w 0x118c05584e30c3e 0x3b428986de81db 0xa5c03f85470a0a 0x1e74271861f10a2) (w 0x6dc0ce407f8156 0x187c428851281db 0x2ac3ce819d89c6 0x7a61318950836f))) (q (q (w 0xa721daca850a1d 0x2542232c2650246 0x44595829b03a2 0x7a431487dd08ca) (w 0x1f7c008807d08ca 0xed412687150ffa 0x1b7c4ba86a11656 0x18a440b87dd036e)) (q (w 0x1fc055879d09c6 0x214433c407f82ea 0x6de314861f102e 0x1343cf807f0061) (w 0x7a65428bc880ff 0x25d2246c9750d41 0x2ed433f4505890e 0xa5c05587a10166))))) (q (q (q (q (w 0x98c54e829a8a27 0x1f7440b84651536 0x138c30e86290fda 0x2a1458e451f8156) (w 0x121c38a85130cab 0xc22282c5050d42 0x121c2828513950a 0x2ac4418a228a0b)) (q (w 0x1a965428aa68cf3 0x141436f879902d2 0x19e452488748a0b 0x1e7c282807e8d8b) (w 0x93c40f407f809a 0x1c542d686a10a0b 0x144405984d10cfe 0x5740e982970156))) (q (q (w 0x16b632a87a089a3 0x1232268c6df09a2 0x16b446686290fd6 0x196c39f876709a2) (w 0x1a92246c6c10062 0x12342438799115a 0x1540048950891b 0x6040dd8101041a)) (q (w 0x2d1c40685e90432 0x1c52268c15d0f6e 0x8422d6c20b0222 0x280413085ad1202) (w 0x205c2cb84d10dbe 0x2ac27186290fba 0x1b04246879d1626 0x1fe026879f00fe)))) (q (q (q (w 0x118c3cc81630f95 0x94c1da448d8156 0x21445db43b5891a 0x118c2ef848d8c3e) (w 0x13454289750f32 0x28bc2d144d18f3e 0x19fc2ef8629102e 0x1b0426886a10452)) (q (w 0x1e7c03f872b076a 0xe2422044d1809a 0xb2c01888c10f1a 0x1c54278837d0f32) (w 0x118c440879d0c5a 0xed436082530a1e 0x2a14129850b1086 0x1e7c02684d10e56))) (q (q (w 0x2a141be438980fe 0x2f1c46087bc876b 0x9245e543b5876a 0x676055819c89a3) (w 0x134647684d10e29 0x20d20cec19d0dbd 0x1a8406280c90a3a 0x8d412a818f0322)) (q (w 0x13c410585f5046e 0x1e8438a8af700a2 0xa0413a827d0ee2 0x16ac0e1832f04c2) (w 0x6743ce89db09a2 0x1cfc3b383b50d82 0x1cac3cf804d0cb6 0x3161c486df00fe))))))) (q (q (q (q (q (q (w 0x1e7c06281e90c29 0x2a0422240c5809a 0x1e645368714831f 0x142c283824908c6) (w 0x13a0cec3d913b6 0x257a197c7650e96 0x1cac36f819d0952 0x205c4048798833b)) (q (w 0x1c5410584e30c52 0x2ac0ce850f0492 0x6761ec86df0e56 0x3121dac0791495) (w 0x13403f8389033a 0x136c018404d8f3e 0x208c062c4e300ff 0xe2615085bf033b))) (q (q (w 0x187a026c04d0df5 0x5043b044d19746 0x124c57a41418cbe 0x168e04e8aac8a3b) (w 0x127a2d6c3cd0a01 0x6ec0bc449f837e 0x13439287988bd3 0x54c3b246158dbe)) (q (w 0x2dc232ac8990576 0x289c2e78015079a 0x1fcc22084430a02 0x173e271861f10a2) (w 0xc4c16b89bb069d 0x197e27287d08627 0x1f4230ac6150df5 0x18a4269881716ca)))) (q (q (q (w 0x20405584e3118a 0x1a8437d87990d4b 0x1343b3873f0cb6 0x1b8e0d186148dbf) (w 0x1b8c38a897309c5 0x36c02687670e7e 0x1b7c37d80ab0f32 0x1342bf879c8dbf)) (q (w 0xa5c12d81a48dc7 0x18540fc804d09ea 0x13427584fb08c6 0x2674271425b8e2a) (w 0x1e64379c0ab064e 0x1cfc12d80db0df6 0x96e02687150ece 0x13ac12d86e30f31))) (q (q (w 0x187c3f9804d0e2a 0x19fc0598abd018a 0x8b405582970dbe 0x96e37d86df0cfe) (w 0xae236fc0350ee1 0x7d440d46e38452 0x185412d872b04a2 0x18d441185de8deb)) (q (w 0x13437a87d30e1f 0x1bd630a87630df6 0x137c02684630cbd 0xc457c81a50f42) (w 0x96c39581f5048a 0x21fc3eb44df8c2a 0x22403e861f0fe6 0x2314467847b08d6))))) (q (q (q (q (w 0x82c26c84eb0fa2 0x1343b3873f0cb6 0x137c38a86f50d42 0x1a863cc86fb0f42) (w 0x28ba031c063034d 0xd4c30c46f5902e 0xcbc407830f0cfe 0x13340318765009e)) (q (w 0x14dc30a81f503da 0x18e350825b0e56 0x1a841d485b70cfd 0x114c3a9825b0e56) (w 0x278c20c406380c6 0xcbe29b863d03db 0x203c02784a3038d 0x14dc0fa8765065e))) (q (q (w 0x1a8430a825b0e56 0x63425f8070838f 0x19540a980290342 0x19fa0c6c53703ea) (w 0x24a43a9818d0752 0x1a8412d872b0c2a 0x71c023804900c6 0x114c01681868093)) (q (w 0x19fc1d4875300c7 0x7d40e38049045e 0x12612d872b0c2a 0x1e6423788530061) (w 0x1c5427580490f3a 0x26fa024c04d09be 0x2345b441879216 0x10c2046c60b0ae2)))) (q (q (q (w 0x686237818d82c6 0x23320e3c16310e5 0x36c049425b8c3e 0x1e644398b6c865f) (w 0x1cfc32d87df0e2a 0x1fcc31488170ece 0x185402688cd0c3e 0x1bec02486c11202)) (q (w 0x9141bc40498062 0x18a440b81c6809b 0xc1a0e3c61f0fe6 0xe9c02443079076) (w 0x1a040b688cc86f3 0x2ac05983790062 0x19e453e866a82db 0x223c1f780790d02))) (q (q (w 0x1a241df816d0d0e 0x19aa1bcc0ab0166 0x2a6c0eb823b049a 0x27a44bc82610366) (w 0x1f7440b88bf167a 0x1a0446686290532 0xc433b86450ce6 0x1a241bc86670092)) (q (w 0x2ac059816d0d0e 0xde65ab871c82db 0x5b602483a702d9 0x2ac05983a70ce1) (w 0x1ed2059c16d0092 0x1304285416d8342 0x1c3456b43bf960e 0x1ecc0d087a8897f)))))) (q (q (q (q (q (w 0x137e55d87868983 0xcd619a83390899 0x2ca19cc7ed12ed 0x22a2059c52f0a76) (w 0x138c30f885102c6 0x278c15445718156 0x14fc02442a9880a 0x5460a88048880b)) (q (w 0x12229cc5390091 0x14ec02445318a62 0xf861f080488a77 0x12229fc5410091) (w 0x53c02443e987d2 0x52e0a58048829f 0x1221f1c3e30091 0xd4402445358a6a))) (q (q (w 0xf961f2804886a3 0x1221f3c3e70091 0xd5402443df87be 0x103e207804886ab) (w 0x122205c40b0091 0x104c024440d881a 0x104620880488827 0x122216c42d0091)) (q (w 0xd6c024435986b2 0x10be217804886b7 0x1221afc35f0091 0xf4c024415782ae) (w 0xf561ea804887a7 0x1221ebc3d70091 0x51402444098812 0x50e0a18048828b)))) (q (q (q (w 0x12209fc13f0091 0x554024415982b2 0x10f621e804882ab 0x122219c4330091) (w 0x10e40244437886e 0x10d621a80488873 0x106a024c43b0091 0x107c1b0441b883e)) (q (w 0x10ee20f854886c3 0x150a2a0c41f0a8d 0x14f4059441f883e 0x150e1f0893e8167) (w 0xfe20d6c4d90359 0x54c10043f98452 0x50611581408403 0x20122a3c01b1519))) (q (q (w 0x13c40dc4549852e 0x16de14b8a168373 0xc3a2e7c46f0b9d 0x18561f2860b87aa) (w 0x142a30cc1570879 0x2c1c305463d87c2 0xf841c0460b8a16 0x196e1b480588cab)) (q (w 0xc233bc7710575 0xd642664335866a 0x10dc03684328cff 0x1a861e9830e80db) (w 0xf7c21946c187be 0x1c3635086fb86aa 0x138c30e87ed0669 0xd6417a433580fe))))) (q (q (q (q (w 0xd6c0ac804885eb 0xe36207838c8e2b 0xaf4161827f1025 0x17d2395c8610e33) (w 0xffc4e141418282 0x826025820887ff 0x82c388808b0d21 0x10f22fac2110432)) (q (w 0x21c34e472f86aa 0x9ca043caa50cce 0xcd44a04273866a 0x155619a85548e7f) (w 0x1122e8c3350ba1 0xcd447e4045866a 0x156619a85588e87 0x170a2ebc3350bad))) (q (q (w 0xcd42a945c3866a 0x1d2e19a88348aa7 0xd1a3a6c3351359 0xcd45374347866a) (w 0x1d5e19a8a768ea7 0xb323afc33510e5 0xcd456742cd866a 0x1d9e19a8ae68ec7)) (q (w 0x78a3b5c33515b5 0xcd42c341e3866a 0x1dbe19a8b408b0f 0x9c214cc3350531) (w 0xcd43f54271866a 0x158e19a85628eeb 0x2dd2276c33509d9 0xcd42d04777866a)))) (q (q (q (w 0x1e0619a8a9a8b43 0x18323c2c3350ff1 0xcd4533460d866a 0x1e4619a89648f1b) (w 0xec23ccc3350fad 0xcd44a943b1866a 0x1e7619a89908f37 0x25ca3cfc33513f1)) (q (w 0xcd419b47a1866a 0xc3619a830c866f 0xc523d1c33511c5 0xcd414f4315866a) (w 0x1eae19a8a12853f 0xfd2300c3350c01 0xcd428f43f5866a 0x173e19a85ce8a3f))) (q (q (w 0x1bca352c3350d49 0xcd40e346f3866a 0xc1e19a8306838f 0x1e7a0cec19d0c69) (w 0x2c142578315037e 0x187c31287f30ad6 0xc56150810108ee 0xeb408181db0e95)) (q (w 0x40e492829b053a 0x76e16b85c70ba1 0x10cc19ac40903d1 0xac3b888f08f5b) (w 0x27c1158157017e 0x168e02385a28f5f 0x1e6a3dec3d513f9 0x150c28547c594f2)))))))) (q (q (q (q (q (q (w 0x209c4d080308a87 0x136427184e50c3a 0x124624889a08f93 0x116c51447d589ca) (w 0x1dc10947d7863a 0x2ac3f7820d0c76 0x1f8e41b869c8fb3 0x8d408280730195)) (q (w 0x443bb845d0ba6 0x32e207852880e7 0x246a22ec4530cfd 0x12244fe45d38f9e) (w 0x1f3e1f287bc8cff 0xbe23f5c9890ec1 0x2c1c3de47f986b2 0x14c42a147bd8a16))) (q (q (w 0x1ef645e87bc8a87 0xd643fdc4090865 0xe744da83a70efe 0x1e24352869c900b) (w 0x1cec40283d507ae 0x1e0c3c383a70cae 0x5140ac804e900b 0x203e31884c89017)) (q (w 0x23da40ac4d91249 0x103c1c547c58f8a 0x1e7c131879c9037 0x187c3ee87f308ca) (w 0x1e7626d84e30c52 0xa4e14984130a51 0xb3a3cfc2651471 0xbac18942cf84ce)))) (q (q (q (w 0x11142598913001a 0x11cc0af81d50302 0x187c308859710a2 0x233c006c6230c52) (w 0x3600684e285d7 0x31e06380c90f31 0x3263b8815907f1 0xc2189c9a70061)) (q (w 0x17045a346338c66 0x20be102835c9053 0x20d60a284110091 0x10ca3dec4a90f79) (w 0xa6a41dc3fb0686 0x138c31487dd062a 0x15d403b84d6862b 0x82c05586570e76))) (q (q (w 0x210e00886f70e22 0x21b442181330ea5 0x231440b87df0022 0x18740e184eb01fe) (w 0x98c3ce86290fba 0x1f4c435831d0762 0x1cec271861f0fe6 0x1e1c37b820b0156)) (q (w 0x1cfa1d8c7110cae 0x1f4c07f83b11456 0x195c39d84eb10d6 0x1fcc3ee861d0386) (w 0x2ac27186290c3e 0x1bdc388820b0f0e 0x1cec28f87e28763 0x1b6c1d887890cae))))) (q (q (q (q (w 0x18a440b87df02d2 0x1bdc38880ab09c6 0x1cfc59587e28e7f 0x1f7c3ee81690db6) (w 0xec43c48629102e 0x1c4437b80ab09c6 0x1e0a1d8c7830f0e 0x1cfe32b873b0f02)) (q (w 0x1445798aa30d79 0x99c131878b0e7e 0x1bdc3fe8aa508ca 0x1bdc28f87828e7f) (w 0x1dba28fc73b0cae 0x147a3a9c49b0aa2 0x1cfc14d829d00b6 0x1bdc38880ab1106))) (q (q (w 0x147e37b80ab0b82 0x19fc266835313f9 0x1b6c0fc84a9100a 0x138c31488171306) (w 0x114c37b87110156 0x10c3f8878a8cff 0x1b6c0fc867f0cf6 0x138c31488171306)) (q (w 0x1bdc38887830156 0x13ac41b87888cff 0x1cec2ba807709ae 0x1c4410580ab0cae) (w 0x19fc4da869d0dee 0x1f7c4c180110db6 0x2314314861f102e 0x2ac35e878309c6)))) (q (q (q (w 0xec437b87110416 0x200c3c143b18a3e 0xec44668629102e 0xbda1d8c6f70e22) (w 0x114c17a451f86b2 0x1834008855085eb 0x1f7c3fe8a11035e 0x205c11a829b053a)) (q (w 0x187431481c30fba 0x78443641af8416 0x1fbc30685550cff 0xec4018473f8156) (w 0x77c01081808763 0x263423883468043 0x141a0c0c40107fa 0xf842e2434787c2))) (q (q (w 0x25e5a7809687fb 0x5600a80130431 0xbea200c53b0a0d 0x21b23cec45306b2) (w 0x11f428047e38242 0x20de1d38688900b 0x210e229802f1419 0xc1c106807d1189)) (q (w 0x138c30f87f310fe 0x11ac23780ab108f 0x1fcc3af484988f6 0x216e314861f102e) (w 0x2ac3a4866509c6 0x11bc235847b108e 0x1c9405587490cca 0xc64166854a908f)))))) (q (q (q (q (q (w 0x110428085ad00fa 0x13a442887f3118a 0x1f4430f84d309ce 0x5ac166c0ab09c6) (w 0x199442383310b5b 0x21860598540908f 0x10f2431c14b0879 0xd64431487386b2)) (q (w 0x93c536871e90c7 0x1ea41f886e90a16 0x22063828463090e 0xfc644083f10a0d) (w 0xfc61f880b30e09 0xaea440c53f0191 0x8a410188810a7e 0x51442a82ba9103))) (q (q (w 0x8a420283f90192 0x5160598b4c8193 0x223629f81570581 0x1a4a0f7c1ef15ed) (w 0x1df438d488f9262 0xb323bec6a70dca 0x72c2aa42cd9092 0xd6c024489983ae)) (q (w 0x1db4065489d82aa 0x14a2450c40f113a 0x93437248a38eda 0x22a63fe8a230e36) (w 0x1d6245cc19904b1 0xe5c1d087931142 0x22fe3d983a30d0a 0x22fa2b6c28b0ad9)))) (q (q (q (w 0x1daa45fc65b073e 0x236e3cf85511132 0x22fc32d839f13c1 0x1e4c20789448cb7) (w 0xe8c342839f072e 0x6b632d81ad0f66 0x205c3f98097066d 0x1dba04bc6290c3e)) (q (w 0x22bc24e80e101da 0x23444b38b4702ba 0x1f743a286610d8e 0xb32070c56f102e) (w 0x18a440b875f02d6 0x2eb2076c0ab09c6 0x1fcc07686a70de6 0x1c9427186e50c3e))) (q (q (w 0x2ac3a286610f4a 0x5540a1804e859b 0xb5e00a82d6866f 0x187430f87d91355) (w 0xf1416b80ab09c6 0x6b43b184fd0b8e 0x1d1416687a5074a 0x212428042d78cc2)) (q (w 0x1c6c0d186a70792 0x134c27586e50422 0x205c3f982d7107e 0x1e942ef86290c3e) (w 0xb363a28661059a 0x95c40f8a4b1301 0x15b42a042d78dca 0x1c6c28585051302))))) (q (q (q (q (w 0x15b61f786e504ae 0x15b43fe807905ad 0xb343d882970d4e 0x18a440b81ad0f0e) (w 0x1ecc3f886c685af 0x28bc14c88030d0a 0x72440b87450cc2 0x1f743d282d712f2)) (q (w 0x44438d456d8c52 0xb5c4f482610ada 0x1f7416687b10dca 0xe6c55542d78c52) (w 0x178c5e784430f26 0x9842ab86850b92 0x27a407080890102 0x1f740d687450cc2))) (q (q (w 0x288c0b4861f10a2 0x205c16b8809041a 0x1412070c7a50c52 0x1c6c07086a71722) (w 0x214416b81691306 0x1e1c314861f102e 0x1e9416687b1035a 0x2782070c0ab09c6)) (q (w 0x292c4c0834710f6 0x82c3ef87fd00f2 0x38405587450cc2 0x6b43c382cd0f62) (w 0x205c30e88270386 0x118c5db42d78c52 0xf8416b871b0612 0x1e1c16687b101c2)))) (q (q (w 0x21443d286e5035a 0xb5e05584e30c3e 0x143a2b6c3a90eb1 0x6644af456f87c2) (w 0x5a40db84e28b8f 0x3841f085c98156 0x1ec416b81ad0f0e 0x196e3d28463059a)) (q (w 0x1a6440b88a90f49 0xf8432d850f0156 0x1e1c16687b101c2 0x1e1c1f08a55035a) (w 0xb343d880e1035a 0x35b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,83418980732527781374738439),(2,8117522257818525302825),(6,35667481097708563572564009),(10,169329421623301),(16,10920981420936351850501),(17,10920927381589449711621),(18,9740205143287027277828),(19,837725059920863261),(24,102),(33,116556755902488),(34,1751925545827958790),(36,1153043564357484640),(38,9445602263284059578521),(39,11678236816),(44,116556756066369),(49,1085478022927425681),(51,995364242830393397),(52,1044950024864473233),(53,12819243169),(54,1153043565162668128),(57,1924905700797557618061887983740116983552853263527559995398),(63,119),(67,954848893110493205),(70,983017481616946023962196983814),(74,53199119357137852752724021),(75,113945870567539482871308294),(77,1252047977422446610),(80,7121294493948409356441),(81,9408803352378351247512),(83,1148550411030372542),(85,974901),(89,141304224686133),(90,869291496448467097),(91,104464410419349),(92,900814489178906668),(94,8762597706001829352324231035011134),(98,376),(99,262466260354309242285340016644),(100,1139516821214666848),(101,1153061706769350752),(102,4612172462718655569965),(112,1080925489730166837),(114,85838345315541998721253396),(118,940872212515291535689791021062),(119,1896084170183843876),(120,9445602263834016612505),(121,4482927558662444386088048768786577),(127,96725650673923516201844767),(129,285875567684741415310731710263201156706153295587385350),(131,14362935381),(132,14020912673430140526628),(134,508962286787248173),(135,828749752879448200),(136,139100973129901),(137,64875145895956),(141,132503500562568),(155,1441214009675620369),(156,3173137234747667398660),(159,88521357631584),(160,1153054008711544985),(161,88521357598816),(162,1139543209426657333),(165,88521223381088),(167,88521223315552),(168,106113677893728),(170,88520954880096),(171,106113677860960),(172,106113677795424),(176,62871559102898838361587865),(178,1603336998385688581),(182,76776087272057784441937961),(184,161631296618535),(185,77380144857950869198864553),(190,10920927384338228887560),(191,1697919188704075821),(192,4103509998749526120755143230250195249145184262),(194,1085478023464296606),(195,37782916814591226429079572),(197,117661972889684),(198,563009333827641385),(199,13135072689504459202596),(201,8892235968219786322073),(202,14094388902452215595102),(203,742854090684827965437199548428),(206,381),(207,102816686661782),(208,563012082606710825),(209,12550774941),(212,38387564200851424833544228),(213,486445391383273517),(214,131948912058421),(215,7646770497895939762241768792465414),(216,208915598630997),(219,113949376025397332955013156),(220,115464000900497403604779055),(225,3383611),(227,933444572279579254040194949126),(237,262470492258837264976979705860),(241,158471136067117589551607054342),(244,139102852391113),(246,9445881516149851037840),(247,869292046204280985),(248,132503030800542),(249,4259869748676089639589028280855962115845038086),(255,15906545869),(256,7674714822310257369228),(260,1080961228892078239),(267,11363577193310118625316),(269,32946327961800135745257476),(272,94568201232428),(274,1157531218985951385),(301,3407975),(303,4686036000205548462125),(311,14093884494344469569567),(312,19345137664821423367127046),(313,38083487868848175575072774),(315,106115691405456),(324,1711436585461522509),(329,140754602418272),(330,2580789),(332,933445176594915115363383812102),(335,8782521062515531727418118790938648),(340,1148550409084166301),(341,77378373754336014710939805),(346,207266465685596),(355,1612353545167495235),(356,9445602264932790042777),(359,572019279445581869),(360,1603336997580480517),(362,13422592085),(363,1080925487582584876),(367,7379400247656378327068),(368,179226167279687),(369,1638599),(370,1753287),(373,38387564191841479215652905),(375,3959857172),(376,68725651185684),(378,8892235975917911220320),(382,7010330263142041124950),(384,13423386765),(385,1333157856262234119),(387,152464613262181271276534353499174926958598),(388,1139540462862295213),(390,63144577091458478169275069904367697924),(391,1786060),(393,1720444884227702843),(394,2535593388460983907129252750139398),(397,1144000625471078444),(399,130567973429475023482552332),(401,14429184071),(403,68725181472821),(405,1085497816955330684),(407,10201767965),(408,7248584740),(409,237708969987889299084955287558),(410,9335056922225732558944),(411,95668317397088),(412,2941046),(413,139103053717532),(414,121510330073116),(415,563012079385419817),(416,1148557007496159389),(419,1153060608667197536),(423,12396644407632368042000),(424,114912724066400),(426,132505178579040),(428,132505178546272),(429,114912455172192),(430,77380624486803734560841873),(431,132505178087520),(432,1080978823225868385),(434,4612235513113438691369),(435,9445602261634255159440),(437,119859385426093),(439,20771662180297450013049727533095092245),(444,1134993426082119724),(445,66801010733993954571919496),(452,4362469408),(454,1148536115768270944),(472,1153038065322328129),(474,139102919499797),(479,9445877019147159175294),(489,121510733455456),(490,139103053766752),(491,121510732996704),(495,121510330736736),(496,139103053717600),(497,121510330343520),(498,139103053652064),(499,121509793472608),(500,139103053258848),(504,1144053409747542142),(505,34894767854672817308930610306929878352900552933406),(506,8782521062515716226389001617244184),(507,14362542165),(508,1153027620096778400),(510,13135221308291692625956),(511,115457101795693092269727831),(512,1139543212715376736),(513,4259615216634763967252362663348849758540267526),(514,141304224292960),(515,1387155418031357981),(516,122610245099616),(517,140202699612256),(518,122610244640864),(519,140202699579488),(520,122609976205408),(521,140202699120736),(524,9445881501854723326096),(525,1144036915529629793),(526,1144036915530088606),(527,1157564759124344929),(531,95667780509840),(533,92362533871653),(534,122610378874976),(535,122609573568608),(536,563009333827641380),(537,1153043565163184224),(538,999920077515260000),(539,1153043565162791008),(540,9445732885816805687392),(541,1157563658807017569),(542,1153042464845856864),(548,131957435891899),(549,13134568224770857803817),(558,77380144848939819975647328),(559,869298094726135952),(560,195720318328899),(562,1441187618846138397),(582,1697978020092805221),(584,4686022498755535495230),(588,9298154421375527026716),(589,14093884496543895527471),(590,119997251088368065889673222),(591,13503584177088541573183),(592,1697919189308506160),(594,117660630319168),(595,17047609518),(607,9372085520008555503742),(608,9372026922632642732073),(609,139102852063389),(610,1153061709319487676),(613,15495773989153834278957),(616,1697916439924940841),(618,9408979020803512574109),(619,1878068122742308914),(623,8855392024066247000113),(624,14093884494344268292155),(630,314473947251642101741538902022),(631,1144053408405823614),(639,309515538777341526818572050452),(641,1022646071533597714081020026916),(642,1139540462392533149),(649,1139540462392533165),(654,1891643242719313968),(655,8892235975917910949984),(664,141304359002208),(666,141304358903904),(668,141304358510688),(669,141304224686176),(671,141303418986592),(672,1157564758318645345),(673,9408978991658132209692),(675,2435177405305369804804),(676,58337054131051667529572405),(677,25390246441303524050518020),(678,1769950938648330244),(679,208922041376893),(680,1787965337157812228),(681,262472305979671137239836409884),(682,1783450743219552262),(683,1842008532686258180),(684,1841997538375368710),(685,229255422976036),(686,3449141),(687,3481897),(688,3547417),(689,6491133682618564365657779818700806),(691,3252489),(692,3350797),(693,3481969),(694,131954818023449),(695,1139540462392541280),(696,9445872497398072647721),(697,17114300603),(698,207993874909093293629307404292),(699,3252501),(700,3350805),(701,9445818439364976771232),(702,16020111928430140967780360),(703,1711436586065731685),(704,10293688548984243838994),(705,8523849836),(706,3547421),(707,237698391407338813264566026246),(708,1697925784700149813),(709,756690502862282780),(711,3252519),(712,3350823),(714,1139531116543377477),(715,3547433),(716,1703885830812074789711195846787076),(717,1441221704109383721),(718,3481901),(719,14228324449),(720,277313379838514095941922979846),(721,7379526384184972271769),(723,563017031550378085),(724,3350833),(726,37782916814569784878538758),(727,4612172462718655569956),(729,1148557006153941176),(730,120960574529689),(731,72844901854204564517593141),(732,69827377897573),(736,2629750),(737,1769972933713297474),(738,1603402427917967396),(739,131957301927981),(740,8117526718533238956077),(743,37783285803520845226197021),(744,1783483732595408962),(745,563014831117393949),(746,1080956277935153192),(747,1837526928123854914),(748,986394433884217503),(751,3080245),(753,118210252054681),(754,131951596798037),(755,14647012061241271173124),(756,89462835157434469720555528),(757,3514721),(758,37783101282031964330000416),(759,562166743273858388715174512609646518255620),(760,9334975842586549657757),(761,13577312604388260913200),(762,11364149214791137140772),(764,118210453528729),(765,64987105284037425824145511),(766,72845197015620544632070284),(768,419246486577307446105311256853306878853126),(770,1441205211434975257),(773,140754468438112),(774,14610114065644726198278),(777,109961364119576),(778,16980353120),(779,1603350194404761636),(780,9445723872019474489440),(781,14362935448),(784,66498742336049359281422377),(785,1896077572308312105),(789,139651399745662),(790,1139516821147590809),(792,132503030833310),(793,572019281861386281),(797,1860053724232826930),(798,1153060607123488864),(799,9445602263284059545757),(810,139102516314208),(815,69827377938540),(827,9445602263833815416976),(828,55528894341140),(831,531486882799026193),(844,3539062),(845,13422469172),(848,121510330728544),(850,37782658402526765449945094),(860,102807827218460),(861,9335038892430503157900),(864,14832803936),(866,66498778923260289801887780),(875,1139532216391082036),(876,56826376431345803499569292),(879,869299743054078093),(881,7121298999746992873632),(889,37782658537641903110135836),(890,1950091077801451545),(893,9445818455309573267552),(900,14227873844),(902,9445818455310110204000),(903,3121205),(906,9445732875370438467680),(908,9445602263833815392416),(914,68726255165485),(917,9445602263833815392413),(919,9445818454209524400224),(924,38388006967746293205049384),(927,153824412690510952114422457537849150554118),(929,1765436344710070278),(933,262470491963644309505084358662),(934,14610393299268996825094),(937,519972560624336064954789577156713108258820),(939,119697676230361338300080194),(944,132504104607902),(945,119697676230361337964535874),(946,140200686117008),(947,63140905975318706502330627941512380422),(948,140200551866512),(949,980545228758551464768329465862),(950,17114325136),(951,14610114065644726231046),(952,12953575568),(953,77378373745328265700417696),(954,1072094459851175063384188231686),(955,2271899778577406276412820123099173),(956,869297544030847129),(957,484613267821985457193702311154799597518854),(958,72542670417288912957702172),(960,6247232241761881723086555094056966),(962,6490608786370463900501393728012294),(966,2576128490155725788161253572739078),(968,8782563163357863997766467527614470),(972,32039854976030797620887556),(973,21104029996759812081859804496444760070),(974,8892235974816587382880),(975,1441205211435065375),(976,7646777936115420112298391967596569),(977,63140865363456567636623088149843804166),(981,980545229865572285270007611398),(982,633901772789741109507687784544),(983,968384433756512352),(987,1441214007528112173),(988,1153060607123620028),(989,14362542177),(990,9335137985368079204436),(991,1711436585864273949),(992,9445881516147971702928),(993,102815948415129),(994,517282369415833396300641252732358625533958),(995,3416373),(996,69827377897534),(997,64878434623524),(998,1603343596529295405),(999,1139532215987470420),(1000,68727664984172),(1001,208915598770235),(1002,4686036009554417606718),(1003,277332120513260106701752254508),(1004,8377618183791122047808766073937926),(1005,9445872493555621511226),(1006,3547457),(1007,169328750534692),(1008,3481957),(1009,88518605414448),(1010,169881795076132),(1011,783719254499467401),(1012,11364338332983225557012),(1013,1085473625820504217),(1014,3383655),(1015,119989614136321549866778630),(1016,140199545086105),(1017,3416445),(1018,38387564200851425974460461),(1019,119997251088368066158075910),(1020,8892375589155761094752),(1021,9445723878068265287776),(1022,169328750534676),(1023,4686036000204541804589),(1024,1387164214124494889),(1025,1387164214527172649),(1026,1711436584656273453),(1027,828757450534666376),(1028,1387164214124494893),(1029,106114550341728),(1030,1387137825644060713),(1031,77380144857966262831390878),(1032,508962287189925933),(1033,106114751766686),(1034,1720444885033271358),(1035,3547445),(1036,3501383071577974980467292127556326289148264452),(1037,140202162569312),(1038,4685981958109330366512),(1039,1139540462392541341),(1040,1603350193598996521),(1041,3449209),(1042,1507391),(1043,3383679),(1044,531460493177856032),(1045,4612235519711716933680),(1046,9445872482560236691616),(1047,9445877012549283946641),(1048,1153060607123488925),(1049,207265190420548),(1050,9445701354021337686112),(1051,139648178307169),(1052,77380144857964063808299177),(1053,1153042457329131601),(1054,6198831172425498492968),(1055,14020912673430744506413),(1056,725163659357847616),(1057,1085478022927425689),(1058,3449189),(1059,9371513511723756068893),(1060,2535571101912835170095422731689990),(1061,3219755),(1062,4685765761137155276832),(1063,797230050293841964),(1064,3416421),(1065,68727664902247),(1066,106114751733918),(1067,12953567401),(1068,9445872493555554295920),(1069,933444572279579254039859404806),(1070,102816686530710),(1071,8117526741073227325476),(1072,9482770507293168246837),(1073,77380144776882224662519904),(1074,11342651542),(1075,572025878931218477),(1076,12953313433),(1077,208915598639163),(1078,64875548508192),(1079,1711437685778587693),(1080,127554691473544),(1081,9445818454209255964768),(1082,64877964591140),(1083,9445872506201682804776),(1084,140199075192969),(1086,8892375593002575192173),(1087,208915598630941),(1088,1085473625686220896),(1089,2531446),(1090,117661971939353),(1091,106115422945430),(1092,869297544232149145),(1093,210565000568940),(1094,72844901930778955745534048),(1095,1135012663508934684),(1096,1153060607123529885),(1097,860288695642955912),(1098,140200350539951),(1099,1153060607593242781),(1100,14610114067294798987270),(1101,139104396091610),(1102,9445732875367754113120),(1103,139102516387993),(1104,9445881501855260024928),(1105,140754602934416),(1106,1139531666635063469),(1107,120409141239965),(1109,12617998511),(1110,94569274712101),(1111,1387137825308483604),(1112,140204712902849),(1113,486444288650395689),(1114,12550865071),(1115,208915598639155),(1116,864795044787486765),(1117,77380661380308926557708457),(1118,9482765981148183789652),(1120,14429790361),(1121,11806425167262682259485),(1122,3557179412),(1123,1697924137647489074),(1124,208915733127276),(1125,1753207),(1126,3080295),(1127,3080319),(1129,117660629598233),(1130,1153060607123366045),(1131,25234210844),(1132,1139532212229275676),(1133,6490611253485830265544532700479492),(1134,119860458913820),(1135,139103053758677),(1138,1387155418031357977),(1139,1139531116543770772),(1141,14429913241),(1142,1387141124380270633),(1144,118210252177561),(1145,8620657979698414902769169346240553),(1146,14430027929),(1147,1441187619047448601),(1148,140754468831445),(1149,14966800539),(1153,4612194984565083340848),(1154,4612235519711582486576),(1155,93096659763450305191444521),(1156,209464213676068),(1158,1228863),(1160,1139532766214004890),(1162,9335119975916029411356),(1163,10920927384338698674184),(1164,1153060607526346952),(1165,1711436584387567645),(1166,9371900821838244323349),(1167,3407999),(1168,1139532216055365696),(1169,66497856833785376866992273),(1170,14093884498194169839678),(1171,881506403376827796856758509604),(1173,77380144830936419401334960),(1174,9335115467919967354944),(1175,58337681405925716353351833),(1177,17114341545),(1178,131949784834093),(1179,774702702348509208),(1182,138552827412505),(1186,14899929241),(1187,15385039467770274029609),(1188,1603350193598996516),(1189,196820501061639),(1190,1153061707037991102),(1194,111225344823623436009480237),(1195,13577312604387119833129),(1196,828754700681265192),(1197,14832099453),(1198,13134536690778379681813),(1200,208915733127260),(1201,1603340847750160425),(1203,1441187619047579689),(1204,17114292374),(1206,563012082606710820),(1207,1860056470595788853),(1208,103914654597269),(1210,1139540462392418461),(1214,69827377856604),(1215,131952670539813),(1216,1139541012483276844),(1217,1387164214527172653),(1218,1085478023464353961),(1219,756688303839027224),(1221,7416419872882147139732),(1223,1148557009375428796),(1225,12752068761),(1226,50780492806005723402395672),(1227,1139543211641413805),(1228,105563317510208),(1229,113945944534679554886213694),(1233,756636626188566556),(1234,195726291017764),(1236,14631403572),(1239,4685765761137155244052),(1240,10920688686960572899353),(1241,119860459208768),(1242,14228717593),(1244,11806488200064876650521),(1246,38387896287284599861002288),(1248,1711436585059000412),(1249,14093884496544566927454),(1252,14093884491596093202491),(1253,64875548622880),(1254,119860459012136),(1255,14093884494345543311407),(1256,762647535842285814455130685465),(1257,14462679751585358856222),(1258,1157564200911765568),(1259,1441187618846269481),(1260,1441187618846138393),(1262,911213333594110427042786172969),(1263,3080446),(1265,140203907358895),(1266,1387155418031357957),(1267,864785694038827049),(1268,1441205211435089949),(1269,11585104751532957933594),(1270,9335119974268372779052),(1271,72540235212877955829497896),(1272,1391671665263812649),(1273,1603340847750225961),(1274,1139541012482785324),(1275,1139541005369638956),(1277,138553096503420),(1278,119860996178004),(1279,138552693424252),(1280,1441214007528112169),(1282,563017030408970281),(1283,14094316844858177667134),(1284,531471488830963737),(1285,46732801245209),(1287,1153060607123480749),(1288,169328347652115),(1290,77378373727307819138678941),(1292,983017482207241834319828893702),(1293,684579032150540312),(1294,1157494380983779424),(1295,1441187617638129681),(1297,1387164214124453908),(1298,1711436583582261277),(1299,1711436585461456925),(1301,15385134061505733156914),(1302,12953542825),(1303,1387141124380139545),(1306,120960574914760),(1309,1603336997244936233),(1310,77378373745326615426211985),(1311,1153060607526346940),(1312,13577312605488040910893),(1314,106389051217826614904102941),(1315,1603411766250217513),(1316,120960573808661),(1317,139102919499924),(1319,905319193217540233),(1321,13135072689507143614565),(1323,1441214007527940128),(1324,14430044313),(1325,1612358493171146822),(1326,15237582629114894729310),(1328,208915598811243),(1329,1711436584387780667),(1330,120960574455877),(1332,10920927384338698674214),(1333,1139543212715376833),(1336,119997251088368065554096134),(1337,14899929288),(1338,1441205211434917905),(1340,208915598762085),(1341,208915598680155),(1343,229255422976068),(1346,16980353237),(1347,208915598762029),(1348,1878069770868596777),(1349,1697925785773776937),(1352,11363649242107258019859),(1353,12953518224),(1354,76473450488727500792217756),(1355,752701397534941437366261555216),(1356,93096659763450305191419924),(1358,1612353544697290799),(1360,1711437685778554909),(1361,140199075192976),(1362,954846687443263509),(1363,990909022788296740),(1367,761196308627398792),(1369,1612358493171146790),(1370,1153060608667246805),(1371,68727396466780),(1372,1153060608666984621),(1374,17114292408),(1376,12953542840),(1379,4169419053361137033236),(1380,563014832191479900),(1382,3375157),(1384,9445872506201146097821),(1385,1612398076529352756),(1386,7121298999746791473305),(1388,1144036915731415198),(1391,119860459044908),(1392,999920078253678749),(1393,140199343759513),(1397,1711436584656314445),(1398,175934678769696),(1401,1441187617638162449),(1403,106114550341785),(1404,140200686092475),(1406,4686036006804833083421),(1407,9335119975919049900076),(1408,14362091572),(1409,1878069770264682516),(1411,140754468577468),(1412,15385579921718139854884),(1413,117111747322013),(1416,1441221704109482016),(1418,1080956273908154417),(1419,12953551035),(1420,109964384665773),(1421,9445872508950931677341),(1422,1148557009375559900),(1423,59380540940324),(1424,15237978948631150862439),(1425,12617998399),(1426,2629685),(1427,8154415749262129758261),(1428,1148557006153941145),(1429,1441214007527841809),(1431,9298028311789867204636),(1432,16980123835),(1433,10920693193859070722056),(1434,1153060608667033787),(1436,102265050841141),(1437,69827377799213),(1438,1441221706257014815),(1441,4685981958109330366509),(1442,102258474131485),(1443,1441187617906696224),(1444,1139543212782469172),(1445,117659019255848),(1446,1153060609002528941),(1447,169330495365139),(1452,120960574521496),(1454,911225422852347120575190532112),(1455,105015911235728),(1457,1697925785169862676),(1461,1139531665762648237),(1465,7822338324943477121108),(1469,13208400242012120932399),(1470,9445872496304399974500),(1471,14361993268),(1473,842268248274862104),(1476,4686036006804967432240),(1478,999909078707388488),(1479,138552827412565),(1480,195728975372324),(1488,131957301805101),(1491,1153060608935428268),(1492,218256145448999),(1493,14020088513049668526157),(1497,119997251088368065889640454),(1498,4685765761137155219481),(1503,851283137400242204),(1505,14228054100),(1506,111225861386503995819302957),(1507,119861063262405),(1508,120960910532809),(1509,140754468643004),(1510,109961364021272),(1511,1603336997244936237),(1513,138551887888469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2292858 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c05a802906cd 0x9c34842cd845a 0xa43b8899286cf 0x89611682250306) (w 0xb3205ac1ef0169 0x2d41fc822d0142 0x55c06040a1844a 0x7be079843c816b)) (q (w 0x2b1a112c41d0869 0xd7c22a42cd8416 0x1f7c0f987fc8cb7 0x21ee10582670ebf) (w 0x194c36a81450e16 0x1d410d48a98e6e 0x19e44048bcf0886 0x2144314881702d2))) (q (q (w 0x202626d84e30c3e 0x1fc4385887b0eb9 0x1f0c0e18827102e 0x1b5430e862903f2) (w 0x194c26d872509c6 0x21ee05087230e6e 0x21d41b480131011 0x5a426d80430cf2)) (q (w 0x1fc41028aa29013 0x205c454875a917f 0x21ec40481c3104e 0x1d74271861d0c52) (w 0x2943aa86f1117e 0x194c050872309b6 0x11a4276840290f7 0x21b4257831700ba)))) (q (q (q (w 0x764134826b0962 0x1f0c36a84038f6e 0x1f742b589c90e16 0x18743148625104e) (w 0x1cdc32984db119e 0x1c8c4608751092e 0x136c20144ed8142 0x1f7430e8827092e)) (q (w 0x233c312856b0c52 0x21ec27687588807 0x194e22a818889db 0x1d7443c887b045a) (w 0x99c4f544ed89da 0x67c5af487b89e2 0xa403c87fd0e26 0xa7409080bf0176))) (q (q (w 0x2fe116821d04c2 0x1ff20cfc22d1169 0x70c588887b01ba 0x18a440b87dd0c3a) (w 0x3040cf87e681bb 0x59c3a9419f845a 0x84c10c84d3041a 0x67e090819f00f2)) (q (w 0x72c13587810f1d 0x67c436829d03ae 0x1cf432c87c30dba 0x205c3ee861d104e) (w 0x138c06e87130c52 0x1f7405f809d0156 0x2ac2718629102e 0x28439480310f2e))))) (q (q (q (q (w 0x6e43c240bf8df2 0x209c3ee82990a36 0x136430e86290386 0x67e105826709e2) (w 0x110c3ca84630a09 0x68c36e81690e4a 0x187c0cf88510e26 0x136439e865909c6)) (q (w 0x1e5c05280430df2 0x2fc34f80a10e52 0x6e657180bf8f1e 0x1b743c988110df1) (w 0x2fc55e87130372 0x21e408d878f045a 0x230405fc0bf045a 0x2fe2f180be8373))) (q (q (w 0xbe214cc3990371 0x1a6014822d00d2 0x27ba17cc02f0ff1 0x5d41cd86f108a6) (w 0x141432a87028a0b 0x554551870510e2 0x1bf40dc822d0182 0xe6c37841558532)) (q (w 0x178e0dc802f0a0b 0x224c4c9415582aa 0x8b4432809d009e 0x1a428247538bc6) (w 0x6e41c382e50ea6 0x14161ad865a80d3 0x10d418585210839 0x1c407981ef0076)))) (q (q (q (w 0x18445e287048077 0x10d421e88450a42 0xbdc165837b0882 0x814380845508e6) (w 0x1bf417286cd0076 0xc4034821f0a0a 0x27405788070ea6 0x55404885e310ca)) (q (w 0xa640dc8387045a 0x1a61cb81b88077 0x147a01dc03b0dee 0x2be22384570596) (w 0xee2079c45305f1 0xca41be4115822a 0xaec0a8825c82ab 0xa9441741ef8582))) (q (q (w 0x202c16042058ee2 0xcfc33642a58a7e 0x8ac335868705f3 0xdee1ec837c8653) (w 0x1b820bbc177095d 0xc222ac6e70342 0x1ebc36a4457892e 0xe5c1d0866b0dba)) (q (w 0x147e13389ca8a0b 0x10ca290c3eb15bd 0x2bfc28445e386b2 0x1b7232dc52f131e) (w 0x103c53947538736 0x1f9e1d4866a8f0b 0x138c31486f50f41 0x1b3c37080ab0da6)))))) (q (q (q (q (q (w 0x1bd636686e7074e 0xe043fcc0791189 0x1b34367882f8416 0x1bd637a83a707c2) (w 0x14c431e889f04b1 0x36c0cf84e284b3 0x1b3c05586d30c96 0x138a432c6cd0da2)) (q (w 0x1ba4432868d01ba 0x1b3c36880ab04b2 0x1e0212cc6cd0cd6 0xa6412c486584c6) (w 0x96635686f50cd6 0x11bc08781850dc9 0xbc46287d100f2 0x8b4366820b0156))) (q (q (w 0x3ca438c6cf09d6 0x21c436a487985ca 0x1b9c37081b90736 0x1ab437a866b04b2) (w 0x1b6c034822084b3 0x6e212cc6ad04b2 0x21c635686f58736 0x1ab41168abd04b1)) (q (w 0x83400a821a9127 0x86e10884470886 0x1741348ba90e99 0x724436829b0962) (w 0x1b9455984970306 0x1f742b5818908a6 0x187431486250fda 0x192c44986e909c6)))) (q (q (q (w 0x8b436886cd0156 0x1ab443886d5005e 0x28442a3405d8062 0x6f60de817090e3) (w 0x224e5e383df06f9 0xea436a83a715be 0x17411086db0cd6 0x11340de84509153)) (q (w 0x172c2c682e1037b 0x1fb440b8a110a9a 0x21d430e862902d6 0xea41ce80ab09c6) (w 0x1a3435286e68b97 0x1b4c32583e307c2 0x2b845ac46a5874e 0x1b7435288a90812))) (q (q (w 0x96436683a7073a 0x17411086db0cd6 0x6d414d405d8dc2 0xea410d41b5837e) (w 0x58c32583a30443 0x18a440b861f10a2 0x1b3402e80ab09c6 0x2c74473852084b3)) (q (w 0x71c2b186e70dd2 0x118c10680790aea 0x84410c82cb002a 0x192c36d8a3b0886) (w 0x21443ee81630da6 0x138c31488170c3e 0x148637286d10156 0xb9c29080b9088d))))) (q (q (q (q (w 0x138c30f885102c6 0x964366805d0156 0x28ec1ba82188173 0x205c30f885102c6) (w 0x17405584e30c52 0x192c05c821b0d9a 0x205c30f885102c6 0x17405584e30c52)) (q (w 0x1d3413940b98d9a 0x40402a85e70376 0x295c1088a01002a 0x279c48b8a691476) (w 0x165c42888030172 0x18a430f87dd102e 0x1b4c325816309c6 0x17436886cd0156))) (q (q (w 0xfac28340558dc2 0x2e64c08adf00bb 0x1ab436a82290309 0x118c36e88b30736) (w 0x2e455a8415082e 0x924367820b0dc2 0x14dc25488b10cb6 0xe6436e40b980aa)) (q (w 0x14dc294840b082a 0xc1a080c0550502 0x1dc3ef886b075e 0x11ac31d88170fe6) (w 0x1f4430e86290c3e 0x1b4c32584e3118a 0x1de275820b0156 0x21cc36e839b0da9)))) (q (q (q (w 0xaa403b86ce84b3 0x1de18886e70952 0x32c40583df04b1 0x28435642598a6e) (w 0x1a341d3866b038e 0x192c4f1807704b2 0x2e437382810da6 0x1b8402a80ab09c6)) (q (w 0x1de36d810115be 0x21fc24e8a610ba1 0x40612385728173 0x1f7a12cc93300a9) (w 0x138c3148817115a 0x2c1a154c2590156 0x156a1bac5330492 0x404346441588de))) (q (q (w 0x1b4c32586ad0172 0x1fcc31488170622 0x2ac37284e30c3e 0x1b3c1ba86e700ee) (w 0x1b3c51680550552 0x2ad2080c0550552 0x2b7c22a8533091e 0xaa635686e500aa)) (q (w 0xc4629982490989 0x1b6a05cca270171 0x1de08080770552 0x1da080c85700a9) (w 0x101431e407784b2 0xaa602f81e284b3 0xdd602a85f90fcd 0x14fc0a883e310e5))))))) (q (q (q (q (q (q (w 0x192c173821a882f 0x1b541ba875288ab 0x1b8430f885108aa 0x205c45687df0d9e) (w 0xdd605584e30c52 0xdd222ac53f08b9 0x214410d41018202 0xdd6314861f102e)) (q (w 0x1d7a262c3e116b1 0x82c05586d30c96 0x205c30e88270386 0x98413a86cf0c52) (w 0x40427186e900aa 0x18ba03bc0ab00ee 0x1b32080c57f1642 0xe7c282407780ee))) (q (q (w 0x15603b80550746 0x1bc44e8ad90879 0xb0c140827f0ee2 0x1de0ab87af057a) (w 0x10d2282c3590091 0xaa4256452187f6 0x13a42e842a9895e 0x1014286455b89ce)) (q (w 0x18ee24688cc8ac7 0x103c065889d0ed1 0x48c3a5464b8a6a 0x138c23788328cb7) (w 0x1f6451585d08cd7 0x205c3f9821112c2 0x18a430f846b08f6 0x2b3427288cf0cbe)))) (q (q (q (w 0x32c38a87648d1b 0x123c40f46a5881e 0x554418853b091f 0x5561d2881f07de) (w 0x95444f83a90ce1 0x1f1c48f415582aa 0x9541d280c88d5b 0xe9420246cd8e4e)) (q (w 0xfa423185f28d9f 0x23b43888897166a 0x18a431288170ad6 0x2ac27181d50d9e) (w 0x1e1c1d287bc8be7 0x1af437b82550be6 0x1540aa87270d9a 0x1f34428825a82ab))) (q (q (w 0xc437b878304b7 0x167a366c0550be7 0x1e1c12a853d0282 0xfa40a888728d9f) (w 0x1b343c3853d0d9e 0x1b3639381550e9e 0x14f424746cf9616 0x123a368c6cf0d9a)) (q (w 0x1bb405986cd0d9e 0x123e36688310da2 0x205c4c18b170e15 0x1d7426c84e30c52) (w 0x1c8c3aa86f10682 0x1b340aa8055091e 0x1bb4417870682ab 0xfbc0aa824f04aa))))) (q (q (q (q (w 0x11cc2e441558d9a 0x13c40638236891f 0x5c60dd81708b93 0x1afa366c1bf16f5) (w 0x288a367c1b911ea 0x28bc5a246d18102 0x94c1d380c88da7 0x18a440b898300aa)) (q (w 0x1a3c050866711ae 0x208c46b46d58d46 0x1aa4275857f0c6a 0x15236ac6a30daa) (w 0x43402a46db84a6 0x236428546dd84a6 0x11cc55c80548dc3 0x15a42eb46e588c6))) (q (q (w 0xf2452240338066 0x1b9e20988548ad3 0x20ea374c3430879 0x13e425685170776) (w 0x139431a86110c82 0x1906122805489f3 0x15238ac06d1145 0x20b402a475383fa)) (q (w 0x1ef613089248ecb 0x1ae23f3c24904b1 0x193437e886f0f8a 0x1fcc31487dd0dde) (w 0x1ae638180c50c3e 0x1f161e983df1351 0x124c2e189d30a2d 0x209c3f984c710fe)))) (q (q (q (w 0x187430f81c904d6 0x272c231846b08f6 0x114c42984e310da 0x173c38083590062) (w 0xe741d386ef0256 0x139426c83a90de2 0x2cec02a45cf8e06 0x1bf42e7868f0346)) (q (w 0x1ae638186b90d5e 0xd6e0a7835b0869 0x14aa296c7690a59 0x15fc380876d0a6a) (w 0xd6c29686eb09d6 0x1fb43f9844d0926 0x1bf4271861d0c3e 0xe2c16e870307c6))) (q (q (w 0x1bc45ac84db081e 0xe9c05286ff0f8a 0x1bdc1ce86f90752 0x11ac3cd452d8746) (w 0x173c35789cb0cbe 0x1bbc326812b0dfa 0x14b438284d90e06 0x99c35c86ea8b9f)) (q (w 0x1fcc2cd84fd0206 0x11ac23d88270fba 0x197c30e86290c3e 0x1bbc32686af018a) (w 0x14b438284e509b2 0x652081c6fd0e06 0x114c2a984c7075a 0x1c0427e835903f2)))))) (q (q (q (q (q (w 0x118c235847b08de 0x40c59d80550cbe 0x187441384e50dde 0x1bf4271861f0fe6) (w 0xe8c1d486f10b9e 0x14b438284d9074e 0x139408041038e06 0x113419185168203)) (q (w 0x31430e87ed104e 0x160c23184c90926 0x14fc1ac88350ec2 0xe9c01881010e02) (w 0xe7437c83a90de2 0x139426c81030dda 0x1a92080c6fd0e06 0x40438281958a72))) (q (q (w 0x1be41d381030dda 0x4061d486f1073a 0x14c41c582ed0865 0xc8e1f0837d081e) (w 0x1eb219ac3350715 0xf8437c837d05da 0x14b61ac87ac85db 0x1bc408082ed0669)) (q (w 0x1be41d186f70752 0xcd2176c3a7073a 0x233c30e87ed15a6 0x1c14176853b0e02) (w 0x1bdc37881010646 0xe741d183a90df2 0xcdc0244101874e 0xd6429a843285db)))) (q (q (q (w 0x14860908520866b 0x173e4fd83e911b9 0x12662e783e50931 0x173e33e83a30efd) (w 0x18d40cb8a870f45 0x8642d8855d0b3a 0x5c0018009000e 0xc1d280248007)) (q (w 0x57414d87431096 0x49c00b85550ace 0x29d40e986050542 0x5742af817a8007) (w 0x84421288b6800f 0x6ec00386370b62 0x74c150829b02ba 0x6c13940038006))) (q (q (w 0x23b40ae800302f2 0x29d414d8597102e 0x74c3ee82a1024e 0x261d18680800f) (w 0x12620bcc3590c31 0x91415f419787ae 0x224c18741fd83fa 0x159e1f58b1c848b)) (q (w 0xbb22cec53b068d 0x136c22642ed86b2 0x36c2628042889b 0x1545a1866e8c0b) (w 0x18143338975049e 0xd1c29d86850d06 0xdea302c4630086 0xc3c30cc4410596))))) (q (q (q (q (w 0x15bc5b5863788c6 0x15045e5465f87c2 0x154126865f0d73 0x10c28882971482) (w 0x13c433784970952 0x187c42884e50d0e 0x1a0c46786250ad6 0x2c8c4de476d8d02)) (q (w 0x247a3d1c56f08c6 0x76402a865f10a2 0x1a0c34080430f46 0x1fd402a47a38eda) (w 0x1e8a3d6c24d0cda 0xa5c34087ad0d72 0x12a434180430a22 0x1e8e26c84908d73))) (q (q (w 0x1a0c35c866f04ce 0xeb42a946b98eda 0x77425080c48edb 0x5d439c44a18cd2) (w 0x1a1c340846f0942 0x128634184970d72 0x186c17287bb05e9 0xdf41ef830e85eb)) (q (w 0xb8c1c584090086 0x69a35cc675074a 0x7e423186b90602 0x1a142c1847d00aa) (w 0x21245c141a78942 0x19bc23e805510ea 0x1364339868d0416 0x542a546b98c8a)))) (q (q (q (w 0x18a410688170d72 0xb9c33684e30d1a 0x13643228673034e 0x160c23d804306d2) (w 0xb2c35c866c834f 0x1a142c181a705ea 0x69e34386810942 0x136443a89870cd9)) (q (w 0xba422842f58d02 0x10fc33689950436 0x1fb402183690c8a 0x214431488170c3a) (w 0x1a0426c84e30c3e 0x13ec34181a705ea 0x138c30f87f309ca 0x1520d3c68709b2))) (q (q (w 0xd5451a42e986d6 0x15217ac43d10e6 0x1a0404982571012 0x191454283810a16) (w 0x1a1433680b30d06 0x10c1d281a70942 0x15430281aa86d7 0x2c4433781450a16)) (q (w 0x48427186290fba 0xdac1f0868105ea 0x1a140d3866d0166 0x10c26c86830942) (w 0x67e06e819e834f 0x139424d82691335 0x152134c61d104e 0x188c26542f58346)))))))) (q (q (q (q (q (q (q (w 0xe94207867c86d7 0xe2c30d449b8736 0xb9c17182e70936 0x12861e280728937) (w 0x205c1d281690435 0x233430f88510c52 0x14ec25c85248997 0x10cc242830f0816)) (q (w 0x1004242830f0816 0x182a200c6150a76 0x2e4422a46058a76 0x19f60d386710406) (w 0x19d41d08aa70cf5 0x260c2d887e10cfa 0x5a430282490cde 0x19b44cb80550d02))) (q (q (w 0x1a240d386710c2a 0x171433d467d8802 0x1a040b486750742 0x19a447685b10fc2) (w 0x924337899700aa 0x1854336867d0c0a 0x100434481a70ce2 0x19ec1bd81e88b8b)) (q (w 0x111c4b782cb06da 0x16ac2d887e10b8a 0x5a433e866911da 0x19bc4cb80550d02) (w 0x185433686050492 0x100434481a70ce2 0x69c38a868883d3 0x7643f1436d8ce2)))) (q (q (q (w 0x122c1928055087a 0x2ac1b6840b061e 0x69c34481e90d0a 0x21921b6c6150ce2) (w 0xdb4283437b88ca 0x1b74340436d8c2a 0x182c124866f0416 0x7a61b681e90d0a)) (q (w 0x19b21b6c409086d 0x69c33841e983d2 0x14c420286890b8b 0x185428341e983d2) (w 0x19f60ec886c8c0b 0x19cc0f087810d01 0x159c18746838c8a 0x1a142978487156a))) (q (q (w 0x205c46d80550d06 0x994044807d0fba 0x272c46286290366 0x19cc09884e310da) (w 0x1a240f4807f0c8a 0x1a0e336820b034e 0x135634484d5126d 0x25d4231863b0061)) (q (w 0x1a14340848f00aa 0x18a440b87df09aa 0x1a0c33383ef09c6 0xfbe33681a700fe) (w 0x1e7c3b581d10aa9 0xfbc2cf4137826e 0x18c3e043ef83d2 0x2af408e823103e2))))) (q (q (q (q (w 0xa5c24d867512d2 0x69c344828b0a52 0x1a241f7866f0a5e 0x44402a4063834e) (w 0x138c30f88510f9a 0xa2c03186850d02 0x1a2433683ef0cde 0x602031c07f034e)) (q (w 0x1464028849503c6 0x215c13087710a36 0x15ac13789cf1306 0x18a43128827102e) (w 0x191433984e30c3a 0x13c40f4817500fe 0x19bc11485b30d12 0x4460318671145a))) (q (q (w 0xaec3b8835d0c25 0x44434282030166 0x18c33882290b66 0x446336868103d2) (w 0x260c3e3861f0189 0x94c33680550d02 0x19c4516866f0222 0x8a4549411180c6)) (q (w 0x78e40380548303 0x110a1aec47312ad 0x138c30f8851130e 0xfbe03f81110cda) (w 0x118c3ef85130cdd 0x138c314881707de 0x444336807f130e 0x134433443ef8d02)))) (q (q (q (w 0x138c1f780550222 0x1a12088c46300fe 0x123c336449594d6 0x19c45428111092a) (w 0x1a041f7805500c6 0x245a031c1e90b3e 0x159401287431666 0xd3c2ac85dc804b)) (q (w 0x2e63f980b88223 0xd3e37d83d31365 0x1dfc3c586a51369 0x94e1d182530c7a) (w 0x1cd439183230e4d 0xe8c1d482530e52 0xc8e191878e84a7 0x1a8a1f7c3e10a59))) (q (q (w 0x12563c187a7113e 0x19c34988630e45 0x11e406382388937 0x40433640c78336) (w 0x11e60dc86b28473 0x6e435f85f90d61 0x13560dc895889a3 0x1c02047c579011d)) (q (w 0x28439840e181c2 0x146e2a480548a27 0x144c296c1ad0e01 0x1c040d687308a27) (w 0x5422acc2290a93 0x1c040d68731074e 0xae22b2c5130d0a 0x15442782510502)))))) (q (q (q (q (q (w 0x159614b85650ab2 0xa0429486e703dd 0x15940cc83a70a72 0x156428986850466) (w 0x91c58b41ef8682 0x7bc2b2c71b0683 0xe8c3c341ef8a92 0x144c34281ef0af3)) (q (w 0x16ce28985e483df 0x177610587ff0f49 0x7bc3d983410e36 0x1d64503835a8683) (w 0x16ac1d48771104e 0x9840d1871b0ffa 0x15442782510572 0xa5c26c85590682))) (q (q (w 0x1ecc27285130d0a 0x5442d9878707c6 0x68e0f784f5083e 0x94415c86df01f9) (w 0x177414b8055109e 0x1e1c1f187b30ab2 0x13d420f81510b66 0x15940d1807903de)) (q (w 0x1544278a148347 0xa5c3d981510bba 0x68c31f871b03de 0x144c34283a70ab2) (w 0x7be1d386848347 0xd4401c43418a26 0x47c3ac80fb0872 0x7d442a83a9022e)))) (q (q (q (w 0xfa41558a3d0586 0x9541a08151080a 0x144c34281a30f62 0xe62a487010ab2) (w 0x1c0404082ef0e35 0x28434280390d4e 0x28b439840398a92 0x15201cc0390a5a)) (q (w 0x94402a41a38496 0x7ee0fd80548497 0x1520fcc1f900a9 0x93402a41f783ee) (w 0x9462438054849b 0x972155c48900a9 0x69402a425d8332 0xd062458054834b))) (q (q (w 0x15201bc03700a9 0x95c02a41f583ea 0x7ae0f5805484af 0x15201ac03500a9) (w 0x18c402a435b9246 0x25604a8054890f 0x152244c77900a9 0x265c02a448b8f86)) (q (w 0x14b640980548a27 0x1522acc92f00a9 0x25d402a432b8656 0x16ce46a80548acb) (w 0x152184c30900a9 0x2c6c02a45dd9632 0x130e26180548bcb 0x152309c85900a9))))) (q (q (q (q (w 0x17c402a4631914a 0x18ee56a80548be3 0x15231fc77300a9 0x18b402a45b78b6e) (w 0x1a0e39580548c5b 0x137a352c71900a9 0x12fc02a44df8332 0x1360268054897f)) (q (w 0x82235cca0f00a9 0x2d3402a42098332 0x5160a280548dbb 0x15236fcb6b00a9) (w 0x66419446e7901e 0x64e0c980548653 0x55238ac199174d 0x7f402a41558332))) (q (q (w 0x7f632f80548333 0x17b202ac25300a9 0x243c1425383ba 0x2a8c0fb87f08bdb) (w 0x3b4110857483ef 0xb1400a8075061a 0x21d410c821108f6 0x18a440b8725163e)) (q (w 0x18743f6894b10a2 0x138c30f87f314f2 0x5c422740758156 0x16c54b40ed893e) (w 0x16e14d89cb153a 0x1694304858d01da 0x1f7410685e70a9a 0x18743f6894b0c52)))) (q (q (q (w 0x58c0b580ab09c6 0x18a43ee805a82e3 0x156a02dc0ab09c6 0x110428087d10632) (w 0x886271861f10a2 0x1d3a24fc0390d8d 0x632304c6750746 0x2bac2ad418d88fa)) (q (w 0x10fc27d465f8ec6 0x187c2e584d30fe6 0x1ea403a84e3118a 0xc405587490cca) (w 0x1fa233ac0b30f6a 0x19d40628629102e 0x138c3d0831a8ceb 0x20435587a90e4a))) (q (q (w 0x1d2405987b50cea 0x2f1a33ac3a70156 0xf8c219837f0812 0xd6403c80810d56) (w 0x1e2c1ce87970cea 0x29431583a70746 0x86453c81708d8f 0x105c40b87f30e6a)) (q (w 0x231435586290c3e 0x1d24254884709c6 0x1e2c01887a90156 0x29431583a70746) (w 0x19d41f787b50d8e 0xe743cb83a30f16 0x5c61d380a50c56 0x13ac43584a10fbd))))))) (q (q (q (q (q (q (w 0x1e2a1f7c20b0fa6 0x5c438244178746 0x128613a819882e3 0x140427387770421) (w 0xcf2315c4fd116e 0x187c3f983bb09fa 0x24242bf467591ae 0xffc34f46c788de)) (q (w 0x1b54516869087ff 0x1c660e283368dab 0x2bdc13e81eb0575 0x9f611586db0eca) (w 0x1a5a395ca2d0d15 0xe84333869f0f5e 0x1ce61cf83a3072e 0x5e22c4c58911ad))) (q (q (w 0x192c35547438a7e 0xda423780590d4e 0x1a5c35183a30cce 0xe5c34f839f0742) (w 0x1a3a325c7390d26 0x162632586910b12 0x84a325c3970d3d 0x140427d84d306e6)) (q (w 0x18a430f88170fe6 0xdce2c4868f11ae 0xe8c33388a10c95 0xda402c86ab0a62) (w 0x1ce434983730d52 0xe341ca869e86e7 0x199c1b9869705c6 0xda402c86ab0746)))) (q (q (q (w 0xdce1cf87390d26 0x12621c6c1f908b9 0x12221cac4f507aa 0xd7c3b8449982ae) (w 0x174227dc4930992 0x6c41448a61011a 0x29d43a5408d969e 0x13644e7428994f6)) (q (w 0x13c413381ae8b13 0x1b8239cc19f0c97 0xd1a370c24d06e6 0x1fdc2aa47638a62) (w 0x1a5a2c3c5870ed7 0x76418a47738736 0xeb43eb477789b6 0x23242728519102a))) (q (q (w 0x10fc0b185ca8ef3 0x2314269864710a6 0x235c31488170432 0x1e0601886a30d2a) (w 0x199c05f80f30ee5 0x6f413082dd0f02 0x16943ab858d00b6 0x15fc3f7854d0d4e)) (q (w 0x8342c5816302d6 0x231410c8a7909a6 0xc426d86950c8e 0x205c30e87ed0d46) (w 0x235c30f87f30c52 0x15040fe40bf8d26 0x1a7430f88510d46 0x1b842b980f386e6))))) (q (q (q (q (w 0x2fc3548145049a 0x205c03c87fd0d22 0x2c720fec8d70c52 0x1a4439c86ab067a) (w 0x1a543238251028a 0x1a74354869311ae 0x43c0f145a586e6 0x8b40dc82df005e)) (q (w 0x15440de8a110cce 0x4dc34580110b1e 0x1a4440182ef0fbe 0xc426d86950c8e) (w 0x1f7430e87ed0d46 0x7f446b8629102e 0x1a4c34785a50d4e 0x1b842b988608023))) (q (q (w 0x1a3c3548011049a 0x1b842a180f28023 0x2372079c373049a 0x118c1a084410b2a) (w 0x1a4439c86ab0ec6 0x1aa42d2801101e6 0xdcc34e86950c8e 0x235c30f88510d46)) (q (w 0x4634781fd0d26 0x135c1078a6510e9 0x13a427e83bb075e 0xc426d83730d3a) (w 0x235c30f87f30d46 0x3b402d40bf817e 0x16a4303807500b7 0x170c4b0862b0b22)))) (q (q (q (w 0x11bc23d85530bae 0xc426d83730d2a 0x18a440b861d0fda 0x235c30f87f314f2) (w 0x4405f86a30d26 0x154a03ac68f03fa 0x1d422085010632 0x21441b98695017e)) (q (w 0x1fcc0088a7903fa 0x1a8c34788d70c3e 0xdcc529869c80eb 0x1a8c46b861f10a2) (w 0xe943ec821a817f 0xdcc1dd80bf09ee 0x214431488170c3a 0x187c35187f30cbe))) (q (q (w 0x2fe323869511ae 0x844237816300b5 0x2fc4b088b70a02 0x175c2e185a90c0e) (w 0x197c53d8aeb0b1e 0x7f40088a7900ea 0x187c3f688170fe6 0x1a3c46b861d0c52)) (q (w 0xc426d86930d2a 0xe9c33340118d46 0x1d623181a480b7 0x118c23e8b1d0d51) (w 0x11cc35380110d46 0x235a05fc0110d46 0x1a8c1b9869d091a 0xeec05f83bb01db)))))) (q (q (q (q (q (w 0x201419e80ec81e7 0x3cc46b861f0fe6 0xdcc34e86a30022 0x3b419e80be81db) (w 0x235c30f87f3100a 0x1a8c1b9869d01e6 0x132c34740bf8022 0xc4008864706e6)) (q (w 0x118c2ce40ed8d46 0x1a3c3fa81ab0d4e 0x1aa401883730d3a 0x235c30f87f310de) (w 0x1a8c05f86ab0022 0xd1a008c0ed0d26 0xa0405340bf880a 0x21cc3b940a78022))) (q (q (w 0x23741ef85371016 0xdcc34e80110816 0x278c053840f0d3e 0xa0400840a78022) (w 0xbec016804e81db 0x114c5e383531176 0x3ce1d280a6805b 0x43e35187250d1d)) (q (w 0xb402580470831 0x3b434b894d11ba 0x14dc1b9869d01e6 0x1940cc402d8022) (w 0x20843ef82f70d22 0x159c26686a908b2 0x27cc22384630596 0x205c1b9869d0b16)))) (q (q (q (w 0x1a2c30f88510c52 0x7b41ab8207005a 0x113416e894d11ba 0x14dc01885270926) (w 0x235c30e87ed0022 0x44140868f0d46 0x144c4c1868e805b 0xdcc34e86a9067a)) (q (w 0x18a440b8011008f 0x197a032c6a311ae 0x1f7c27580ed8fb2 0x196348806501e7) (w 0x1aa4051810f0c81 0x9ec56083110456 0x1a3c032802d0022 0x187434a8647014e))) (q (q (w 0x187c3f98629102e 0x1a32016c6a311ae 0x1a3c032c4d90416 0x1a54351802d0d56) (w 0xcf428540a38c8e 0x1aa429e83730d3a 0x28c02340a78022 0x235c31488170022)) (q (w 0x21bc35440478d46 0x1fcc00882490c82 0x1aac35188d70c3e 0x28e0238691005a) (w 0x13941b986750d39 0x28c01686ab014e 0x187c42889a4805b 0x235c351868f02c6))))) (q (q (q (q (w 0x28c04983848147 0xdcc34e822b005a 0x11c3488ac10022 0x11c348872b0022) (w 0x202c0cc402d8022 0x1b5400840478a7e 0x187a051c02d0d4e 0xb435388d7082a)) (q (w 0x28e051858b0d46 0x13c401888eb07fd 0x9f434886ab080a 0x209c115862d1652) (w 0xb435388d70c3a 0x4405186a90db6 0x96434e405b80b6 0x16c00886db06e6))) (q (q (w 0x21443e680a30d52 0xb435388d70c3e 0xafa008c68f0d46 0x8bc357402d8a5a) (w 0x28e401802680b7 0x29e0af84730661 0x1c1405984ef0ae1 0x4de54580c4821f)) (q (w 0x42087c10f0f6a 0x211c3d4415182a2 0x218437241a58e0a 0x1e2c344856f0c5a) (w 0x934231808b0102 0x58c05184430432 0x6943da87a9014e 0x187c4288629102e)))) (q (q (q (w 0x7b638280ab09c6 0x93410c810f1239 0x205c38280a302c6 0x6943da89df0c52) (w 0x101c1df878a821f 0x205c3d48163021e 0x1ecc05989df0c52 0x1c140d287b503da)) (q (w 0x2e63e380b8821f 0x61e1e6808b030d 0x69638281710981 0xdfc1658a3b0f51) (w 0x1e430f885107c6 0x31431488171532 0x16dc3d941ed8e0a 0x1d243328097011a))) (q (q (w 0x1fcc31488170e0a 0x21720fec0c50c3e 0x83e4448761013a 0x19943d983ef0e3e) (w 0x443828a990e92 0x92c34142df8456 0xb7c254833f083e 0x7f43c581ed14f6)) (q (w 0x694344822b0292 0x187c0e188170fe6 0x13d4062861d0c52 0x18ea0d2c7050022) (w 0x524048835b0ee2 0x7f6483870483db 0xabe15b82af043d 0x5561b4815503f9))))))))) (q (q (q (q (q (q (q (q (w 0x105a0fec0a70f51 0x138c314881702aa 0x1ed400887050156 0x1a240878735034a) (w 0x9fc01a86d882ab 0x85403c863b0ee2 0x1c7c10587a902c6 0x52412a870505ea)) (q (w 0x205c0aa81fd0e6a 0xfc43d984e30c52 0x2ac39a81a50f6a 0x55608780110e0a) (w 0x441f881fd0f65 0x29c3d941a5821e 0x1fcc41f87a8814f 0x314314861f102e))) (q (q (w 0x69638281a50f6a 0x83423d830d0ae9 0x8641088443002a 0x1ea40b1844714f2) (w 0x187c40b88510fe6 0xfc43da80c50c52 0x443a486650f66 0x18a200ac0a50e0a)) (q (w 0x7f6271886d053e 0x29405585b310c2 0xa5c0b6816303ba 0x9215bc0110e0a) (w 0x29d409381650a9a 0xa7c4288b4f128e 0x187c3ee88170b2e 0x2ac271886d0c52)))) (q (q (q (w 0xadc3c5816303ba 0x5405287490cca 0x694087870502aa 0x963f9808c802b) (w 0x12fa00ac0150f51 0x1c14401871f114e 0x1ea40b6888304ae 0x1ecc38280110156)) (q (w 0x5c4053408d82e2 0x43c00a8689011a 0x23ec21c40158f52 0x5424586ca811b) (w 0x2ec0148426814f 0x22d4014c3370182 0x2ee00a86cb045a 0x42087c3e30021))) (q (q (w 0xe6c3ae412785ea 0x55600a86cb0372 0x2440b6c3970f15 0x211c008814b1316) (w 0x8b40dc81550f52 0x1c143da80150d96 0x1e840b4831a82ab 0x177c423896d0022)) (q (w 0x1ed43d487050e92 0x5543448171093e 0x6f40184155802a 0x16341d4839d05c2) (w 0x28442ab854d0b9a 0x5ac05587490cca 0x542ef861d0fda 0x1c7a0d2c7a90e0a))))) (q (q (q (q (w 0x82c23183e10612 0x84422187cd0f16 0x177c30f885111ca 0x5c424f870502aa) (w 0x1e405d4171802a 0x5c438f86891446 0x2ee38281691306 0x5c63d481a502e1)) (q (w 0x5b2053c0bb014d 0x1c7c3fe80790caa 0x5c434481b9014e 0x1ea40aa80150d96) (w 0x177c38240a78e0a 0x29e05387c70c3e 0x543658299106d 0x118c0c74015814e))) (q (q (w 0xf541b640a78a0e 0x55612580108177 0x42048c0910021 0x2b64024416d8b6a) (w 0x42c1544171887a 0xf8c2da418f8d9a 0x6f605086bc834b 0x1f6044807d0f31)) (q (w 0x1cca0a5c14b0021 0x27b428442a98142 0x273215bc50b07aa 0x2cc438d42df8682) (w 0x1ec4314881711da 0x1d1405584e3012e 0x127c1b480590e62 0x22c51142fb8cc2)))) (q (q (q (w 0xbee17d80148623 0x1c74399822b041d 0x205c3f988ed107e 0x2ac27186290c3e) (w 0x83e059836900b2 0xc6e119839309a1 0xf0c105836f09fd 0x1b2435884e508fa)) (q (w 0xc6c05081690156 0xbec10780b30a7e 0x219c399420f802a 0x541b48059041e) (w 0x14fa107c2fb0166 0xe5c23c431b873e 0x1ccc23e81868663 0x2cc10780110636))) (q (q (w 0x541b4805905f6 0xe8424d418782d2 0x18e440b8311073e 0xda402c873310de) (w 0x1c8c1f48862841f 0x83c008839f0742 0x61c1b480590e62 0x22c33c4187802a)) (q (w 0x2a541a34187830e 0x2232107c53b0c7a 0xe7435f42fb8ec2 0xcf65c480308637) (w 0x1e1a1a9c88f0d65 0xd5e38087b100ce 0x1cca0cbc0db032d 0xd5a1adc6ed164e)))))) (q (q (q (q (q (w 0x138a1abc701035a 0x19cc3438097812e 0x1c9a1b6c0ab0c8a 0xf944d9436f8762) (w 0x1cbc187437387aa 0xe4e1f087ce870b 0x1e0a1dfc22b11d5 0x7a21e1c72d00b2)) (q (w 0x13640c381691412 0xfa42f243ef802a 0x14ec30243e98a76 0x140a1f8c30f090a) (w 0x17d42d585b10fc2 0x1acc1f7816307d2 0xdbc02c87070dda 0x541e1853b0952))) (q (q (w 0xfbc37643e98802 0xfbe00a83c300b2 0x93c33c80a5010d 0x1c9c1b786f70086) (w 0xf0c29d84a907de 0xfa2043c401002a 0x14ec043838d049a 0x1dd431488cc810f)) (q (w 0x1bb40c3872687d3 0x141a1f7c3c30086 0x1bb4393818704a2 0x56a0c3c3c30086) (w 0x22e4069843700da 0x14ec283850b04a2 0xfc41ea84090772 0x3ac28540d3814a)))) (q (q (q (w 0x10241dc853b086e 0x34e06983f107aa 0x1024069894503d1 0x24640c340d387e2) (w 0x12a4219835901d7 0x5429d83f107aa 0x3aa0c3c1e90802 0x1432075c0150952)) (q (w 0xfc41ea8347010e 0xfbc00a40878a76 0xe0414380b687df 0x21c12883ef041e) (w 0x3ac1ac8171066e 0x100429d83d50952 0x61c20681e901a6 0x227c1f7408787e2))) (q (q (w 0x12a40f480870bca 0x100429d83f107aa 0x2de1ea8506810f 0x34c075c3a31109) (w 0x25c443940d3810e 0x34c31e89190702 0xfc41ea8087014a 0x22445ac40878a76)) (q (w 0x14ec1f883d5010e 0x34c0bc891881a7 0x21c29d83f107aa 0x41e083818a81a7) (w 0x41a0b8c39b0f1d 0x34c0ab81790176 0x14ec1f883d5010e 0x41e05086c28177))))) (q (q (q (q (w 0x1bda0c3c0a10d5d 0x7a2041c0830102 0x1fec06980bb01d6 0xfc41ea853b06b2) (w 0x83e22c84cc8317 0x34c05d89b503d1 0x53c21e40bb8316 0xe7417040d386be)) (q (w 0xc422885cd0752 0x198c3a388710aae 0x83410c857f02d6 0x1fb440b87f309a6) (w 0x187c46281d103ba 0x204436861d0c52 0x4409580ab0bbe 0xa5c2a4823905ea))) (q (q (w 0x98c4e5418b814a 0xbbc4ec80a90e7e 0x198c3a3871d0436 0x21443ee80ab0746) (w 0x18a440b8a110c3e 0x76a054c3a90bbe 0x14040b584e90632 0x15fc3358a6108c2)) (q (w 0xea4054846f12da 0x177c30f88510fe6 0x15240c582390156 0x2a61d180a5052e) (w 0x1e4040810f0701 0x2b400585e68317 0x4ac0408a71118a 0xe8c1d385530ba2)))) (q (q (q (w 0x5a423e87e48017 0x1e5411c878f1446 0x14e413d80cb0fce 0x190412380110102) (w 0x9ec06580eb0472 0x2941d3839d0a72 0x169c3c7428795f2 0x1b0407543198f26)) (q (w 0x1e408943d5874e 0x1c4c4658bc706fe 0x186c11c83d5050e 0x44e1ce80eb014a) (w 0x44c20583350631 0x1c4c30d83a709d6 0x294465839d050e 0x4343c7411387aa))) (q (q (w 0x1e5420080550f26 0x1c4c11c820b0226 0x144414b839d014a 0x43614383a70a72) (w 0x44e2198351061d 0x1e141d381950219 0x1772086c3a7021a 0xf7c1be8411090e)) (q (w 0x103c00a87551676 0x1d5427285a70eb2 0x103c00a84d9136a 0x6561d380a50c36) (w 0xc24143c48f0471 0x187441384e10e16 0xfc43ac81ff09c6 0xf7c18581950eb6))))))) (q (q (q (q (q (q (w 0x13641fd89b50eaa 0x29430d840f002a 0xa1c36d4195874e 0xc2c1f8875904b2) (w 0x2941d3875507be 0x6041074287936a 0x1d840ac87d108c6 0xd5429f8835087a)) (q (w 0x13643aa85a70eb2 0xa1c3ad83df09ca 0xe9c30d810d002a 0x186a086c9b5014a) (w 0x1c8c0ca80a514e6 0x28d44da410d821a 0x2d8c4674159821a 0x1a840ac41818102))) (q (q (w 0x4361d389b5021a 0x420acc3db0021 0x6940084195832e 0x6961ee8010832f) (w 0x1f4c0d883cb00e5 0x82c3fe87df10d6 0x70c33087450efa 0x1fcc31488170c3a)) (q (w 0xf3458140738c3e 0x187c03981b18116 0x3f607e801080e7 0x164033817905a9) (w 0x5e61e1853f0f06 0x22ba107c5310449 0x28434042258102 0xb5605586fc850f)))) (q (q (q (w 0x443c1824b03d9 0x21ac2e98a630776 0x7b630f87f305aa 0x19743a087770061) (w 0xebc46385de8497 0x82c27580ab09fa 0x21fc09342d58e1e 0x1f4430f84770fe6)) (q (w 0x1c5c27480ab09c6 0x103c00a42d585aa 0xc660dd85548617 0xb521a8c2f50e21) (w 0xb5627480ab0b4e 0xc21aac5310b65 0x21f423043af9296 0x21440fc8453058e))) (q (q (w 0x187430f86b50fda 0x1c9443a84e302c6 0x19ac3a2803106b2 0xfca163c0ab058a) (w 0x9ac2a383ad089e 0x9a428c89610a2e 0x14d4249801509ca 0x7e4229838d098e)) (q (w 0x58c0b4839d058e 0x4341ac84a902d6 0x11ac23d84630752 0x1fcc30e88270fda) (w 0x18a440b8a110c3e 0xc21eac0ab09c6 0x10fc1ea86490b96 0x58c1d4810d058e))))) (q (q (q (q (w 0x252c50c822087ab 0x1fb440b87f300f6 0x1874314861f118a 0x2ac42984e309a6) (w 0xce44a542218062 0xf541ba43398062 0x88423785490672 0x2ac1d383a9052e)) (q (w 0x88605584e30746 0x8841d482c70219 0x1dac3004221874e 0xbfc1828480858f) (w 0xc1629a801485ff 0x195c27181af0ded 0x99c27884d90e76 0xe9c02141af8086))) (q (q (w 0x15ac22b84b08673 0x2ec2a484e30c4a 0xce43c484d9052e 0x137c1d380ba87ab) (w 0xf6e0218789052e 0x6bc388824d0a15 0x18541ea878907b6 0x8621eec7890672)) (q (w 0x1f743d58a110fde 0xfbe2ef8629102e 0x72412685f116e5 0xfc63c481af0e22) (w 0xfc4008808307dd 0xa5c43088bd03c2 0x1e24288873b0cae 0xf741ea80430f06)))) (q (q (q (w 0xf561ea83db0dee 0xd421edc34115a1 0x19fc1f741af835e 0x21b402f83ee87bb) (w 0x195c021812b0106 0x15241ea84d90e76 0xa5c3c483390176 0x1bdc0d780110f06)) (q (w 0x20e0bf85de80bf 0xce405d85490f06 0x17c37b82970f12 0x5fe210876c80bf) (w 0x2ecc306874d1395 0x9a43ee8817143e 0x6be26c80c50c52 0x1de447b81250b0d))) (q (q (w 0x1f7430e88271396 0x1fcc27e8629102e 0x139426c84e30c3e 0xbfc09583d0824b) (w 0x1fdc2f085ff10da 0x9ac3a68045058e 0xc743148817024a 0x138c30f87f309fa)) (q (w 0x11626c84e50fa2 0x1fdc27e83ad0ba1 0x209c3e387f3102a 0x11fc27285bb0b7a) (w 0x88437b412588da 0x17c3c1804304d3 0x17e13487828087 0x14c2134c28b0029)))))) (q (q (q (q (q (w 0x5414b836f074e 0x3aa145c7890086 0x10c00a85310196 0xd435d89fc8197) (w 0x1e4400883db029e 0x18a406582610ed2 0xe9c29886f70bbe 0xa5c2a4828b049a)) (q (w 0x10c00a873b0cae 0x1b741d840cb8f12 0x17c3c480cb0a5e 0x17e3c18043002a) (w 0x19ec02181f70029 0x200c1a8405f80be 0x32e4668629102e 0x11ac4eb879f0511))) (q (q (w 0x1bda0fbc7d308f6 0x17c35e87830196 0x8642cc82108197 0x32e06580308513) (w 0x86c145c3a50175 0x216c40b88510f12 0x58c27186290c3e 0xb1e39d86570156)) (q (w 0x21fc53c8aeb0065 0x18e43df84e28067 0xb1c37b42ff8c52 0x1af43c180cb0022) (w 0x68437b40cb80be 0x17c35e87830f12 0xb1e14b80cb0a92 0x1e4413981bb14d1)))) (q (q (q (w 0x18a409681230b2e 0x1bdc05584e310da 0x10c39d86570466 0x2f0c436423383ba) (w 0x8cc1b785310262 0x1e0c0218015058e 0xa5c065854903ba 0x200a021c05f0d7a)) (q (w 0x1c4437b80ab1106 0x10c00882f50d7a 0x17cc021c78300be 0x1e2439286f680bf) (w 0x152402187830176 0xc202fc29700be 0x132c37b40cb8996 0x1e0c021865700be))) (q (q (w 0x127418c40438062 0x259c0bd8b2b0246 0x1f7440b859707ea 0x138c43683a90c52) (w 0x17e0ee80ab02ba 0xfd20aec1d30629 0x68c008417b83a6 0x8ce2a888988347)) (q (w 0x10a139c4db1051 0x225400a42c7873e 0xce626c84e08633 0x1d7a1a8c2f50e2d) (w 0x209c0e1820b0156 0xeb6298801486df 0xc3c1d8c3eb0dbd 0x2ed459c43d1849a))))) (q (q (q (q (w 0x441d38763002a 0xc3c1a0806307ab 0xf521e8c4c307a2 0x2d621eac5650612) (w 0x124401843db87b2 0x5405584f104ce 0x94416b83db06a2 0xf441ec806307aa)) (q (w 0x10401f873e87b7 0x28443ee87ef0f56 0xfe2ef8629102e 0x74020ca5b0061) (w 0x21442218461007e 0x177c30e861f0fda 0xb5c231801507b6 0xf6403183d504a2))) (q (q (w 0xd54008401d87a2 0x2b201fc1350256 0x6600c8017076a 0xd5429886b906cd) (w 0x74439f89d9074e 0x110c230886d0032 0x205c2b088511422 0x177c314861f0fba)) (q (w 0x94416b84630156 0x6601f83d907aa 0xea41ce83230219 0x7400c803f874e) (w 0x231200cc3d100c6 0x151a00ec4d30316 0x11342288a11036a 0x18a43f687dd102e)))) (q (q (q (w 0x23340b1816b0c3a 0x8843a380ab163e 0x7461e989fa826b 0x103c29a83350df6) (w 0x1fbc30682a08647 0x284410d81b50956 0x1f7440b8851089a 0x1874314861f0fda)) (q (w 0xc8c3d88135119a 0x1e5440d803105ba 0xda411087470cc6 0x15840058b02826b) (w 0x62c314861f102e 0xb542ef846708ea 0x103c1c7809905ae 0x14d438683348017))) (q (q (w 0x74429418b881e 0x1e3c018818b0016 0x4d43d387410cba 0x2e1d4839d021a) (w 0x8843a3866307b9 0x2a438b401d8156 0xe0404982f505de 0x24e00c824507a6)) (q (w 0x2ac14e87dd0179 0x26c1e085808153 0x284405680e901c6 0x20440b85610b0a) (w 0x12c0ad84348137 0x131c28b84a707f6 0x25842a784630fae 0x18e432188c910fe)))))))) (q (q (q (q (q (q (w 0x14402980570136 0x2ac14b81b30b42 0x2ed427280db014a 0x4ac054826b035e) (w 0x29400c4051802a 0x52029c3a30086 0x10c029800b003a 0xe9c09580810746)) (q (w 0x2b40b58138803b 0x205c2b080570432 0x6cc13586290b42 0x23144e584e3041a) (w 0x2c018801507d2 0x6b404386630e8e 0x10c0558297003a 0x88409580810746))) (q (q (w 0x20433c839d074e 0x7609580ab10da 0x62c01887770f49 0x15e02187410cba) (w 0x284413581670465 0x205c14e82a10432 0x75c3c6409b8fba 0x15742df829d0542)) (q (w 0x258418e85d10fee 0x18e44648a8710fe 0x1e3c02b80150136 0xe9c1d4839d021a) (w 0x4ac04083a30f4e 0x26e00e87410cba 0x36c05283a70989 0x26e1d180430136)))) (q (q (q (w 0x10c02983a70015 0x2d62054c09b0746 0xa842de87f30a9e 0xd6422981f900a2) (w 0x4ac06d80a50f4a 0x6bc36183a30086 0x1d0400a80530f4e 0x12a404940518cba)) (q (w 0xe9c1ce810d00a2 0x7404d80a90752 0xe8c02180a50102 0x14632584e2803b) (w 0x1d0432e80150156 0x24e00e801106a2 0x24c110805306f1 0x14204dc01d0022))) (q (q (w 0x88405586630e8e 0x54049809b0032 0x24e1d18043014a 0x10c04980530015) (w 0x1e9a005c3a70746 0xe8c021803f00ae 0x1e3c1d48755074e 0x14400a403f873a)) (q (w 0x197400580ab007e 0x2f2451a40518e82 0x93c28781ff0b8e 0x1e9a029c3e30e2e) (w 0x10c0558053062a 0x197400e80110746 0x1e940ec80510e82 0x34c3e040538016))))) (q (q (q (q (w 0x15e00a8a1d0526 0x197415081330e9a 0x12a41d1804307c6 0x24c44187f68127) (w 0x7400880ab164a 0x1c5c3a0865d0016 0x2322049c05300a2 0x1fcc01f8015024a)) (q (w 0x2c049829b0b7a 0x21c3d387410cba 0x11201fc29700a6 0x12a43a0865d0746) (w 0xa5c02980870f4e 0x2c01f81cb03ae 0x1c5c02984a900ae 0xe8c02183e300a2))) (q (q (w 0xfe1d3801d0022 0x5a41d383e30d89 0x74008800b007e 0x2e1d180430156) (w 0x9200ec40b0029 0xb4c08840258f8e 0x1160218726807f 0x432028c0590085)) (q (w 0xe44bf40538752 0x16636d8b2e80af 0x1152043c6410c7d 0xacc58b40938406) (w 0x2a626d88748137 0x1df2056c4e50a31 0xa0410240bd8ea6 0x1de115807681a7)))) (q (q (q (w 0xa2071c2c503b5 0x2c4e84029845a 0x43611584d481d3 0x10f202ac39d00a9) (w 0x2c0bd4111841e 0x4ce26c868c824b 0x52063c469018d 0x14bc00a41358a66)) (q (w 0x5ee29b80148273 0x520c5c5230029 0xa0400a41ad8946 0x6d613d8014835f) (w 0x520e5c2910029 0xa1400a41d78506 0x816147801483b7 0x52107c28d0029))) (q (q (w 0x104c00a42218a72 0x91629580148467 0x52135c5270029 0x149400a427b8a52) (w 0xa06288841c802b 0x1512141c5110835 0x144420f42858a22 0xa3e2888540851b)) (q (w 0x42067c0cf0021 0xfb400840d181a2 0xde01b80108523 0x4212ac2550021) (w 0x93c0084247848e 0x5260a48010849f 0x420a3c1470021 0xd4008414d829a)))))) (q (q (q (q (q (w 0x4f609e8010806b 0x4209dc13b0021 0xf9c008429387ae 0x53e0a78010853b) (w 0x4209fc13f0021 0x3e4008425784ae 0x3de07b801081f3 0x4207dc0fb0021)) (q (w 0x36c06a401181ea 0x35e06d80d681ab 0x56a07ac0db04b9 0x36c45c415b81b6) (w 0x10cc00e8bc681b7 0x9a4383425d86b2 0xb4e0d6826a8567 0x520b9c1f102e5))) (q (q (w 0x4fc02741f18926 0xba216ac43700da 0xba60d182d781a2 0x8ea038c03500e1) (w 0x95c28742f584d2 0x93c4c18706862b 0x2484283431d84ae 0x7fe0ff8a348647)) (q (w 0x26ca141c3b70505 0x87a19ac29102b2 0x33c11f435184d2 0x244087837e847f) (w 0xd9e134826a86ab 0x187a1bcc1590701 0x9605584e3004a 0xe5c21b830b0e51)))) (q (q (q (w 0x71e0e388ce876b 0xe3a1dbc03501f5 0x1ac10e43d18616 0x78c0c1809d155e) (w 0x2c40f1406b805e 0x6a415941e3813a 0xc439682cd02d2 0x194a0d4c6ed00f2)) (q (w 0x8b411180b10236 0x6a410f40b185ce 0x60c22981c90e62 0x2c4391802f0312) (w 0x2ec39940b1845a 0x78c111411b8e62 0x1c1a058c22d0162 0x14c3384183824e))) (q (q (w 0x6a61d382868313 0x2cd401382550fb5 0x78e29e844308c6 0x142c1ec8b490a11) (w 0x45608e8114843b 0xc3a08ec1af04d5 0x6bc13d4223865a 0x10b40d68244850f)) (q (w 0x14fc0d782c1054a 0xace1d9830e854b 0x114c1ac853f1071 0x76c0eb804e859b) (w 0xace159804883af 0x17121eac1ad066e 0x2bb413d43d78746 0x18e43ee82b30242))))) (w 0xcb423183bb0a02 0x159c4b9096e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83418980732527781374738439),(1,792319407653467446512659537929),(2,8117522257818525302825),(3,8782595357053584033469011673325609),(4,10201366613),(5,4362510361),(6,35667481097708563572564009),(8,6936696432327499284508),(10,140753462083710),(12,9335011851584909254700),(14,122610244370528),(16,10920981420936351850501),(17,10920927381589449711621),(18,37783101209960075835547654),(19,837725059920863261),(20,783719254163882080),(22,77378373754336013100236844),(24,102),(25,63140865351077167243674691114094403588),(26,79724055724060),(27,112709404557340),(28,16107511920),(29,92919000735796),(31,16783450768580803538775026325046558726),(32,196821105123398),(33,14227767361),(34,14228652116),(35,72844901930780604878290988),(36,1153043564357484640),(38,9445602263284059414572),(39,11678236816),(40,14228119617),(41,1638425),(42,77380587075343898116456473),(43,16107044901),(44,869298640253190172),(45,869296443176157224),(46,1153060608667197645),(47,2292149991765513021866647983824902),(49,16979787800),(50,38388006913682753892818950),(51,995364242830393397),(52,11342651477),(53,905324691513876524),(54,1153043565162668128),(56,62870636594530326946349084),(57,513185690071592072441068811619086568357929),(58,103365905063980),(59,9445638295379881697376),(62,262470491963644313353307987974),(63,119),(65,62129185398829),(67,9445602263284059471916),(70,77379369959579687197040736),(71,123615764234714201433718788),(72,117108257234972),(73,8892393603553935302752),(74,53198639584143957704482860),(75,37783285677400812931096582),(77,106115422888097),(80,12953395353),(81,11364032074464669016093),(83,107603843818199402138083364),(84,56631627382820),(85,974901),(86,14093884498194169970750),(87,7221114759714129761101140428849188),(88,864784047456559168),(89,141304224686133),(90,7121271958905895845984),(91,1153060608667246688),(92,1032479775865131533801154125830),(93,16980516960),(94,7121240411162475331612),(95,1139540462392582240),(98,376),(99,3501383072741921637725931318843306200285626372),(100,1139516821214666848),(101,3726679198236229869574),(102,4612172462718655569965),(103,102815008776220),(104,120409073868828),(105,8892235973168796770473),(106,102265185853469),(107,119857371897885),(109,864795044786577437),(110,13909417024467765731357),(112,131948912320577),(113,32039855012065095822385156),(114,85838345315541998721253396),(116,93096623027622779346518041),(117,14363033625),(118,562209614730481804955957795391653032534022),(119,1896084170183843876),(120,9445602263834016612505),(121,68629103360654516431756534283059503110),(122,1135011022428807197),(123,8117288053044910587932),(124,8117414157133414563868),(125,8117414157133414498332),(126,8117414157133011845148),(127,96725650673923516201844767),(128,426009),(129,138542827601945),(131,106113140555816),(132,14020912673430140526628),(134,106113140441128),(135,121510329843740),(136,626464158842225524521135489120),(137,9445732885817477111904),(138,120960977199255),(141,864759305693036608),(142,140753461846142),(146,130869762040908876253306908),(147,12549718044),(153,38388006913682753490141190),(154,141304224292990),(155,68726255099945),(156,141304224686206),(157,88521357598748),(158,106113677910044),(159,88521357131804),(160,1153054008711544985),(161,88521357598816),(162,1139543209425674284),(163,88520954880028),(164,106113677860892),(165,88520954478620),(166,106113677795356),(167,88520417607708),(168,106113677393948),(170,106115556016156),(171,106113677860960),(172,121510733455388),(173,7084274890716094791709),(174,2535593388460983907129252548780038),(176,62871559102898838361587865),(178,1603336998385688581),(182,120960574496796),(184,14362116169),(185,77380144857950869198807198),(187,111225344864161877822070821),(188,596751177649268580281624559669),(189,141303418986622),(190,10920927384338228887560),(191,262472003748189207586060640284),(192,4686035995256739307545),(193,864726316719898652),(194,1085478023464296606),(195,106113140162600),(196,109964048924736),(197,131406606360702),(198,563005482315653161),(199,33618529652633358863682985320977307980612711546886),(201,8892235968219517755436),(202,121504357154844),(203,117108256800796),(204,77380144655278989422886956),(206,381),(207,933445175451212475894826467334),(208,563012082606710825),(209,103916398542876),(210,139103053766684),(211,83571407069208),(212,106114214297697),(213,486445391383273517),(214,132507191599230),(215,12953575550),(216,1878069769794920477),(218,106115691405438),(219,113949376025397332955013156),(220,11342651478),(222,954869234142969896),(225,3383611),(227,314474552636889116590632837126),(229,12819226750),(232,9298154425778942476384),(235,106115691053182),(237,106115691176062),(241,7221164289405512887351385772171300),(244,139098422247448),(245,106114751782956),(246,933465125937239824622254776364),(247,131951596798049),(248,140752387555439),(249,4259869748676089639589028280855962115845038086),(250,106114751733804),(251,63144820480372211274722460208317407238),(252,132503030800428),(253,106114751537196),(254,292182865889313420883146276888),(255,130306893586632),(256,7674714822310257369228),(258,105015911112830),(260,1080961228623568941),(263,105015911243902),(267,11363577193310118625316),(269,881506398985921727018633035782),(270,9445872508950462038068),(272,141300197212256),(273,15906611418),(274,11363433064927097757721),(281,122606217838688),(284,1245236),(287,855787295844065308),(290,1153052361390276734),(291,106115557187612),(293,4612194980166499835949),(294,139100906020908),(295,139100906020892),(296,139104396091436),(297,37783101282031964329943072),(298,139101174472732),(299,139100904849436),(300,1139527816666644576),(301,508963389520125997),(302,633898146012273251823100346464),(303,4686036000205548462125),(308,12819325054),(309,140753461821566),(311,14093884494344469569567),(312,19345137664821423367127046),(313,463906498767298592),(315,106115691405456),(317,140752388079742),(318,1153060605781024812),(320,1004422578033639551),(321,1004389588725129313),(322,1157563658807017599),(323,140752388104318),(324,6247190151800545975120112402874372),(325,16980516937),(326,1157563658806485089),(327,1157557058515492961),(328,121510330736668),(329,121510732496924),(330,2580789),(332,11342651489),(334,121509792972828),(335,8782521062515531727418118790938648),(338,72845934961957882362314848),(340,1135000025098584128),(341,132507057627180),(343,17248559265),(345,4888652521455877145842990254391361),(346,207266465685596),(347,77380587372632053205434412),(355,14227873857),(356,9445602264932790042777),(358,8892402610753190043744),(359,572019279445581869),(360,1603336997580480517),(361,1153054008510111870),(362,9445732885814523461660),(363,846779544685084700),(367,9335119974266762002472),(368,179226167279687),(369,1638599),(370,1753287),(372,102814739431452),(373,38387564191841479215652905),(374,77380144785889425058111584),(375,3959857172),(376,68725651185684),(378,12617998462),(380,5608373210486552207384),(381,72844901930778954537574496),(382,7010330263142041124950),(383,237502901002269),(384,13423386765),(385,1333157856262234119),(386,141303418437728),(387,152464613262181271276534353499174926958598),(388,1139540462862295084),(389,122609975935072),(390,63144577091458478169275069904367697924),(391,1786060),(392,11363649259700249534493),(393,1720444884227702843),(394,1139540462861123612),(396,103366643802238),(397,117659018788889),(398,762647535842285834796834136092),(399,130567973429475023482552332),(401,9445872506201683001408),(403,68725181472821),(404,76169447912162146384158744),(405,1085497816954929196),(407,10201767965),(408,864775246799437864),(409,237708969987889299084955287558),(410,995412628522663964),(411,95668317397088),(412,1720444882952659003),(413,139103053717532),(414,572025879736918064),(415,563012079385419817),(416,139104127393836),(419,1153060608667197536),(423,633898146086096263511691493440),(424,12550865022),(425,1135012670488444956),(426,959374483037880348),(427,1135039062325493872),(428,132505178546272),(429,1135028616360886336),(430,13577312600538829135913),(431,132505178087520),(432,1080978823225868385),(434,4612235513113438691369),(435,140753461796990),(437,4169459612147069067305),(438,9297843607025775648792),(439,8377397775758169701577374646501382),(441,1139532214645293120),(442,113944985119323643720269830),(444,120410818641948),(445,435612606985325750195599801331971679977478),(450,9445818454210396815456),(452,4362469408),(454,77380144848939819505287212),(457,139103052759124),(458,139103052759068),(470,141304223744096),(471,24025939975),(472,1139527817471950892),(474,633891798118463874873483239488),(475,66497856775236931906011164),(479,14429986969),(481,116561118486628),(488,118207567347808),(489,121510733455456),(490,5192893617875235301538553465389152),(491,105563317854293),(495,121510330736736),(496,139103053717600),(498,139103053652064),(507,14362542165),(508,1153027620096778400),(510,13135221308291692625956),(513,314470925933311831738558029830),(514,141304224292960),(515,1387155418031357981),(518,122610244640864),(533,92362533871653),(534,122610378874976),(535,122609573568608),(536,563009333827641380),(537,1153043565163184224),(538,999920077515260000),(539,1153043565162791008),(540,9445732885816805687392),(541,1157563658807017569),(542,1153042464845856864),(548,131957435891899),(549,13134568224770857803817),(550,196819964190790),(555,8523751535),(558,77380144848939819975647328),(559,869298094726135952),(560,195720318328899),(562,1441187618846138397),(572,864775246866546728),(579,132503030710316),(580,869297543158374444),(581,102815679848492),(586,689118919420182556),(588,869297542688145452),(589,348489190615015498512782893624681956810780),(590,119997251088368065889673222),(591,16107044904),(592,9445818439364909465644),(594,117660630319168),(619,1878068122742308914),(630,900812844475146312),(636,8519245897221822683028383396102240),(637,633898146602478984690291040352),(642,9445818455308767592544),(653,58336906516547437068722220),(654,1891643242719313968),(655,572022028224651296),(656,990906273674027041),(662,106114751643692),(671,141303418986592),(676,16107700336),(677,25390246441303524050518020),(682,1783450743219552262),(683,1842008532686258180),(684,58337681405923516726059052),(685,1783494180170465346),(687,3481897),(689,9335115471768325161056),(692,106390084249006641032732701),(693,3481969),(694,131954818023449),(696,9445872497398072647721),(699,3252501),(700,131955623329817),(701,9445818439364976771232),(702,16020111928430140967780360),(705,8523849836),(706,3547421),(708,1720444884227678255),(715,3547433),(717,1441221704109383721),(719,14228324449),(721,7379526384184972271769),(723,563017031550378085),(724,3350833),(726,37782916814569784878538758),(727,4612172462718655569956),(731,72844901795638525223673900),(732,69827377897573),(736,2629750),(738,105563317854232),(739,131957301927981),(740,427415756497255400472092983257965246070788),(743,117661972496470),(745,563014831117393949),(746,1080956277935153192),(747,1837526928123854914),(748,986394433884217503),(751,3080245),(753,9445818455310042996832),(756,89462835157434469720555528),(757,3514721),(758,14228324452),(759,562166743273858388715174512609646518255620),(764,118210453528729),(765,64987105284037425824145511),(766,72845197015620544632070284),(772,116561655562312),(773,140754468438112),(777,9445872493555553796140),(778,16980353120),(779,1603350194404761636),(780,13135221311597743800421),(781,14362935448),(784,66498742336049359281422377),(785,1896077572308312105),(790,1139516821147426860),(792,1139531666635063340),(793,572019281861386281),(795,13135221321493349236837),(797,7121298999745919000620),(798,1153060607123488864),(800,106115557187628),(810,139102516314208),(813,17614096549201299611998955276368740358),(815,14611532742962621194306),(821,563014832191479876),(827,9445602263833815416976),(830,531486882799132704),(844,3539062),(845,13422469172),(850,9445602263833815285804),(854,2531455),(860,1153060607123480620),(864,14832803936),(867,563017031214735396),(871,108861919510568),(872,11363649242107526488089),(873,1387210943368503321),(875,1139532216391082036),(877,139101174472748),(881,7121298999746992873632),(883,77380144857966262831267884),(884,1153042461624107089),(889,37782658537641903110135836),(890,11342651465),(893,9445818455309573267552),(900,14227873844),(906,1153060608935428141),(908,1076465325107781728),(914,68726255165485),(919,9445818454209524400224),(924,113945944268946835436380166),(929,8892321545959897243744),(933,262470491963644309505084358662),(937,132504104607788),(944,132504104607902),(946,9445872482560236585004),(947,63140905975318706502330627941512380422),(951,14610114065644726231046),(952,12953575568),(954,1072094459851175063384188231686),(957,484613267821985457193702311154799597518854),(968,8782563163357863997766467527614470),(972,32039854976030797620887556),(973,21104029996759812081859804496444760070),(974,8892235974816587382880),(977,572024230469492798),(983,968384433756512352),(987,1441214007528112173),(988,1153060607123620028),(990,14094172729670303137886),(995,3416373),(996,69827377897534),(997,64878434623524),(1000,68727664984172),(1001,208915598770235),(1002,4686036009554417606718),(1003,277332120513260106701752254508),(1004,8377618183791122047808766073937926),(1006,3547457),(1007,169328750534692),(1008,3481957),(1011,1139527816666636384),(1013,1085473625820504217),(1014,3383655),(1015,119989614136321549866778630),(1017,3416445),(1020,9999654962),(1024,1387164214124494889),(1029,106114550341728),(1030,1387137825644060713),(1032,508962287189925933),(1034,1720444885033271358),(1035,3547445),(1036,3501383071577974980467292127556326289148264452),(1038,4685981958109330366512),(1041,3449209),(1042,1507391),(1043,3383679),(1045,4612235519711716933680),(1054,6198831172425498492968),(1056,725163659357847616),(1057,1085478022927425689),(1058,3449189),(1062,4685765761137155276832),(1063,797230050293841964),(1064,3416421),(1065,68727664902247),(1066,106114751733918),(1067,12953567401),(1069,933444572279579254039859404806),(1071,8117526741073227325476),(1075,572025878931218477),(1076,12953313433),(1077,208915598639163),(1078,64875548508192),(1079,1711437685778587693),(1081,9445818454209255964768),(1083,9445872506201682804776),(1084,8892294524360522408032),(1085,11585127271180362227738),(1087,208915598630941),(1088,1085473625686220896),(1089,2531446),(1091,106115422945430),(1093,210565000568940),(1094,72844901930778955745534048),(1101,139104396091610),(1109,12617998511),(1113,486444288650395689),(1114,12550865071),(1115,208915598639155),(1120,14429790361),(1121,11806425167262682259485),(1122,3557179412),(1125,1753207),(1126,3080295),(1127,3080319),(1129,117660629598233),(1135,139103053758677),(1138,1387155418031357977),(1141,14429913241),(1142,1387141124380270633),(1144,118210252177561),(1145,8620657979698414902769169346240553),(1146,14430027929),(1148,140754468831445),(1149,14966800539),(1153,4612194984565083340848),(1154,4612235519711582486576),(1158,1228863),(1160,1139532766214004890),(1162,9335119975916029411356),(1163,10920927384338698674184),(1164,1153060607526346952),(1165,1711436584387567645),(1170,14093884498194169839678),(1171,881506403376827796856758509604),(1173,77380144830936419401334960),(1174,9335115467919967354944),(1178,131949784834093),(1182,138552827412505),(1188,1603350193598996516),(1189,196820501061639),(1194,111225344823623436009480237),(1197,14832099453),(1198,13134536690778379681813),(1200,208915733127260),(1201,1603340847750160425),(1203,1441187619047579689),(1206,563012082606710820),(1207,1860056470595788853),(1214,69827377856604),(1218,1085478023464353961),(1219,756688303839027224),(1221,7416419872882147139732),(1225,12752068761),(1228,105563317510208),(1233,756636626188566556),(1236,14631403572),(1239,4685765761137155244052),(1240,10920688686960572899353),(1241,119860459208768),(1242,14228717593),(1244,11806488200064876650521),(1248,1711436585059000412),(1249,14093884496544566927454),(1252,14093884491596093202491),(1253,64875548622880),(1254,119860459012136),(1258,1157564200911765568),(1259,1441187618846269481),(1262,911213333594110427042786172969),(1266,1387155418031357957),(1268,1441205211435089949),(1270,9335119974268372779052),(1272,1391671665263812649),(1273,1603340847750225961),(1274,1139541012482785324),(1275,1139541005369638956),(1279,138552693424252),(1280,1441214007528112169),(1282,563017030408970281),(1285,46732801245209),(1293,684579032150540312),(1294,1157494380983779424),(1298,1711436583582261277),(1299,1711436585461456925),(1302,12953542825),(1306,120960574914760),(1309,1603336997244936233),(1311,1153060607526346940),(1315,1603411766250217513),(1316,120960573808661),(1317,139102919499924),(1319,905319193217540233),(1323,1441214007527940128),(1324,14430044313),(1326,15237582629114894729310),(1332,10920927384338698674214),(1338,1441205211434917905),(1340,208915598762085),(1341,208915598680155),(1343,229255422976068),(1348,1878069770868596777),(1352,11363649242107258019859),(1353,12953518224),(1360,1711437685778554909),(1362,954846687443263509),(1363,990909022788296740),(1369,1612358493171146790),(1370,1153060608667246805),(1371,68727396466780),(1376,12953542840),(1380,563014832191479900),(1397,1711436584656314445),(1401,1441187617638162449),(1403,106114550341785),(1406,4686036006804833083421),(1408,14362091572),(1411,140754468577468),(1412,15385579921718139854884),(1418,1080956273908154417),(1419,12953551035),(1423,59380540940324),(1437,69827377799213),(1438,1441221706257014815),(1443,1441187617906696224),(1444,1139543212782469172),(1445,117659019255848),(1447,169330495365139),(1454,911225422852347120575190532112),(1470,9445872496304399974500),(1471,14361993268),(1478,999909078707388488),(1479,138552827412565),(1488,131957301805101),(1493,14020088513049668526157),(1503,851283137400242204),(1506,111225861386503995819302957),(1507,119861063262405),(1510,109961364021272),(1513,138551887888469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2292858 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f321edc3d30445 0xc2c1c543dd936a 0xf8e18580148717 0x12e41af81d70489) (w 0x1140ab830b0092 0xe6c1d0867b0efe 0xf9e1ed830500a6 0x1d441f184b907a9)) (q (w 0x1d3c182839707ba 0xf561ed83e7065a 0xc1411183b30029 0xd64182892a8447) (w 0x88c25d84b507aa 0x2ec143835a87b7 0xc141ed83b307a6 0xf9c15989fe87cf))) (q (q (w 0xf6c1d983d305da 0xc141ea8223035a 0xe8c02142238176 0x19c33642b3834e) (w 0xacc05d83a30d0e 0xbc2159c22307a6 0xacc37b8789154a 0xa4c1e983bb0176)) (q (w 0xe841cb8b8c8527 0x1412159c2930766 0x1e2439982b302ae 0xf4c02883b30176) (w 0x118c2c182930446 0x25f439942938446 0xf4c02882930a7e 0x88c23183bb0176)))) (q (q (q (w 0xbea149c32d061e 0x742159c22b10d2 0x1ebc3ca41d187be 0x1ccc1d183970d0e) (w 0xbc61b480bb00a2 0x6b426481c10489 0x1a1c3ca830b05da 0xd6405d83a3072e)) (q (w 0x70614982f1060a 0x52c182830b0091 0x2ec39989ff00a2 0xcb60e8878885e3) (w 0xcb21eac0bb0382 0xf5405d875b0742 0x1d8414082a4865b 0xa9602488690766))) (q (q (w 0x13241d982810315 0x18a20c5c2930092 0xc0407e43b38eea 0xf6e1d4868687ab) (w 0xa3a1f3c3a7034d 0xfa6285850f04a2 0xc21f5cbc50061 0xec43dc43ed903a)) (q (w 0x142c44d828e87df 0xfce19d816c87e3 0x1ac40b1837509c5 0xfca1fac6eb0c9e) (w 0x99c31487dd13d2 0xda4173829907ea 0xffe06284d900a2 0x66c211831f0b91))))) (q (q (q (q (w 0xeec16580df0322 0x21ec11a81f30672 0x70c41383810706 0x16ec3ee80790112) (w 0x4c44f489af109a 0x82c13384f1092a 0x19743a086fd0e2e 0x1441b484d907fe)) (q (w 0x93c1f8850e8113 0x37e19d809106f2 0x6e406283b30d7d 0x37c1cc873d0cb2) (w 0x24344e54191852e 0x4c426c8191013e 0xa0a0c8c29701be 0x9341138241022e))) (q (q (w 0x1f74357838f168e 0x233431481b9013e 0x37c09883870062 0x2c040288191052e) (w 0xf9c02880890322 0x37e4e480308113 0x24412b8a4b0c61 0x37606e8026822f)) (q (w 0x6461f08019022e 0x209c0c880df0dd5 0x152426c84e30c3a 0xc20c8c2970176) (w 0x99c278819b8f46 0x152402881910e2e 0x1c5a0c8c2970176 0x8d60ec808307da)))) (q (q (q (w 0x64411a82cf0dd5 0x64614b80bb0a92 0x138c312856b07d5 0xec431b423589b2) (w 0x214411a824d0612 0x136437e84e30c3e 0x2ec2a4805107c2 0x66a11ac191052e)) (q (w 0x98403c88c509a6 0x934318823b1496 0x6e420180308337 0xa0e14b800b0b8a) (w 0x1b0c2158775053d 0x138c43686290506 0x764041865d0e82 0x64411a800b0336))) (q (q (w 0x22405d83e10a92 0x22626c8051052e 0x197402f82830d85 0x67c38b819b0e82) (w 0xf8432e87410eaa 0x136427180510016 0x45e1f081168323 0x20c08b819b01b9)) (q (w 0xf842a484e30322 0x171426c80510176 0x142a08bc2970016 0x37419d819184ae) (w 0x138c041828f0d72 0x37626c82970952 0x23e405989191135 0x3742a480510166)))))) (q (q (q (q (q (w 0x37608b8051052e 0x45c06e83a50ea9 0x4ac01d85c481bb 0x2554175886d0d5e) (w 0x18942b5829703b2 0x10da08bc4d909c6 0x27a41fd812107c2 0x1bac13383391396)) (q (w 0x1f7430e88270d72 0x66e26c84e30c52 0xa6c2e2803b1629 0x1f7437582671372) (w 0xa5c26c84e30c52 0xa0e1d88a34846b 0xa3c1f08235049a 0x1441b481170336))) (q (q (w 0x152406e86f10dfa 0x93c1414117852e 0xd520cdc0510676 0xfac0cd423587aa) (w 0x138c312856b0dfa 0xa5c2a484d901ba 0x37c2a44117822e 0x209c08b86eb052e)) (q (w 0x136406e84e30c3a 0x37c14586f081bf 0x138a044c08901ba 0x1d1c33184d9033e) (w 0xdd206ec7030016 0x58c3ba828905a2 0x214431488170016 0x37e26c84e30c3e)))) (q (q (q (w 0xda41ba81690915 0x1b240dc839b0cc6 0x37438e84e301be 0x1e9c381800b0d0e) (w 0xda404486630e8e 0xf6a044c05109b2 0x37604487330142 0x37e1058a2d0e39)) (q (w 0x262a08bc0a10d0d 0x22c3438149045e 0x1c720cdc0790746 0x67e130827703e6) (w 0x198c16182bb029a 0x16441381c30e8e 0x1d6c4c2828c849f 0x67a141c16903ea))) (q (q (w 0x54407e82b9006a 0x198c1278283021e 0x187441381c30e8e 0x66c3c4807903ea) (w 0x138c31488170426 0x5a402c875b0156 0xaa434380810452 0x138c31488170426)) (q (w 0x1ccc06f87330156 0xdd4472811680b3 0x1ccc33180dd00b2 0x138c31488170112) (w 0xb0202cc0ab0f4e 0x28a06ec1af0442 0xb0206fc0ab1106 0x9ea08bc20702f6))))) (q (q (q (q (w 0x14fc024419b8616 0x74143419f82ae 0xc2f48006840f 0x1f744b381d30b2e) (w 0x1e01a804e8007 0xc3a127c1a3047d 0x6962858b07034a 0xc3a102c205049d)) (q (w 0x1a02127c1590522 0x287413d4283874e 0xa2e13489928513 0x4f40a6852d0ced) (w 0x24d4429413d8d4a 0xc2c37d8a348537 0x117c067804e8553 0xb4645a880a859f))) (q (q (w 0xa46148803701f9 0x5ec122823305f5 0xc7e1cf878285d7 0xd7c475818b0879) (w 0x5043b8827f0546 0x141c1ec831e8317 0xe7c1f240b7816e 0xa8e05b830f0a0e)) (q (w 0xc3c151805d0f05 0x9f4004405d816e 0xd041878a3f0f06 0x23b2004c05d0db6) (w 0xaf438b81af0d5a 0x17611586fd01e2 0x205c476809b0e2d 0x1dc427182bb0c52)))) (q (q (q (w 0x2ac115805d02a6 0x17636186fd0012 0x23b204dc4930239 0x17412487171106) (w 0x1bf400486c30156 0x282c12c878280bb 0x24215805d0d02 0xc2c3c740b78dfa)) (q (w 0x187c467839d050e 0x2dc12a82250f8e 0x1bf402e86810012 0x17434083a70d86) (w 0x2202ec0a10013 0x20446240b78192 0x1c5c10580a10d02 0x2dc12a824902a7))) (q (q (w 0xa0a004c0090dfa 0x117a004c00900ba 0x125202ec0d1076e 0x101427a8681073e) (w 0x95458b40b78012 0xc4e13083128547 0x2420283a7016d 0x23b45608716816f)) (q (w 0x1b0c4678629102e 0xa0c37e80a10456 0x120c1e384288707 0x12c4259845b0a2a) (w 0x15541a6812f03be 0x84c24e81f30c06 0x82c13785890fbe 0x17ac2b5862d0e2e))))))) (q (q (q (q (q (q (w 0x18940e18827102e 0x233c30e86290c4e 0x1bf405587410cba 0x1e94202813509ea) (w 0x41c00480b70a7a 0x2420283a70d02 0x2409a84050706 0x2241d681a48013)) (q (w 0x95c27a80090e5a 0xec41bc830e816f 0x95c05b82c70122 0x1cb437e800b0d02) (w 0x7418740b78012 0x9342248366820f 0x1cb404483ad0176 0x1c5a097c4f50012))) (q (q (w 0x1bf4045812f05de 0x50c06a412f816e 0x741dc80d5886e 0xd1c1268341061e) (w 0x1e0c0a1c3e10c7a 0x2c34083ad025e 0x2439680890dfa 0x230a097c0b709ea)) (q (w 0x1b0a0d2c0ab0b82 0x1a040d2c1a50532 0x1cb409781df8016 0x7ce37e80b70012) (w 0xb1c0f989f711f1 0x7ce004872d025e 0x1e92137c24d05e9 0x4bc0f980b3034a)))) (q (q (q (w 0x1cb40058681016e 0x176a05bc6fd0012 0x15ac0968b5d093a 0x21b42498817024a) (w 0x17c1b386290c4a 0x2ac3a0865d09c6 0x13d404483ad0dfa 0x2dc05d87a503b2)) (q (w 0x1b0a02fc0090e5a 0x2c340805f0516 0x2439680890dfa 0x13cc3a5405f89ea) (w 0xd2c1998469018e 0x12c42578755068a 0x9ac11684931316 0x98c13286c302ce))) (q (q (w 0x1edc40687df04c2 0x70c3ee88170ad6 0x1874314862500f2 0x21b427182ef0242) (w 0x1a0405587410cba 0x1e940ec83ad0016 0x1c5c10580b70176 0x1cb404486fd00be)) (q (w 0x1bf202fc4f50012 0x24396805f03be 0x1bf40058681092a 0x17c163836909ea) (w 0x2df2063c0090e5a 0x1254340412f947e 0xda427a86fd0016 0x24396805f058e))))) (q (q (q (q (w 0x9cc4c986c282cf 0x36c09882690062 0x1a04063812f02ce 0x13d404486fd0016) (w 0x1cb402f82c7016e 0x31c3d240098012 0x2637e80090166 0x17e18088fb01ed)) (q (w 0xb3a05bc2a70129 0x31e15f81fb03d6 0x243d386fd016e 0x21e396808702aa) (w 0x31a05bc2d7076d 0x1e0c08780b704ee 0x1cb40a88155010e 0x8dc14a8212810f))) (q (q (w 0x36e07e80c300f2 0x243d383270df9 0x43c048823481ef 0xd43fc80fc825f) (w 0x1bf410581550ee2 0x1c5c07b8783021e 0x59e3968151010e 0x1e407c811905a9)) (q (w 0xafc29681eb118a 0x3dc3c1810f02ce 0x54404387170416 0x21e37e872d02aa) (w 0x46614b83c304d1 0x1c5a0b3c0690d85 0x466021811901ee 0x1a020d2c1a30475)))) (q (q (q (w 0x59e37e800b02ce 0x4640d283270e2d 0x1e9c37e80870086 0x2c34081970012) (w 0x8fa043c6fd010e 0x25438b852d055a 0x243d386fd01ee 0x1cb40a88155010e)) (q (w 0x55405b827681ef 0xbcc47d8434816f 0xd5409780c101f2 0xeda08cc10f0122) (w 0x82c3b8803501b6 0x1bf413080b70e2e 0x884272815102aa 0x243d380870e5a))) (q (q (w 0x36e07b8783021e 0x1cb40d2c1550475 0x8ac08c40db81b6 0x1cb40a881550233) (w 0x76606d80f70f06 0x243d387c90f49 0x214233881883bf 0x23142c181c300f6)) (q (w 0x1d0432e85df0c3a 0x1e9c10587a509ca 0x1b8a03dc6fd0012 0x1e407c408583ea) (w 0x9b403d88c50186 0x82c0ec868103be 0x1e0c08780db0e2e 0x544110853f01ee)))))) (q (q (q (q (q (w 0x21c37e872d02aa 0x2874012816680f7 0x1d0432e80430786 0x1bf403d8297010e) (w 0x1a040cb80090f4e 0x10e37e807b0016 0x1ee15e81db0a59 0x10a043c1b50349)) (q (w 0x7b42ef40db863e 0x3de00487a70dfa 0x31e3968155018d 0x1cb4063824f016d) (w 0x3dc02140b781b6 0x2dc38b82830e5a 0x52414140b78086 0x2de3968043016e))) (q (q (w 0xe0406d8159061d 0x36c39681550522 0x31c0488282818f 0x1cb2063c0db0086) (w 0x2de05b80c7055e 0x4ec02781a30631 0x93c16340c7828e 0xb1c0b680b70086)) (q (w 0x2dc00586810086 0xc8408340438dfa 0x43c1aa843d086e 0xaf205bc1490442) (w 0x54411081b5048e 0x1d0432e809681b7 0x10c00487a70156 0x1cbc08340978dfa)))) (q (q (q (w 0x5743d28a1d086e 0x52c04b8783021e 0x1974396800b0d02 0x1e9c37e80ab0e82) (w 0x25e36180430012 0x1e9450582b30d01 0x1d0432e8783004a 0x10ac36180090f4e)) (q (w 0x25c0d780430dfa 0x21cc1d48754804b 0x1a0419f87a501ef 0x54401280b7021e) (w 0x1bf436180970442 0x9602180090f4e 0x1e0c01280690bd9 0x2154119827a812f))) (q (q (w 0x5440d782290582 0x72c4c940b78442 0x4ee04880298052 0x1cb404b800b0d02) (w 0x9637e8025016e 0x1e9c00186290189 0x10ac36180250012 0xb02001c0430dfa)) (q (w 0x6bc0a4822b0fd6 0xcfc3d2809782f6 0x243d386fd0d86 0xa0c001872d0086) (w 0xa643404003804a 0x1bf439680b78016 0x6a40018025028f 0x18a2001c0250006))))) (q (q (q (q (w 0x1cb405584e3024a 0x9636186fd0086 0xd5421b824700bd 0x50408788730122) (w 0x1e9429f815102f2 0x1e9c37e86c3067e 0x3da02fc0430012 0x1a041d18783021e)) (q (w 0xcfc3d2853f00be 0x243d3802502a2 0x10c37e86c30006 0x233421282b4804b) (w 0x10c396803104e6 0x1b0c00180090f4e 0x23ac0b8405f804a 0x3de02f822b0eaa))) (q (q (w 0x3dc060802b1525 0x17c0a4822b0122 0xa0c012839f0f06 0x5b43404025804a) (w 0x1cb41e1800b021e 0xc2015c0030dfa 0x1394021805f8536 0xe00487a70006)) (q (w 0xc29f887300a5 0x1a041d18783021e 0x9401581510142 0x9405b86fc8007) (w 0x6a4396402b8006 0xe01280030056 0x962ef80b90c3d 0x1d54171838b02e1)))) (q (q (q (w 0x10e04f83d08057 0x8cc00e8bc702c1 0x9a41b3827b035a 0x275c2aa40b786b2) (w 0x1c5c10584eb01fe 0x1e0c02182e5016e 0x205c579849d0362 0x18a430f81c30fba)) (q (w 0x1e9400586810c3a 0x1e9c0018025143a 0x19743a086fd0012 0x8cc17640b78056) (w 0x2ac05b84e28173 0x2de361872d0dfa 0xa4c15581070865 0x30611087530992))) (q (q (w 0xe1207bc22b1119 0x202c07fc30f07be 0xa24060801d035a 0xe8c3c1805306b2) (w 0x8843a980f70d02 0x943d280b7035e 0x1e9c00186c30cba 0x3063a086fd0012)) (q (w 0xbec07a809d110d 0xbf204ec22b0282 0x30404e8681073a 0x8840d780250f4a) (w 0x1d0432e86c3016e 0xc37e80090f4e 0xa4c12e879c816f 0x10ca017c38d005e)))))))) (q (q (q (q (q (q (q (w 0x1bd434040c18526 0x1ae116806a820f 0x1bf4092c00b0d02 0x92a0aec02b016e) (w 0x2c34081b9072e 0x58600487a70dfa 0x5740b088790f49 0x2c34081b9070e)) (q (w 0xae01580b70dfa 0xa1a0aec1af10ad 0x57439641618466 0x1a62015c0b70056) (w 0xdba05bc0ab0eea 0x1d4c446881704c2 0x233c3d2861d0c52 0x8ac24c8717004a))) (q (q (w 0xac36180b70e5a 0x1bf400487a70006 0x1a020b3c65d0e82 0x59e0b3817180a6) (w 0x3d42d1827505f5 0x943d2853f0282 0x2dc396822b1082 0x1e9c001802b0d86)) (q (w 0x19743a086fd0012 0x1ab4112417982ce 0x59c0bc8681032f 0xac00186fd0d86) (w 0x1bf4005810682cf 0x5c2083c1670eaa 0x59c083872d0142 0x197405b872c820f)))) (q (q (q (w 0xac37e80030e82 0x1ebc1528742816f 0x14fc14b822b1082 0x943d28359016e) (w 0x1e9c00186c30cba 0x41c3a086fd0012 0xf043eb8a5c82cf 0x233c2c181810c3a)) (q (w 0x2ac4ad843307f6 0xd6405b853f09ca 0x1d0432e80250f4a 0xac36181670d02) (w 0x1bf400487a70006 0x59c3408197020e 0xac37e80030d86 0x1bf4092872c816f))) (q (q (w 0x17a092c107016e 0xac00487a709ca 0x1a044608879024a 0x41c37e872d0016) (w 0x2dc0a9802b816e 0x21202fc0030dfa 0x8a413a864105a2 0xac516805e820f)) (q (w 0xc5c2ad402b816e 0x17ac24e84fd0ad2 0x187c31388170fe6 0x23341fd82ff156e) (w 0xf2404f8031071e 0xe643c7800b0d02 0xac361872d0cba 0x2ac00487a70006))))) (q (q (q (q (w 0x1c5a02fc7410dfa 0x5ec055804d0ba6 0x1b0c32e80250f4a 0xe9c340822b0e82) (w 0x1e9c01586fd0006 0x1e3a05bc05f0012 0x2dc07a83990bf2 0x1a043d2817b0282)) (q (w 0x1d0432e83a7004a 0x1e9c001802b0dfa 0x17e02f86c30012 0x17c05bc19d1541) (w 0x243d380030056 0x2610782d28007 0x17e00181470055 0xe00181a90055))) (q (q (w 0x17a015c009009d 0xa7c15040038006 0x1cbc16d405f8fba 0x51e048837f024b) (w 0x1c8c1d08045021e 0x1acc0d08731060a 0x1120a9c0030296 0xd6424d843d021e)) (q (w 0x1cc4182815305ce 0x1acc0a580030342 0xcfc37641538dda 0x1c07e41678e62) (w 0x1bfa003c2050632 0x49c37584eb10a6 0x1524001846f0342 0x5e60b1869a82e3)))) (q (q (q (w 0x86451d8377116d 0x205c42887f30422 0x2ac27186290c3e 0xc0bc869b0303) (w 0x293c038804e82f3 0x8cc24386e7035a 0xd6421e80490526 0x52c0b8830502f2)) (q (w 0x1c41d086b680e3 0x205c3f9830c82e3 0x18a430f83cb09ce 0x5ac2718ab70fa2) (w 0x1ad435780ab12da 0xa7418741798c92 0xd64024843d003a 0x17540bc4197860a))) (q (q (w 0x1c40b881970a92 0x232a038c14b0006 0x21cc09241718086 0x43c0a58305024b) (w 0x19ac2a4417986aa 0xd54165817102f2 0x1c60018071008a 0x74c02f85f71291)) (q (w 0x1c94357405f82be 0x1c402f8003032f 0x1c600180a502a6 0x54e1d683950321) (w 0x95c15b41918d92 0x7f20cec733075a 0xbc45c741a583ba 0x1e241d0875b06b2)))))) (q (q (q (q (q (w 0x6942a480bb02f2 0x67405280ab02c6 0x1c0a0cec00300e2 0x54e0ce807102a6) (w 0x6761d682570c79 0x54e03881530321 0x1c43d880830e05 0xed20c8c00302a6)) (q (w 0x6a60a583ad072a 0x47c00e83430221 0xf8c135801506ba 0xdac31184930c22) (w 0xc0a585490352 0xc7200ac3ad072a 0x6942fb86ed102e 0x18f40b882cb088a))) (q (q (w 0x1524022847306aa 0x2940c883ad002a 0x56001815302be 0x10f208fc0bb17a5) (w 0xc1408f83590382 0x43c0928354823f 0x54182811f008a 0x1aba00ac0710296)) (q (w 0x1b2405d849f0106 0x1c40a98015023f 0x68400140158006 0x49639886ed00e3) (w 0x6b437382ab1365 0x53c219804f003a 0xc144398359027e 0x8cc015413f821e)))) (q (q (q (w 0xc1421e843706be 0x11409f81888057 0x19c400181631416 0x1bb43998125002a) (w 0x4941d68054824b 0x602092c0150ce2 0x7a44ff866d02c6 0x1a1a0a7c3690746)) (q (w 0x21443bd415383d2 0x18a430f8375102e 0x2c27186730c8a 0x60611c80ab02c6) (w 0x540928003029e 0x53e1d18044824b 0xd64219830b0949 0xc140a7810f0312))) (q (q (w 0x54338812502ce 0x9ec0e282d482cf 0x234c0c4c30b07c6 0x59c39983ad072a) (w 0x2d1a0b3c0150ce2 0x2a242de85931362 0x17e0e9815f00be 0x54c0c8c00b0201)) (q (w 0xc092805f034b 0x1aba02fc167002a 0x59e33481258016 0x5600a805f0d66) (w 0xd6c1e983df1365 0xc2c2f1405f89ea 0xe5c1d087290e46 0x94398805f060a))))) (q (q (q (q (w 0x9637687210ca2 0x94022805f0701 0x17c012804510be 0x9ea012c6ed02c6) (w 0xc2c1f184370e32 0xdcc1cb8729075a 0x17c553804480bf 0x1ccc376816306e6)) (q (w 0x27c4074405f804a 0x1141a3863d08c6 0xeb402f81e90746 0x1bb40b180250e66) (w 0x12e02580b8804b 0x45421b806d02b5 0xf4437d830f07a6 0x9400a405f8616))) (q (q (w 0x9a412140258006 0x220c0b1840680db 0x544658b7f008a 0x2e602180450006) (w 0xc0c22081bf007d 0x1f742cb88451402 0x133c31c86351056 0x1404481812d0246)) (q (w 0x7742378253156e 0x10ca01fc3cd0742 0x1b9c111832b003a 0xe8c01f815281d3) (w 0x272c130827a807f 0xc2c024812100fe 0xe843048359060a 0xc00a803f0d0a)))) (q (q (q (w 0x9402283a30172 0xfe02280b907ee 0x289c37789dd0cb5 0x19ac5008a570606) (w 0x18942b585970342 0x21fc31487dd15e6 0x138c30f87f314f2 0x21ac1e7874a8173)) (q (w 0x1bac377864d13ae 0x29e443f8af30146 0xae360802a822b 0x28c37584650229) (w 0x2419b802a822b 0x205c30f87f3022a 0x5c427186290fba 0x2e42a483050006))) (q (q (w 0xfc00a800302e2 0x11ec55b402b804a 0x93431e40b9879e 0x21b40dd876e8243) (w 0x1d1c3c8849d14d2 0x165c40b81dd0e06 0x7c2096c4e30c52 0x118c4fa84af003a)) (q (w 0xeb41f083470ae2 0x165c2b58303025a 0x138c00686290c4a 0x3a2006c36903ba) (w 0xe6c3ad83590096 0xc1405d83e30f2a 0x1d6c0e8887281d3 0x2ec0d6839b066e))))))) (q (q (q (q (q (q (w 0xb94057412d860a 0x7c3ad835911e6 0x157c3f089170736 0x3a405181d30b62) (w 0x10c3ca812d06ce 0x2ec182870302c6 0x540b8800d0a92 0xc012802b007e)) (q (w 0xae0d08238801b 0x205c3f983510229 0x138c314861f0fba 0x1524182805f1196) (w 0xae0d282310056 0xa057c49306cd 0xfc00680150056 0xe743c9400d804a))) (q (q (w 0x1f410688c4804b 0x5ac43f8a790f32 0x2e430f885b0fe6 0x1374357802b89c6) (w 0x192435a80430d7e 0xfe001800d002a 0xbbc358824d0c15 0x10e1d686af0116)) (q (w 0xd0413d801d1399 0x10c1308045068e 0x2ac27186290f22 0xeb405d849f0d5e) (w 0x1ad400a803f0d92 0xc00686b30c92 0x5600686b302ce 0xc00a800d032d)))) (q (q (q (w 0x54001800d023e 0x1fcc3e98182801b 0x1bb405584e30c3e 0x5d4198401588de) (w 0xfe022800d1332 0x11e2021c4dd08f1 0xc14154411582ea 0x56e1cd8728823f)) (q (w 0x1cc409f8723023e 0xfc0878003002a 0x11bc2d6896c802b 0x4fe055802a823f) (w 0xc14185834f0551 0x1cc401f82e702b6 0x19443768015023e 0xbc391415b8006))) (q (q (w 0x47c398830502b6 0x1bb4328800d0006 0x234a0adc03f002a 0x47c398830500be) (w 0x1bb400a815b0ce2 0x5601f80030ca2 0x19c206ac3e101a9 0x7448880d500aa)) (q (w 0x6741a3812113da 0x5439983ad007e 0x12e0258172802b 0xa600680b10051) (w 0x43c0c48055894a 0x1c9437640d5807e 0xc06a83ad0e66 0x47c37640d5802a))))) (q (q (q (q (w 0x17c090c0390ca2 0x34001873300aa 0x15601f80d50052 0x1294185811303fd) (w 0x2ec1f083470b8e 0xa400a803f00aa 0xc140908732802b 0xc06a8015075a)) (q (w 0xf2c2ad4015801a 0x110c55b87d10fde 0x2d3c30f885108c2 0x11bc2718629102e) (w 0xfe03480448053 0x11401f83970b9d 0xd64060845c80ab 0xfe01f800c80bf))) (q (q (w 0xe8c32280290cd9 0xe8c001807f02a6 0xf72014c03f008a 0xe40fc830500be) (w 0x154185803f0052 0x12a014c045001a 0xdb4336404b86b2 0x1141d18029007e)) (q (w 0xe8c03481e88053 0xa60068029008a 0x1d6a01fc1a3025d 0x1fe41bf404b8096) (w 0x2b2416584d30776 0x1cda02ac66b0b4e 0x1fb44a5802b0736 0x6e401884e30c3a)))) (q (q (q (w 0xe41828179005e 0xa4006800300aa 0x18a44128790805f 0x8b43a3866309c6) (w 0xe409680e880d3 0xbc0dc813b00d2 0xec01481710006 0x12a017c015001a)) (q (w 0x1c940dc812d0736 0xbc0418039060a 0x5400680030076 0x1bcc50d402f8052) (w 0x1914339813f0ce6 0xbc34387250cda 0x644017866d0006 0xec11c402f802a))) (q (q (w 0xeb431e82570106 0x50a025c0bb0072 0x640804069875a 0xea034c06903d2) (w 0x30605d80390106 0x7a4095807f0cf9 0xe402580690182 0x54014802f0176)) (q (w 0x4f2006c003001a 0x14b200ac1550456 0xbcc16d402982c2 0xd5421e80b50642) (w 0x43c0a880910456 0x8ac01480dc805f 0x81c06b402982ae 0x27407a820900da)))))) (q (q (q (q (q (w 0x8ac0d782c1057a 0x1baa025c22102ae 0x14b4164406981be 0x1b60ab82210466) (w 0xa1a03fc75301ed 0x1c02036c22100da 0x6bc036407f80fe 0x3bc28e406d801a)) (q (w 0x8cc342824508de 0x8840e4852d0ea6 0x5440aa82be816b 0xfdc07f867a8183) (w 0x34110830b003a 0x30408f8685050e 0x19140d78163016a 0xc00682210cda))) (q (q (w 0x35e0d6811c81ab 0x1a1406a80dd9016 0x58c05a80c1023e 0x1b432281af0cda) (w 0x1b600682210006 0x2d611080290cd1 0x54a06ac8690a59 0x88405a806d0052)) (q (w 0x6bc0064029801a 0x1bac27586c680db 0x3419f832901b6 0x2d6001802902be) (w 0x1c02074c18d0005 0x3405a80e90566 0x12ba05ac06d0052 0x754544860f0136)))) (q (q (q (w 0x2d204dc47d0442 0x2d600680290096 0x10e2074c6e91209 0xbec1758233097a) (w 0x13ac074849f01df 0x36c35e86b100ce 0x72402586af005e 0x2d40d7822b0582)) (q (w 0x34110829702ae 0xbe001802908fa 0x10dc1ac830b0c35 0xeec06e8067887a) (w 0x11f411085af016b 0x19a417c868502be 0x34001802f0cda 0x204438e402f8052))) (q (q (w 0x1c0c115804b01b6 0x1ec419680ee8097 0x6bc11582c10096 0xa4017815302ae) (w 0xa600682210006 0xa400181a10201 0x3ac07f8792805f 0x7600e830b073a)) (q (w 0x72025c2210239 0x291c373401d8442 0x1f841ce8793035a 0x58c04082190b62) (w 0x8cc29680c10616 0x10bc4058221035e 0x34014802f003a 0x6b402540db8006))))) (q (q (q (q (w 0x7440580db0e02 0xa1c0068029005e 0xc6a00ec00d0442 0x884143802f8616) (w 0x76014801d001a 0x202c06683bb00cd 0x3411080090472 0xd92025c00308fa)) (q (w 0xe7438984eb016a 0xc2c012804b0442 0x74001800d0136 0x8841438029014a) (w 0x202c0244025801a 0xd640178245035a 0xea44b686b7093e 0x940d786af02d2))) (q (q (w 0x341108003003a 0xc2c49e401d8052 0x884143801d0052 0x9c375401d801a) (w 0x340ae801c804b 0x8cc216802c803b 0xd0418740298442 0xa1c36d80290a1a)) (q (w 0x88400e81af040e 0x185400e4029801a 0xa405d8714805b 0xbe00e800d0442) (w 0x2fc5d083250221 0xbc158802d01d6 0x66c0f482330052 0x6bc1158287040e)))) (q (q (q (w 0x7405d800d0442 0xe5404680fa801b 0x1b4006821e803b 0x341cf8044801b) (w 0xb6163800c8053 0x4fc376402f8d66 0x1ccc024c7210ca2 0x23a025c00306a6)) (q (w 0x4c16285d70792 0x111c53d820d116e 0x21443f988010432 0x187c235847b102e) (w 0x58c27184310c52 0x3444d440138156 0x2efc063823d0522 0xca033c09104d2))) (q (q (w 0x41407280e7001e 0x29d457581cd0e96 0x27a443f89c10542 0x1baa007c3c90262) (w 0x1fcc007806703ee 0x18a430f87dd0b0a 0x1bbc3268137018a 0x3400183690026)) (q (w 0x3c009866c801f 0xa41b4800d0006 0xe941ba400f8096 0x1c0c055816309c6) (w 0x198c1b4800d0006 0x2732007c00f0052 0xce04880c70522 0x18e440b85ef0425))))))))) (q (q (q (q (q (q (q (q (w 0x82c27587d30c5e 0x68c019404b8156 0x10c40b5804a8067 0xcc068823c8097) (w 0x1f7a019c2690346 0x187c40b87f301da 0x13ac062861d0c52 0x6da033c6490d6a)) (q (w 0x11f4062861f1612 0x19c358803302d2 0x1abc055802b0d5e 0x19a432486b50052) (w 0x3400786c90006 0xa61d3800c801f 0x31c003400f801e 0xae1f98044800f))) (q (q (w 0x3c0068671073e 0x58c05587ca8067 0x24b412680de80cf 0xe7c022806708c6) (w 0x3c001800d0dda 0x9a411340338066 0x82c3948707013e 0xc8a033c8b30732)) (q (w 0x19c231847313aa 0xcc376839f008a 0x3c001800d0ce2 0xb61b4802d0067) (w 0x19e1f980190cd9 0x774036c1310711 0x37c36b408d801a 0x4e43098ab50a0e)))) (q (q (q (w 0x19c04680e104a2 0x114019800d0006 0x19b2016c00f005a 0x19e163808302da) (w 0x19b45a4809106f1 0x38409c85710a0e 0x34163833b00ce 0xc0168033001e)) (q (w 0xb40e9800d00da 0xb600683a70066 0x95c28489150a15 0xbe016802e8067) (w 0x244287837905bd 0x19e33482570676 0x205c1bd826f0d61 0x21b431481e10fba))) (q (q (w 0x1ad405584e31396 0x3409880030c92 0x3c01780670d5e 0xb1a017c02d0d66) (w 0x127c128813910ee 0x1acc006800f005e 0xb1c359400f805a 0xda432480ca805f)) (q (w 0xc007802f0d5e 0x341d3802d001a 0xd2405784ac801f 0x68c0488006805b) (w 0x19440798706800f 0x205c30e87330e42 0xbe30f87f30c52 0x138a003c335000d))))) (q (q (q (q (w 0x1c0ba8043005e 0x1bb4338839f008a 0x1c84328813e800f 0xe9c39986ed000e) (w 0x1e007800d0006 0xec0558055058d 0x38a02ac59f0087 0xf14337856b005a)) (q (w 0x5ac31284e909ce 0x19ac3e88ac90096 0x2ac09f843109c6 0x19b4322867308de) (w 0x12a421d805506d2 0x3400780030086 0x38c53f402d800e 0x187c1e283bd09ce))) (q (q (w 0x138c55b87d102d6 0xec021c0ab0862 0xda4021866d06d2 0x12e11681928087) (w 0x1fcc43581270e16 0xec05584e30c3e 0x864106800080ab 0x1f62000c2110436)) (q (w 0x197c2bb8001075e 0x1cda000c7ed0156 0x15427b80011086 0x187c40b88510fe6) (w 0x2ac271861d0c52 0x10c1b481f90076 0x16a401e81e480ab 0x1cda01ec5d7027e)))) (q (q (q (w 0x1fcc53d803d0096 0x5d405584e30c3e 0xa844f481b30072 0xec09882ff0fba) (w 0x10c23d846b00aa 0x286a01cc039074a 0x1fcc32f87d909d6 0x18a430f8375102e)) (q (w 0x19cc05584e30c3a 0xf61b4866d0c8a 0x191401e813f0cd9 0xb1c1d280390ce6) (w 0x3c0068003005a 0xe943ad4007800e 0x1c14c8686805b 0x341d3800f001a))) (q (q (w 0x19c408a800e800f 0x341d3800d0732 0xb1c00c82388073 0x1c007800d0532) (w 0xe9c34340078072 0xf61cc84788033 0x3c021c2990019 0xc40d582388097)) (q (w 0x2c031405588fa 0x1c0a025c04b0472 0xa6402a86870016 0x3c00680030096) (w 0xe7c1ba4007800e 0x1c01c400f89c6 0xe6048898a800f 0x1a025c8690ec1)))))) (q (q (q (q (q (w 0x95415e4055812e 0x1c943d84067826a 0x1c040d7822b00ce 0x1c0a4800300aa) (w 0x1abc0af8b1e80ab 0x154033c47304b6 0x13a02ac0430006 0x6bc57b811710d2)) (q (w 0x1b606b804f8456 0x1c24f808d82f6 0x25e0d6804e811f 0x25c1cc88f10f25) (w 0x8ac0d78135023a 0x50400480f4812f 0x3a004c17b009e 0xb9c04b80090cc2))) (q (q (w 0x1c02004c15f09b6 0x1540478009011a 0x19c001800d000e 0x1b2004c0430006) (w 0x23d43c94043826a 0xb8c02187590736 0x1bc2021c0070012 0x10c12d804f874a)) (q (w 0x10e0018009001a 0x15605083a50d6d 0x13c02a818d0059 0x1c00680030086) (w 0xe9c03140098012 0x10e0068009005b 0x10c11c87250031 0x26004800d0006)))) (q (q (q (w 0xaec161814d03ad 0x2600480308087 0x1a12027c22b000d 0x2413e40558af2) (w 0x18ea033c007026a 0x240aa8149035e 0x19c2cf406d800e 0xe7c3c44067801a)) (q (w 0xfba033c00d00ce 0x2400381350db6 0x1c0ae86c8811b 0x62047c067011a) (w 0x19c046800d00da 0x6d4320823a80db 0x1b4047870301be 0x1c0018067011a))) (q (q (w 0x52403d40678012 0x7d4334406d8086 0x10e0aa806d0086 0x19a203dc39f0019) (w 0x236003804f0452 0x23e27580ab0b4d 0xa441b080350401 0x1564048803903ae)) (q (w 0x55435786f70073 0x6d42ac40978292 0xe204dc6bd0e22 0x26c4d1814902aa) (w 0x25c047814902aa 0x23c3374039893e 0x127c01c866d010e 0x1ec046804302f6))))) (q (q (q (q (w 0x24003800d0006 0x192409f403980ce 0x10e117805b0d6a 0x19cc02dc645027d) (w 0x174c012407b8cda 0x136055817b009a 0x127a04bc0ab1591 0x61c1e48097009a)) (q (w 0xc00680070012 0xe4046807b00ce 0x286a01cc0670006 0x138c31488170fbe) (w 0x19144c380ab027e 0x24027866d0ce6 0xe4001806702ea 0x524244871a809b))) (q (q (w 0x185c0aa806d02f6 0x205c3ef861f10a2 0x58c05584e30c52 0x13c043866e809f) (w 0x138c31488170fbe 0x422027c1630156 0x205c3f9804f0792 0x58c27186290c3e)) (q (w 0x23c437c404f8156 0x13c33681af0732 0x340018039009a 0xa40338009000e) (w 0xac1cf80ba800f 0x2600380890e66 0x1b2412a853d0af5 0x240a480a10456)))) (q (q (q (w 0xc742844009893e 0x18a42318817001b 0x1ccc2718b1f0166 0x1c001808909b2) (w 0x143419d859e8053 0x1b22015c2550a7a 0x2c7c231802b00b2 0x127c00381690052)) (q (w 0x1d6a015c0030012 0xb0406980398752 0x14fc10188810452 0x54c39986c902a2) (w 0x1c044802b0176 0x260188009093e 0x1cc439980b30019 0x118c31488170112))) (q (q (w 0x138c30f885113e6 0x36001800709b2 0xae12a853d0281 0x91c13a804b0571) (w 0x8ac0a4802b0e3a 0x1ec4151871a8097 0x205c476800d0096 0x1c26c84e30c52)) (q (w 0x2240148730801b 0x78c33d4029800e 0x23b40b483a70097 0x18a440b839f0032) (w 0x1364271861f10a2 0xa40f78003000e 0xc40018169001a 0xe840a38788801b))))))) (q (q (q (q (q (q (w 0xcb429f87430eb6 0x1d62014c14b0176 0x13620283a100ee 0x95402682590f0d) (w 0x3408d80290f62 0xa600380890012 0xcb429f88730071 0xe60a981510176)) (q (w 0x1ec412a825900a9 0x3408d80290072 0x2600380890012 0x3600388670005) (w 0x87438440098012 0x1bb412a80bb0a7a 0x1c0400380890e06 0x13643e840098012))) (q (q (w 0x1c272800308fa 0x3a004c0090053 0x13643288039874a 0x1c044800302d2) (w 0xefc32c800e809b 0x5a426c8399074a 0xe2007c0070006 0x5a400384d90cc2)) (q (w 0x3c02640398006 0x1361d385c4801f 0x214436887df0095 0x138c314861f102e) (w 0xe4007804d0032 0xc0b484d9073e 0x3e00680070012 0x1bdc55a88df06f9)))) (q (q (q (w 0x2a423182cb073e 0x284357815f12c6 0x138c30f88510a7a 0x1c04381803109b2) (w 0x3c00380890dda 0xa400782390006 0xd7c3b8809c801f 0x2ec29f832d087a)) (q (w 0xf84053401982ae 0x1f841cb87870073 0x9243c980a30b62 0x101424f80770f5e) (w 0x10dc52c82808097 0x1e1c1f089190b46 0x8ac02587590742 0x28400c87b1080a))) (q (q (w 0x55c004800302d2 0x3c00380890236 0x1e4360837e8033 0xc4410c82cb008a) (w 0x18e440b816904be 0x12e003800310de 0xdfa006c00d0031 0x1e2422382cb065e)) (q (w 0x5a405d832d0746 0xc36885b10fc2 0xe402a401982a6 0x1f8400c87b1080a) (w 0x54c08d86d10b62 0x5a400780070112 0x6600680090006 0x1b440128a2d0cd1))))) (q (q (q (q (w 0x205c02581690fbe 0x13944378a050c72 0xc003800d0032 0x1c0a004c00f0012) (w 0xc00380bb1676 0x2600780090e02 0x14fc0a8810f10e5 0x3e12a8258801b)) (q (w 0x1dc403780610039 0x8ac07882bd0586 0x660ab840504aa 0x7600180830011) (w 0x22437680a10471 0x18cc00e86af000e 0x2600380090006 0x10200ec0b10ca9))) (q (q (w 0xa4004403985c2 0xe7c0de80448013 0x61420684328053 0xd6404982930656) (w 0x14fc11483a90eb6 0x2ec34380bb0012 0x22408d86c90142 0x10624f80bb000e)) (q (w 0x4fc025c0651435 0x19cc00380090006 0x13602080530c8a 0x13602680530cd9) (w 0x124c1fd888b0a2d 0x24c166805f08c6 0x10427284d9009a 0x14fc00481f9000e)))) (q (q (q (w 0x1baa027c0a1093e 0x15626c86ed0a3e 0x17e37582670dd9 0x1bb409f80650305) (w 0x1c00487210ca2 0x148419c40618006 0x40a033c6eb00aa 0x171405d80610016)) (q (w 0x4fc0014061800e 0x104027806080db 0xe6c276404f893e 0x64c02780310372) (w 0x13c004849f045a 0x1860a5812e809f 0x18201fc14b007d 0x2232037c00902aa))) (q (q (w 0x14fc03780430316 0x24359883d0ea6 0xc0278041093e 0xfc3584043809a) (w 0x1ad4004873900da 0x10c271804d0c92 0x13c00384d90082 0x3201fc04f0d5e)) (q (w 0x192435a86af00da 0x127c01f8041009e 0x10c09286b28087 0x2732021c04f0cd2) (w 0x83418382d90756 0xdd41aa846b08f6 0x233c09f85830266 0x1ad400183690012)))))) (q (q (q (q (q (w 0xb9c02080070c92 0x13c3578043007e 0x1062dc8006807f 0x13601f80438006) (w 0x125c3ea818f1385 0x1fb423784e50012 0x18942b5861d104e 0xc00384d909c6)) (q (w 0x1432027c6510062 0x10141f08a3f13ea 0x322036c7030db6 0x2402c806f8db6) (w 0x166004806d000e 0x134029c05302a5 0x1e636d825880ef 0x1da041c5b90111))) (q (q (w 0x7439940878142 0xc02080070112 0x7601f8077010e 0xba2020c04d00b1) (w 0x27b45258241065e 0x1361f08309049a 0x143c231861913d9 0x214402686d304ae)) (q (w 0x177c314861f102e 0xf8400185c50012 0x10400380890e66 0x1c02080890dda) (w 0x208c22b84f8809b 0xc23784d9119e 0x1c25484f5050a 0x106020803f009a)))) (q (q (q (w 0x74020800900d5 0x28fc16f850c803b 0x10636d840507c2 0xc047811f1345) (w 0x1043648649007e 0x74357801d0012 0x10404186b28083 0x1c001803f003a)) (q (w 0x145c0858270803b 0x8c0e784ab0a32 0x111c238854b0042 0x85433184d30886) (w 0x37c04087df0fce 0x58c26c829706d2 0x21442cb861d104e 0x18a440b8a910c3e))) (q (q (w 0xc00e8007119e 0x249c38e402185ce 0x84007810f024e 0x187c40b885100a6) (w 0x2400388cf0c52 0x54c001801d02c6 0x9d44558046801f 0x4a40f340218c82)) (q (w 0x7c2d4857d122e 0xe4417b85cd0132 0x11340b782dd05c2 0xb2c2648493089e) (w 0xc4221844708c6 0x157c3f0839d0f2a 0x16ac2d8820b0fda 0x20401080a3004e))))) (q (q (q (q (w 0x58c00384d9052e 0xb9c0a98003003a 0x1ec41ac853f0ea6 0x14c007800900f2) (w 0x14c03c87b1001a 0x72007c009001e 0x191403e401f80e2 0x21fc53c82c50102)) (q (w 0x58c51d80b90432 0x30429f856c8043 0x1c2a011c00904ea 0x2405e80230752) (w 0x14fc13a80c08047 0x2f401186850cde 0x58c3ef8009003e 0x187c42887f30042))) (q (q (w 0x3c4678629102e 0xc00e800709b2 0xb9c33083748047 0x7c0108023001a) (w 0x187c40b88510fe6 0x58c00788cf0c52 0xc00384d906d2 0x5dc559400d803a)) (q (w 0xc0038497163e 0x18943f6856b0062 0x11bc007c8cf0c3a 0x360068238803f) (w 0x24010c49901bd 0x34010806c8047 0x10c004801d0006 0x1fc29f818a8043)))) (q (q (q (w 0x8ac24480df0e02 0x340ab801d0006 0x662010c0210012 0x49c08c402784ee) (w 0x34010815502ae 0x58c1fe400d8012 0x187c4288003003a 0x22439986ed119e)) (q (w 0x1a010c00d000e 0x74010846f001e 0x48c4e5400f8006 0x1c26c874b0f36) (w 0x28ec377403f8006 0x5f43264041858a 0x10401f80170036 0x1fcc2cd8af310fe))) (q (q (w 0x11ac3ee859710a2 0x160c05c86290c3e 0xc26c804909c6 0x8400e800d000e) (w 0x28ec5248218802f 0x18a440b810f02c6 0x138c376861f10a2 0xc00384d9003a)) (q (w 0xc200dc017001a 0x60201fc1630152 0x7400b801b06d2 0x21ec03340438006) (w 0xb9c1ac80c307ea 0xda403080f9024e 0x187441381c302ea 0x1364001801b09c6)))))))) (q (q (q (q (q (w 0x2440a5801d000e 0x5c08780430a92 0x3e007800d0012 0x17c02a817f1029) (w 0x258453c804108f6 0x3c0d185831476 0x1fcc02183550596 0x187430f882710a2)) (q (w 0x1364010801709c6 0xda400480070006 0x1712006c00d003a 0x3e003800d029e) (w 0x5e0038afd0005 0x155c2e683970071 0x214410a820d02ca 0x18a430f87ed102e))) (q (q (w 0xe8408d88cf0c3a 0x1bb404581c702c6 0x194439080450006 0x6e003800d00a2) (w 0x3402883310089 0x3e007801b000e 0x8ac36484050ec9 0x2400781570142)) (q (w 0x72419e849e8037 0x1c00180950b6e 0x14400d81870012 0x3c0ab8007001a) (w 0xc011800e8037 0x1c0c202827c803b 0x6c0078009003a 0x2b424986e68037)))) (q (q (q (w 0x9c130827906be 0x1c04375853f0332 0x209c3f981b1144a 0x25f430e861f08c6) (w 0x13640048017119e 0x6c1e68007001e 0x54a00bc00f02ae 0xa00dc0170746)) (q (w 0xe8c00b801b00f6 0x5c03786bc802f 0x6e0078009001a 0x195c001813f0ded) (w 0x3400d87890e76 0xe4c2b1401b802e 0x1b6c0b1844308c6 0x187c4288009001e))) (q (q (w 0x1cec0e38789119e 0x3437b80070cae 0x3e001801b002e 0x1c0c2b1805d13e9) (w 0x1c7200bc15102aa 0x32404281070626 0x3c0a8800902aa 0x1c467861d104e)) (q (w 0x1b2420280328037 0x6e00780090036 0x2ec29f83f90d91 0x240aa801b093e) (w 0x1baa00dc00f02a2 0x214083851b0626 0x3c0a8800902aa 0x273200ec01b000e))))) (q (q (q (q (w 0x33c2ec80fb006e 0x254047852d0d62 0x209c1dd801d0d5e 0x233c237861d12fa) (w 0x554001800d00a2 0x6c00781510012 0x2204357401d800e 0x55400e849f0b6e)) (q (w 0x6c00781510012 0xd8c4b787068037 0xe8c0a981b9024e 0x1bb435988cf0c3a) (w 0x6c003800d00a2 0x13a00ec009001e 0x7400680510036 0x52c1eb4021800e))) (q (q (w 0x24010884f012a 0x6c37686b3001e 0x1c00e800d00a2 0x340ca86208037) (w 0x7600d800f02a2 0x2400e8195002d 0x101400a4017801e 0x3c0048703003b)) (q (w 0x257426b4017802e 0x1c74278820b042a 0x21440b1881709b2 0x233c30f8629002e) (w 0x74003801b0006 0x3c1d181530012 0x241d181530912 0x5200bc00f02a2)))) (q (q (w 0xdc4225401d8a7e 0x5a010c61f10a2 0xc00d8007003e 0x98427d80ac803f) (w 0xa4c3a9853f0182 0x1364006800506ae 0x13d400781510012 0x6c467861d104e)) (w 0x8e00f8017000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,309078004857281910402145371086139588037322999169515544),(1,100),(2,8117522257818525302825),(3,126),(4,45),(5,4362510361),(6,1744992),(7,786461),(8,6936696432327499284508),(9,37782658542155397939404824),(10,1153027617746944028),(11,106111194366037),(12,1139516818865258524),(13,6443147304),(14,8892199922375168720924),(15,106110456168533),(16,113945243450313416339005481),(17,869296992865222741),(18,102261359853597),(19,77380144655277338343374892),(20,116558500995112),(21,1139543209829146652),(22,16979787873),(23,933482959032199898278952173621),(24,102),(26,79724055724060),(29,92919000735796),(30,864775247604744232),(31,55529901039657),(34,14228652116),(37,25257908095448602980815446258728763398),(40,14228119617),(43,16107044901),(45,45943793286274185831882776),(49,16979787800),(50,38388006913682753892818950),(52,837725059920764957),(57,513185690071592072441068811619086568357929),(58,103365905063980),(68,8523841601),(72,117108257234972),(74,53198639584143957704482860),(80,12953395353),(84,56631627382820),(91,69827377766429),(100,1139516821214666848),(106,106114751602732),(111,837725059585220637),(126,8117414157133011845148),(131,869297543761887276),(134,106113140441128),(147,12549718044),(159,4612140918277193048070),(162,1139543209425674284),(164,106113677860892),(168,106113677393948),(170,106115556016156),(172,121510733455388),(204,77380144655278989422886956),(207,8892330557007442681952),(209,103916398542876),(211,83571407069208),(222,954869234142969896),(227,314474552636889116590632837126),(252,132503030800428),(267,11363577193310118625316),(270,9445872508950462038068),(284,1245236),(299,139100904849436),(326,1157563658806485089),(327,1157557058515492961),(332,11342651489),(370,1753287),(390,63144577091458478169275069904367697924),(394,1139540462861123612),(413,139103053717532),(425,1135012670488444956),(431,132505178087520),(458,139103052759068),(499,83571407331393),(500,76472675522812218574643244),(505,139102516355100),(549,13134568224770857803817),(580,869297543158374444),(588,869297542688145452),(592,9445818439364909465644),(671,141303418986592),(676,16107700336),(705,8523849836),(717,1441221704109383721),(731,72844901795638525223673900),(764,118210453528729),(765,64987105284037425824145511),(766,72845197015620544632070284),(790,1139516821147426860),(860,1153060607123480620),(871,108861919510568),(877,139101174472748),(937,132504104607788),(947,63140905975318706502330627941512380422),(952,12953575568),(977,572024230469492798),(990,14094172729670303137886),(1006,3547457),(1007,169328750534692),(1014,3383655),(1017,3416445),(1035,3547445),(1043,3383679),(1064,3416421),(1127,3080319),(1138,1387155418031357977),(1144,118210252177561),(1146,14430027929),(1165,1711436584387567645),(1170,14093884498194169839678),(1189,196820501061639),(1214,69827377856604),(1266,1387155418031357957),(1338,1441205211434917905),(1408,14362091572),(1438,1441221706257014815),(1445,117659019255848),(1493,14020088513049668526157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2292858 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x7c011801d0e01 0x1c6a00ec009001e 0x740b185b70fbe 0x205c00781510012) (w 0x1c00b88cf0c52 0x7600f80030036 0x544004853f0941 0x23943804023801e)) (q (w 0x205c01180570d0a 0x7c00388cf0c52 0xfec0cf4023803a 0x9c130835f124a) (w 0x2426c853f0332 0x9e003800f02a2 0x9c38080730129 0x209c00f801d0046))) (q (q (w 0x5c27288cf0c3a 0x1c00680510012 0x5e00781510036 0x7600484630629) (w 0x214400e82170895 0x233c314861f102e 0x82c0018163000e 0x2409387070dda)) (q (w 0x340288733072a 0x3c00b801b000e 0x3402886ec803b 0xc3200fc017000e) (w 0x11ac00f816313ca 0x14400b86510e42 0x2eac3148817001a 0x6c271861f0fe6)))) (q (q (q (w 0x1c272800309b2 0x84376401f803a 0x1c26c84e312fa 0x34028801f0006) (w 0x1c00e80170036 0x240aa80c8802f 0x3c0068017008a 0x7603286f68037)) (q (w 0x1cec32b80030e22 0x1af4003801b0f12 0x11200dc00d002e 0x1af400d8009020e) (w 0x1200dc017001a 0x160228151072a 0x1400ec01d0f11 0x1cec32b80070e22))) (q (q (w 0x6c007800d002e 0x3c00481270006 0x5c00c8044800b 0x74002800f001a) (w 0x5c39d8657000e 0x1c42007c003001a 0x24002800f0932 0x160068017008a)) (q (w 0x3637c85f900d1 0xa007c00901a9 0xe7c0024017804a 0x440ac80d88033) (w 0x1dc413f803501fa 0x4614687530572 0xd42fe83a50e9d 0xa343a982b90ee2))))) (q (q (q (q (w 0x1c0aa8019000a 0x240a480150456 0x6c04880108037 0x540a4822b0912) (w 0x240aa8005000e 0x1a1c025866c8023 0xc00480110c8a 0x3c15c4011800e)) (q (w 0x1c4427887a304c2 0x18b401583f30f0e 0x55400c81490456 0x4403180070012) (w 0xe9c002400f8062 0x19ca007c00f0023 0x3c00280a1074e 0x1ad40b180a8802b))) (q (q (w 0xc3778031002a 0x1cca007c00f058a 0x1bb200ac0070112 0xec357401b801e) (w 0x29d459e8766803b 0x1400380030b36 0x1c1f38004803f 0x7600d801d0036)) (q (w 0x1f743f9894b003d 0x1874314861f0fda 0x6c018801d09c6 0x3c00a800709b2) (w 0x240d180748037 0x1c26c84e3005e 0x24002835303f2 0x3c00a846f0a92)))) (q (q (q (w 0x200ec0030036 0x205c42887f3074a 0x138c30e86290c3e 0x2c00384e509b2) (w 0x7400180050032 0x160c00780150036 0x60078015000e 0x412b833b07d1)) (q (w 0x1140028009000e 0x1bba000c019001e 0x439081a70016 0x1ad2005c007001e) (w 0x29437780130532 0x439080890016 0x140038003001e 0x14f410e40018032))) (q (q (w 0xe9c02d86868017 0xb400280010006 0xa3c35c400f800a 0x3c11c4013828a) (w 0x240098006801f 0x1ef44784013800a 0x246c1fd862f104e 0xe1c04f800d071e)) (q (w 0x1c26c80030002 0x284357822b000a 0x23d2006c0051602 0x2c04003809f0bf6) (w 0x5c38084f10062 0x1c0c36d862d0016 0x140038001001a 0x37c086400b8012)))))) (q (q (q (w 0x400183870bf2 0x1e5432c81c6801b 0x400380030d9e 0x3417280050732) (w 0x37c5a540178016 0x2c00680170c5a 0xc00080090142 0x52005c00f000a)) (q (w 0x360008003027e 0x3400980df0079 0x400586510dda 0x2e00780050006) (w 0x1c00181c70051 0x195c0078001000a 0x1bda006c0190016 0x18b43c440138032))) (q (w 0x6f4009800d01be 0xc007800b008a 0x2600080190012 0x1c00080b70111) (w 0xfc35a4001800a 0x1bbc00886730142 0x400482c50e42 0x6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h52 h58 h60 h64 h81 h90 h91 h105 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2292858 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1225,Z2392,Z3811⟩,⟨Z452,(R u91 Z1586 91),Z2776,(R Z3954 u114 114)⟩,⟨(R u7 Z713 7),(R u37 Z1882 37),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4030 u90 90)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3443,Z4133⟩⟩,⟨⟨Z153,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2439,Z3860⟩,⟨(R u91 Z538 91),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2832,Z3973⟩,⟨Z758,(R u101 Z1932 101),Z3247,Z4065⟩,⟨Z1122,(R u60 (R u44 Z2237 44) 60),Z3545,Z4152⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3883⟩,⟨(R Z598 u108 108),Z1657,Z2903,Z3992⟩,⟨Z790,(R u101 (R u71 Z2000 71) 101),Z3310,(R Z4091 u114 114)⟩,⟨(R u71 Z1163 71),Z2339,Z3619,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z363 71),Z1553,(R Z2722 u49 49),Z3931⟩,⟨Z663,Z1787,(R u57 Z3011 57),(R Z4011 u114 114)⟩,⟨Z878,Z2058,Z3339,Z4115⟩,⟨Z1202,Z2367,Z3742,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1231,Z2409,Z3821⟩,⟨Z457,(R u91 Z1591 91),Z2795,Z3959⟩,⟨(R u7 Z722 7),(R u101 Z1889 101),(R (R Z3206 u122 122) u125 125),Z4051⟩,⟨(R (R Z1020 u82 82) u83 83),(R u44 Z2175 44),Z3472,Z4138⟩⟩,⟨⟨Z184,(R u91 Z1425 91),(R Z2459 u64 64),Z3864⟩,⟨(R u44 Z559 44),Z1639,Z2859,Z3978⟩,⟨Z769,(R u101 Z1937 101),(R (R Z3260 u123 123) u125 125),Z4071⟩,⟨(R Z1126 u85 85),(R u60 (R u44 Z2243 44) 60),Z3551,(R Z4157 u114 114)⟩⟩,⟨⟨(R u71 Z321 71),Z1530,(R (R Z2566 u49 49) u58 58),Z3899⟩,⟨Z609,(R u37 (R u1 Z1677 1) 37),Z2909,Z3997⟩,⟨Z796,Z2028,(R Z3316 u124 124),Z4101⟩,⟨Z1182,Z2345,Z3641,Z1182⟩⟩,⟨⟨(R u71 Z367 71),Z1562,Z2757,Z3940⟩,⟨(R Z678 u30 30),(R u44 Z1820 44),(R u57 Z3111 57),Z4016⟩,⟨Z882,Z2117,Z3380,Z4119⟩,⟨Z1209,Z2371,Z3757,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2415,Z3828⟩,⟨Z479,(R u91 Z1597 91),(R (R Z2804 u114 114) u117 117),Z3964⟩,⟨(R u71 Z739 71),Z1905,Z3211,Z4056⟩,⟨Z1032,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3506,(R Z4142 u115 115)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1446 u90 90) u124 124),Z2477,Z3874⟩,⟨Z574,Z1644,(R (R Z2884 u52 52) u64 64),Z3983⟩,⟨Z774,Z1958,Z3293,Z4075⟩,⟨(R u7 Z1135 7),(R u37 Z2285 37),Z3568,Z4163⟩⟩,⟨⟨Z334,Z1540,(R (R Z2618 u49 49) u52 52),Z3909⟩,⟨Z635,Z1728,(R u57 Z2922 57),Z4002⟩,⟨Z800,Z2048,Z3322,Z4106⟩,⟨Z1191,Z2351,Z3665,Z1191⟩⟩,⟨⟨Z386,(R Z1574 u27 27),Z2765,Z3945⟩,⟨Z690,Z1856,(R u57 Z3118 57),(R Z4022 u90 90)⟩,⟨(R (R Z938 u17 17) u27 27),(R u44 Z2128 44),Z3386,(R Z4123 u115 115)⟩,⟨Z1215,Z2375,Z3776,Z1215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2427,Z3835⟩,⟨Z493,Z1614,Z2815,Z3969⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),(R Z3233 u64 64),(R Z4060 u115 115)⟩,⟨Z1076,(R u60 (R u44 Z2229 44) 60),Z3519,(R Z4147 u114 114)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1472 u30 30),Z2485,Z3879⟩,⟨(R Z594 u108 108),Z1653,Z2888,Z3988⟩,⟨Z780,(R u37 (R u7 Z1974 7) 37),Z3300,Z4082⟩,⟨(R u7 Z1145 7),(R (R Z2325 u105 105) u125 125),Z3613,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1547 u90 90),(R (R (R Z2697 u114 114) u115 115) u124 124),Z3923⟩,⟨(R (R Z651 u69 69) u73 73),Z1749,(R u60 (R u57 Z3000 57) 60),Z4007⟩,⟨Z804,Z2054,Z3328,Z4110⟩,⟨Z1197,Z2361,Z3679,Z1197⟩⟩,⟨⟨Z440,Z1582,Z2769,Z3950⟩,⟨Z701,(R Z1869 u108 108),(R (R Z3179 u58 58) u64 64),(R Z4026 u90 90)⟩,⟨(R Z991 u28 28),(R Z2142 u58 58),Z3420,Z4129⟩,⟨Z1221,Z2381,Z3784,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1226,Z2394,Z3813⟩,⟨Z453,Z1588,Z2778,(R Z3955 u115 115)⟩,⟨(R u7 Z714 7),(R u37 Z1883 37),Z3198,(R Z4032 u90 90)⟩,⟨(R (R Z1017 u82 82) u83 83),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3445,(R Z4134 u114 114)⟩⟩,⟨⟨Z155,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R u44 Z2440 44),Z3861⟩,⟨(R (R Z541 u67 67) u73 73),Z1634,Z2841,(R Z3974 u114 114)⟩,⟨Z761,(R u101 Z1933 101),Z3257,Z4067⟩,⟨(R (R Z1123 u82 82) u85 85),(R u60 (R u44 Z2239 44) 60),Z3546,(R (R Z4153 u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3886⟩,⟨Z599,Z1658,Z2905,(R Z3993 u114 114)⟩,⟨Z791,Z2011,(R Z3311 u124 124),(R Z4093 u115 115)⟩,⟨(R u71 Z1165 71),Z2341,Z3620,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1555,Z2753,Z3935⟩,⟨(R Z673 u30 30),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u64 64),(R Z4012 u115 115)⟩,⟨Z879,(R u57 Z2067 57),Z3341,Z4116⟩,⟨Z1203,Z2368,Z3746,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),Z2411,Z3823⟩,⟨Z459,(R u91 Z1592 91),Z2799,Z3960⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),(R (R Z3207 u122 122) u125 125),Z4053⟩,⟨(R Z1021 u83 83),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3488,Z4139⟩⟩,⟨⟨Z185,(R u91 Z1426 91),Z2463,Z3866⟩,⟨(R u44 Z564 44),Z1640,Z2863,Z3979⟩,⟨Z770,(R u101 Z1938 101),(R Z3262 u123 123),Z4072⟩,⟨(R (R Z1127 u82 82) u85 85),Z2276,Z3563,(R Z4158 u115 115)⟩⟩,⟨⟨(R u71 Z330 71),Z1534,(R (R Z2567 u52 52) u58 58),Z3901⟩,⟨(R Z621 u5 5),Z1712,Z2910,Z3998⟩,⟨Z797,Z2030,Z3317,Z4103⟩,⟨Z1184,Z2346,Z3644,Z1184⟩⟩,⟨⟨(R u71 Z368 71),Z1563,Z2758,Z3941⟩,⟨Z681,Z1831,(R u57 Z3112 57),(R Z4018 u90 90)⟩,⟨Z884,(R u44 Z2118 44),Z3382,(R Z4120 u114 114)⟩,⟨Z1210,Z2372,Z3762,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2418,Z3829⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R u91 Z1598 91),Z2806,Z3965⟩,⟨(R u71 Z740 71),(R u37 Z1906 37),Z3225,Z4057⟩,⟨(R (R Z1044 u5 5) u17 17),(R u44 Z2224 44),Z3509,Z4143⟩⟩,⟨⟨(R Z270 u5 5),Z1447,(R Z2482 u108 108),Z3875⟩,⟨Z575,Z1646,(R (R Z2885 u52 52) u64 64),Z3984⟩,⟨Z775,(R u37 (R u7 Z1962 7) 37),Z3294,Z4077⟩,⟨(R u7 Z1137 7),(R u101 Z2304 101),Z3570,Z4164⟩⟩,⟨⟨(R u7 Z337 7),Z1541,Z2692,Z3915⟩,⟨Z641,Z1729,(R u57 Z2925 57),Z4003⟩,⟨Z801,Z2049,Z3324,Z4107⟩,⟨Z1193,Z2356,Z3666,Z1193⟩⟩,⟨⟨(R u1 Z392 1),(R Z1579 u27 27),Z2766,Z3946⟩,⟨Z697,Z1857,(R u57 Z3124 57),(R Z4023 u90 90)⟩,⟨(R (R Z943 u17 17) u27 27),(R u44 Z2130 44),Z3390,Z4124⟩,⟨Z1217,Z2376,Z3778,Z1217⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u91 Z1373 91),Z2432,Z3854⟩,⟨(R Z519 u27 27),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2824,Z3970⟩,⟨(R u71 Z748 71),(R u37 Z1911 37),(R Z3234 u64 64),Z4061⟩,⟨Z1083,(R u60 (R u44 Z2231 44) 60),Z3524,(R Z4148 u115 115)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1495 u85 85) u89 89) u125 125),(R Z2486 u108 108),Z3880⟩,⟨(R Z595 u108 108),Z1654,Z2889,Z3989⟩,⟨Z785,(R u101 (R u71 Z1988 71) 101),Z3304,Z4085⟩,⟨(R u7 Z1146 7),Z2329,Z3614,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1549 u90 90),(R u37 Z2703 37),Z3925⟩,⟨Z652,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u60 (R u57 Z3001 57) 60),Z4008⟩,⟨Z805,Z2055,Z3331,Z4112⟩,⟨Z1199,Z2362,Z3691,Z1199⟩⟩,⟨⟨Z443,Z1583,Z2770,Z3951⟩,⟨Z702,(R Z1870 u108 108),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4027 u90 90)⟩,⟨(R (R Z992 u28 28) u52 52),Z2161,Z3424,Z4130⟩,⟨Z1222,Z2382,Z3787,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1227,Z2401,Z3816⟩,⟨Z454,Z1589,Z2793,Z3956⟩,⟨(R u7 Z719 7),(R u37 Z1885 37),Z3199,(R Z4033 u90 90)⟩,⟨(R (R Z1018 u82 82) u83 83),(R (R Z2168 u105 105) u122 122),Z3458,(R Z4135 u115 115)⟩⟩,⟨⟨Z163,(R (R u91 (R Z1392 u83 83) 91) u123 123),(R u44 Z2448 44),Z3862⟩,⟨Z546,Z1636,(R (R Z2855 u115 115) u117 117),(R Z3975 u115 115)⟩,⟨Z764,(R u101 Z1934 101),(R (R Z3258 u123 123) u125 125),Z4069⟩,⟨(R (R Z1124 u82 82) u85 85),(R u60 (R u44 Z2240 44) 60),Z3547,(R Z4154 u114 114)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1528,(R (R Z2564 u49 49) u52 52),Z3895⟩,⟨Z602,(R u37 (R u1 Z1666 1) 37),Z2907,(R Z3994 u115 115)⟩,⟨Z794,Z2023,(R Z3312 u124 124),Z4095⟩,⟨(R u71 Z1175 71),Z2343,Z3632,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1556,Z2754,Z3937⟩,⟨(R Z675 u30 30),(R (R (R Z1817 u67 67) u97 97) u115 115),(R u57 Z3106 57),Z4013⟩,⟨Z880,(R u57 Z2076 57),Z3352,Z4117⟩,⟨Z1205,Z2369,Z3752,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),Z2412,Z3826⟩,⟨Z460,Z1594,(R (R Z2800 u114 114) u117 117),Z3961⟩,⟨(R u71 Z733 71),(R u101 Z1895 101),(R Z3208 u125 125),Z4054⟩,⟨(R Z1022 u82 82),(R (R Z2218 u105 105) u108 108),Z3500,Z4140⟩⟩,⟨⟨Z186,(R u91 Z1428 91),Z2465,Z3868⟩,⟨(R Z567 u28 28),Z1641,(R (R Z2880 u52 52) u64 64),Z3980⟩,⟨Z772,(R u101 Z1939 101),(R (R Z3263 u123 123) u125 125),(R Z4073 u114 114)⟩,⟨(R Z1128 u82 82),(R u37 Z2278 37),Z3564,(R Z4160 u115 115)⟩⟩,⟨⟨(R u71 Z331 71),Z1535,(R (R Z2615 u49 49) u52 52),(R Z3903 u90 90)⟩,⟨(R Z625 u5 5),Z1724,Z2911,(R Z3999 u90 90)⟩,⟨Z798,Z2031,Z3319,Z4104⟩,⟨Z1187,Z2348,Z3651,Z1187⟩⟩,⟨⟨(R u71 Z369 71),Z1568,Z2762,(R Z3942 u90 90)⟩,⟨Z687,Z1845,(R u57 Z3116 57),(R Z4019 u90 90)⟩,⟨(R Z887 u17 17),(R u44 Z2119 44),Z3384,(R Z4121 u114 114)⟩,⟨Z1212,Z2373,Z3763,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1312 u28 28) u58 58),Z2420,Z3830⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1603,Z2808,Z3966⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),Z3231,Z4058⟩,⟨(R (R Z1046 u5 5) u17 17),(R u44 Z2225 44),Z3512,Z4145⟩⟩,⟨⟨Z287,(R Z1469 u30 30),(R Z2483 u108 108),Z3876⟩,⟨Z577,Z1650,Z2886,Z3985⟩,⟨Z777,(R u37 (R u7 Z1971 7) 37),Z3298,Z4078⟩,⟨(R u7 Z1139 7),(R u101 Z2311 101),Z3589,Z4167⟩⟩,⟨⟨(R u7 Z339 7),Z1542,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3918⟩,⟨(R (R Z646 u69 69) u73 73),Z1732,(R u57 Z2928 57),Z4005⟩,⟨Z802,Z2051,Z3325,(R Z4108 u114 114)⟩,⟨Z1195,Z2358,Z3668,Z1195⟩⟩,⟨⟨(R u1 Z395 1),(R u91 Z1580 91),Z2767,Z3948⟩,⟨Z699,(R Z1865 u108 108),Z3158,(R Z4024 u90 90)⟩,⟨Z970,(R u44 Z2132 44),Z3412,Z4125⟩,⟨Z1219,Z2378,Z3780,Z1219⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2434,Z3858⟩,⟨(R u91 Z525 91),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2829,Z3971⟩,⟨(R u71 Z749 71),(R u37 Z1913 37),(R Z3235 u64 64),Z4063⟩,⟨(R Z1097 u30 30),(R u60 (R u44 Z2233 44) 60),Z3531,Z4149⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1496 u89 89) u125 125),(R Z2487 u108 108),Z3881⟩,⟨(R Z596 u108 108),Z1655,Z2895,Z3990⟩,⟨Z787,(R u101 (R u71 Z1997 71) 101),Z3305,Z4087⟩,⟨(R u7 Z1148 7),Z2332,Z3615,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1551 u90 90),(R u37 Z2710 37),(R Z3927 u114 114)⟩,⟨Z653,Z1765,(R u60 (R u57 Z3002 57) 60),Z4009⟩,⟨Z875,Z2056,Z3333,Z4113⟩,⟨Z1200,Z2365,Z3696,Z1200⟩⟩,⟨⟨Z446,(R u91 Z1584 91),Z2771,Z3952⟩,⟨Z704,(R u37 Z1874 37),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z4028 u90 90) u114 114)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3433,Z4131⟩,⟨Z1223,Z2385,Z3801,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1228,Z2404,Z3820⟩,⟨Z456,(R u91 Z1590 91),Z2794,Z3958⟩,⟨(R u7 Z720 7),(R u37 (R Z1888 u5 5) 37),(R (R Z3205 u122 122) u125 125),Z4050⟩,⟨(R (R Z1019 u82 82) u83 83),Z2170,Z3469,Z4136⟩⟩,⟨⟨Z164,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2450,Z3863⟩,⟨Z557,Z1637,(R (R Z2858 u115 115) u117 117),Z3976⟩,⟨Z768,(R u101 Z1936 101),(R (R Z3259 u123 123) u125 125),Z4070⟩,⟨(R (R Z1125 u82 82) u85 85),(R u60 (R u44 Z2242 44) 60),Z3548,(R Z4156 u114 114)⟩⟩,⟨⟨(R u71 Z320 71),Z1529,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3897⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),Z2908,Z3995⟩,⟨Z795,Z2025,(R Z3315 u124 124),Z4099⟩,⟨(R (R Z1177 u83 83) u85 85),Z2344,Z3635,(R (R Z1177 u83 83) u85 85)⟩⟩,⟨⟨(R u71 Z366 71),Z1557,Z2755,Z3939⟩,⟨(R Z676 u30 30),Z1818,(R u57 Z3110 57),Z4015⟩,⟨Z881,(R u57 Z2080 57),Z3353,Z4118⟩,⟨Z1206,Z2370,Z3756,Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1296,Z2414,Z3827⟩,⟨Z462,Z1595,(R (R Z2802 u114 114) u117 117),(R Z3962 u90 90)⟩,⟨(R u71 Z736 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3209 u122 122) u125 125),Z4055⟩,⟨Z1025,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3501,(R Z4141 u114 114)⟩⟩,⟨⟨Z187,Z1437,Z2470,Z3873⟩,⟨Z573,Z1642,(R (R Z2881 u52 52) u64 64),(R Z3981 u90 90)⟩,⟨Z773,(R u101 Z1940 101),Z3292,(R Z4074 u115 115)⟩,⟨(R u7 Z1132 7),(R u37 Z2281 37),Z3566,(R Z4161 u115 115)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1536,(R (R Z2616 u49 49) u52 52),Z3907⟩,⟨Z628,Z1726,(R u57 Z2919 57),Z4001⟩,⟨Z799,Z2033,Z3321,Z4105⟩,⟨Z1189,Z2349,Z3663,Z1189⟩⟩,⟨⟨(R u71 Z370 71),Z1569,Z2764,Z3944⟩,⟨Z688,Z1848,(R u57 Z3117 57),(R Z4020 u90 90)⟩,⟨Z924,Z2126,Z3385,(R Z4122 u115 115)⟩,⟨Z1213,Z2374,Z3775,Z1213⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1313 u30 30) u58 58),Z2424,Z3833⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1606,Z2811,Z3968⟩,⟨(R u71 Z745 71),(R u37 Z1908 37),(R Z3232 u64 64),(R Z4059 u114 114)⟩,⟨(R (R Z1049 u5 5) u17 17),(R u60 (R u44 Z2226 44) 60),Z3515,Z4146⟩⟩,⟨⟨Z293,(R Z1470 u30 30),(R Z2484 u108 108),Z3877⟩,⟨Z584,Z1651,Z2887,Z3987⟩,⟨Z778,(R u37 (R u7 Z1973 7) 37),Z3299,Z4079⟩,⟨(R u7 Z1143 7),(R u101 Z2317 101),Z3610,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1546,(R (R (R Z2695 u114 114) u115 115) u124 124),Z3921⟩,⟨(R (R Z647 u69 69) u73 73),Z1734,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4006⟩,⟨Z803,Z2053,Z3327,(R Z4109 u115 115)⟩,⟨Z1196,Z2359,Z3670,Z1196⟩⟩,⟨⟨(R u1 Z396 1),Z1581,Z2768,Z3949⟩,⟨Z700,(R Z1866 u108 108),Z3166,(R Z4025 u90 90)⟩,⟨Z971,Z2135,Z3415,Z4128⟩,⟨Z1220,Z2380,Z3783,Z1220⟩⟩⟩,⟨⟨⟨Z141,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2435,Z3859⟩,⟨(R u91 Z529 91),(R (R Z1631 u28 28) u64 64),Z2830,Z3972⟩,⟨(R u71 Z751 71),Z1931,(R Z3236 u64 64),Z4064⟩,⟨(R Z1102 u30 30),(R u60 (R u44 Z2235 44) 60),Z3534,Z4151⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1497 u85 85) u125 125),Z2560,Z3882⟩,⟨(R Z597 u108 108),Z1656,Z2897,Z3991⟩,⟨Z788,(R u101 (R u71 Z1999 71) 101),Z3306,Z4089⟩,⟨(R u7 Z1149 7),Z2335,Z3616,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1552 u90 90),(R u37 Z2716 37),(R Z3929 u115 115)⟩,⟨Z657,Z1773,(R u57 Z3010 57),Z4010⟩,⟨Z877,Z2057,Z3335,Z4114⟩,⟨Z1201,Z2366,Z3710,Z1201⟩⟩,⟨⟨Z450,(R u91 Z1585 91),Z2773,Z3953⟩,⟨(R u7 Z707 7),(R u37 Z1875 37),(R (R Z3183 u30 30) u58 58),(R (R Z4029 u90 90) u115 115)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2165 u105 105) u108 108),Z3439,Z4132⟩,⟨Z1224,Z2388,Z3810,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
