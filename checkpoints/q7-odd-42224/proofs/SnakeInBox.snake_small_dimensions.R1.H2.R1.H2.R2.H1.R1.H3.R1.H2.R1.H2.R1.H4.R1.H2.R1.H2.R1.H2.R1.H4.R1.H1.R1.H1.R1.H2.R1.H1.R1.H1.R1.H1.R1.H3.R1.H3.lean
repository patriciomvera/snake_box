import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s830222 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 125908377247941) (lf 3227993) (lf 9518817198302440767492)) (node (lf 117110136283269) (lf 1810525) (lf 131952670539816) (lf 117110136283269)) (node (lf 6778331173) (lf 16712016103) (lf 131955623329876) (lf 6778331173)) (node (lf 169328347742228) (lf 141304224768237) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 73735) (lf 1925315) (lf 3441021) (lf 73735)) (node (lf 10330573015638421454868) (lf 1008927827197329612) (lf 1695926) (lf 10330573015638421454868)) (node (lf 127005875314855) (lf 15772442795) (lf 16644866148) (lf 127005875314855)) (node (lf 855785096552431766) (lf 141304224686305) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 630797) (lf 15101206733) (lf 1884295) (lf 630797)) (node (lf 10671579287) (lf 1153045214430625952) (lf 131953878499386) (lf 10671579287)) (node (lf 12819243183) (lf 139104127590605) (lf 12819243183) (lf 12819243183)) (node (lf 7010609527555859234970) (lf 3244303) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 10403111059) (lf 117112082825364) (lf 125354526933016) (lf 10403111059)) (node (lf 123705863954585) (lf 1044961022799544484) (lf 1753295) (lf 123705863954585)) (node (lf 7583703057) (lf 137454121795762) (lf 7583703057) (lf 7583703057)) (node (lf 21475344432) (lf 3506485) (lf 21475344432) (lf 21475344432)))) (node (node (node (lf 1597587) (lf 8486466157489704943750) (lf 3514795) (lf 1597587)) (node (lf 1237015) (lf 68725987057749) (lf 102266661453876) (lf 1237015)) (node (lf 6778429477) (lf 16175145189) (lf 15302574180) (lf 6778429477)) (node (lf 846777897163571364) (lf 141304224653533) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 1368199) (lf 14832771277) (lf 3383707) (lf 1368199)) (node (lf 828750302635278472) (lf 123710025162911) (lf 15302312036) (lf 828750302635278472)) (node (lf 6715398561535624495238) (lf 8389501035) (lf 16913318012) (lf 6715398561535624495238)) (node (lf 136901614297269) (lf 141303889133792) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1695889) (lf 8855446076609906966672) (lf 2031751) (lf 1695889)) (node (lf 14966579351) (lf 15772475619) (lf 1753283) (lf 14966579351)) (node (lf 16040452267) (lf 1974385) (lf 16040452267) (lf 16040452267)) (node (lf 9224227823600260169882) (lf 3490073) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 3556941843) (lf 118211594469526) (lf 138548666662936) (lf 3556941843)) (node (lf 123156108083344) (lf 1071984270166999238) (lf 15302516836) (lf 123156108083344)) (node (lf 12282405043) (lf 17181909176) (lf 12282405043) (lf 12282405043)) (node (lf 565315) (lf 3375425) (lf 565315) (lf 565315)))) (node (node (node (lf 4630585349) (lf 127557309087940) (lf 3457393) (lf 4630585349)) (node (lf 118209782161559) (lf 8389369941) (lf 123157382692916) (lf 118209782161559)) (node (lf 99517145063557) (lf 15638241449) (lf 16913186940) (lf 99517145063557)) (node (lf 846777897163456660) (lf 1153060609606910172) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 9740061023700435124228) (lf 8707854109071898083468) (lf 1597575) (lf 9740061023700435124228)) (node (lf 3959644179) (lf 12986944727638820388896) (lf 16912924796) (lf 3959644179)) (node (lf 10920940892388331913224) (lf 68726792429645) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 136901614280873) (lf 3416479) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 1695903) (lf 14698602707) (lf 12215058456) (lf 1695903)) (node (lf 2214846489) (lf 1603340847951945764) (lf 15302418532) (lf 2214846489)) (node (lf 1450033) (lf 9445818464107210014928) (lf 1450033) (lf 1450033)) (node (lf 1564735) (lf 3522845) (lf 1564735) (lf 1564735))) (node (node (lf 29138736029701) (lf 189122443157588) (lf 11274838056) (lf 29138736029701)) (node (lf 11476983971) (lf 1908841) (lf 16107823216) (lf 11476983971)) (node (lf 12550856883) (lf 16980599003) (lf 12550856883) (lf 12550856883)) (node (lf 1859779) (lf 3506497) (lf 1859779) (lf 1859779)))) (node (node (node (lf 13221568645) (lf 12175328519692063703106) (lf 3187075) (lf 13221568645)) (node (lf 7895918115861830975622) (lf 123709890928845) (lf 16644472884) (lf 7895918115861830975622)) (node (lf 1026913085091496068) (lf 16712016041) (lf 16644833376) (lf 1026913085091496068)) (node (lf 101717107859607) (lf 1153060608667254972) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 11342585993) (lf 1827023) (lf 15033491552) (lf 11342585993)) (node (lf 1279072873855746060) (lf 141302345474257) (lf 14362820666) (lf 1279072873855746060)) (node (lf 8560118005452542083208) (lf 139104127639781) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1116994424494424216) (lf 3547567) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 10805715081) (lf 1531274456747122708) (lf 13892780056) (lf 10805715081)) (node (lf 2214797329) (lf 128108474179749) (lf 16107724912) (lf 2214797329)) (node (lf 401425) (lf 2056419) (lf 401425) (lf 401425)) (node (lf 105015911309487) (lf 3375413) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 117110136283283) (lf 14832853147) (lf 14362673192) (lf 117110136283283)) (node (lf 29139809902627) (lf 15638257893) (lf 14363033684) (lf 29139809902627)) (node (lf 1482805) (lf 2072701) (lf 1482805) (lf 1482805)) (node (lf 13758931077) (lf 3391829) (lf 13758931077) (lf 13758931077))))) (node (node (node (node (lf 1335429) (lf 125908377182341) (lf 3408225) (lf 1335429)) (node (lf 810731505810817156) (lf 68725987057755) (lf 16644374568) (lf 810731505810817156)) (node (lf 29139809902597) (lf 136904835915945) (lf 16644735060) (lf 29139809902597)) (node (lf 103916265447589) (lf 141304224768221) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 188423) (lf 1925339) (lf 3473789) (lf 188423)) (node (lf 10330573015638421438472) (lf 1135030266232520908) (lf 14228570196) (lf 10330573015638421438472)) (node (lf 100617059360931) (lf 1941613) (lf 138553766936676) (lf 100617059360931)) (node (lf 855784546461073558) (lf 141303956250849) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 9961593105864873607174) (lf 16175079633) (lf 16107044871) (lf 9961593105864873607174)) (node (lf 12819095707) (lf 15504023779) (lf 16644522042) (lf 12819095707)) (node (lf 16040468655) (lf 1135037413930598604) (lf 16040468655) (lf 16040468655)) (node (lf 9224227824150620029098) (lf 3326231) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 7748434236364146507923) (lf 120960574849172) (lf 15436283928) (lf 7748434236364146507923)) (node (lf 123705863905425) (lf 1062975421309026468) (lf 15033172047) (lf 123705863905425)) (node (lf 132503030849705) (lf 141303956185273) (lf 132503030849705) (lf 132503030849705)) (node (lf 21475344416) (lf 3522869) (lf 21475344416) (lf 21475344416)))) (node (node (node (lf 1597603) (lf 15637995717) (lf 3391845) (lf 1597603)) (node (lf 1252017190627065862) (lf 6510321749) (lf 13893009460) (lf 1252017190627065862)) (node (lf 55528894275589) (lf 132506789388457) (lf 1884374) (lf 55528894275589)) (node (lf 846777897163571348) (lf 141304224653501) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 1630343) (lf 14832738501) (lf 10200743943) (lf 1630343)) (node (lf 828750302635262088) (lf 1008928926708908190) (lf 1884342) (lf 828750302635262088)) (node (lf 8486285992611741450374) (lf 68727060930661) (lf 16644964464) (lf 8486285992611741450374)) (node (lf 101717107875993) (lf 3195139) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1302663) (lf 14430150867) (lf 16912539772) (lf 1302663)) (node (lf 14966841503) (lf 15504007331) (lf 15033172035) (lf 14966841503)) (node (lf 12819226791) (lf 13577312604388730732592) (lf 12819226791) (lf 12819226791)) (node (lf 139100906021045) (lf 3522841) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 46732801122323) (lf 122060220711062) (lf 98967321215016) (lf 46732801122323)) (node (lf 11208532131) (lf 1044962122311188646) (lf 1884239) (lf 11208532131)) (node (lf 12550840499) (lf 16712007864) (lf 12550840499) (lf 12550840499)) (node (lf 1614019) (lf 3408193) (lf 1614019) (lf 1614019)))) (node (node (node (lf 4630814725) (lf 127556637982856) (lf 3482023) (lf 4630814725)) (node (lf 118209782145171) (lf 123709890978005) (lf 125356405981236) (lf 118209782145171)) (node (lf 125906229469349) (lf 16712081641) (lf 125359358771296) (lf 125906229469349)) (node (lf 101717107957927) (lf 1153060609606910140) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 9731907717) (lf 663631) (lf 1695879) (lf 9731907717)) (node (lf 119857371898002) (lf 141302345490653) (lf 12482797626) (lf 119857371898002)) (node (lf 101716705222823) (lf 8389501029) (lf 101716705222823) (lf 101716705222823)) (node (lf 136901614280857) (lf 3449251) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1695919) (lf 14430134419) (lf 102264782405656) (lf 1695919)) (node (lf 270361) (lf 1603338648727093284) (lf 1884227) (lf 270361)) (node (lf 3288719401) (lf 8892402629997261095088) (lf 3288719401) (lf 3288719401)) (node (lf 516155) (lf 3424553) (lf 516155) (lf 516155))) (node (node (lf 46732801155093) (lf 1794139) (lf 11274936360) (lf 46732801155093)) (node (lf 15235113123) (lf 62129454227497) (lf 2031695) (lf 15235113123)) (node (lf 12282388643) (lf 16980598971) (lf 12282388643) (lf 12282388643)) (node (lf 1613893) (lf 3522881) (lf 1613893) (lf 1613893)))) (node (node (node (lf 11074183301) (lf 1695949) (lf 3219847) (lf 11074183301)) (node (lf 1253401) (lf 139103322218709) (lf 138550545711156) (lf 1253401)) (node (lf 1368103) (lf 16040960235) (lf 138553498501216) (lf 1368103)) (node (lf 855785096552530086) (lf 778303) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 11342651529) (lf 1958095) (lf 15301640199) (lf 11342651529)) (node (lf 2214846487) (lf 1153045214564942032) (lf 123157785346106) (lf 2214846487)) (node (lf 8560118009301034107016) (lf 139104396091621) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 172627486793770) (lf 3178761) (lf 172627486793770) (lf 172627486793770))) (node (node (lf 11879456905) (lf 1531272257522401300) (lf 116558433779736) (lf 11879456905)) (node (lf 53328528744465) (lf 130307497435301) (lf 2031683) (lf 53328528744465)) (node (lf 925745) (lf 2056403) (lf 925745) (lf 925745)) (node (lf 105015911309471) (lf 3391797) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 99516071190661) (lf 16846151899) (lf 123156577386536) (lf 99516071190661)) (node (lf 3557072931) (lf 136905372803303) (lf 123159530176596) (lf 3557072931)) (node (lf 20669964324) (lf 25502392428) (lf 20669964324) (lf 20669964324)) (node (lf 15369674949) (lf 3424597) (lf 15369674949) (lf 15369674949))))) (node (node (node (node (lf 1597573) (lf 8412670172895966150788) (lf 3440993) (lf 1597573)) (node (lf 954846693886673028) (lf 68725718605909) (lf 138549740404776) (lf 954846693886673028)) (node (lf 55528894308389) (lf 15638257833) (lf 138552693194836) (lf 55528894308389)) (node (lf 103916265447573) (lf 141304224768189) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 1122439) (lf 1053962173398220994) (lf 3506557) (lf 1122439)) (node (lf 828750302635278484) (lf 1826911) (lf 1753270) (lf 828750302635278484)) (node (lf 127005875298467) (lf 68727060930667) (lf 16108011632) (lf 127005875298467)) (node (lf 101717107974313) (lf 141304157634800) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1302673) (lf 15101206673) (lf 16107233392) (lf 1302673)) (node (lf 14966579355) (lf 15772459235) (lf 138550948364346) (lf 14966579355)) (node (lf 11745452199) (lf 132507192090855) (lf 11745452199) (lf 11745452199)) (node (lf 9224227824150620029082) (lf 3408153) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 1220629) (lf 122060220809414) (lf 131951596797976) (lf 1220629)) (node (lf 123156108132504) (lf 1062977070777794724) (lf 15034081376) (lf 123156108132504)) (node (lf 132503030800529) (lf 17181909224) (lf 132503030800529) (lf 132503030800529)) (node (lf 175926021586976) (lf 3359035) (lf 175926021586976) (lf 175926021586976)))) (node (node (node (lf 873787397950718084) (lf 15637995657) (lf 3424613) (lf 873787397950718084)) (node (lf 100615582834835) (lf 68725987057741) (lf 116560312827956) (lf 100615582834835)) (node (lf 99517145063587) (lf 16712016101) (lf 16107880560) (lf 99517145063587)) (node (lf 828761849185206420) (lf 141304224522429) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 1122313) (lf 15906480325) (lf 11274616839) (lf 1122313)) (node (lf 1269787) (lf 53332555800609) (lf 16107618416) (lf 1269787)) (node (lf 1384489) (lf 7584194661) (lf 138554572243056) (lf 1384489)) (node (lf 136901614297257) (lf 3227907) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1433735) (lf 14698586323) (lf 92369177608216) (lf 1433735)) (node (lf 1318945) (lf 8634112179769926238370) (lf 15033983072) (lf 1318945)) (node (lf 16040452263) (lf 141303419363537) (lf 16040452263) (lf 16040452263)) (node (lf 12685099188) (lf 3391773) (lf 12685099188) (lf 12685099188))) (node (node (lf 3556974613) (lf 999917328870719638) (lf 12215189544) (lf 3556974613)) (node (lf 11476967587) (lf 1071984270166769830) (lf 1884367) (lf 11476967587)) (node (lf 12148170915) (lf 140754200363192) (lf 12148170915) (lf 12148170915)) (node (lf 1630403) (lf 3440961) (lf 1630403) (lf 1630403)))) (node (node (node (lf 10000343173) (lf 127557309087880) (lf 3252619) (lf 10000343173)) (node (lf 118209782210711) (lf 139103322218715) (lf 15436513332) (lf 118209782210711)) (node (lf 125906229436549) (lf 136905372803241) (lf 15436873824) (lf 125906229436549)) (node (lf 105015777091751) (lf 1153060609606779068) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 10268778629) (lf 1712335) (lf 1753223) (lf 10268778629)) (node (lf 6241394715) (lf 141302345490641) (lf 12482895930) (lf 6241394715)) (node (lf 6789194545579406164104) (lf 132507057873125) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 136901614182553) (lf 3482023) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 927837191354318982) (lf 8043744303020015894674) (lf 10201096216) (lf 927837191354318982)) (node (lf 270353) (lf 1603340847750348836) (lf 1884355) (lf 270353)) (node (lf 7583703087) (lf 9445818464106941382832) (lf 7583703087) (lf 7583703087)) (node (lf 516143) (lf 3457321) (lf 516143) (lf 516143))) (node (node (lf 5704687637) (lf 14967087323) (lf 13892911144) (lf 5704687637)) (node (lf 8338730055520019054755) (lf 132506789404901) (lf 2031823) (lf 8338730055520019054755)) (node (lf 12282388627) (lf 16846250171) (lf 12282388627) (lf 12282388627)) (node (lf 14295867589) (lf 3195211) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 13221666949) (lf 1794255) (lf 3391869) (lf 13221666949)) (node (lf 48930482233365) (lf 139103322218701) (lf 12483739706) (lf 48930482233365)) (node (lf 100616656707747) (lf 16040943843) (lf 15436906596) (lf 100616656707747)) (node (lf 855785096552530070) (lf 141304224751857) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 6198790635083801870468) (lf 1712209) (lf 15301927012) (lf 6198790635083801870468)) (node (lf 6375596055) (lf 1153045214564941984) (lf 125356808634426) (lf 6375596055)) (node (lf 7315218469) (lf 132507057823949) (lf 7315218469) (lf 7315218469)) (node (lf 172627486793754) (lf 3162383) (lf 172627486793754) (lf 172627486793754))) (node (node (lf 10134659219) (lf 120960574963908) (lf 14362542104) (lf 10134659219)) (node (lf 6509830169) (lf 1062977070778040516) (lf 2031811) (lf 6509830169)) (node (lf 3288670225) (lf 1859795) (lf 3288670225) (lf 3288670225)) (node (lf 105015844126878) (lf 3424565) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 117108257235077) (lf 14967070875) (lf 125355600674856) (lf 117108257235077)) (node (lf 55528894275619) (lf 16175145191) (lf 125358553464916) (lf 55528894275619)) (node (lf 20669964308) (lf 25502392412) (lf 20669964308) (lf 20669964308)) (node (lf 14295801989) (lf 3490133) (lf 14295801989) (lf 14295801989))))) (node (node (node (node (lf 1335443) (lf 15503909063) (lf 3490145) (lf 1335443)) (node (lf 954862087049461892) (lf 8389369947) (lf 12215287860) (lf 954862087049461892)) (node (lf 3557072901) (lf 136905372803301) (lf 15034138720) (lf 3557072901)) (node (lf 101716973625493) (lf 139105067180221) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 1237127) (lf 7315628109) (lf 3539325) (lf 1237127)) (node (lf 828746454143238280) (lf 123710025195735) (lf 15033876576) (lf 828746454143238280)) (node (lf 127005875364007) (lf 68726792478821) (lf 2031846) (lf 127005875364007)) (node (lf 101717107974297) (lf 141304157569248) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1433745) (lf 16174948497) (lf 2031623) (lf 1433745)) (node (lf 12819095703) (lf 15369789603) (lf 1695939) (lf 12819095703)) (node (lf 12819226795) (lf 1080995317913600174) (lf 12819226795) (lf 12819226795)) (node (lf 9224218816401005428890) (lf 3424537) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 29138736029715) (lf 122060220809366) (lf 16644243480) (lf 29138736029715)) (node (lf 123156108132496) (lf 128108608413863) (lf 15301640271) (lf 123156108132496)) (node (lf 97318457376912) (lf 140754200363192) (lf 97318457376912) (lf 97318457376912)) (node (lf 21475229728) (lf 3350935) (lf 21475229728) (lf 21475229728)))) (node (node (node (lf 2483101701) (lf 15637979273) (lf 3457381) (lf 2483101701)) (node (lf 118208171548823) (lf 8389402717) (lf 14362771508) (lf 118208171548823)) (node (lf 125906229436579) (lf 136904835899561) (lf 2031830) (lf 125906229436579)) (node (lf 846776247694688404) (lf 139104127525053) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 22541666230281) (lf 15906611405) (lf 12482723847) (lf 22541666230281)) (node (lf 3959676955) (lf 12986944728738600517664) (lf 2031798) (lf 3959676955)) (node (lf 10920940892388331929636) (lf 8389533805) (lf 16913465468) (lf 10920940892388331929636)) (node (lf 136901614297241) (lf 3252619) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1433759) (lf 14295916691) (lf 98966247473176) (lf 1433759)) (node (lf 270367) (lf 1876069) (lf 15301640259) (lf 270367)) (node (lf 16040583343) (lf 141303419347153) (lf 16040583343) (lf 16040583343)) (node (lf 16912982196) (lf 3490077) (lf 16912982196) (lf 16912982196))) (node (node (lf 5704458261) (lf 53332287332377) (lf 102265856147496) (lf 5704458261)) (node (lf 15235063971) (lf 1071983720075411622) (lf 16107044943) (lf 15235063971)) (node (lf 12148170899) (lf 16980599019) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 3473729) (lf 1728707) (lf 1728707)))) (node (node (node (lf 11074084997) (lf 127557309071496) (lf 3449251) (lf 11074084997)) (node (lf 6715326495144419672198) (lf 139103053766869) (lf 131953475846196) (lf 6715326495144419672198)) (node (lf 810740302977712260) (lf 16175145129) (lf 131956428636256) (lf 810740302977712260)) (node (lf 105015777091735) (lf 1139548160517701820) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 10268844169) (lf 1695943) (lf 15033171975) (lf 10268844169)) (node (lf 1279072873855795220) (lf 141302345490593) (lf 116560715481146) (lf 1279072873855795220)) (node (lf 8560118009301034123428) (lf 139104396091627) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 833265998702641304) (lf 3514795) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 3288473613) (lf 1744981) (lf 10201194520) (lf 3288473613)) (node (lf 794657) (lf 13134568226422339960868) (lf 16107044931) (lf 794657)) (node (lf 401449) (lf 9445818463007429755056) (lf 401449) (lf 401449)) (node (lf 516127) (lf 3391789) (lf 516127) (lf 516127))) (node (node (lf 99516071190675) (lf 16846135515) (lf 116559507521576) (lf 99516071190675)) (node (lf 1351717) (lf 136904835916005) (lf 16913129596) (lf 1351717)) (node (lf 12550824083) (lf 16846119099) (lf 12550824083) (lf 12550824083)) (node (lf 15369609413) (lf 3342673) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 13221798021) (lf 1925327) (lf 3416479) (lf 13221798021)) (node (lf 10330320810210796666888) (lf 139103053717709) (lf 1491023) (lf 10330320810210796666888)) (node (lf 100617059377319) (lf 16040943787) (lf 131956697071716) (lf 100617059377319)) (node (lf 828762948696850582) (lf 141304224751841) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1155085) (lf 12396716465226540220432) (lf 1884167) (lf 1155085)) (node (lf 12819112095) (lf 1153045214564843680) (lf 15436562490) (lf 12819112095)) (node (lf 1351139265060569100) (lf 139104396091597) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 105016045559979) (lf 3211535) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 10403094675) (lf 120960574963860) (lf 123155503644696) (lf 10403094675)) (node (lf 6509830161) (lf 1062977070778040484) (lf 16913031292) (lf 6509830161)) (node (lf 7583703081) (lf 1728691) (lf 7583703081) (lf 7583703081)) (node (lf 175926021586976) (lf 3473717) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 117110136316053) (lf 14698569883) (lf 15436415016) (lf 117110136316053)) (node (lf 3557105701) (lf 132506789404841) (lf 15436775508) (lf 3557105701)) (node (lf 169328347742228) (lf 208915598770268) (lf 169328347742228) (lf 169328347742228)) (node (lf 15369543813) (lf 3539285) (lf 15369543813) (lf 15369543813))))))
set_option maxRecDepth 524288 in
private def p830222 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x137626e817c887315bc21c431b8636179a2f6c15f0aa1179e2f3843889b3057c26c45eb82020b422f4c19b033e031c04cc05d0131179e2b785b309290c6e1ce831b095a179624b85e1835210f4292431b863612742f084888bc70fac1fc84de8bc3176425f45db812a0aac13244df84de01bc14582588637131c26f831b0bb6142a2efc14b0255177616182f705bd176e18d848f0bb306a421e45d785ee0daa2cec1a906d50c6e0af839f063612540d481690ba60dac2ec80f70bae063406e826f00ca079c2ce83ed078e169c044819d029604ac00380030109176617881d3092a05a40d4815f073e11041f683c707a604bc08d819f0112145403785a68ba70c341b5431b8636174a2ebc1010a250c6e18d843d0352040424945d586b20d6c175819904d1174e18d839f0602057c21e82070352124424980dd03a60bcc0f283eb07da102c1e9813086370e74110c2f7058610f410381c105d200a40cc8127024a16241a3825304420c6c0ff82dc8ba306a40b481888a73074c22044df82be0e7c25380dd03a607941f583ed08160f4c25584a506020e7410384d509520bcc0808130829b0ba4175814d068d04c6098802d042607cc16944d5840e0b0c0e082e9029a0d1c094831b01d60b7a263c453098e135226ec53507d613660e981e0898f074c26344d5889e1144268c1a908c610f6180836a81b7001421e402f805e036c05144cd8a2e10d428a44c980120f9a263c44108970fac29a854e888b01cc0be444182ae078221ec00b0012104a21cc365060212aa21ac39d08670bec1b2443186b6097a214c2c506c10036222800c883710e420d441588961052209c4490825104621a84108803110420043e7887a0f9a112c433044907b601581ec841308dc10443c388660f0a112c4310449002e0058224800b0014112400980120892006c4d90019106e266800c882b137c006441389ba0032208c4c90019100626a800c87cf134400643c3898e00320f6c1ed001907be0f7800c83d707ac00641f183e200321e0c3e7078508fe20a84008003106c000422b88261042021c3c1008500c62e2822a80430084018423383e214e2045c233047d008e011808a86db0e8c1b6403d804a00f204cc0270131025e0138096825700a40954129805204a2155c239055509560f78254868f08ec1a342cd83e20b32104c1ed041109f611c827c8757081c1744075852201d2000c3ab00010f9621483e48b9f024c0ce45cd812a06722e5c54b03011726048826a8b8f1134082846086ab041428f407580ea163a047c08f055209aa13cc20704d509de13b8279038908ae2e3822a840b07ac102422b86aa0d5c117831b044908a611582290421171e0f581ed0421171611d823506a9170e16182e88b830c2416e458f82fa0f761ee858f06f916fe04482a504cd16f6134826b04a20aaa0c8c1b1032116ee1b5836906260e9a2dcc10505e604c22acc1a90ab1162e125825e8b07067c0ce814b0b05105e20b858b06f9063e130835f031d16de0e881a28b6b06341af82608b0310141584417851209621b6c31306d90f562c083d487970cac1bd43c7882e0f1a1dcc3b907950efe1df80428b670c041b243b5876a0f522d8c12103350ebe1d7813087a7105c1e943af875e0f4a2d7c093033d16b61ad85ab812209a22d4c02d0261169e13780dd01411696048819c8b4707440cd45a1861a0d9212dc07304b5167e08e819a88130d6c2c943c988120f2229cc359058a14e41c8459d833e066c04481d101c702840ef83af078d038607080e28b3702440cf41c18586081c17c82ea81d30c0407440c1838607041bb80c10165166606e856506f5165e039818085770b0c0fd82f905c10a9e15382ba8b2b0a9c128826482c7058c02a459383ea09722c8c0910b11163e20b842081d3081c2c4835d05d50396072804501d109f6062827d0555163624c81050a41162e21083fb882e0fea1e7c2c705bd0ede1db83ce8aff0c4c1b243bd877a096a20fc2c305b90f3620f83cc87b70cec16f422d845a08ac1c843b183020ec41ed42498afe084c10a81f704911626103826887630ec42b0458786660dea2a3c54705ad16160fd82e08a7705fc29d82d28b0702fc02a4581876a0f7a2bfc235046e08521e8c3b907a1102e20f840a8afb04340c4457b82da06221ebc41f07ad15e60b780770315151e2a3840a8aef14d41f54575848608522b9c1fb05ba0d7412e457184860b02206c417081915be0d483688adb0bdc1b2456b858e0b821fac0d303c508660218219077e106c1fa45698336067c06380988acf0a6c12f45658a86079a203c409080d0b6616c82608ac706cc1b5441d855e107420f84028ac30fac0f3455f849609a22aec16f00f2062a2adc15b03cd15660b4819c8aaf0dcc1b0455587da079a2a9c1570aa3034c0f3441982fa0f8e1dc83e287fb092c13243bd87fa0f821ddc29106f9038e07180548063010c01883bd08320eea2a7c0ff02f5153606e81e28a970ecc21043fd876e0ff22a4c0dd0a89151e20f83ea8a8b078c1be854387d6150620f841c8a7f06bc1b4436783520d9a29ec31506cd0ebe20b83ec875b00041d783ac8a770f7c207c413081d0fce1dc83f287f3107c1fc4539852a0a74112453785360e421d9c3b307b914d620f83da8a6706c41b5422184420032298c1fb04b9) (ReplayFast.packedGroup 6 0x5f420e837c857f0f4c159825e80630e8c1218211042a006401e805900b60fdc15f82750061032612583fd0abe0f4c064825f04ea0aaa211c3a306c9027604e849c861f0c3c1b5441d80ca0a0412f4417877e0004033c06702f9027604e85f6864b0a24039858e851b10642134283820a108c16b427185e609c2098c289082d028620e837c813b04c426284bf09820c9422983a3097612e404e83130b3a0dac24481ad08de15ac25b824b0142019412f8261050207ec1be84bd084e041430640a181ba15ac25b824b085e12cc25a80a105020a341418531097a04140c083b307da108405e8327864e0dea050c37d014210922b5c28900e6105a25fc4bf0971100e3008402897f0c9422984bf06d606b423785ed097e16742448131098a170425e832508a60fac2b585350a8203dc1be8597050212dc305c24b0a61170609884c5097e0dac2ce81ad0912132423744bf86c61702192c1af0b810ab617d836a84e30414097409d813a170211fc31906d5027609884c5035e114c0d48489035a11bc21784b3096a182c25e809d06fa0a0425f828f09760e8c260815f047e019403984b703f6098a11fc131098a12d4259842f013a0df41bd818107660fb41d881e107660fb406c842f096a179c11f82270262131425982ad09760e8c2608325017a0a1413844bf8262131425a84b3085e06b423781a9091206bc229809d06f60c8c30584bd01ee12fa04ec42707e60f8c06c817b020603e40be8067013a0eb42f381e28c170414225860a8c1b0f8c0bd460b820a04c4262842f096612d41bd837d06560c9c198828109820e8c25d826f050612e425b80bd0496097c1f580650a6a06022f5c35d0b5515ae1f58541026213141bd8323065612f425fc5dd097d1556147837c89ab0c1c2b543d384d20994064805d012d04c62e0860d026217dc2e08363073a130409682f3097e12f425c822109a904c62fb85c1073a13042f584bb0c1e057c24e81af08a603742aa849d0972183c1e9840d097e17dc1ce84c102be17041b182070c16088409884bc8c1f1704306c46f035a1272305c5c1035212240d680ff08dd173613582690b7a0d7c06585cc8c1305840f3415583aa05540f24607849609722e0c5c106d501f603e82610032029a302c29704bd180e0fe825c875f055c1d7460187f209622ffc0dd03cd17f606e81e48bf70dbc1c945f78b820d922f5c5a30b830c0425f45bf873e0da22dac20300360b922d1c39f06c90f6e2ef8558878b06cc1b443bd85360e7c1ca416f82d206a40c5838d06d101c60c685b502de05b403843af875e079a12dc1fb04c105961b78360810f0c2c1ed4071840607aa009c087014d004618c8532801f01c400780a3078a14d41fc817f0026096a007c00f00220ef20b1c16502c516661d1857e877b0ef40bf44078236168a050c3c9080e02842df82ae8ae3090c10b456582d2069c0cf454b8122157a2a4c17302ea07aa29cc1fb05c2147e1ae826089bb15941bf4415882a0ccc211c40f08460dea264c32b020a0dec225c54b02f5105619985ea87ef0e8c2b843f1861a16721ebc09304a616221e6c30109290f1e1448548878315941be4219840e141a068c1570b3102f606c80d0817702ec05e82ae81a3054c10c80d103ae078a0a9c15303aa078206cc15d01b2079a1ccc2c305f20b7a1cbc4f7001600140048414870f0cec1c8431b86360cec1a084f100160014004800c8637147c274833f0016001426442b183de07c41b040b185f21352011c023090a120c236846f016211ac0d4843d08fd02c623b844d00e602c41b2813f860211fa058c39f0bea11ea011c0230962141423484c50a5e02c4296813f093608c60d481f786260daa09fc52d00e604fc0fb85710a3507de03985f4827f0e8c2fa851a816312c405881a9087a14a2058c4690a0a126c039802f0989008e18d84c30046055c24c84670a0601cc26e404181120282017c15f09b9008e2338503004600bc295815701a6079c1f583f9008102be0fb85c08083137c2b88518807f13d41cc8395066e0cfc1b880da805f008c26184f508ce01041ac836f06e2036c057838702be074c1fa852707d60fbc1eb840b045600bc29082f3065a04041a5813f007e0b5a057c4670986008c020836f09ea0dc406d839906460d04290810105e6074c2fb8440808312bc0b483910646057c06981e707d6102c020852101170bcc2f54041872213d4225402f83ee0be416e40238986119c28183970a560e8428c853907d60fb41f883cd078e101c13780dd00de0a2c2d3802f016e02e415880af01620104045802307820fda01fc03f03e608f41184397895e130c1cb852105e614e419681010bef0fac20582d0872f0e5c17c8526872f05a41cb83850716149c16182df06c20454087841304a6143a1cbc4f50bee0e5c1ac836f06e20b740fb80da8bef13d41c0844b86820ce406d844b06c20b0c293444b84a2143a18dc31b08b6128c2fb848d089612dc246845b0bf614042fe84fd0a7204142bbc57702f517f619d81cd073117ee246855182be153c29a83eb0aa1112e1cf839d09f614040af80dd0896079a2fbc1a9098f10f427f431b898e17dc18d42ef85de13b22fcc17d03a617c22fbc15700e6034c2f745f583a617ce0be80dd0be315dc0f145db8bb609a22f7c0ff0761179e0ea81d70085)) (q (ReplayFast.packedGroup 6 0xdec1be83270662016c28384370996138c2538219017a09cc14285db049613ea02dc05b074610ca018c2070061016e27784d708860a1c05e402f846a00bc29783150a3500be157823500b600bc28a839f06ca05fc28e830704731544292417f805e08e411a8515073e0d94178810502fe0f7c1d9840f07da0b44191839106e6130c26c82d8847301940398238805f08d4096802f086a0d4c30382ef09f6129c266811700e608842898219020a0bcc0bf83df0602084c1da85a886a710d419ac5510a1900be11a802f0636141a017c235025a026c0bc802f094e06dc2df402f886a07cc11a802f00e60c6c26682210a260414179853a805f08d41eb802f06370e7c2d9402f899a13ec125858b00ca007420d817305960d841b9802f0975016e15782350a32149c28784af00b6140c306816584ba159c00e83d7040e07d4209859501b605cc165816480b7143c29382350a3204b404d831b040e16542a8852b07420d1419b82fd0486036c10a835703f2016a18dc44507660fb41ef83b5095e026c09681790372143c29382350a320c6c2908207068614ac26c833502e2130a1a1c2fd0486084219ac15f04e2101c19f431b8a4e10742a8852a85ff05c42db42af855e0bfc29783158b321544296430f8afe14b217fc29d052a0bbc293850f01b615441a2852a85df154416cc39f06ca0c042cc8524855f08d428c851b0aa2133211dc5270a1e12bc30685030b12081c06f802707fa176c13d827506c2097412f801d0a9108e6285858b09fd08d607f823483cb037430d83ff07f60fcc20281e4846b01b411a41e5855e0e6c0f242378a4e143c0e08520846b03740ab83b0843f074c0f1413382e2067a06fc2cb06ba081c2c483fd0bb6009c13a85c0809313d427680490941025e18181b506d501c606f86088093012423a812106061862024c4f5009208d427440498092122c03884f70992025a038c0490916087c04b839f09ca035c0af81e707d614d42768133025213a2024c04909d9014e03f81b30ac601c416c8051821e045412781ee8093014c10f812d046e01440248239047613dc1cf838d0396039c27083fd004609ae0d9843c847704cc274809702330bcc20a4053825a128402981a902d2174408c818a846b04cc276411980360464099845302560f0a08cc2370476046407580ef05dd087e250821f0ade122a10fc4ed026613a408280970942057c1c9853f08b104ce17b85c2825304140bd409789ea087c04b8459036a06bc09484ec812f087c27a823700a208e404d823508ea04cc24584e1035209941358253012d08d627a862b043d04ce27a84f1061e0e8c27280dd026608d411d821f06c60d4c0a882ff09d204140a3c1470ac10c3e27a813309e208d411d831306a1087e27a823f043d04a627a84f105f604a210fc4f5026613c40298049046a08ec27682fb043d0bfe27884f5060e170c276421f82ce0d4a10ec169034e062a10dc1cb031504ce27a8133064613c410e821f043613a418d8335060e04b4029804902ce055c26e85c4843704cc278821b05f613b210dc2cf043e086c1a1839d025a014c0248628825308dc029823b05d218641658128826711d427a82ff09e20c5418784f7073a1714099853c861f0c3c315c1ad0941170e11b823b0b850c3e10f821b06f20c3c1a142ff85fe13c21e1c19f00ba0f0a314c1670b890bfe27682ff0c3113761d184e501ae0a3c26e46278a860dea2f8c0c70be20152312c1e10a86161a1d5c301075505b60d8816c8c47147408284948c430fcc2fe461f8602085a02dc05b0079166e0d7859a86ab12041aa849685b71484295832b0a5d045e23d815f0a2d005e17b82c3035a167430f8029024a188c08b801705ba007c31041178442141a00bc2db069e045c00b82168c47187c092802905ee0b0c17081ff0c4307ac1eb85068c3f0bdc161821905d50e4e03680d3076108be1c9822f0729187629a817c8c3701cc12c45858612186a1d6c2c50b0902861cd80a0872f032410384aa828f14d40bd4103818e066c07a814703b903e608180f907590cd619e8335072d186e1ae82dc8a3f147c16e45678496159a30cc23704760bb22e0c35d0b81185e09680228b07163c2c14615835a0daa018c31300610d060d68340815f0cf4057434585fa0d1220ec33b0839036e27a80da841300ac10444c3813a130a309c0f102550f561ea817a8c2301ec088818c8c1f0a4c14c800a85070cac141460d8a06092c287460182ea104a2fbc31105b915a62c785688be305c408f81d90335170612e825f003a01740f845af81860772136c253012609b2063c19f018e066a2cfc10d022207ba2c7c0270052067a2bec1730b3d15ee18f81c88ad70cbc1bd440381ae0a2c201416d82da15f2262c37302d6072c0e2419182220642260c207042512fe12f825d00f207aa201c403055d04ee22e84f904de141a01cc039027512f60e581d3098512e60b8819c856f05cc092819e840b0adc05280150151006600c8204896f0a3c06b8544896b17c40c044b382e607b209cc13700b604e224ec1750b5d0d06181836a867f057c0f0433989ea0ce41a080da866f13d419f833701b51226182820705d9114e087857a885f00240028082884b03fc2364287850e0df2000c0fd02160004034c06902f9107617a841e868b0d1416483aa87ef) (ReplayFast.packedGroup 6 0x12b40af84a5016212a408283d504e1005e007801704e6119c0d585270a1e0484048819f06be164200bc17900d6120c01980350a5e01c4290858d002e05ea038c06b090600cc01a852f00e203fc113817b076610841bd832307da0f641f2852705ea0b0c16f841f003e05fc04580750a05022e28785270496028c26181d3043e02d40de407180d6120c01980350a5e14ac1d280ff02be143c2938449044e051c14080cd057a0b041548126806b003c233850f0122149c0bc80710a42163401a852b0742081c1a28595068616b411680da806b0bcc01a4071859e022a01ac15f02f60f7c1d983b507da04bc26c833f02360bfc261403380d6120c28c80330a5e0a3c07f8226806701ac019800f08ce143c0488527040e04f2019c06b006600d400784670a1e02442938207068a162417e85d504a20cdc06d8229072100d6241852b006a05e42c6815f01ae146201ac50f0a4e003c2338091040e0be403880bb006a0114124403380d6149c00784670752143c048820707ae0d142c482fd0bd60bac1748251024a0d3406d8033082501c60e083d7024a104a035c07100d60da2074c59b05ce16aa035c06b032601c41d180e90a5211fc29284c90ba61472074c07100d6064c1d180e9037501f6048807d06d506ee285850d0a2211e42eb84c90a11064e03585bf00e301ac00781af08c603a422e406b80d60da4035800f035e16cc231406b80d601c40fb83a680e301ac007839d00e2064c231850b01220dac09e820d015203340bc847f0a4a188c0af8146832701ac21e417d82be02f608280d680fb092c2a5807d05ce00242cd40718ba601ae00781af08c6117c226806b08d202f422d8289044e03dc2e380710bb902f600781af08ba118c1b180de80e30c8c0c9837a80d7003c0d7845d08c6117c215845508ae11341b1839d08ca057c05e845b00d60ed4207822108c2171c17985b905a600b40f984c080d70fbc1ef833f00e205f40bd85e700d603e205ec00f035e11341ce846502be1174231845f06c602f42e380d781ae051a05ec24b058602f40f2800906c20dbc1b883810376107a0f2c60304060e2420f414d82fe173c209400585260012004c1750965001614c814d000a00240f683fc824f07041228127008106ee101820103430894004800b03d506661638360832f0a6c3054195824a15a20bfc1730c010596013802b04d1058e01380290341012602485f0829b01243074149809210ba09ec0490b9904c60248162800b0124002400980920022005c049001503860248582817701242de4073809208ca02ac04901c101060248054804309f41334017876610842c3400f801e005c24185270a1e12bc020800f004214bc28c80730986037405d4073801e12bc29380170906048403980210a5e14640b8819b03a20c942a685030c1a0fac29a854107ed01ce00780210a5e1464257850f0a4e005c241832500e6140a05dc1d3043e0fa41f583e50a6a15040dd817b027a0dea051c2c304020d841ba837701b501ce18280de8043003c00b84830a4e143c25780210083048418283d7040e165417582c90596036c0bf8412806707e410840218066003c28c826f00e612bc2fa84c302e20082019c00f06f205942814021801e005c24184af01ba149c09085f302fa07441f081a307920102007c01700660084255846d09460c0c00785a300ea12c2007c0330042128c03984a704de003c09884b0801f00cc01084a3094e12ac24f8435095a0a2c00740218042005c14240218042005c07482368043008400b80330682120423b847b086a0c942424021802e08dc0748148801f09bc30d83fb080a0ffc1dc83f300e6005c06e81550b4e079400780a30176058401041498602005c1a0847b006611dc0398349046e0d941b583a701ba17e4237837302e2081c0a6835d059216241328199032e09f417681c902920d1a0a6c20702e20eac0a682eb063e06640ca81c904fa09e2019c287050200cc15a829b03e212c215ac033002e08dc157c4ab0136081c0644033802e00cc11b4287802e08dc04d858b049600cc255820707a500ce142830100660902142c47f04e706b411f4241860208e606f836a846f11e428583410949059629782570c1a12bc287852704760a6c0b2422787ba05ea06fc0df040e02f210cc36f06e2036a05ec55f03320baa04fc2f305a1022e290850f0a4e08dc10382f9024a16541eb8413067207fc20f402f865a022a00bc02f002e13cc26d8447013e140c22283b307da10841bd837d044e0a1405e409f805e027c14081f186fa109c0368418813f005c287824b03e20ecc210809e83e305f4032825e813f005c28782350a32149c017837906f607c4036809e83e3092c01682070a620b6c17e8574813f05f41d983ed07c20f2400b84af013604b40bc81b901a617e40f1809f0986074404484b88327109c1f1854e817b0ca405e405b860e108a00bc235002e14542cc8238802f08d402d80170326166419a4193846a016c00b812d013605e407481b70bae12a2074c30100670d94180836b07ae03a4180803281d30124103859506020bb407482eb063a009c16581f1000a05fe0fc8241042100ce02482070baa0f5c01481250326049c0cc82b104f20aa415a80550066085200bc4a70a26175c00b856c80b700bc11a8105099205ec1d983ed0842))) (q (q (ReplayFast.packedGroup 6 0x1bc069801700820fac1fc8049001e137c24883cd0b45012624c80bb09050106069855a807706942d84039864203cc166402f807212bc017801108d900e60098041002e00bc24181a50136095c2878527024200e401d8062808300bc0d4843d0081011e0e881d3013900be0178047094e004c137815f00de137c20183ff07361882023c02f002e12ac18d84ae805f057c009804900f600bc0268518805f004c00b80490a1e149c03d83f507d6102c10383d70b2a011c0178520808f033c023407b8092149c2878169002e0d2412b81d103a612f4261837300f60ea40a9407b898a081c1eb85950166025406282788093004c00b81a90092130c0e9843d02be16fc28a804d8bc617f2024c1a902d2057c09681cb01c200ec032843d06e603c42df81d10a2a037413780e30112046c075819e802f003c00b8499090e1254024834108d5012600b800f0026013424d4017802e12ac257804908da0c0c29940498026005c02684b0802f05a400b850f0a4e023c2418121034a12740cd80c7016a01240ee814f091101260d2812100f60122047c0170a5e01340094017835210f400b8041835208fc23f40178bb2004c02685288027003c05380130932121c0a284948027029c00984ab04d612ba009c0a700ee029c0d38013014e003c00b8499095e069c05280a8802f029c00780170936121c24a806b01d206bc048815f00820d7c09380ab06d2081413340418b4a07440204017814e06cc06b80a703660d2400b808e814f1144007844f09a2119a009c00f04ae00a406681cb0026029c08140cd8b7e05a40a080910b4a1674066813c8283142c1808140802716fc00940e9801e1264243846b017f0d0424a40a9869201dc047c43d02d2142c2d280910b36052c1e2859d03ba0e9c05f808f041a02a2052c01700ef143c05e852680ab029403b80e8802f10f4014816b0692142c2d2809103b20f141d38055002e02a20a0c5630a1d04e6231843d08cd01260b8804880fb06bc03e40498b1e012201fc3a1007d025e0b980968097069c0254137861a15ca088c15b0221010602081e0826b0c642d14131835216fa088c1e102220faa08fc1e9099e0bcc14141118a8215aa026c5ed0083150c1dd403982d2066c0cf80c700ba02d407081dd010a050400a8134803b1124089803902d206340c4830b009a143c154801d01da104a01cc317026200e408f813680730c5c09880390081021e0898086807f00fc14e829501b60cdc2fd40878742021a03dc3050271005e0b48091033a15940a5852706d6005c10682a90b9101de03d807703dd021e19d8073010d007600a801d0ae1043e08783ce821b034c0ab8291078103860b580e081db094c0498266813b02740b483730396131407681c280c705a40c68111021a02d40a6809304a61274031814b0b5d03b60ae805f03521744014801b01da0ac20b1c05d07b612720aec1690352062a0a9c395045e09dc150405183f6014415d414783f6063c028c05104c104ce126860480030efc000817a823b00440e7411582f2073a081c1b5091e05b408185790821040e03d81908187070c06181c681eb07fc17240a781ea001c05340f586e605ac0e580a7031203bc07683610386071c12880c3818602ca06bc43d0955035624a8435092d033e08781150825029e0b5837301aa086a01dc16b0435009e0b481ab0076012c03f80a7031a1844013810d0b3e07ac130404d823a15f41638103037e03d2025c077011a029a014c0270052012c026816302660772055c14706d100ce0d781690b1e167403f816f04360634131825f003e093c0f780eb033600cc10780aa819b083401980a8802705a40d780cd01ae072c1b98013000e174407780ed019d01a629184e70876133c0344147855a0e9a0a2c1af087904be0d381690122029409e82b700ee01ec0f640bd834e05a404880a5056e02f2066c1a702d2035c0e583730312001c00182cb01da0334067c361038e09fc12a40698aaa01a421340cd812204f415b81ec808714a402184270aa9010e1f183f3087e134c275804280d30fcc1f18043808601a4066404382a6010c0f180cf03cd048e0fd83090421004e0b88091023604cc0ce80070006048c07581db002e004c070c1cb0311029604880a700b3029402c80e0804b05c4012412786be00242d541258aee087a019c0bf0066077208dc1710266177c0ce40f182e2070c0cd80e7828a184a012c0f101cd005e012801681ff0cec18482de81e3068c07881c281cf068c0e181450255035e0d381690b1e072c1b9821d01ab01dc03d82b0819f05742f34043819e035402140cd81f205ea05ec07700f6104a05dc1570bdd02d60868111082502c60d4859d06d20bec1d340a181ba09bc14480a1078d00860ba82530126008403140a387f608f42c04035859600d204bc0070329022e17d839d06cd01c603c8081056101ae007848e808f0ce41cc40378532036a01ac12505d500ce02380e6802f00dc020400f802e12bc255800f08a2025c255830108da12ac01984a50b46108c25884ad099202c4254403388da00cc25382f705f612a40be84ac806700cc253846d06ca00d425384ad02be01ac05e84a880d70704252403388da046c01982f105ee0bec25484ad020a057c1ea812e8067129c1b28033006b0e74258828f084a089a019c11b08da) (ReplayFast.packedGroup 6 0xac013809b0066013c00b824b061a174c2d081fb0c1606dc13082b3057203b410b80150105005e019800f002d013e0198031801e00c2019c02b004e026c02780330602081c2ce8094806700cc25540058496059418685d30b42182c0a382b3000a061c1d64033809e00040d483f10aba016c23f80330a39016e0b481a9000207440e985590336130c07380c0809f05e403d84ff06021674251402b805601aa023c1a90b7500f61ae82cb00fd00ae2528001004e026c2e881a902d205742f480eb004610f40954023835205a42f4804f029602642ac4001804e026c02d80010056008c18c861500220d94055838507160e3405981370b16181c12580c900ca07f410384a701ba121c01e85f9098500f6041800702ee017c02e836104ce0b3411183210556032c0e440238056000402d80270136008c05580b3007a06dc064836906d60e341058606807b0004015802300b602ac059800f092a0f3411c40238056016c013809b007a0e5c01e805b004e026c00080e503960de4011838d0afe0242020c08f09fd00f600081cb0986074c02d80270136039401583790b3a15bc186831306020e34011860703e611fc28e80410a4900ae2528273000200ac01e830d06ca0e2c1c68136807b12940008027007a011c034807d06ca0e7403b847d014e120203ec069007a011c180847f00ef08d40134069807a123a023c00100b6009c23d8513092204140348365073a011a034c05b08f604140138313008f045c1c9403d8b3a0c04285402b800200ac03584a500b6141c013809b027600041bc81cb008e03942a6861707d613e414083f900de0962015c0b508ed000608e8069000200f40fd802b0a2100f602d8027001e14a425880b100cd0006034807703f60004015c5d3049609840c281ce8003045403b8069061a0004013809b00fa123c256857f007a00ac1b58209030a014203ec30d0b3a073a01ec1fb0246084c123834f007a16d428f407780d20c3402d802700ee02cc2e981a9094501de031800f0b3a019a034c00100b601dc034852d062612c40fb851101be14a2034c07d02f2009c02d8077013602ec03485bb036e02fe18080de80d3016c03e851500d2027c23e40bd8aaa01b42e540bb88f2141c034c06900b2009a03ec00100fa0c3c03e802700b610e405d407d80b60e9c189807d09361674258407d80b6009c03e80bb892611ac02c849080fb016c1d383130b3a1294013805b00ee026c0648207094e11b402c851c80ef003c02d802700ce10e4013805b00ce0e9c189859d0962018c03b4067891a1244050849a8003016c1a483a70b42000418c805b06920e9c1b2400180b60d241d385b300ce0004294406780b60d241d385b306920e9c24a856f0955016e007805a80530dec1be8323050204da000c027005211cc216847108fa0f2c21383e307e6034c04481e702aa075c0b080008053047c264843b09ce00a41f98067067d016e02d839f0b66125402d839f0b6604c4255405b80b601f40e74017802e166424b40178936005c24983cb084e0fcc01385ed08d501f603e80bb0306174a05dc30d0a7206142e9407d804e00b60698599005a1784256402d82b6079c1f58541005a06c4139843d0962161c28e402d82b6079c1f7822b07d61504205856b0a46121419682f3020201f41a582d7005a08f40f9861f0a51016e018859900b604c41cf8091811e16cc27f4031804e026c2468013092e01ac1b68495090e06b4018407b8b32024202dc07b039e0fc402d84a280f7009c0e780110b3201ec048c091011d01ee282847709fa01ec28040b5816a003c23540ab802602aa05ac013090211fc045846c8167003c24640ab801e0352024c3610706012430340a9892e145c1aa80dd0249029e0ad81090725029608380fb011902260848088813f161c084844a813b004c2cc852c8127092c0b2855f07fa176c049827504f6181c30181eb0a92066204ac24b07fa0afc1b2405b80b6023a048c0130bc9019e1f983e301b2179c0bd806701f1023e00984ac811b075c0ea84168113034c03684b480ff180c25f400d810201e4006407d82020eba03dc32b0c4e17b203bc4fd08ee016427d40638142129a02cc33301a1015627c80130a1900de149803680a712640848520809b0e841c34029884e15aa013c0270052003c24c40298052009c053800f00d6125403e84868053003c0138029091900be1ce857e804f009c0178467034e12ba025c13305360e8419b84310a6d01260f9804185e6040419685470881009e01384af004e035a019c1570c49009e0bc8029006601040248503004e120a024c1790052010401980490ac6009c09f404988ee0d0427f40418066119c11f844c806704e403b813902f200a402085bf006613fc09784f88083010409c826b0a51010609c8041046201da020c13902d205e401480490096140c03f80410319012e0b4858f0bae014c27f4049827205e401480490a5604642904049898e012421e851c809310f40b4807f031a03dc292832b06f61084206809e8083033c0468059009500a6014849908ce143c29380bd095d00a60098029089e125c2438495035e0ab2014c029005f06cc0d484508053004c0178029046205a4232850d0a4a024415b80550b3900be25784ab055a12b2009c013005e003c24c8017817e121a009c013005e)) (q (ReplayFast.packedGroup 5 0x561f18027000213cc22384db01a601b40f3818102b20292008c32f06fe0a04298824f019e0aec293400b800a00240fd80010a5e0df42b5837b050214ac19185850a61000e0fd831102260b8429c835900050026000852f0a42002404f8498801300042908001095e00042978587084e0fcc01383f502d200042978587084e0fcc01381d10aa6120c01d8526800b000429780270a060024000852f0a06002c002400d821e033c07a841280170004009852b004e12bc00580750931002e0868483034a0072002c0010a0614bc01380050013028428c4005800a000428180130a56090c25780078a4e081c1eb82fd006a084410a841303f20062002c50f0003009c04d8001000a001c1398009026a0e5a004c005000e092c00481fb04c201940008273002212c4243828d005100260008273002212c4243809f0951001e0008011004a00040088031000200440194005894a09cc0004003858e01c2000c027002a005c01582af002e00ac00a824108fe005c015824b002a0014013809b00020c342d0860b0126096c2ce829f052e0e241c185b5029200242144001804e0054002802b005e005c12580010136008c00585150006130c054815f0bfa0fac29a849502521472001c24b02e2155c0b88373001a0b34003800301e6020c09980c2801b05c411183210186071c02f80208017000400280170056092c011802f0ade06a42e8816902ba1574040800b001a00b41f3400b849603bc1b0836f06e20e0c204800a805b092c20080ef0091008e0e881d309860dcc0b885570072070a00bc0050046005c012c0ab0165008e002802f011e128a00bc0170002009c04d81a90ba2057421e801b010a06a40038162802f009c002800100d6129404d81a90ba205a40ae85e9004603ac095808b00a9005600280010b320e7c2d98015008215bc05584fe802b0a6c1de835b06de0dc4301825d03ea0682002c015000a003c24d4005802a001402384b0800b00540158001004e027428280050059005601580270136005400b80330b7606dc05f8027002e00540698025008611cc216847108f611ac23e80890aaa0a3c03680bd0c3a109c07e810b07d60f8c1e8808d0bfe015c05c4025804e0054069809b002e00ac01985bb036e092c000830d0b42182c12d83a705021514013809b03a2074c261817104ee0a8c057833d06b216d40e2802500c2020a021c015002e145402184948067009c0078066802f005401580270136011c00b80c90066092c2dd85a103f6096c1d3808100f2061c26a81ec806700ac013809b002a011c00b80c9040e11b428e802700b2129a00bc027002a011c03184a2802b) (q (ReplayFast.packedGroup 4 0xb52006c027013600140008449030a01fc04b85268017000401385210016029c24c400b800205a40018005000e0a6c12b84490a4e00f43068360800f0a6c1ad85930431001600084af0002140c009852b000e0c24001833b004e002c28c826f001e143c00284990a4e0a94006820704d9002e0008503004e01bc06980130a56001c1848003067611241d08243007e01cc1ab835101fe02bc16e815101ee007c2a4800b093207342cb837307c20ecc02683b707da0a0414a81df016e036c0e880ad0af5002e00180070002140c009852b06120cec1d0807305ba03fc00f803f04860d5c1a88143021e021c0e5818302ce01140ee814d0a1d001e0038001095d00261d08337071e0a9a003c0010a06004c295802701a601bc004851904de0a2c00380a304b100260008503002614ac1218007800e143a002c06f0805000e00084af000214bc0058519096e00040018499004e002c297851900da155430e842707d60052001c0270002112400281690012000c24181fb0a5e002c28c81570bfe0fac2a080110a560c24147837f0646003403c851e80170004005801d0931002e00b8001000a002400c81fb0a5e0444005852b084e0c241f182e101ee05ea00ec0010012001422485270576014403c80ce80330d7416280370a61005e005842707e6) (ReplayFast.packedGroup 2 0x212bc013809b0002000c0028007001207ec14d8197003214c4131835f049e093419c82e30bee033c00d81b9082603ac2f44007800e0026000800504ae08ea003c0010a42000c002829b000e002c295804b0742090c01f80650a6e00241918337049a09740f9800d0932014c0c083df081e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok830222 : (runProg 5 (evenMask 217) (s830222,get4 s830222 0) p830222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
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
  intro h14 h22 h28 h32 h58 h59 h63 h64 h100 h108 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s830222 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1755,Z3727,(R (R u1 Z18 1) u5 5)⟩,⟨Z486,Z2329,Z3995,Z486⟩,⟨(R u22 Z877 22),(R u100 Z2681 100),Z4136,(R u22 Z877 22)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3186,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 Z1899 101),Z3876,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z569 u28 28),(R Z2377 u78 78),(R Z4040 u27 27),(R Z569 u28 28)⟩,⟨Z952,(R u101 Z2745 101),(R Z4155 u60 60),Z952⟩,⟨(R Z1392 u123 123),Z3304,(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u100 Z2048 100),(R Z3930 u51 51),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u71 Z742 71),(R Z2487 u108 108),Z4061,(R u71 Z742 71)⟩,⟨(R u71 Z1163 71),Z2796,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1494,Z3385,Z1494,Z1494⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z2167 u108 108) u122 122),Z3954,(R u65 Z424 65)⟩,⟨Z791,(R Z2591 u122 122),(R Z4117 u43 43),Z791⟩,⟨(R u32 Z1202 32),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z3569,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1817,Z3763,(R u65 Z32 65)⟩,⟨Z493,Z2341,Z4018,Z493⟩,⟨(R u22 Z882 22),(R u100 Z2685 100),(R Z4141 u43 43),(R u22 Z882 22)⟩,⟨(R Z1336 u122 122),Z3198,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z1933 101),Z3881,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z597 u108 108),Z2415,(R Z4044 u27 27),(R Z597 u108 108)⟩,⟨Z964,(R u22 Z2762 22),(R Z4160 u51 51),Z964⟩,⟨Z1424,(R (R Z3315 u96 96) u127 127),Z1424,Z1424⟩⟩,⟨⟨(R u71 Z322 71),Z2061,(R Z3934 u60 60),(R u71 Z322 71)⟩,⟨(R u71 Z749 71),(R u121 Z2525 121),(R Z4088 u43 43),(R u71 Z749 71)⟩,⟨(R u71 Z1171 71),Z2859,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1499,Z3437,Z1499,Z1499⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z2220 u108 108) u123 123),Z3958,(R u14 Z446 14)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z2641 u123 123),Z4121,(R (R Z810 u78 78) u96 96)⟩,⟨(R u121 Z1265 121),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3614,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u100 Z1865 100) u108 108),Z3829,(R u1 Z39 1)⟩,⟨Z529,(R u14 Z2348 14),Z4027,Z529⟩,⟨Z904,(R u100 Z2689 100),(R Z4145 u43 43),Z904⟩,⟨(R Z1340 u122 122),(R Z3205 u122 122),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R Z164 u36 36),Z1957,Z3914,(R Z164 u36 36)⟩,⟨(R u14 Z605 14),(R Z2461 u64 64),(R Z4048 u27 27),(R u14 Z605 14)⟩,⟨(R Z996 u28 28),Z2770,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1435,Z3331,Z1435,Z1435⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z2102 121),(R Z3943 u27 27),(R u71 Z331 71)⟩,⟨(R u32 Z764 32),(R (R Z2563 u49 49) u58 58),Z4092,(R u32 Z764 32)⟩,⟨Z1182,Z2906,Z1182,Z1182⟩,⟨Z1553,Z3458,Z1553,Z1553⟩⟩,⟨⟨Z454,(R (R (R Z2244 u36 36) u43 43) u60 60),Z3985,Z454⟩,⟨(R u65 Z849 65),Z2647,Z4125,(R u65 Z849 65)⟩,⟨(R u121 Z1274 121),(R u121 Z3137 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3618,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 (R Z1888 u5 5) 37),Z3866,(R u65 Z65 65)⟩,⟨Z541,Z2366,(R Z4031 u60 60),Z541⟩,⟨(R Z913 u86 86),(R u100 Z2693 100),(R Z4150 u60 60),(R Z913 u86 86)⟩,⟨Z1375,(R Z3210 u122 122),Z1375,Z1375⟩⟩,⟨⟨(R u100 Z186 100),(R u101 (R u71 Z1999 71) 101),Z3926,(R u100 Z186 100)⟩,⟨(R (R u14 Z678 14) u30 30),Z2475,(R Z4057 u43 43),(R (R u14 Z678 14) u30 30)⟩,⟨Z1020,Z2784,Z1020,Z1020⟩,⟨(R Z1446 u96 96),Z3339,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z2140 u41 41) u58 58),Z3950,(R u71 Z365 71)⟩,⟨(R u32 Z775 32),Z2583,Z4096,(R u32 Z775 32)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R u121 Z2939 121),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z1590,Z3563,Z1590,Z1590⟩⟩,⟨⟨Z476,(R u101 Z2311 101),(R Z3991 u43 43),Z476⟩,⟨Z866,(R u100 Z2676 100),(R Z4132 u43 43),Z866⟩,⟨Z1288,Z3158,Z1288,Z1288⟩,⟨(R u100 Z1751 100),Z3708,(R u100 Z1751 100),(R u100 Z1751 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1758,Z3759,(R u65 Z22 65)⟩,⟨(R Z487 u78 78),Z2332,(R Z3996 u60 60),(R Z487 u78 78)⟩,⟨Z878,Z2682,(R Z4137 u60 60),Z878⟩,⟨Z1325,Z3187,Z1325,Z1325⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1901 101),Z3877,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z572 u28 28),(R Z2379 u78 78),(R Z4041 u27 27),(R Z572 u28 28)⟩,⟨Z954,Z2753,Z4156,Z954⟩,⟨(R Z1393 u123 123),Z3307,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u100 Z2054 100),Z3931,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z745 71),(R u121 Z2516 121),(R Z4062 u60 60),(R u71 Z745 71)⟩,⟨(R u71 Z1165 71),(R Z2804 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1495,Z3430,Z1495,Z1495⟩⟩,⟨⟨Z436,(R (R Z2169 u108 108) u122 122),(R Z3955 u51 51),Z436⟩,⟨Z802,(R Z2592 u122 122),Z4118,Z802⟩,⟨Z1215,Z3096,Z1215,Z1215⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z3570,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u100 Z1847 100),Z3776,(R u65 Z33 65)⟩,⟨(R (R Z519 u27 27) u43 43),(R u14 Z2342 14),Z4024,(R (R Z519 u27 27) u43 43)⟩,⟨Z884,Z2686,(R (R Z4142 u43 43) u51 51),Z884⟩,⟨(R Z1337 u122 122),Z3199,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 Z1936 101),Z3895,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z598 u108 108),(R Z2432 u127 127),(R (R Z4045 u27 27) u51 51),(R Z598 u108 108)⟩,⟨Z966,Z2764,(R Z4162 u60 60),Z966⟩,⟨Z1428,Z3319,Z1428,Z1428⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z2093 121),Z3936,(R u71 Z327 71)⟩,⟨(R u71 Z751 71),(R u121 Z2529 121),Z4089,(R u71 Z751 71)⟩,⟨(R u71 Z1172 71),(R Z2885 u64 64),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1533,Z3439,Z1533,Z1533⟩⟩,⟨⟨Z450,(R (R Z2221 u108 108) u123 123),Z3981,Z450⟩,⟨(R u65 Z840 65),(R Z2644 u123 123),(R Z4122 u51 51),(R u65 Z840 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3615,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u100 Z1868 100) u108 108),Z3830,(R u1 Z45 1)⟩,⟨Z535,Z2356,Z4028,Z535⟩,⟨Z905,(R u100 Z2690 100),Z4147,Z905⟩,⟨Z1369,(R Z3206 u122 122),Z1369,Z1369⟩⟩,⟨⟨(R u100 Z180 100),(R u37 (R u7 Z1962 7) 37),Z3920,(R u100 Z180 100)⟩,⟨(R (R Z647 u69 69) u78 78),Z2464,Z4051,(R (R Z647 u69 69) u78 78)⟩,⟨Z1001,(R u22 Z2771 22),Z1001,Z1001⟩,⟨Z1436,Z3333,Z1436,Z1436⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z2106 121),Z3944,(R u71 Z332 71)⟩,⟨(R u32 (R u14 Z770 14) 32),(R (R Z2565 u49 49) u58 58),(R Z4093 u51 51),(R u32 (R u14 Z770 14) 32)⟩,⟨(R u32 Z1187 32),Z2908,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3510,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨Z456,Z2276,Z3988,Z456⟩,⟨(R u65 Z856 65),Z2660,(R Z4126 u60 60),(R u65 Z856 65)⟩,⟨(R u121 Z1276 121),(R u121 Z3138 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1712,Z3619,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1889 101),Z3868,(R u65 Z69 65)⟩,⟨Z546,Z2367,Z4032,Z546⟩,⟨Z917,(R u101 Z2729 101),Z4151,Z917⟩,⟨(R Z1389 u123 123),(R u63 (R u59 Z3230 59) 63),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨(R u100 Z187 100),(R u101 (R u71 Z2000 71) 101),Z3927,(R u100 Z187 100)⟩,⟨(R u7 Z710 7),(R Z2482 u108 108),Z4058,(R u7 Z710 7)⟩,⟨Z1022,Z2790,Z1022,Z1022⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3351,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z2141 u41 41) u58 58),Z3951,(R u71 Z366 71)⟩,⟨Z776,Z2586,(R Z4097 u60 60),Z776⟩,⟨(R u32 (R u22 Z1197 22) 32),(R u121 Z2940 121),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z1591,Z3564,Z1591,Z1591⟩⟩,⟨⟨Z480,(R u101 Z2316 101),Z3992,Z480⟩,⟨(R u22 Z869 22),Z2678,Z4133,(R u22 Z869 22)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u100 Z1752 100),Z3710,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1763,Z3760,(R u65 Z23 65)⟩,⟨(R Z488 u78 78),Z2335,Z3997,(R Z488 u78 78)⟩,⟨Z879,(R u100 Z2683 100),Z4138,Z879⟩,⟨Z1326,Z3188,Z1326,Z1326⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 (R Z1904 u69 69) 101),Z3878,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z595 u108 108),Z2382,(R (R Z4042 u27 27) u43 43),(R Z595 u108 108)⟩,⟨Z958,Z2755,(R Z4158 u51 51),Z958⟩,⟨Z1422,(R (R Z3312 u96 96) u127 127),Z1422,Z1422⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z2055 100),Z3932,(R u71 Z320 71)⟩,⟨(R u71 Z746 71),(R u121 Z2519 121),Z4063,(R u71 Z746 71)⟩,⟨(R u71 Z1167 71),Z2833,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1496,Z3433,Z1496,Z1496⟩⟩,⟨⟨Z440,(R (R Z2217 u108 108) u123 123),Z3956,Z440⟩,⟨(R (R Z807 u78 78) u96 96),(R Z2593 u122 122),Z4119,(R (R Z807 u78 78) u96 96)⟩,⟨Z1227,(R (R (R Z3099 u108 108) u122 122) u123 123),Z1227,Z1227⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3589,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u100 Z1854 100),Z3778,(R (R u65 Z34 65) u69 69)⟩,⟨Z522,Z2343,Z4025,Z522⟩,⟨Z892,(R u100 Z2687 100),(R Z4143 u43 43),Z892⟩,⟨(R Z1338 u122 122),Z3200,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z141,(R u101 Z1937 101),Z3899,Z141⟩,⟨Z599,Z2448,(R Z4046 u27 27),Z599⟩,⟨Z970,(R u22 Z2766 22),Z4163,Z970⟩,⟨Z1429,Z3321,Z1429,Z1429⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z2096 121),Z3940,(R u71 Z328 71)⟩,⟨Z758,Z2537,Z4090,Z758⟩,⟨(R u71 Z1174 71),Z2893,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z3452,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩⟩,⟨⟨(R u14 Z452 14),(R Z2222 u123 123),(R Z3982 u27 27),(R u14 Z452 14)⟩,⟨(R u65 Z843 65),(R Z2645 u123 123),(R Z4123 u51 51),(R u65 Z843 65)⟩,⟨(R u121 Z1270 121),(R (R Z3104 u108 108) u122 122),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3616,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u100 Z1869 100) u108 108),Z3854,(R u65 Z63 65)⟩,⟨Z538,Z2358,(R Z4029 u51 51),Z538⟩,⟨Z910,Z2691,(R Z4148 u51 51),Z910⟩,⟨Z1372,(R Z3207 u122 122),Z1372,Z1372⟩⟩,⟨⟨(R u100 Z182 100),(R u101 (R u71 Z1988 71) 101),(R Z3924 u43 43),(R u100 Z182 100)⟩,⟨(R u14 Z656 14),Z2469,Z4054,(R u14 Z656 14)⟩,⟨Z1017,Z2780,Z1017,Z1017⟩,⟨Z1440,Z3335,Z1440,Z1440⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2112,Z3946,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u32 (R u14 Z772 14) 32),(R (R Z2566 u49 49) u58 58),(R Z4094 u51 51),(R u32 (R u14 Z772 14) 32)⟩,⟨(R u32 Z1191 32),Z2910,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3512,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u14 Z459 14),(R u101 Z2304 101),Z3989,(R u14 Z459 14)⟩,⟨Z859,Z2674,(R Z4127 u60 60),Z859⟩,⟨(R u121 Z1277 121),(R u121 Z3149 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z1749 100),Z3663,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1895 101),Z3874,(R u65 Z70 65)⟩,⟨Z559,Z2369,(R Z4034 u27 27),Z559⟩,⟨Z945,(R u101 Z2738 101),(R Z4153 u51 51),Z945⟩,⟨(R Z1390 u123 123),Z3301,(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨Z188,Z2011,Z3928,Z188⟩,⟨(R u7 Z723 7),(R Z2484 u108 108),Z4059,(R u7 Z723 7)⟩,⟨(R u22 Z1083 22),Z2791,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3382,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2164 u108 108) u122 122),(R Z3952 u43 43),(R u65 Z415 65)⟩,⟨(R u32 Z777 32),(R Z2588 u122 122),(R Z4098 u60 60),(R u32 Z777 32)⟩,⟨(R u32 Z1199 32),(R u121 Z2942 121),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z1603 u96 96) u127 127),Z3566,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩⟩,⟨⟨Z481,(R u101 Z2317 101),Z3993,Z481⟩,⟨Z873,(R u100 Z2679 100),Z4134,Z873⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u100 Z1753 100),Z3713,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u100 Z1799 100),Z3762,(R u65 Z31 65)⟩,⟨(R Z491 u78 78),(R u14 Z2339 14),(R Z4017 u27 27),(R Z491 u78 78)⟩,⟨(R u22 Z881 22),Z2684,(R Z4140 u43 43),(R u22 Z881 22)⟩,⟨Z1328,Z3193,Z1328,Z1328⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 Z1913 37),Z3879,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z596 u108 108),Z2409,(R Z4043 u27 27),(R Z596 u108 108)⟩,⟨Z961,Z2758,(R (R Z4159 u51 51) u60 60),Z961⟩,⟨Z1423,(R (R Z3314 u96 96) u127 127),Z1423,Z1423⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z2056 100),(R Z3933 u60 60),(R u71 Z321 71)⟩,⟨(R u71 Z748 71),(R u121 Z2523 121),Z4084,(R u71 Z748 71)⟩,⟨(R u71 Z1169 71),(R Z2856 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1498,Z3434,Z1498,Z1498⟩⟩,⟨⟨Z443,(R (R Z2219 u108 108) u123 123),(R Z3957 u60 60),Z443⟩,⟨(R (R Z808 u78 78) u96 96),Z2630,Z4120,(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z3100 u122 122) u123 123),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z3613,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u100 Z1860 100),Z3780,(R u1 Z38 1)⟩,⟨Z526,(R u14 Z2345 14),(R Z4026 u43 43),Z526⟩,⟨Z899,Z2688,(R (R Z4144 u43 43) u60 60),Z899⟩,⟨(R Z1339 u122 122),Z3204,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z158,(R u101 Z1939 101),Z3907,Z158⟩,⟨(R u14 Z602 14),(R Z2458 u64 64),(R (R Z4047 u27 27) u60 60),(R u14 Z602 14)⟩,⟨(R Z992 u28 28),(R u22 Z2768 22),(R Z4165 u60 60),(R Z992 u28 28)⟩,⟨Z1430,Z3322,Z1430,Z1430⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z2100 121),Z3942,(R u71 Z330 71)⟩,⟨(R u32 (R u14 Z761 14) 32),Z2541,Z4091,(R u32 (R u14 Z761 14) 32)⟩,⟨(R u71 Z1175 71),Z2899,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z3456,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩⟩,⟨⟨(R u14 Z453 14),Z2236,Z3983,(R u14 Z453 14)⟩,⟨(R u65 Z847 65),(R Z2646 u123 123),Z4124,(R u65 Z847 65)⟩,⟨(R u121 Z1271 121),(R u121 Z3136 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3617,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u100 Z1870 100) u108 108),Z3861,(R u65 Z64 65)⟩,⟨Z540,Z2361,Z4030,Z540⟩,⟨(R Z911 u86 86),(R u100 Z2692 100),Z4149,(R Z911 u86 86)⟩,⟨Z1373,(R Z3209 u122 122),Z1373,Z1373⟩⟩,⟨⟨(R u100 Z185 100),(R u101 (R u71 Z1997 71) 101),Z3925,(R u100 Z185 100)⟩,⟨(R (R u14 Z675 14) u30 30),Z2471,Z4056,(R (R u14 Z675 14) u30 30)⟩,⟨Z1018,Z2781,Z1018,Z1018⟩,⟨(R Z1441 u96 96),Z3337,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u7 Z337 7),Z2117,Z3949,(R u7 Z337 7)⟩,⟨(R u32 (R u14 Z774 14) 32),(R Z2567 u58 58),Z4095,(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2911,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3528,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩⟩,⟨⟨Z469,(R u101 Z2310 101),Z3990,Z469⟩,⟨Z864,Z2675,Z4129,Z864⟩,⟨(R u121 Z1280 121),(R u121 Z3150 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z1750 100),Z3696,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1896 101),Z3875,(R u65 Z71 65)⟩,⟨(R Z567 u28 28),Z2372,(R Z4039 u27 27),(R Z567 u28 28)⟩,⟨Z948,(R u101 Z2742 101),Z4154,Z948⟩,⟨(R Z1391 u123 123),Z3302,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z247,(R Z2034 u36 36),(R Z3929 u51 51),Z247⟩,⟨(R u71 Z739 71),(R Z2486 u108 108),(R Z4060 u51 51),(R u71 Z739 71)⟩,⟨(R (R u22 Z1102 22) u30 30),Z2793,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z1475,Z3384,Z1475,Z1475⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2166 u108 108) u122 122),Z3953,(R u65 Z418 65)⟩,⟨(R u32 Z778 32),(R Z2589 u122 122),Z4100,(R u32 Z778 32)⟩,⟨(R u32 Z1200 32),(R u121 Z2944 121),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u32 (R (R Z1627 u28 28) u30 30) 32),Z3568,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u32 (R (R Z1627 u28 28) u30 30) 32)⟩⟩,⟨⟨Z482,(R u101 Z2320 101),(R Z3994 u51 51),Z482⟩,⟨(R u22 Z875 22),Z2680,(R Z4135 u51 51),(R u22 Z875 22)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u100 Z1754 100),Z3715,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p830222 ok830222)
