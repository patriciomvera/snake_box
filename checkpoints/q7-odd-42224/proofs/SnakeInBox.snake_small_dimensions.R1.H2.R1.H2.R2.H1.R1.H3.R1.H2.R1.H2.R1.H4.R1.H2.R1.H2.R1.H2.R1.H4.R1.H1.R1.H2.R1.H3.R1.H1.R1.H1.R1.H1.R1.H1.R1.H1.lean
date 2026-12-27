import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1862843 : Store4 := (node (node (node (node (node (lf 286739) (lf 8486285992611741450374) (lf 123709622493337) (lf 3473751)) (node (lf 5435957257) (lf 3959840787) (lf 57731273498665) (lf 14362001415)) (node (lf 6715326495144419672198) (lf 106115691405487) (lf 17114783959) (lf 12482723884)) (node (lf 88521357631641) (lf 1794243) (lf 3408153) (lf 589891))) (node (node (lf 2483200005) (lf 1044928033423917192) (lf 123159933780124) (lf 3506535)) (node (lf 10403111059) (lf 12148162724) (lf 69826438324327) (lf 105563317338136)) (node (lf 119307280490633) (lf 9371810785588751483038) (lf 16712007896) (lf 12080144436)) (node (lf 2885984291) (lf 5704933395) (lf 3522857) (lf 647240))) (node (node (lf 1122313) (lf 12819243183) (lf 123709622460577) (lf 3424633)) (node (lf 86321931657363) (lf 1107989974220062870) (lf 974931) (lf 105563585773596)) (node (lf 18143888236565) (lf 106115624206496) (lf 115457138711701987074490430) (lf 12214403126)) (node (lf 55528894275619) (lf 1761367) (lf 3522871) (lf 1695844))) (node (node (lf 24740957888517) (lf 11879702697) (lf 61029808365607) (lf 11275395112)) (node (lf 30238247673875) (lf 33538661785629) (lf 2023543) (lf 102265856147496)) (node (lf 12819112095) (lf 55531042021381) (lf 3514795) (lf 117660227125306)) (node (lf 30239321546787) (lf 48934106603593) (lf 3293511) (lf 1835108)))) (node (node (node (lf 1335429) (lf 22542605918217) (lf 1008925627905638552) (lf 3277151)) (node (lf 10805715081) (lf 12148170899) (lf 66527500738633) (lf 819207)) (node (lf 18143619768341) (lf 106115691372703) (lf 16577650871) (lf 589868)) (node (lf 88521223381137) (lf 647239) (lf 3522845) (lf 14227767363))) (node (node (lf 11074084997) (lf 32438613270563) (lf 12913148743045081579550) (lf 3285391)) (node (lf 46730922074131) (lf 12148048020) (lf 17114718439) (lf 116558433779736)) (node (lf 972861642219094152) (lf 35738356260897) (lf 2089087) (lf 13893009460)) (node (lf 11208532131) (lf 14430134419) (lf 3244337) (lf 1835080))) (node (node (lf 40133852274697) (lf 16040452267) (lf 7181475939) (lf 3539321)) (node (lf 117110136283283) (lf 104466155454634) (lf 1007667) (lf 10469629980)) (node (lf 10478020867438799912972) (lf 680003) (lf 140203706269886) (lf 117659958689846)) (node (lf 29139809902597) (lf 103367511432038939215151126) (lf 3178813) (lf 17047347326))) (node (node (lf 1302673) (lf 11879653521) (lf 108203214782563847118569510) (lf 12080701492)) (node (lf 47832447000599) (lf 35738356244527) (lf 8121147447) (lf 11274879016)) (node (lf 14966579355) (lf 98531217785703672605851654) (lf 3227913) (lf 136351925076026)) (node (lf 56628540153895) (lf 48934106505241) (lf 3457353) (lf 15435874404)))) (node (node (node (lf 1335443) (lf 10920940888539839889416) (lf 14698569883) (lf 3195235)) (node (lf 14027071633) (lf 12550824083) (lf 16712016103) (lf 17046683655)) (node (lf 10330573011789929414664) (lf 105015911309487) (lf 1693423836756623448) (lf 1835052)) (node (lf 123708011454621) (lf 1695943) (lf 3211559) (lf 1835075))) (node (node (lf 73735) (lf 26941055131661) (lf 140202699612375) (lf 3359091)) (node (lf 46731190542357) (lf 11437512784544503578646) (lf 1958121) (lf 126454038577176)) (node (lf 32437539397651) (lf 11806208975238779502624) (lf 70927023726655) (lf 12080414772)) (node (lf 11476983971) (lf 48933972254741) (lf 3424565) (lf 17046683720))) (node (node (lf 79791760533807327459983364) (lf 35737416622125) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 99516071190661) (lf 35738222026797) (lf 13651140118577370775602) (lf 15033663516)) (node (lf 2214846487) (lf 1728707) (lf 3195139) (lf 136351656640566)) (node (lf 55528894341157) (lf 118211661586583) (lf 3350935) (lf 126458065109076))) (node (node (lf 1433735) (lf 3691421747) (lf 9076870068535266394278) (lf 12886007872)) (node (lf 84023517438318590189256710) (lf 69823350956079) (lf 7986798679) (lf 117659019165736)) (node (lf 1318945) (lf 8486466157489704943750) (lf 3260687) (lf 13893107776)) (node (lf 88859811084653856798556166) (lf 66526426767385) (lf 3178833) (lf 139653412798566)))) (node (node (node (lf 1089541) (lf 128104447402149) (lf 1794205) (lf 3506533)) (node (lf 1812127763) (lf 1387141674136125460) (lf 7449960547) (lf 10200907800)) (node (lf 119307280507029) (lf 140200551866527) (lf 136905708339416) (lf 17046683692)) (node (lf 8264866511433774596240) (lf 15101206673) (lf 3375401) (lf 15436636262))) (node (node (lf 1122439) (lf 4228259887) (lf 15101321433) (lf 3539315)) (node (lf 46731190509573) (lf 855784546461073558) (lf 15638077617) (lf 10469343260)) (node (lf 120409073885339) (lf 11806492703664705503264) (lf 115457138711704186634747998) (lf 102266795671606)) (node (lf 1351717) (lf 1531270608053633044) (lf 3359031) (lf 14362992726))) (node (node (lf 92919001391241) (lf 35737416605713) (lf 13134550210374361710628) (lf 10201653272)) (node (lf 117110136283269) (lf 33539064438813) (lf 1859795) (lf 139648446742556)) (node (lf 6375596055) (lf 42336097181701) (lf 3350935) (lf 12482838586)) (node (lf 99517145063557) (lf 9076770979996205891734) (lf 3522881) (lf 14362116182))) (node (node (lf 927837191354318982) (lf 3959873587) (lf 9076870067985174806694) (lf 1105999)) (node (lf 100615985504407) (lf 69823216705591) (lf 16712130791) (lf 136350717116456)) (node (lf 35736342732825) (lf 99135754527527676485877768) (lf 3211543) (lf 12885721152)) (node (lf 127005338443943) (lf 136904298930391) (lf 3490133) (lf 127005338443943))))) (node (node (node (node (lf 9518817198302440767492) (lf 8486322024707295297670) (lf 136903762026649) (lf 3490135)) (node (lf 3288604689) (lf 12282405043) (lf 66527500755017) (lf 14362402902)) (node (lf 7895918115861830975622) (lf 106115691405471) (lf 17114783927) (lf 12885426220)) (node (lf 106113677910173) (lf 14631420098) (lf 3424537) (lf 1597512))) (node (node (lf 4630814725) (lf 1044931881915957384) (lf 1826911) (lf 3539303)) (node (lf 14161207443) (lf 12148162708) (lf 69826438291503) (lf 13087473688)) (node (lf 720660063086346376) (lf 9371810785588483047582) (lf 8523833451) (lf 13087703092)) (node (lf 2886000675) (lf 14430150867) (lf 3440941) (lf 1695816))) (node (node (lf 22541666164741) (lf 16040468655) (lf 1013431976446263456) (lf 3449251)) (node (lf 99516071190675) (lf 9076653868811560468630) (lf 974899) (lf 10469531676)) (node (lf 33537319477269) (lf 12953452704) (lf 140204243271902) (lf 12214460470)) (node (lf 29140078370853) (lf 48934106488855) (lf 3359035) (lf 15436734566))) (node (node (lf 9664831620) (lf 12953460911) (lf 108203214782563847118798918) (lf 360455)) (node (lf 47830433718291) (lf 11658617006051033448476) (lf 8523817079) (lf 105564391079976)) (node (lf 14966595743) (lf 13222035588) (lf 3522821) (lf 15033909306)) (node (lf 56627600613411) (lf 66526426882133) (lf 3342663) (lf 15436873830)))) (node (node (node (lf 1597573) (lf 26940786647049) (lf 1827035) (lf 3318163)) (node (lf 11879456905) (lf 12550856883) (lf 66527500738601) (lf 1106020)) (node (lf 18143619751945) (lf 140200686117047) (lf 2039929) (lf 1695788)) (node (lf 106113677893785) (lf 778319) (lf 3178785) (lf 14228676692))) (node (node (lf 13221568645) (lf 11678343330) (lf 140202833862875) (lf 3309935)) (node (lf 29139004465171) (lf 1499191) (lf 17114718383) (lf 117657945423896)) (node (lf 972865490711134344) (lf 70922862583869) (lf 70927023824991) (lf 116560312827956)) (node (lf 11476967587) (lf 8043744303020015894674) (lf 3260721) (lf 819272))) (node (node (lf 40134926016521) (lf 12819226791) (lf 6778806307) (lf 3187075)) (node (lf 86321931657349) (lf 104466155454618) (lf 811091) (lf 13892812828)) (node (lf 10537361557) (lf 811075) (lf 1148553160883421374) (lf 15033876534)) (node (lf 55528894308389) (lf 103367511405016791359471638) (lf 3195197) (lf 117661971955796))) (node (node (lf 1433745) (lf 12953460881) (lf 108203214782563297027211302) (lf 12214255623)) (node (lf 47832446984211) (lf 35738356244511) (lf 8523800679) (lf 11274936360)) (node (lf 12819095703) (lf 98531217821735768159698950) (lf 3162383) (lf 139650460008506)) (node (lf 56628540137507) (lf 66526426865737) (lf 3490121) (lf 16643981412)))) (node (node (node (lf 1597587) (lf 10920940892388331929608) (lf 1843419) (lf 3375461)) (node (lf 1204243) (lf 1482805) (lf 15638257833) (lf 17046757502)) (node (lf 10330573015638421454856) (lf 105015911309471) (lf 1693419988264484952) (lf 819244)) (node (lf 106113677861009) (lf 1827023) (lf 3227943) (lf 1835203))) (node (node (lf 188423) (lf 26941055082509) (lf 140202699579551) (lf 3391859)) (node (lf 46730922074117) (lf 11437512780695877238806) (lf 1958065) (lf 136349643374616)) (node (lf 50031738724379) (lf 11806492703664705601584) (lf 70927023595583) (lf 126455917625396)) (node (lf 12013887651) (lf 1531272257522516036) (lf 3473717) (lf 14227767375))) (node (node (lf 79791760605864921497911300) (lf 35737416622121) (lf 15504007331) (lf 3383707)) (node (lf 117108257235077) (lf 35738222026781) (lf 2023651) (lf 10469802012)) (node (lf 4228128799) (lf 1859779) (lf 3227907) (lf 139650191573046)) (node (lf 55528357404677) (lf 9076798002144061571270) (lf 3375425) (lf 136353669906516))) (node (node (lf 1433759) (lf 3959857203) (lf 8781695141208057757862) (lf 1597575)) (node (lf 84023517546408279781031942) (lf 69823350956063) (lf 7986798647) (lf 15033761832)) (node (lf 35736342749213) (lf 40136939708425) (lf 3293455) (lf 116561118134336)) (node (lf 88859811120685952352403462) (lf 123709622509781) (lf 3375445) (lf 139654620758136)))) (node (node (node (lf 1409359877) (lf 792726454291169416) (lf 1843413) (lf 3539301)) (node (lf 10134659219) (lf 1387137825643986964) (lf 8255299691) (lf 98966247473176)) (node (lf 88520954929289) (lf 140200551833775) (lf 16712122600) (lf 100067638165556)) (node (lf 8265006124671624773776) (lf 1728595) (lf 3408169) (lf 16644595832))) (node (node (lf 1237127) (lf 7449485359) (lf 15101321377) (lf 3252619)) (node (lf 46732801187861) (lf 1107989974220161190) (lf 130857454665904) (lf 98966515908636)) (node (lf 120409073868947) (lf 11806492703664571285536) (lf 115457138711704186634747966) (lf 105565330604086)) (node (lf 24741763391523) (lf 1531272257522401300) (lf 3408183) (lf 1835087))) (node (node (lf 684626317392527492) (lf 35737416572945) (lf 1603336999258325028) (lf 10469212167)) (node (lf 7822122132367603810436) (lf 35738221977645) (lf 1859763) (lf 11274649640)) (node (lf 6375858207) (lf 55531042054213) (lf 3416479) (lf 12482895930)) (node (lf 92370051022980) (lf 9076798002144061472918) (lf 3547567) (lf 126458199326806))) (node (node (lf 1187857) (lf 3691405347) (lf 1908841) (lf 1695879)) (node (lf 118209782161559) (lf 69823216705567) (lf 16712130775) (lf 139649252048936)) (node (lf 35736342732817) (lf 876635) (lf 3227927) (lf 126456722931776)) (node (lf 127005875314855) (lf 123709622509721) (lf 3539285) (lf 127005875314855))))) (node (node (node (node (lf 1106053) (lf 1384489) (lf 136904298930329) (lf 3539287)) (node (lf 5436088337) (lf 12550840499) (lf 66527500754985) (lf 1835015)) (node (lf 7896026205551422750854) (lf 140200686117051) (lf 16577781975) (lf 548908)) (node (lf 106113677910169) (lf 5436448837) (lf 3490073) (lf 1597519))) (node (node (lf 78582687194285503361908741) (lf 1044931881915941000) (lf 69825364451415) (lf 3211631)) (node (lf 7748434236364146507923) (lf 99517749035156) (lf 13503516619794991923246) (lf 10201137176)) (node (lf 7969714099905612644488) (lf 9371806279240076607646) (lf 8523833435) (lf 12080185396)) (node (lf 6644097059) (lf 14295916691) (lf 3522861) (lf 14227767368))) (node (node (lf 40133852209157) (lf 11745452199) (lf 1859683) (lf 3473785)) (node (lf 117108257235091) (lf 94905178124558541550665770) (lf 1007715) (lf 13087506460)) (node (lf 85835946946058649289785356) (lf 565315) (lf 140204243271870) (lf 13893025846)) (node (lf 24741763391493) (lf 52232641372183) (lf 3440955) (lf 16644694136))) (node (node (lf 385055) (lf 106114751733905) (lf 108203214782563847118798886) (lf 1105964)) (node (lf 30238650343447) (lf 1564735) (lf 8121147495) (lf 11274838056)) (node (lf 10671579287) (lf 56630687899719) (lf 3547567) (lf 12483067962)) (node (lf 30239724216359) (lf 48934106603545) (lf 3375433) (lf 16644833400)))) (node (node (node (lf 1204359) (lf 10920688686960707141640) (lf 1794203) (lf 3342687)) (node (lf 14026940553) (lf 12282388643) (lf 57731139051561) (lf 15436144742)) (node (lf 84628054144109948558278664) (lf 140200686117039) (lf 13872528070710259417176) (lf 14227767340)) (node (lf 123705863938201) (lf 909391) (lf 3277089) (lf 14362001475))) (node (node (lf 11074183301) (lf 12483674283) (lf 140202833862871) (lf 3342703)) (node (lf 46732801122323) (lf 11437260579116744491030) (lf 140203773452463) (lf 15033630744)) (node (lf 972865490711117960) (lf 70922862583857) (lf 70927023792191) (lf 117659824472116)) (node (lf 12013838499) (lf 1744981) (lf 3375413) (lf 15435874376))) (node (node (lf 40134926082057) (lf 16040583343) (lf 7181492323) (lf 3219847)) (node (lf 99516339658901) (lf 102816283967642) (lf 811059) (lf 116558702215196)) (node (lf 720662262378037388) (lf 1614019) (lf 70927023808577) (lf 12214632502)) (node (lf 55528088969221) (lf 103367511432038939215052822) (lf 3244349) (lf 15034122324))) (node (node (lf 1695889) (lf 864788446912512144) (lf 128108608413863) (lf 12214919222)) (node (lf 47832447049751) (lf 69823350956091) (lf 8523800663) (lf 13892911144)) (node (lf 14966579351) (lf 963883583311200390) (lf 3211535) (lf 13087801408)) (node (lf 56628540203047) (lf 48933972287513) (lf 3195211) (lf 17046683748)))) (node (node (node (lf 1597603) (lf 10920940892388331913224) (lf 15101288605) (lf 3391845)) (node (lf 1543675923) (lf 33538661720085) (lf 136904835915945) (lf 85772107743256)) (node (lf 10330573015638421438472) (lf 140200551866551) (lf 1693423836756508760) (lf 15435874348)) (node (lf 123708011454617) (lf 1958095) (lf 3309863) (lf 819267))) (node (node (lf 319495) (lf 11068316686594672508964) (lf 8265145767599913156766) (lf 3424627)) (node (lf 46732801155093) (lf 11437512784544503480342) (lf 16040927409) (lf 139648178307096)) (node (lf 102815008792731) (lf 11806492703664705601568) (lf 69827243663455) (lf 136351522422836)) (node (lf 15235113123) (lf 1531272257522515988) (lf 3506485) (lf 14228774996))) (node (node (lf 92918464454789) (lf 35737416605737) (lf 1603338648727339076) (lf 3441023)) (node (lf 117110136316053) (lf 33539064504365) (lf 2023635) (lf 126454307012636)) (node (lf 6375612447) (lf 46734412161093) (lf 3252619) (lf 105565599039546)) (node (lf 55528894275589) (lf 8191327264458147414166) (lf 3408193) (lf 139652204838996))) (node (node (lf 1695903) (lf 3557187619) (lf 9076843046387410583718) (lf 589831)) (node (lf 100615582834835) (lf 34638576148527) (lf 7986667575) (lf 11275108392)) (node (lf 35736342749209) (lf 99135754527527676485877828) (lf 3326223) (lf 117660629778496)) (node (lf 100616656707747) (lf 136903762043093) (lf 3391829) (lf 100616656707747)))) (node (node (node (lf 2483101701) (lf 1044931881915957412) (lf 1843357) (lf 3359079)) (node (lf 10403094675) (lf 11363464594523139899412) (lf 7449960491) (lf 100065759117336)) (node (lf 119307817394327) (lf 140200551833759) (lf 16712122584) (lf 102266661453876)) (node (lf 1335331) (lf 5839167571) (lf 3424553) (lf 17046683715))) (node (node (lf 1368199) (lf 7449468967) (lf 123710025179297) (lf 3375481)) (node (lf 46732801122309) (lf 1107989974220161174) (lf 1007735) (lf 100066027552796)) (node (lf 981871590655615122) (lf 12953567408) (lf 115457138711704186634616894) (lf 12214362166)) (node (lf 29139809902627) (lf 14564368533) (lf 3473719) (lf 1835215))) (node (node (lf 756683911430455428) (lf 11215841098488869093392) (lf 1603338648727093284) (lf 10470088732)) (node (lf 7822230218758660702340) (lf 35738221977629) (lf 1728691) (lf 98967321215016)) (node (lf 10805829787) (lf 55530236715013) (lf 3449251) (lf 13893058618)) (node (lf 98967120789636) (lf 9076798001593970114710) (lf 3211591) (lf 136353804124246))) (node (node (lf 2214731785) (lf 3691405331) (lf 66527500755045) (lf 14227767303)) (node (lf 118209782145171) (lf 69823216672815) (lf 16712130743) (lf 12080021548)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 3277079) (lf 136352327729216)) (node (lf 127005875298467) (lf 136903762043033) (lf 3359063) (lf 127005875298467))))) (node (node (node (node (lf 1204357) (lf 26940786663461) (lf 1117015867454570708) (lf 3162463)) (node (lf 5436219409) (lf 12148170915) (lf 57731273269289) (lf 1835143)) (node (lf 1253401) (lf 106115691372719) (lf 16577781943) (lf 1597484)) (node (lf 123708011454623) (lf 663631) (lf 3522841) (lf 1695939))) (node (node (lf 10000343173) (lf 1400875) (lf 69825364418591) (lf 3244399)) (node (lf 1220629) (lf 99517749035156) (lf 13503584176538449985582) (lf 13892780056)) (node (lf 972865490711134356) (lf 1581121) (lf 8523833403) (lf 12080242740)) (node (lf 87650737709102135901454371) (lf 14698602707) (lf 3178801) (lf 14362001480))) (node (node (lf 22541666230281) (lf 12819226795) (lf 6913040483) (lf 3506553)) (node (lf 99516339626131) (lf 94905178124558541550665754) (lf 1007699) (lf 10469572636)) (node (lf 10478020867438799962132) (lf 581699) (lf 140204243140798) (lf 116560447045686)) (node (lf 55528357437477) (lf 103367511432038939215151174) (lf 3522875) (lf 17046683727))) (node (node (lf 9961593105864873607174) (lf 12953460905) (lf 108203214755541699262988326) (lf 12080021511)) (node (lf 47830836387863) (lf 35738356244535) (lf 8121147479) (lf 13087604776)) (node (lf 12819095707) (lf 98530627489893313900199942) (lf 3178761) (lf 126456320278586)) (node (lf 56628003282983) (lf 66526426882121) (lf 3408201) (lf 17047486590)))) (node (node (node (lf 1335431) (lf 10920940892388331929636) (lf 14967070875) (lf 3514795)) (node (lf 11879587985) (lf 12282388627) (lf 66527500509225) (lf 16644104312)) (node (lf 10330573015638421454868) (lf 140200686117023) (lf 1693423836756623464) (lf 14362001452)) (node (lf 106113677893777) (lf 1712335) (lf 3391779) (lf 14362894422))) (node (node (lf 13221798021) (lf 26941055131685) (lf 140202833862815) (lf 3482023)) (node (lf 29139004497941) (lf 11437512784544503578662) (lf 1144045712428351662) (lf 10201366552)) (node (lf 1269787) (lf 70922862583841) (lf 70927023726687) (lf 15033860148)) (node (lf 15235063971) (lf 46734814781461) (lf 3391797) (lf 16643981384))) (node (node (lf 79790579942186610048679940) (lf 1450033) (lf 6913024035) (lf 3416479)) (node (lf 117108525703317) (lf 35738222026805) (lf 679987) (lf 117658213859356)) (node (lf 2214846491) (lf 1630403) (lf 3162371) (lf 126456051843126)) (node (lf 29140078338053) (lf 122610110881943) (lf 3309885) (lf 14227898452))) (node (node (lf 1302663) (lf 1466419) (lf 9076870068535266394310) (lf 12483354682)) (node (lf 84022336846697872777953286) (lf 69823350956087) (lf 8523800631) (lf 116559507521576)) (node (lf 14966841503) (lf 1035941177349128326) (lf 3244303) (lf 12885491776)) (node (lf 88858040197222780681601030) (lf 66526426865689) (lf 3244363) (lf 136354877866086)))) (node (node (node (lf 873787397950718084) (lf 97318121824421) (lf 1794261) (lf 3457381)) (node (lf 1812111379) (lf 1387141674136125476) (lf 16712016041) (lf 92369177608216)) (node (lf 84122774184073) (lf 140200551866543) (lf 136905775456473) (lf 16643981356)) (node (lf 123708011454609) (lf 1513254010252525584) (lf 3326247) (lf 1597540))) (node (node (lf 581639) (lf 3288719399) (lf 9371954918371161129118) (lf 3506547)) (node (lf 29139004465157) (lf 105015642841239) (lf 1908913) (lf 92369446043676)) (node (lf 102814874558611) (lf 96718788228421268288176160) (lf 69826438225983) (lf 139650057355316)) (node (lf 8338730055520019054755) (lf 12544182333624451366932) (lf 3522869) (lf 14362001487))) (node (node (lf 92919001325701) (lf 26941055115281) (lf 1603338648727339044) (lf 3539327)) (node (lf 99516339626117) (lf 33539064504349) (lf 2023603) (lf 136349911810076)) (node (lf 2080595991) (lf 55530505183301) (lf 3293443) (lf 13087752250)) (node (lf 99517145063587) (lf 9076798002144061571222) (lf 3440961) (lf 15034138710))) (node (node (lf 1695919) (lf 3557187603) (lf 9076870068535266164902) (lf 1105992)) (node (lf 118207768879251) (lf 34638576148511) (lf 17114800375) (lf 126455112319016)) (node (lf 18143888220177) (lf 99135754527523827993837576) (lf 3178773) (lf 15033958464)) (node (lf 100617059377319) (lf 119311441764505) (lf 3473749) (lf 100617059377319)))) (node (node (node (lf 4630585349) (lf 8560081976655523119240) (lf 1745053) (lf 3457383)) (node (lf 12013707411) (lf 1387141674136010772) (lf 1957999) (lf 102264782405656)) (node (lf 119307280507017) (lf 7084410014100092207262) (lf 136905708339416) (lf 105565196386356)) (node (lf 2617548835) (lf 6107603027) (lf 3457321) (lf 17047249022))) (node (node (lf 1630343) (lf 11879702695) (lf 15101272225) (lf 3408249)) (node (lf 83418980732527781374738436) (lf 1107986125593821334) (lf 974947) (lf 102265050841116)) (node (lf 1286173) (lf 12953567392) (lf 115457138711704186097745982) (lf 13087719478)) (node (lf 55528088969251) (lf 972894631594852500) (lf 3506487) (lf 819279))) (node (node (lf 24740957921293) (lf 106114751783081) (lf 1892455) (lf 11274616839)) (node (lf 1237015) (lf 35738221912093) (lf 135255098540210) (lf 100066832859176)) (node (lf 10805829783) (lf 55531042086981) (lf 3482023) (lf 116560715481146)) (node (lf 1368103) (lf 1777753) (lf 3227975) (lf 139652339056726))) (node (node (lf 3288473609) (lf 3959840803) (lf 57731273498697) (lf 14228185172)) (node (lf 118209782210711) (lf 106115691405495) (lf 17114783975) (lf 12214255660)) (node (lf 10625473221738958618640) (lf 1794255) (lf 3375385) (lf 139650862661696)) (node (lf 6715398561535624495238) (lf 136904298930389) (lf 3408215) (lf 6715398561535624495238))))))
set_option maxRecDepth 524288 in
private def p1862843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x109c212884a92cf259c033496987d61ea24b3c56b0c96162a1edc393071e110a1eac3d509aa0f6a4b2c041024915c63148570878b0f14233491389c6244a4b1c3ef0d5925860e5871292bf09c4474495d87c61f5a4adc40d05951d5e27384e90e9110563ab84150d7d21961ce83e310ca14422cfc29b0b3e083a1d7c4cb075e11624acc39d0769227615e82bb01f2227247dc4e311f5255e184830700f125560e881c30de9254e274874e92a3099412f431d86360c7403c494f872a0e3c25d494d873a0f2a4a5c4c3098224ea2a7c64b0a9e000a4a4c237055d251e06f83ca8ad318ec2b4486590ca0eca4a2c4ff095211ba4a1c3d907b60e9c21b49418fe213cc3a9493f8fbe13d43a9493d8c3a166249dc299106e0ed249cc5110c7e193c2fa80bb10e2201a49bc6d905ba1dfa49ac839076924ce223848111ca243c22b4931822a16bc14c492f84e60b3c14c4875857e0af41258874925b0e741f0835b076e21ec22a480b889a113c405482785ce09e41988827123d24ae26383b4925303940708554924f072c441492586b61ec2491c1df057d21861ad886090e3133c1da459f90e2167a490c3f90a39247e07484f5056124761b284668b0f0ffc28e45838c86160a2b2c5650b0d15b62b68066923716bc08a491981aa0a8a48bc8e10a25222e445859e8abf157c2cf48319062144a40ec4e7073a144c43283b48c2b185410a459d8c86167230ac81d0b39156e30a855b0c7e144c25f84c108b221ec1db491581fa0afa488c2d31221244e27487528bdf17bc1be491182f20cd230ac5f50c2a242241cc8390be9243e437859a921b241c35a4861888e1152318c447073a13c41db88610be6194c318490b81f60f62484c45909960eda435c35b10d5241e20287e6920b0d6c1dd490385ca0aea480c3fd0a3923fe1f6804d022923f6202851c91f713943f848f981f60af247bc0b5076d23d627283eb0906144a403c8070a2123ce0fa82ba91e3201c28a48ef85a20cca17ac1e505ea0aba2c2c60f0b0923b616a8273106923ae07d82be91d313cc0f482ae900f201c14c48e78a0e14243e883e30fb5239624081e9041d20a613882db1051238e0f4848704212386403829691bf02d414f45fd8ca617f246ec28b05fe0b2a2bbc09d081a04f205fc003017e153c325857691a3234436384890da5236e271854d0a2123660b8833491af0c2c2a248d18da2234427386cf09ca1b5427186d909c2235621688d38952150a468c5130da2234420d86cc91a30fac36348cf84d6098c03c480f8d961b144074243811e090c03c48cd84e60b3c14b48cb888e115a464c07f00fa0ce2463c49908a905a60b4840f086d15061ce83c881030ddc04083748a7f02d41f68299099e0eda25ec541097a14fa462c5270589230e26184c90a79230622c88bf90360a5a45ec73503961faa45dc4ef05f20ac245cc195068522de28482bc916b17b41be48b38a060af240fc81f0a210c5e18b831900f1225e21685010a8d0c0e145813506260b2a180c301060505760ae82cb059a058444b48b1892e1482457c315057922b60fb8311057122ae20e86ac9153031c15148a789ce1f5a452c41d0f99228e186830f00f1228611181a90449227e17f82bc913b07dc03c489b906e0eda44cc4fd0a3d09861308222912f091c03c4887807e221a44ac33b1127219c14f4891880a1482447c4ff111b12a42a246178c2e143c445c55f0c89207e40f833a91130b9c3b148878a3e0dc627c84fb06e122160fa828d057d220e138829a9103111c23e845890ff0c2c281854490fb206c22c4303860601e243dc6170c5e17da160c4d7058121e60fa828d057121de120887582c201e2439c26100f121c62af85b28b1315942c448099012185212fc25f00f121be327861490db075c150486b873a0eda2d8c50107ad168e2d886430b4521a614480c30545219e40285d490cb204c31f4863850a0a823c5c78b002d21861ce84d090bf19fc3da80788cdf1d5c337801690bb106c397485b89ee208242cc42d0a02150a42bc2670975215627e851c90570b9c4154853904a1662428c0d509ae0a8a427c4fb07ea1472426c10f0b7316e4329857e9097019c1be856d0c9a17b2424c2bb057e05ac081484789f2124428c4845866a209c158482985de20a419948438806147a420c3a307b1032614480c9054517062b285c08ca3194c328483f85060af2320c6430c81105620a8382907b15942db483b87460f4a2d7c5af1073193c2c048378ac216d22b3c63109a1014e03380530ad6192c2b345758bc6156603385590ae920d60e182968bf3072c14b45618ac217e2419c4030a3920c6412863c905f06e410e482d89e6111c0e381e908ae1194309861d8ca61872415c4f304aa07a41988829855e209e2e988258ca616e2411c0070022076a410c4970a35207e320881d8c86175a2aac00300ce1544326856c8aa7000c2aa8552903716cc40cc62f0c2d205e27b851a902b09c414c45d98aca1762409c64f0be920463d487a30f06203e2098382901b0d7c405c00306fa154c31d85ee8abb15742d84399873209a425d48098c9e18fa403c63f100b193c2d7480380ce09742b5864b0b4d200623e848b0f5a07ec37447ff892607ec11147fd8eb21d943af87fb86b60eca3fcc1ab04551fde1e484cf05611fd63eb83e70f51) (ReplayFast.packedGroup 6 0x26e408940438086073410a49eb842a067c10949b99372084a17bc2f7056127a6211853c8cd31ed4334497d8f820054005897c93cf139c2a049e5837e115a4f1c0c713c3035c33749df84ea09dc0e4855313492776023817d0229276e107801d04252766176879893af08ec29d49d5806600c408949d385060a8a4e8c3850775273e1a8835309bd173e00185ce873f0e7c2b8860912b20e5a4e6c349068a0eda4e5c17505d60cd2174c25305d20cca1cfc39f0769272605a892e85f7149c0ac82fa82a7054c0aa853c8a730e341c58538938f0d842a8461f8dda187a490c4fb124126b616789ac8f0f0f7c1db839d0f0d187e00580150026187a4e2c22f1189270e103845886130c2446749c18b2607ca17dc2fb0a7926fe27687dc8cd3002c33449bd85da24424ddc4590c36186441e85610536133c47b49b983be037c16149b789fa146a321c7710c8526d63bb83f90ee926ce1f689809363237c2d788fe935b24bc17689ac8f1f002c3c7475389ee13f43a94961838625824d7c033006204424d6c867066926ae2ef867706ce0a6c23189a98bd216ca4d3c1c31129269617882f30aad268e223848108ad179e1bb845910de179a4d0c3f90eed267e2fb881908b1267630d845892f71ca44bd499b838e115a4ccc2bb057e05ac4cbc09b020526560bc86d093271d1400a800b0026192a4c8c5fd0afd263e125898d835208024c5c7d9038e1c3a4c4c2830541261e1ad845886d3155c2ef8368930b13cc0f484811307111c2334981891a0d6c484479380161e4a3b6c00b0ed925fe33f829a8f371c2c005879a92fb004c319497b802a004c005863a8c870054009800b0c8525de2ea88051069257605a829892530fe442348ef8d62232e27c879e916b019c31584289153005c443c289115120ae1ea83d7007e0e9c1d4801506a11e7e248851a8f37004c00a861089b313641e9479984aa23ba3cbc1e911d2214c1074793802a004c337478f802a004c31a478b908e1f42334c0150cd11e1e37883f90de51e1648f866105ca108c2a34783821e03a43eb476d802a004c32641bb83c206ec1084575871215d41b5473f8e0e1ae416886be8e4713e427d87da8e0f0b4c16f87008dcf071c10a46c589de0aba351c7e109161bca347c6eb0dca1552346c16501420412345c7910f761a142aa468384e219c414c867f900a16ea33dc6ad07e21ea233cc3d507ae14141b7467784ea09dc2a9467389c623ec0fe862e8cdb19b4165467184e20ac2269c271055d11ce23984d308ed19b609d83808cd3004c32e415d80de0572332c2791055198627a88ca8cb30e4444340178d0e005a327c6590c9d1936347864c8c9719b432546438ce2190a31dc6690c75197633f878a8c731a0c31c46378d1a18da31ac65d0c6918ce34586328c5f1a4c317461f8cc2187a308c6650c21183e33b860e870719ec1c145d18cf217421a7c03f069d0dc61c8837086db0e441b6436f87220dba305c67b0c150dae1c4836a86d30e241b4436787120d9a1b5c34706d50da61a3836886cf0d1c1b343838ce60e0a00ac0150705002e00583828027004c1c140178f26005a327c6a3002d19363cd80168c971cfc00b46438eda005a31dc723002d18e63c780168c6f1e6400b46358d8a005a319c797002d18be3cf80168c3f1b9c00b46118e0e005a307c783002d182e3c380168ba31e1400b43818702005a1a7c34f002d0d461a88016869b0d3400b435386a6005a2cbc5d10b2d019e30580668007182c00145e18c1617822c9c63b0b2515ee31d857a8bbf18ec2ef44518c9a1142303c64d1169154632685508b9719342e545638c96158a2edc64b0c0d00962ed80248b43176c2d045a58bb616922b7c6430add15ae327856a834f193c0d346038c1e180a2f5c60f0bd517a6317861e8b1f18bc2f444d18c6e13422b9c63909a115be31a84d08ad718cc26844518c2211420d3c58f034d019e2b980668ac715ac03345578ade019a012c5630049000e2ab8002905300cc494480b89de20a21bec38d06f90d2e1a5880a903b0f8c40e415d80ea0572415c2d1105520b6240882c80a700c402948cb87ca25da443c34f110d10563ae8414917711f446548ad851622b2400c2791175129e244880083e700d40f941ef806a07ba077c03301dd07c601a81f088a30d2c22844a5871a129a214c38d09490e5e1c5842880a300c4028404f8062013a1b5c03706d50da601b836886cf00dc1b34387870e0e5a079c03301e503c601980f08a970c542a5483f89fa20fa121c39504850dc61a7837080bb00e402e405b8072016a081c03b0205041601d8104820300ec0804201807a08020ffc03d03fd080e01e82028aef25743e64437872610da1d5c35107550d8e1a68362886b0e4c21a436d869e0db2257c395095d0dbe1a7836e84930924115414b829615da0b4c39302d125e6185834092ef0e7407483c88ae315c4033454b8a06152a4bac27704ea07242a945518aa2000a4b9c055043525c60f482108ca7191440c845c8b8f176c2e345c38ca6170a43bc08f10ed18a626684568bdb10ac2a345678ca6159a1bec37d094a17b432686248b57194431e458d8b5618a42c640ff8a1203fc15e45f58816151a2dbc6490c7e176c32785b70bea21c414c496f807600f43498503058525b634b81cb0d5d0c16182854892d7)) (q (ReplayFast.packedGroup 6 0x19b60f4866c94830d740ea84588cdb121c30042918f920054009862e821b0a0c15182bf014e043209dc13b05220044003866d15220b324b9c5fd0c3a29041e5426584ca25ca558c2ff05160aea086c0df02192ab617f8aac90932a6c424436d807e0db2557c28b03ee0c4415d4aad8516237405082bc87a713741e9405584ca01541124aab89f6278a4c1c47f13052aa61d480fd07b9247623f844712392a86223847f06b629945508458954f0ffc3564aa5857e05ac15d416f82de0f72551c4af09752a86301861882070a3c0814a438372290a54fc3a5153a13741524a9d83ae07641a8436386c60efa54dc03b007a0afa10ec0a703720a92014c21d0052088a479c28d11e505960fd82be814302840b24a9989d60bc4251853a90db0a1c43640d781ae2a5254bc28505952a560ec82a895270d840294a91848e08aa547c2ff06790c3618684ab0a892a361ca83930a8505960b28102950b0a340fe82be80bb01740954027824e009c0954a7588da0dba4ddc28d069d24563f0822187da12344dd408b843a022c110478f817602bc35446cb851e2452160c6cb0f1d0ae616082b885d7138c46d82ef05d51db63e2876c946301d403b832485b30b6416349ed8706004c00a8351069e18e4216850107ba0f4c1fd810091730edc26584548eab130c2668a8d0a25156e2ad87628c5303ec28483f71081156e2ad8a750eaa099c53a87550c5222e434f462994ea1d544f68629146a1da45428a310a2512b627f84ac950b28d454287688c5328d43b48a850c5128c61f7841b0ebd18a631f886f0c9220f438082e103a218a24f6ca350ed2139c27484e30ec21ce44f6876a9117083c44585128ab728d43b486e10eb228c40e5848b01760d6c1f5855a951b202422b44ad895a0c342a24a83825a057c0944a8183f6088c096812902be21ca53aca350ed21d645418a81146a1da43ac848905ba29d4324883d053e02ec5184a8b847608dc2324a8983f6141c15d4a87897e133424581cb11c2143a542c4890eb12a0e1f58a3194621d7a540c1d10e0129fe0e081d50cee154453ec0ab053129ee14b84cd08b129d651a87690a261394273876714ea1d8253cc1c10aa529de0e5845c94eb141451a876911b61dac46a876294ab063c52a4a738eba10643c94a55830601e2121c30b0a060cfc19e8a55048529c625484ff0a8605bc2a24a6f89ca12142874a6d91d207a4266846494d722ec534c8090a252836138829693c70fd428f45ef8bde067c2a949e193c2075c4f1460189e603a41f483650c020f2c26784cb05662834233460189e6181430085c10bd20acc266846688ef13dc2488476911b10b41e983d5075204040b585468cdf0a1c144866e88ef12a4446894508ee114c12581fe94cf133c1e54a6589e603a41b2894c94c702a4059855094c313dc4194a5f89ee147252ec1710245296e2f485f694b302bc0bc891b92360a7a52bc4fd1065235e27e88208c5318a414b44b5896a235a52ac1630a8d26ee1ad89ba88d7077c235489b91360a7a529c027005a0882528c49508ed293e0ef8468949b201414f4a35946a1d8a426c84d0ce1292e1ec83d302da026c080494385ba0cd207fc3d507b2250c26e816f01fd248e1378922948f148c5234a49873a0f1a523c5251095291606682a29487093c10d4a418996118a51fc0d3077e00ac09449b1816a26c24d1c1cb1345082623f8447041128f627c8a03892a146a2fcc2710bf108262ff860110de163c2f4845906ee0824233425f947a280c4ab818304be0cf251ec18f04ca0d0a51dc8130bfd28d651a8a3d0a3528d63b289210ec2106c3af8759147628d251ec4f90ece1d9420d875f12421d843ac8a3b88fe28e2341c0b50d0528e6223839d07c20d6c22a8a3790f60eca4ddc0b5137520e641c810e946b12443b347fd873a0eb43ac83e10ff9287607480b5143928ce1e48991021d28c63ae84170f2507161b281c4945f175c1984a2d83b2075c3374a2b81be108c33c46158c2a0cea514c83705311776053817102590e8627d83f510750916260839d0742119c2a885dd06cd06c612281b0944f075414d4a19803a007c50c4a25852204dc1654a2389de02ec50f41b1836208aa439c26910e5288628c849106dd287e16e8a1d85de1a0a29fc805102614fa50dc02d01b5227e145889e9377072c4dd84cd0996286644d829a9377072c4dd4a1783d223a42348a0d8bd216f22aac4c90a75039e14182be81c7039c07185548c4309ec13e855084af071c49941c589e6121c0e284cd099623a450683c6838b13cc0f484670c4618842e0860311d2133c1e341bb809a121c27981e911c606ec1598213038a095c4144a1589f60fe428c4a13876e20e40884a1189960eca507c0b102f223fa506c6030b7d031e36a80d7018d282e35e80d70c95282606b860e940f0a0c152495987ca2562502c30b067d280e4ab833e9403138c3d840c78daa031c31b49ff87420eda2d5c44913350bae2d5853c829f0bac0a7833493fb08f411d820e829f053c16342f584f20bd217bc27901ca0bda4fdc25305e20cca4fcc50708a607f423849e185420aa4144828713c127de437881306c2073448449f584b605f419d49f38da2031c06b801693e30a2432549ef86920d141d949e5889627924f6c30b112d0c261a18309067d26e60be85568227) (ReplayFast.packedGroup 6 0x28c211ac44704e6074416a822d917e115a115c86d05420a8c0dc81d9014e115c305861910d203242b086a70f6a0fc448241b380ea06cc3948227850a052e166814b054506ce0e8844706fe0e3c1ca81b508ae18642b081b30ee2215c24b87a30f8a1ef420e82c108361ed405d83eb120906ce22381d1036a115c30d883d05b628340d98744836b11fc3d141b387260e542a588d70f921f14275847d1176153430b41b186fe01dc1c78395044e1e6c4be822d045606c400881b3035606d413682350dda2b243e1830510ae1dc426987c508fa15343e487bd10b21ee420d841d0f6a0b0440e80a701760a9c39444d386fe01dc03a8a8111ae14a419187bd0596107409e4305892e1f143d1847b072a0c143b8854d0f921ef442c87b907ce106c3da83c3873a2b02182c01106fe01d4436872903a222ec3de861b083a20f4160813d05c223745068744846b0e441ca81c7046a1f0c4b58479092211ec27085050f461f143dc83e70f7a144c31f886f08ba106c1ad87b4846b0c143b882350c361e8c3de867308361ed2182c481088e071c1c8837f00ea0e4c1ca83050f9213ac26987c51176184c3de88250c3a107409e82cb11ba0b943a281e913360ab423383df01be0f0c1ea87b889a70e541c983050f9213ac52c874503d20a8439489a3105a184c298882509a509b62d186ed038e2afc4b587c31596186c43785a10c7e01b44a7824f14de1f1452c88e50e8901b603b806d071e0e5413684ba95971bb44d18ac2957f1bb40e3847b15961f0c56687c5150213ac3d18abf088e071c309861b0c3a168411a877114b21d140f488e308ce01341b286a70f72169627d8900846b16842d281c704aa239411a874505b626243944acd8dda22ec437863f14dd2b2e23d81c707220e5423c849109c21e8c3e2850f0c7e21bc22e835b0f6a106c3de45a38b461f0c564c49312d5168e2d1847b092e1f1456184e503a22b1e30b88ba8b470e3c1ca88570ee22b1c3e2894f11ae093c3a2886d0e52074416d8a0d0b4608d2563c4e508fa143c31f886f11762b160e88ac385421ca255fc9a310c61ca2557c7b507d61e8a554c1cb1346206e40d88cc9543072c45f89a29523106400a4a81803629d61ca83930a861f22536caa5155e01e2534c3f906d9219e4338814856b1dd4336876e855b0ad426182ac8b5f16bc0874a6589da1cb252cc4fd1561294626684bf055d26ae2758447042a010c02389ab134923ae27e88ea938327044d248e18ea609c44704809901222024bfc27112fe23a244ac0af02f22252525c2f90d8928be05b867693ef02cc4fb4a0b85520a841438a0a839f073c33b49f1850e27c2510c2670685287e20e874a81e715c42be80f294331fb4177874c836f2a9415d81b7048e0c8250bc3ff10a906f60e481bd0aa512b627f847308de114c43f84ad03fd266e2238a691335259e4b3817e93cf16e4158459d8b3a28ba4d4c8c311d11b9e24686e682030e8c41d8a4b02da0d8c003810090cb1204432497f8b82186a432c44709e607a449389a908cd0d2620288b0848b0d2412244b58a0612d2348c4e710c90dbe1b786908277003409d4973807a00fc239496b87220e54239439f87160e7a122c4cb048924de2498a80921b13c455f47f789ea1fda485c4f314d9038e01980e2920f13cc50b4875871625aa430c4ef143d1f1e27889728f3b0fa4550479385ba2962347c65f0d1d1da654d88748ea713a428746cb87c22992348c03f144119ce23f88608cdf1424485457589f229422b9c3e313cd129601b8574893719cc489415d80d20572234c5090d9511962848aa8889f1d743c9444d807a29d21b8c2850cdd0dbe01f8370852300fc1b74239946a1da20adc7c900160a4200ec271016a25fc159401b8ea6006c00e84f715221f5427d87df07ca13e43f887ed15421ec2076c5c10ae5007627b801d0e6e06e4029c4d70541007600d84f715221f543a984fb0fbe13e43f887c709c203b400e89250fd9007605a827107ca03a41ce8a1311ee00742f985fb104a17f42b2891f05661984532810f03da056c03e805281db13dc076401b89ee243439b89070df6006c076c1cb0fd9006e27b84f90fe2241c37d801b090e1ec200dc4f709f21fc43a989070df607a454887d5121a1cdc13884fb0fbe0e743e386910f3a138449b824f15860a5c2d685b3104a18742af88e90566084411c80ed01d601fc2ab85590c5a1194227844d0aa6129400d846907862862232c61d0ace119424d84a4958713dc48687370d6a1c6434987c90efe0cf41a1818b03261b6418082d70ed524de27b84f90fe21d4c48386fb03d22a443ea890d0e6e09c435a859f041e02ec2cc859b0db2209440288e905ca24dc3bf818b067d24de3a984f7121a1cdc13882970e330b6c38c418d832a063449b490789ee125c35a89070a412b061ad8a3710c1243627b87b109ee13e43f88ac10372243435a8a910faa13ec3ef84e1157e1fb2560c4f70fda13dc27c87f10ea6135c27d87df15221f5456082a5014e125c37d81e908f613843d88a5b888e0e741b283e106b6119c52d83b6958324342904abf87c20d941ce844708fe0d6c22c86130c3217f42f5856107960ddc1db8abd81be01040538128921b13dc4864abb81a22ae60ec82a4956f015c51f8ab595060412559c4d705492a4627b841b0fcd))) (q (q (ReplayFast.packedGroup 6 0x1e8e3798107095619ec3f087770f52072c02687930a8b107c36844ab879e1f9221ec2d5087a106c1ecc2d50fcd00fe01d803f07b110ce18e85470a8a10cc2558078887b23dc3d84243848621fa1e7c2d509c214743d188bf0fe210f449087770fc613cc1e7874a887b138428e82d5117e1fc446e87a311f2228c1858a05087a151a48ac03b12290f3e185887f0a8e090c1e78915807a0ae247bc6fb0fda08843ea48cf906e184a3d1c97509c2147426087a3117e23dc4bf85b50ac225441fc89150c26233a4a8c7cd0c261f8247bc4e107ea161c46e47f18fce1fc41fc8950917f13843cf47a38f4623dc49087a88f4725d4270851b0a3a1e8c3d4858707f222fc3ae4a038fc219cc3f149ed8f9a278e20e86cc92eb138428d82d505b60b744ba87e7083a1b624bfc4c312ba0a5c3e781d10e1925d6258879b0816150a4b5c9510fe1255e0ef82e50571254627887de929f1f8c279874a926f08843d449158fa213c43e54471895211c2309c3ed0c2522fe26084c30f4a02d41f2893a9147228c45f48f98eea13c43bd48f78f5a13c43d348ed91da1ba423f86f691db123424087ac91bb1f8c27887d6919f1f6427887e8914713cc45148bf8e9e13d43ed48a389e21d22080c3a302020f6244ec95512c21b6a029c053152122360298a6c90ef014c4a8487380a627b212fc05304bd03fe02980fe905b014c49b482b80a62952413c05310e50c2602983088017014c005401380a6004a40dc0531055005602980149017014c4ab47c980a621da18ec05306390c5e02983168f8b014c45147c180a622723b4c0530ed11ef602988ce8603014c180407980a601e23dcc41d101d1bb61f687c112b90b5627784e30f721d4427587ef0dda1be40fd84c1098613843de80b50f5e0fb43f586130bf620f43e2877d156208e416a829d03a21c5a16ac2d50e2d1f1626087bd0f72138c3d783ed0fd6184c2fd883d098625743e1c2db0e2d1f0641b86128f7b138c3dc87d30836138c3f287b98f7213b427587bd0fb60fe43f147bd8f721bb427687bd07f228f437847bd89c2280c37686f28f731bb4275884711621bda3dac3ed0f511e8e24a86e88e53125444c46ed8e52138c3d186ec8e531bb427684ef09d61384394849113c626dc3a447a388361f923b8c58502211ca642787da8ddb13ac27784ed0e521bb23aec7a70f9608843ec47298eba1ca43858491142a1d2a3aec7d10e8b1fa411087ac8e531d24385c491136d1bb627187d309c61a9c3f546c5921e1162353c2210f5d194e3e689150f51182e176860a8c630a2c15f461785ba107c36b461386b623da305c2cf0669168e24a84f91085152e173833289b302ec49744d38a120a2c47c446f81d21a0a1f8c365078d0e96517829e872b03344e943938ad201421c8c3a506a10e3e06882a886ff037c1e6423592ea237a115ca630ad9089e0e1829e836b142447c41b189b211e20a5c1e9055901d613c8a4a80db262450d89d280a701b403a80530f821c2c0e387c50f821ef40a5847b08361ed408687a2829713842718a74821b0fac1ad86530a2501de280888c80db01d43e2805300da1f04245838f072a12ec127870b038e04343e184e5117621bc31f851300ee1ef2086c7c1091608141c88395095a25ac3e481df09c61ef4445807788362aba036c053040a01b203ac37f12fa014c0d880750e1606d423d84b709221f0c3d18235044e08ac141814b09fa14741ef8283040a0e4403b807507262624151802d03b606a415d82bf064204641a186a7132e05c402683a1021a1ed42c083db90de19ca115c7c3038e142c39489a30c36176441e85a111da08e411582e505fe1dc412a82db042a0cc402681710f7a1a9c20283da84570a2c164422789221f0c113822a860b0b54550422b8e1608ac12a833d0ee1089e3a2823509221f0c03a82e51462089c394897f134508d627b8a8c84571d1412b870a836b1c2c0e38205071e0e5425d824f136e1d140da89330f8506d61c88077072a13e4237896b08a607fa0d9c1cb0421014e37681b50f8a1c2c0d8838f072a014c3b8826709761f0423d84930f8606cc1154053846a06d43e281b106fe25f4193870b07e2014c182872887e301dc03a8393072a1f24546854907e213fc18f81b30f850c160e881df09c6153426987c3092607ec4a78745049e202a029c053064e124c10c87c303660c144c4874480a7253c10b805305420e4403b839509b60a0c143846f0405014e10b8052836b08d438581b106fe0e3c1ca849712fa215c4a78771042e208451e84d70f8606cc3ae81b5158509b613882ef0d8908d63858ac90f8606c41bf807700ea0e4c1ca897d03661d741368771046a1d1418f82790a96135c18285490f8a1f2427d85270f72168c45883df0546029c1de87b50c620d6c3d1454b90420c143e242358eba09b43b88ac90f86152c11a85a3836a1ca211ac283054621b415082bf005a08d22a5c4d709c213f428187c50f92153426981b91589134e23e8ac687e3140c546430588fa1d743b882d100ee01d41c98395055609e4173831f0a921f24293854d0ea618f4324863f0b86176443782c5066608bc45d42c182f2209a0dac44703a206d440d845684db2b243e1838f072a215c133847b092e08ac3e242358136182a115c7a30eba111c11a8729067a08ac26b8283151a) (ReplayFast.packedGroup 6 0x1ec427687a6843f26fc3f9418d811a299439b408d811a1fac28584e509d2063410f88fb0d621d3c07d83d50fc506363f5818d051a08b43298756845b06341468653045a0a340c687eb09ce023427086ab03f612a424984790732136c41d422d851a08b40c687eb09ce194c378404f86ee0204027428d8fd613a43a5818d0f460f3c0c684e1087603ec18581fb08d20afc26d84dd051a115c23884330f9a1ea43f0835b0f5e126e0e8871088e311ec238445781f60fdc3148a3f069d0c2e379822d86161fac274822d09850c2e3f584e90e9608b60c687a304590a6e0058015118108b60c6829b0ca61ddc185829b045a023435687e107ee1f3422b87a886170b3c0c687eb09d21d2c1858762853708b43f584e7011a1dd4355843b08021f2c3d3829b0fb2115e3f5848f0f850a6e3f582db093508b63f5818d09ce115c11686530ee908b622b829b031a1fac27484e1045a12fc07d84c38826264a25fc42d0b620e9c005881a845b115c31787eb09ce12fc26187d90916072c116462f831a1fac27482dd05b6126c3178693943e1af2317c897059e0b7418a84148937139c38744578eee115c3f5820507b21a8c3f081cb0f5e0d6c3d4445788760a6c3f584e90e96063427080fb0f9a0e8c1eb84318862234a21dc8a70fd50c2e18a888e853702343f584e70d56063432983ce831b1fac27384e3011a138448986b50fbe063431786fa831b1fac271808d0d6a139c3ef877f0fd60a6c271808d0d6a25040c687ed0916072c3d7830b124a1f52185c4e309ce1f7c48980fb09c20e8c21d83d685371fac271808d0d6a139c3ef877f0fd6244c271808d0d6a1c6427387df01f61a4c095829b0df624fc02c880a85371fac271808d0d6a244c27387df01f6009c09384570faa029c26187ed03960a6c2d9881906161ec222bc4e309ce1f7c48980fb09c218a4062845709360afa38cc7eb09c6139c3ef808d0d6a244c270862f0e321bea3bfc3fb0fcd18be07d869303f6124c014862e8e331fac27187ed0396122c4a0877f08361f54500835b0e321eba4a0c7eb09c61f9a317c469057e0a34317493f83f60ae23f5c7eb11b9243e0c9818500f123ae09683bf00560d8a46ec6170fc9235621885429183004c327487b8cea1e043d087ab14f2155a04bc097017d21ce00588728983243c18543b9898212fc22a887b077122fe1fd87e4915f209c3ff43d5885a0fec14883d490772a6c18e87c08fd720ec3f583f909c214723f5c83b011a138445f88fd0fd520ee45f883a90b301ac0cd483b91ba023427089010d591fae35584f10d611f0e0e5835b0f5f12fc26188c08ed724a425546ed928213ac277874e8c271dfc277873a895724fc27784ed0e9100a602b81fb05720afc0148a530f92048a21ec057004e04a43e4802d043510be07d80ff11320fce24a8290879f0234356430b897e12344c3425f81f6097c55542d58efe13b43ba425f874618a451f846d08ae23aa081c96b09d613b43ed40a18d6a13ac358408d879e138404680a106161394274825f0206087c3a7842d07e5040e2708107087a0234050830b04be235427081030ead097e16a825f09561f5212fc2d5087a0284185891309c223ec0fd8ab10ed6097c3f687b10982130c376425f8d260b5c12f86d88617028404683cf05aa13843f9830b043e1fbc21684f307e61d42185c0a1011a0b541e787f3087a041c270830b11aa1fca185c4e10fba13d43a8810383f60c2c1f982b9057610bc08143f38616151a050c4c1098602843e187af09ca1fa41f987d112ba16d42b086130f590fce3e1808d05aa0f3c457821f085a13841f98291107511e61b684788f87023427087c30f5e235442c843c8f5f0f3c05084c309561f4c4ae85b50ac20f3c26087af0c261faa3e1c2d5079e1fcc05084ab0faa02d41f7894a8957106c04640a1811a02843e184ab09ca254a3e1c2d5079e0284457821f011a1f0c272877b059e1d9c18a8896915f23ec3f9477d883a1af2255c3cf0efa0b7420e86d68143023421e83cf05aa041c27084ab0f86235405047c38f861df2255c7190efd10ce3bb83d985b61c42050c4e701421dd2134c4190ed9087e10f84e509ce1f6a10fc7dd09e21fba014c4db03f611d4014845683bb01041bb408d895613943f184e90e9610f41ec8859092612a44b9829309c207ec4fc84330a8609a421884bb011a002c0ee821e90b3124c254875703f60db423940a189ce139427087570fb607ec1678761062a0a2c05082ca8d4f07dc03c40a181420b0a22bc28f137510f61e782d508ae10f437c86fb09ce13a437886df0616225c42c443d90b2115c21e86a709d222bc20d889706161d343a382210e8122be27384e5115e1f6a353c3cf0fd6106c35348f78016004c00a863891a7004c0058015002d22f6247848b0f5522be3d1875690b30f6425584e909ca115c3f1874b0f470c2c44747458026005400586368ca712a442c445788ae1d14329843d09ce1bc421684e50f461bda43fc28b115d1e8e27088d28e8b194c22b87a3075a139c272843d09c21d74216854309521d123d1c4570ca610f427284e10f46139c20d875c8f4710b42a1841b09521f4222bc3cf0efa1be414987eb117a115c353c6a70fa5185e209876c88af12fc2618617052e16cc40c8457091a1eba329c7a30ca61bca3f8c0150c1d)) (q (ReplayFast.packedGroup 6 0x10f41a74071879a0d943d2404b8c62012c15c406f82de143201ec03b007a01bc03889150c620c820b7c16f0c790ba617484fd00421472181c1b9121905be2fe837f02dd03fe07d80fe85d3008417487e30de61ddc3f28475060603544e94303887615342bb88db0c9217641d583030ec511d63f2872f0eee153437984750a8a143c2b7c48f0f5115163bb87e50a9a1bcc34287910f7619242ec883d0156151223ac7e50eee1f3423a896911b511d63bb87e50a9a1bcc32485d90e5e1e443dd8685107a02ac08385a10f52123c2f0443b8506141c07d81f501fe115c208c0c301a20d3a1e3c28301f607d422b843a87570a0c283847505420044004845303560f1c26f82cd08220eaa25fc5d9107a02aa1e3c50701f603fc22b834e8607276438842e980421ddc3f282e9014e1bcc24283030e5e03543e6881d08be084c3eb42e98de61a143c887bb020e0f1c3b182e913a61cba174c54d14de18f432485c30bb220f405582e8878f1bcc145830305461cba181c54d090a1a143c887bb020e29bc32485d9107a16842f080ab85ba07cc055827714f907ce4fd81bd066a07cc19d42bd84aa1c02109c50901f60a4407f41f58a1203ec094812701121da2090c2df097d046610a817112c902962b785c480431f9c01088d70425012e0b088590641008610980210506012c07a8119023e0a92025c02100960294109411f83ae076400b40a585060a440528919080d02962848885014a032e06180d1002d029614180a51572005a010c77700961f8c10982ab0e5e008406f80fb01f2047c065411d866a0ccc041825112cd032e3eb87770fca153439783df0a2218f430e85fd0d0e1a143c882050f52101c24183650796132c23381df104e086c0dc81a10a8900863f287e3023a0082060c0cb0181008601081210fae1f942a683df0a2219242ec863d0c3a1a143c8820505561ea4203848306ca033c06980c502de1b4400b81ef05ba06840fa8a43066500863eb87e50a9a0f7c28886470bd6192441e85d90c7a18742e186850f221eec10282ab0f52101c241836500421b4416e808502de109421381a103de0cd4199817102f6048c020837906ee0e14011834b08ce2a2c0cf868a83df0b9429b8a4f0571068616e854d010a1444324883d0c7a194430e829f122e02dc26484cd04ea2a6423385510b2207ba0b7c651060500861d686870d0a1e44083813f057a1d8c29382ed04e60b3c46682c7125e0b140d08020823b15341ef85110c7e204c324883d0bb218f4328850907ee1f34148811d014e24bc3b184d305ca05bc1da40c18182005a08ec509110a029400b8057024605c430587630516134c08e82e512861b421cdc1d703b21972189c1d703b218e2181c5fd0c3a0f1c26384cb0a7a255c23342bd819e0e6c45682bd062601e215ec39b06060af21cdc0590312048a052c28f01490af648a86a7057105be1cd84c713d20f7208ec0fb0a122a6c15e82bf023a02940fa824b0246015c02c835102de01e2109c7e70eee084c32687188f4720fc4c780e68eff111c1ad8a3708b1193627e898913a6030c06881190c9a005a38cc6f300961f8c10983df0fca153424285150c921764141839513a61b4406180d10232005c38882df04aa0ccc17282b903520a82326c1a901cd084e3bb82130e5e1f9437987a907fa1f5c20187cd073a0f7c1ec862f0da205a605d81690fc118be20c88d284130d6c104462986660cd412d896684271ddc02583df0e5e1f9c3dd87910d0a1bcc2a688db0c92176441e86290da20b7404280ab13f6084a314c3df0fce1cbc46d86490b42176437987e3090a1a143dd8107027e1786388854d05b6095426d81c3097e27ec179821500fb01f44b342e98a4e09cc167860b05d2053c4b382ed01060cca2d8c033006e0f322b9c2df0d7513b616e86b889b70b6c12a833289b30d4c0fec24d08f1012e02581fd13a512fe12a833a88eb0a0c54d89d307ab030c06889ce879f037c2b9404b8eee012c0fd83cf0a0e0f7c39787e70d0e15342888649107a11d436883d501f60fdc31887cd09b21d8a23ac3cf0fce15341ef85110c921764343804b08ea12fc1eac36d07a912fe0fd80fb08d224fc22b82e5002e0cd4065805714b90e2616f86fc812f0b7416d86b88043008404b404b8eee0f3c1ef872f0fce1eec3c886850de6153428886490bb220f402587cd07b227ec20f86d1010a02ac109c1bd103e0cd40f9c25b134906f60b9817b0aad02ae0de83a4810b09dc055880680971f9c2a683df0e5e11d402589390da1012e1d6850b0a0e117c203813f0a9a0f7c39785110c92176437986850f221eec1558107078203ec3d4804b066a182c17283890ec5012e247854d0a2219242ec89fb0c8e17ac2d084bf12ce096c025808513d6084c1bc81f306d617842ca44bf8a9a144432485d913f620f431e865105e605540a984bd1186148c4038297085202b40de862688eb0f64397438985160af21b4c38906d111c60198037129a1a021d2c3a5052d11961a783dc88af141c542443b8186034432641fd8a0e030c0688119002e07f407343d583f6141c249847509b60afc552811f115d0f3e38587e482d3072c1ad889a823b04740b4430b84aa269a0b4c1890ed103f616e829e814b0ea407e80a502d211920dbc1fb0506114c0eb81b6851b1f5427687ca845b) (ReplayFast.packedGroup 6 0x13ec1d0884102da105c21b438f8ada155c53f83a4833704b4541808f03350e361f986588717034454a4371906e0eea05ec0bd144d0ba643688690cba0e6c1c74181819a291415481d903010a3e05689fe83630e341c584bc8343015c55d8225043611340e24169875203dc33c414b850a21b41518abb0186192a08cc6bd0232221c0eb81d90c95049616f833482331af44438a0a8147028c092872f01aa05a408c851d005f135c26a802e82331c443bb87e50a9a028c379804b0e960bbc20f86d10642175c3208118824b012c3a587770de60bbc0b4828f108e052c3f141198ade1d4a051c0a30f9a1bcc0b481190fae211c3f18711024a1f820a5c27112be16ec402871105b620d2092c1c7121a1ea208cc0a302d20f4a082c86f08b103fe2bd80f08147041c3dd87910d0a012c3a586f30eee1f943e680970fc605a4051828f0e5e1f8435180ff0aee05a4025874b0de61ddc3f287d70e221534287863f10de19242d085d90c7a17f441282ef0d0a1e4412a81c70b560c8419c814b03de0854368817103ca010446480cd024a21d417440ff8eee1f942a6850f0c7e21bc31e88250d0e14144b487a906b603fc3b181a1088a1c440e3845881ff1534293880114560baa051c04b0e961bcc3bb87e50a9a0bbc147872f0146033436886a30a1e0dc432440a3820e1eec3c8868500961d2c37987770fca025c3f1854d02d21f84351850f0c7a19242ec85a101fe1c4426e874b05de276408c876301460414346816b059503fe17780ff0e22046612a81c702320ce207fc651104a037c1e881b0812f1534177848514de18f432480ff0b42025a147c7e50eee1534379804b0e960bbc138828f0e2100be01782a487a713ec28e43c5850e0d321c2c2070ea906be20c82e10d81059e0b3801107a9059e14283d5054206bc0d584df05920b341d3816702790c8e20c897a84eb07a403a41cd846e08ec2aa82ae829b0b7405d88670669018e191827500d2018c0a6416f839a05ba0d8c505055a0ac40ef84c9118614ec211849f0361071626b83d282d3012c0e2816908061d2c37986d10fca1ea424787770fca15341ef83850a290e4620b88d2869707a448e4169838a012c3bb86d107220f7c3a587cd07fa1f5c1ce81690e5e1bcc1e2834a87ab0a141ea82a2878b1ea41fe87d705de07a424387e114b6247405386230546170413788e882d31ea437987cd05ba05a21c8c6f3038a0e4436843ab84b605ec19c43918eee012c3a587e50a9a0f7c28883858c920bbc1b8c5d90e220c8612a82df0665084e053831083fb02ec40a4035806600d415641c580961ddc0fe87a907fa1f5c3a586f305de0f7c10988cb0fc607141b284870a5e241c1378271148a1cba109c74b0de60bbc109872f019a0c8415185d304de135c41288e90f3e1f8a109c74b0de6084c1a5c8cb0fc507f63bb87e50a9a0f7c025874b0de6144432485d905de0c8439783df03f90c8606682a3050a1d8c3cc871083fb1ddc025874b0fca153428886490bb20bbc0fe4311850a0a8a174c0df0fed0a3e16d897709b509d60b0832284270bbc4af88250ba607f626d871083df0d7c348414b8a9a144431e882505de1d5415740ff8c3a20940f4848501fe052c52883c483430a1426f40978c3a209417781e911d203fc0a5890b04f609f40ac84a301e215e42be80970aa1062624f81df08e50606143828909ba135c4f88371069e149c1ee842305d505be1b0845881ff209432889a881eb0bbc1768738818323d41ad8808817f0d6c44040978ae2096c4ed402f86c600bc1df4085853e290413a8277017d012e3f3802180420ba402584971131016614180f9010a00ea025c77700960a0c1748021012e00e402b805901f20304283843b03f61f040738aa5111a03d403c81b709b103e602b803901aa0a940eb839106c5030604b80f90a12030207cc021012e0a4407f80c180821f943f187cd0f521f5c3f0854d0aee11f41b2835b0a1a0ddc2c786448077035409482a5157600ec0eb8a9d069a0efa04bc02105d2012c0428283023e0a82042c0c301ea04a2025c02105d2012c39784fd010a125c42140858f9a1ea439480850fae1f843f1849b1219021627e842e80e31504038404b85d200843bb86870fca1cbc042850703f605bc0c0809711b615dc06080f90095030634380cf1059025e343816f030207ec28387770a9a19242ec883d0182025c3f0818902e204b4053849b053d0626305833506421d8a025c04b0255030634380c101f303e4457418183f6141c343805700b2060407a80f9002e01e40fe88f28303141c22b82bf051e005a042c7e50e5e00840c086d1010a084c3fa40858fc61f943bb86850f221eec17482050042084c3eb87a911b6191c2f5863d0c3a153416e80850556120c1b2806f034210940c4804106ee0de41c280230696118c23384a10bdd06262a6806f06ca120c46d86490bb218f42fe818901be0f2c3e384cf0a6e23c42ee8334831319242ec863d0c3a07bc46c812a83031f9401082130fea107c01082130fae1f8c01082e90eee1f9439787cd073a236c32385eb0c7a17f42a687a909060d941e580df018201041bb835b0fc1030634381290256029c0608171031206044d6887900f20c443b1406f89060d9403741fd88a607f2190c28b120505be0fd850701f603fc234893f110a)))) (q (q (q (ReplayFast.packedGroup 6 0x19da0e2c83d13ea25744ef88de80c307dc10b8aa2804b01840e98045004a26720d7c8690135067e409819e834b187422389831246159a0cfc39d0765067651b845c833721a4436860e81270a0c1fd850901f607d40498885082106263c086750f561e9c363870908fa0e741f1850d0c7a192431f86510bb2204c29d8a990a7a1284077887506be0eca077c2df02f6067a043c08700fe0de2049c28307f6142407d81f50cde00f444280d101860d42037c483031218f430e85fd07d60a0c1558471033a01bc1b28093098a14d42314093884e10941b2839d0906062431e85fd07d60f2c32881b10c8e17ac31f886f102614ec54c84a106ca0e741f58abb01260a9405383b481270fac24181b903ae02fc3ca86330126066c077419f84b20cda0cec483031218fc43786730fb1066e2bc857d0c0e15c41aa808083130fac2864181873a0f841f84169841225320a0c47f14b504e635b81d90c69035e1ce83e30769027627e88fc81371b6c0eb81d90c21007e06b86f30a520c9c1d680f90e5e00e43568711003e02740dc809b0fca258c2a685110c7a19242e185d9024a04fc09c819b0ec61d2c1688279138a152a09cc3270a520eb407c872f02720272092c6d1132a049204dc1690541007e2948327075a03e439782e505da0bbc3b1874b050a026c00f81398372218a098ca0f0f5103ce0be856c81af035c38881c70fc1035e2948327075a027204dc98909fa20fc4e982bb005a026c0d48016806700cc079409d8272050400f809d026202c40bc80d711ae1d2c38882df030228f43f18821116213ec1ef87d70fc20e740748447021e28cc2bf85810b0616142958427104a204c2eb84d1055a0edc198827d04f607b41b082590d15060616f817911ae1d2c19a85d70b06208445884fb07be1e0a0b4c4d7104104c617282ef05da1d2c085ca3505062a5c0b482c881af1bcc05881790e220b7c12a83310bae160c09840a990da035c454409d8c5e1b42031c94d1322044200fc7e5027200e44b188db0c9217642a68141003e05e44de8763050a1c4416f8121066a1bcc1728a9706220a8404e811e803f1f9409c803912c6236c31f88130c7a1944412854d0d0a050438881890e960bbc085801f02fa05d4031892b0a7614f41cf823d10e20aba031c0b30152042415882ad099209ec29d823d0d15007e3a582ef0da2236c31f88130c9215942ec854d0d0a1e443dd8339066a094412c82d10ec6018c05389f3022a043c0ce80e510520e7c00f82eb026f131c1db4063850a0a9c08f81d9026e2894166824700c5042e3a582ef0fca258c46d863f102619242d085d90c7a19442a686850f761bcc12a89d906721d8c0be81750622042c053892b0a761a8c0c041898312066e141886d13e60a8a0c4c7e50072258c46d86490b421bcc12a8189009a1ea20c4c6f30fca15bc10a410b8a7a12f42918189021624aa0c4c20d042a08f424288b4830308544fe810b073d05a64e9809d09fa262401e802d0356273a0b1c9e10545053e4eb8802828303e4397413980721ab207cc0f90eed04ce38181af0c8503e607c87cc826323fc3d4412d84aa070c449833081f300e438886ad07b202d43f081d1053e16cc40c85b50ac203e2091c9370de503e63f081d10f5225441ad84cb08b503de4ae81cf11bd02de50f828b059604e43cd409592b6108201cc0390fcd00fe0568a29051d00ee43e8a0c8073028c01d803900ae1f9201cc04b0e96028c01f872f01ee1d8c13c81310eee00ec06a873f05de153404a8039016e03e4096812902e2037c42240b78d0e035454f8289050e2adc00b40958a9a04c407b80d50e7e1c44368876305de0f7c1fb87d706da1ea404a87e30a4e124c288863d104a194403a81890a7502562a682790a4e0bbc34287910f76120c28a863d0c9220942e186510bb201d440088c505b2053c54c853b06660cd40f580df01d61274118822f0266050412c817102461a2c425804106b2009201fc03b014600fc02bc403116100fe3d487e50eee012c3a5803b0866107c368803f09121f8201fc54d04e20bbc3a988e10c7a192441285d9107a19c41368333066a0a6404a819f046e05cc04180b70d1500ee051803f11621f343bb804b01461f9401d80570e5d04c60668869023e0aa202bc74b01ee1d8c13c85270a9a0bbc3c887bb040a25a4288863d0c7e2094328805700ea0bac29d839d084a08f42b58461034a12640f885910c0e07bc228403b8fca012c3a582710f9a1ddc2a682ef0d0a1eec08389690a2218f4412803a807f028c01f811b8e5e03fe436838b10d2005a01fc03f00961d2c13887cd07fa1f5c3d483df086618bc36880bb053216d43f0856110d500fe3f2803f0782101a01fc3df0eee028c025803f0e5e015c3b180f7850a21b44348abb002d015e3eb854d0e96144432485d90c7a19442e1882505de1a143dd81070a4e09e403a88010a76037c17d823d03021b441698335058e06f409880fe807f1ddc2a687cd07be012c3a585110c7a209417786850f76041c138803b8ce209b41ec85110c9217641998335100e08dc04181510176259a01cc0d50746107c1df84170072015c07b803b09ae0a1c0e283d7007e0d3408d81d90336086c148846d044900ee07c803a81ef00340b4405782c610da01cc0d5025a049c01c805701f203dc1e2438d871a) (ReplayFast.packedGroup 6 0x170c3288075118a14ec11e849d034610a42cb862c8133009430b801e8067055c04c803281ef132429c405f85ba02c40bc80f7134a017c0a4416385da03d435f828302c50596283816486e3279c01d410b8a520c9c17282ed0215086e17282ef04350da60058015139d026e52280cd0512026c154411982321c6a1b0ca2d05510d661428a4482a305440a984c90561068e13c8527034601d21aac285157621a443686108297052c38d4155866a0ccc0418154843311fc5604061843201821a5c47f0efd0436244810c868b13941aa40298a0e00a20ecc28b0695008e1a2802280c307ec03041a183b206821aac48113350d461fa838c80e313c4038434d85ba0e220dbc507036d00a6002802886972a6c446433785ba2252189c08d10990c2e046880685ef107c45242eb89ea0d2a12fc3fd04bd0b6627a846e828313c40a0401d811a00720c0c4f103010b36278891c8597106c1c842c78a022352162c50310fd09de534836e83870a0c4f841af835e218a0d5c41d0d71069605682770531031e1ca80c6827b0b7405d883d053e0bcc178813d0dca0e3c37a413d897e070c38240c785162a5c4e982c910d2245443180d103560e0409e80730ff101f60bd833a80470e94011829880871884158403b82f202c40874031806201f2012c01f048e007c0218025043a125c46b8a150076031c1ad81a507da02d40f78371102909662b083ba83df02d41f6874910d617ec41e88df03a21bfa0d2c01f0086125c50a88d7018e0d2410e82c504b200fc05d88ab0d2900fe1f08815106e21aa01dc01f0086125c50a88d70692009410e803b034a1a9201dc44708fe0d6c16383ed016a14fc2dd85ff08e20b2c17782710d961a0c01d82af007e1edc3c681d5038207b42a9882903de012449842cb88fe111c4968748858f0d6c23f84470d3a00ec0e88698818f007c02180c70d4a08740d240c7880a031c3d642c58d3a1d3c24a889084b31f6c39186ab092a101428c4025803e010c01282c504b10b061f682c0858b235c1a488b1104228f41ef87230d621d3c20e80e90daa0b060bc80b1107221aa12cca3d0f59009600f804304b2125c50a80250f4e0f9446b8741083a03a436381790162043c2c082ab90262562012c01f0086125c50a88d707da009438d872d0d9617fc409886b0162085a012c47f07da0f0c00f8043083a0d6c23f83ed092e285446b84470f6e1e343a4870f05de0aac51a827907b616ec2c082b1055e07ac0f686cf02f202c40128115009220a2155c86306260a9e209801284b3007c0218349045d06963a08a1d0f4d06761ce886b0be60d942fe8947034903ce0ba80f2825b09c44ae40e187c221aa063c4f9092a147a021c043003e1bd406380e10dba02d409685b50ac21ba41f68904825b087444e88de81c3031c08380430dea007c1d6827b0dd228d420e86b7025a215442386df0dee23b416986db088e02c40bc82ed06b600941ed85d50b760cc417b80751002096412881eb01c21a3a096c043003e107435b80c70dd21bd41fc86f106b60fb40bc80b10f0e17ec2b2810f01be03a436f84fd05061c2c15f86f703be0502063c043003e1a5c20286f5108e1bdc37488ed124228e43784043854e007c0ce841d0d8e05e438482a7003e067406387ab0396087446f85b30abe16d42c285ad0bfa19d405a83ad04aa04b418582f105e614cc298804308be211c1ef83f913ba1d741b48a4880870bc40e586750f021e8405a87ad11da010c10a820f1356011c0f1839d07ca038c1e442a7803e031c0ce8221048d041620e86d2818f0674083801f075a031c392827b146a04141688708820b0eb4082841d0d8d0416384810704f628d408282250e810a1e009800b0fe104160bc82550cca0b04082422589fa0a0c4e989891242081e4cc802d0352076a082c7a712521eb2063c01f018e1cc437e835b091a013412a81c70dce166c437845c818f041c1d6827b018e107439f40c7875a041c13d8a35018e091c13c82ed06b6081c20e86b9091a013412a82250dce1b542cc8847104a0fe448f86ce818f091c0268107091a0d6c143869309fa0a0c4e989890e1624844cc81b903be06a410880c70b36111c082428786b612341f680b1141e1604409886f10d62424490898a84f70a1420e84130026002c00a81db01b60a9a103c2ef02f202c4507857f0b02160c412881310de175c03a89b3040e0cc211ac2e5043703d454b840d1325083620e85730df9067600f819d043a0834202809d108e086c3a087ab0f5a0bbc118c95f0cfe17e210dc21d04621fa43a7848d06b6086c2fc4231843a08c4177895f0b76201444e8a0c8463121c10e874d03960d6c22384590c3620f414f80bb0ef908360ce86a5003e0eb4357896d091a0d6c106821b8b66206453b420d843a0a7c3c7821a833b08c400f8405108e08343d687e911fa1c8c38a83e1073a0d6c24681c70339083600f8235041a1eac384825784aa095a106c01f041a091e209897c841b121c0f4801f06b6089420286fd11fa248426b820d0e1d08d604e87410e9a121c4908a390e9108c600f822f88260a6a112c44704aa071c36288e4843b0b743dc421b883a1a5210bc41d0d750836486821d02810826336872c83ef19b43a6415582aa259a0f7c175137107162ec81c483470b140d181f083a708d44ae40238046)) (q (ReplayFast.packedGroup 6 0x8407c81a3075a235c17b872f0fae1d2c07480af0da103e620d802481530094085852908360d44010810b004a106c0d180b71162235c46580f904721ea429484ab01521f5c3f0874b0fc609e4074844708fe0d9448f85bd0b7e17a430184630a5e0f32054c52909561f5c3a587e30e220d940eb85d30152049207cc3bd0621009608581c9004901c624b8a14804b01c4012810a815f05e40578312804b0c9c294818d004a03e439580210f96278c057817d01d22182038c10b00e207240858021020e10244584071821602dc0108529124228f410e8103004a1f2c3e787d107d2111c23f8365022608e40be827901d2247c0eb85bd0b7e174c2f48603083a118c03886cd0a5e2442089c863054e0e6a085c10b109e044c3e6802509d613bc3f1870b0e95044e490810b816e008408581130471060612a871081f314a407c872a822706040898181046a1bcc026841f132a1f8436882d3040e1c4211ac41b030108b636786bd0cda1b520c0c107043a06042048529108e040c01287cc843b14a411680250f4906062948181004a1bbc3e7804d0e1a0b44103817913c5081e12a859d0dcd042e16585290216063401286ef0e56096c3d2410b820e14a408584ab004a1f340ecc10704f5042e14284fd1312081c4e940b780420bb411c80b70216072627d882082170bbc05b810b0836235c3a5410b8a52042c0c6802505de05f646b8746816f02dc085817d0e4a0234012884f0f4905f605b810b02fa14b4195832d109e009439587cf0dde1f340e5848d009a107410a82690d9905f605b810b05de0b944278529064e05f40e4808d043a03e20e4c71b05160c8c106809482fb14a419381c9011a03e4012841d142a1f3c37786cd08f601340bc817d0e19072611e86fc816f07640e4852d004a02dc3d2811388361ea205bc1d90392042c296832f05de0b9411a81130db602dc026870f0d720fa405789611235096e3e781cb04b5044e0ec81c90a5a042c11a8025065a0cbc29982ef12aa096c20f81fb009a0a341f4891b015e1af4145811283f7106c379411389fa013414683e903f6246c05786d30d921b4408981b70da90a3602687d90d9e1b9c134c0af149a166a12dc529064e1bbc3e580f9009a0fa420e87930d9908d601282ef0e361b7439887270cce1cb4395872f09fa0a2c08981b70e65076617782e5021614a40c6802503b208d405b84ec846b1bf40ecc2db05be1cac20f86ba83930bbc172810b03b21c2437e80b70e1e0fa436d86b9009a1e4c0e586890f2a1efc0e441d98a52042c0c6802503b21ba439287a504aa258420f83370d8d07660858529031a00940ec83e9046a107c12d87e10de61234026899502f9096e0858529031a00940ec83e9083608d211ec6dd0e621cbc246804d02fa10740bc86ba846b009429483270dde1cac33e87b30f1201340e489e301f107663e586f10e5a262c12a8337083e1b3a085c2ef021608d20bec1c703b1044e17882f305ca0d941f4804d091a08f42bf85990bca0ddc1bc835704be096c0be811284bf158c2f88386847b0b941b284470bfa1874166846303be14dc1bf82c28347068c3d4421f8f521f5c3a5866d0fc5075e07488250bfa075a0e4c179015e1e4c49881150392160c33b85d703e507ee4ea89910b61076612a861483af299c48f41b787fe211a080c3f509f604020d1c3e90fad06060c0876b0dd906063858921020501f612d807c82930b941b285fd0c3a25340c080df0a6e11ac15c404b86ca17f430e81810a6e118a010c04b0d66008439a808d0a520c9c30b803881db0bc44e04099872606f202cc2690dad012e010804b00b202640468529064e075a04cc3270a52075c29484eb09de0634399825f0e350166010804b0132023401283270a520164076874700721f3c10e814905de023401285f90b5a20944af878a81db023429483270345026601080990e5501661fe8405031a00e2025c0210d36023401286a908361ab2017c44701da23a2010c293013214a41938021009600bc3e9875109de075a017c04b004214a41938059036e00bc01c84ef0dda168c36f41b78096016420180210a520c9c102802f01460f4c255402f88060354017858680b30a4c04c804b004214a4193874709de00e402c814986921bba02cc529064e1d1c277803911fa13e43e887cf04ae1c32025c0210526026435486b300961a5c55388b0809723bc34e86af04ae1a62010c293013214a419381b70292012c3e986f900b20fdc200821f0041012e0a481b7052602641938a5709fa14a43778a3d11fa1f44275804a836f0a4c04c8529064e08140a481b70fa607643f781fb078e087c0eb41fb8a520fdc200821f01450766294832709d6075e20d8038836f05241028293013214a419384fd036e23f40518a570fa20a341fe843a836f14a419384eb0347027401c41498526026435486b3142e1ab2045c507019a030c06886b70c6a124c0fd81b703ae022c0ec40a18cbe024c340405194de18fc4378485088e05bc32485a10bb2071c12a8121017e08540bd8050813314a404c84eb09de028439a86b3043e1fbc3a888bf078d028604c8529119613840508901020501d603a85d301de0cd4199817304a21564033860d0c5a165405286570b82171c0d140a58a7614f4214837b093a12641cb88c5073a029203ac279104a) (ReplayFast.packedGroup 6 0x19442ec883d0b4221bc0d8803d0efa00d403780310e0a000c29d84bd0992131429185250a4e0ac4157816f03c2020417181cb124e1164056880c810305642e685c90aa6176c07583968007008427180ab0a9a122c287863d007a209432886490bb216843be80310e0a18740d88035010e01bc31f886f0006132426285230a4a149c15781e506fa10a41af862508b2172c0e582e2800700842a684e30916143c31e861d0ca206c4055803d0efa209401a80870c7e21bc32485a1107a020413881cb04da249c05e89fd03c202b41d780030ace18ac2248428810300842a684e30916143c31e86510156209432485d90b4200f43be80310e120084271848b0a9a143c31e88250c92168432885d900de00c4049861d036200d404386470bd618fc43783eb06b6022c4638080812700d40f282f504a627f415789db05c606fc13e85ce810310a431386250c5a177c2e5836b05c6020440082fb0ab100c6010854d0362122c27181c704aa083c19c821503ca0544018403d80421534271848b0a1e18f432881b10c92176430e882506421bfc01a808700421534271848b0a1e18f44128035007a19242ec83210e11022e010854d018d021e01084e3012e0d1c4c2406f806a00842a681b109c627ec19a81510c5100f6010854d09c6122c28786490bb20eac31f886f0c7a20941f5835b017e094c01e84c9098a270c157403d89c6122c287863d0ca206c431f886f104a14ec29e88c7085218b42ac815905620e141564029815600a408280210a9a138c0558029009600f40458649107a176431e86510f7e1e54344806f0e6202ec16e808705320ccc19a84c902f605cc29d823b037a073c401406f864e14a4010854d09c602ac0c68029009600f437a808b0c92176405080930666093c07687e900de1eaa076c28313a6059408b87fe811714441f587aa807b0084271854d0116192401e8104811722f4287403d804215342ec83210e2500a60c6802109c6012c055854d005218f4324863f0ca2176441e881310de00f404580b900ca03b416d870881db1c24010854d066606c40e88251052e230c33a815480cb0084271854d09120fac1ad828f00ca0d6c1f58489021a0a5445c406594f60744331870500c902e601084e30a9a02ec16e808705320ccc19a81a5024a0754264817b02e614ec11d887a81170084271854d09b61c240e5810c810f02ec07e403d807a021c10b802109c615342948327072a1adc049808b0daa01bc363408b8116274a043c03d0c8e17ac32485d90c7a194431f80870e4a191c2f5863f10de204c32485d90c7a1944010854d07d60d6c05f80b907120cd205cc35b00420fac333854d0362138c0b8817b02e6031c396804f07f603ec40181270476029c09b853a810f00842a680a106660cd404382830dd22aec0cd40a185be06bc3834087804215340d8886f102614a419380c70142013c04380930db5013e0b9817b06b60fac244867304a206f4252856906ea013c12f80b913a100f631f886f102619242ec803d042e0e543638395004215341f586b9038e27644c082130d7d00f601e86490bb200842a683210df9031e1ad8690817f18fc40986490bb20ccc19c814307750216209879a807b19242ec863f10de0214010854d064204fc2458529064e1c241f5835b0e2a141c01e8663017e021c1e080fb02ce1c1c010854d0c7a19440d886470bd619242ec833502e207cc2ef836b03ba04aa05fc3fb010f0d6c1f5819f0e1d021614180210a9a0c840108709017e06e4150406586660cd453d8083038207540e8854f0b16169c0bf806504b900a6287851108fa122c24483e311ce1ba4244847d08f6129c3d687a701f611a444280290c1d01f612e858d02fd012e02589ed00960b9417787470d520bb43af80c70e561f3c17882f305ba008414587890cfa1ecc35484e30a9a042c3d2850f010a192432386ef0bb220f42f584d3071e2a243e5817b0fa20f9c19d8365010d012e17780ab0a52012c50c821b0e361df4028c02109c6153405d82dd024a1d02025c2ed05ca02ac0c6810300961d9438e855b0829012e05582e505da0634081804b0e62107436987ab0042153427183eb0a22192441e863d0f7e1e54344828b05ca02ec16e84bf05321bd426684d315121f640a487e880970b94176818d02060b94055804b042e014416d81aa80a300842a684e30216143c31f886f0c9220f4055805103a206aa028c29f052e29ec1d8875480970d34010854d09c60b94085850f0c9220f402580bb024a0a7c0e88708809700842a684e305ca042c287863d0e4e199c392835b00961b7402886fc80970a2c17284d315121cb4399844700950146010854d09c6143c32485d900fa07cc2b480210a9a138c287863f10de19242d082ef038e09540288459041e112c07641038042138c2a680c702060f8c288863f10261ff20c6c22f0155049624483eb06b6143c31f881302270edc267830a815700842718529064e00e400f86a8810b00842a684e30a1e18fc4378649107a17640e580ab150e021414b410b851611f424584890f5a2a2437441038d3e1d8414181b481f30abc15881ed03d620a205bc2570e2102be4cc898d015313f4141899900e6092c4cb883e804300843f280210c2d00961ce88cf13910086294810b004a00844908350804302a4012810b016e))) (q (q (ReplayFast.packedGroup 6 0x204c06b407f80ca014c172872f01d20f942a384230cc218142b2803b042d01d62fa806e80a7014c14182e500e9014e1e082e5010601fc26b874b05ce014c1d680950ec5014e5398419152e0b2409a8053086a09242a4407f85ca151c03f88890e95020e26180e907ca0e74040c7b9016224d401d407f850a2a5c207806f870601ba03ac00312de140c03a407d8e9617b44c9406580ca0b9c172806700ef1d24281804f809e1f5a033c2e500cd01d62fa806f80260da2033c89700cd019617280650e5a1d84142895b11ed0196172806505ca019e28084310a8d019644b841311ed017e0ef8140809f17b447b404b816a04b41f280e90b5d010e396875d0de100f60748a32806b0fe403b403390b61b7a018c22d0d8d00a63ee885b0de1008e36c86d10daa194c3674003804600842a684e307de144431f88130c9220f42ec863d0ca2170c001802900620bb429389c9139606c419983350a76199c39086fd010608ec01e804b045500c638e88df0e0207443b24029800600c4010854d09c60fbc28886490aca18f4412802902c600cc01a89af0cd6029c4e94033804600842a684e307de144432485d9000600c40148163066618f43288205066a020c0ba803304a206c431f88130b862094079803d021227bc05980a714c6010c02589d30e71012e13f8229118900ce0d887010cc6149c0a74029800600c410280230042153427183ef0a2218fc43786490aca17640bc80b1137a00ec19a833b022a1d6c06f82e505e60bc407a828302ca22dc3b287670ec201440cf4003800600a401180210a9a138c1f785110c9220f400f81ab042e237c0e88104800700a40188205004600842a684e307de144431f88130c9216242b285d902f202c401d8003066a0cec08a82ef05e201fc025804f0e4e035c019405180fe19cc549404f8042153427183ef0a2218fc40980b1139a19242b2817913aa008c2ec83350b1220f431e865112ba03dc02f404b8162051a001c0230042153427183ef0a2218fc40986490aca20f42ec817901620cd419d89d5022a0bcc178807f04ba200c2d480030e4d00a601084e3003e00a43dc403d89c624ac1cf853c8063008c010854d09c60fbc28886490bb2007c018804b007a00842a6841513b206aa025c0210a9a05e44de833b057a1b82018c02109c6007c025803d0062008c010854d09c60fbc2888649107a176431e865113ea27ec02781b106660cd412a81750dfa198c38281d30aad013e01084e3003e15341f785110c92008c018804b083a1b24361865b038a1aea025c031004600842a684e307de144432485650bb205e405883350676275408a807f00961b74375813c809700842a684e307de14443248565016205e408a80230bb20cec41e82550416237c37e40318042138c00f83ad03b100a601180210a9a138c1f785110c9216242ec817901620cd41728a97025e051a011c02109c6007c01182df0109008e01084e3003e203c01084e3083a007a001c0bb0046044a000c0ab0002278c00086a90096000c377802905ba0b7c38383550e5500a638687cf00421e2433e87b309c61534014872b03a200c4324850f09121e92018c5d9107a0ccc19a83a504a206f2014c2e90ddd000e01080010f9e012c271854d0916143c32485d906421c32000c001048e02aa000c0ab083a00c405580010052012c0c68003009e1b6c02886fd00422344324863f0bb220f4409886f00ca1c22028c09b06aa1cfa027c2db05a200f4106886910da013c1ac80cd06c1013e35f813910c500f620e86b680630004018804b0052000c01084e30a9a00f4027802109c6153431e8649104a19442ec803503620ccc19a808300ce0544264894912cd00f6000803100960084055803d083a234201ec0210a9a18f44128651006a06c401084e30a9a18f432488250ca2176419a81510239000602580290006063400082dd05be1c1c36d83550df90006018804b0052000c01084e30a9a000401e804f8a1e1224384403d8c7a192441286510bb20142000c031009600a4001818d015601bc027803d0042138c2a687a10cea01d403e872504e202ec0a68a23102a0c2c0b985ad0aba0f8c41285d7055e0ccc11b81bd0af6164c078800103e101d601084e30a9a149c13c807480fb066c3ac80d1062100f609f802109c6153423e850f0c7a192432885d9107a02e4199833501de093c128817300421534271847d0a1e18f432881b1104a00d431f886f0e4a1e0401e853d0312108c1fd81a10335013e01084e30a9a12241f5835b0a1e02fc31e86490c7e191c41286510bb2204c43785eb006a06c4027406f8dd2197c375802109c6153424483eb06b6143c05f86490c7e191c2ec881310de17ac027c335018e013a033c0830a76054c11d807c80a300842a681b1006a138c199833502f605cc0e68802807b1314523835f08a900c602580290006063401084e30a9a1b7c018803d0c9218fc2ec883d102621bc3a08065023100c601084e30a9a01440a587390a4e00c429d86550c8200f601e850e80630084018803d89121d02018c05102961ce429386ff05be1cf433587430042138c2a6850f0c7a192431f86510bb221bc0778333066a08ec0b9857100ce15b4304862b006210a405288c7050209fc4e340318ce61d02001c02109c602ac2a6848b0a1e18f4324863f104a) (ReplayFast.packedGroup 6 0xa0c05740098e3e04cc01587730d421de438f82210dc6002406e809f014e01c43ba803f0e7613f451e899900be1dea015c3ff0055014e1f0829f00ea26c2021c8b10dc6072c11086a1112201242488775121a1dea004c777014e1de4004871f0266010c39d827108361dcc02988470ef6111c032876f06b611fc02c40658e3e0744381405990fa0a72029c3f90ede00fc3ba40438266027446b86a10dc61dbc0e58221053e1dcc2d981b71032268c3bd40098ef21ddc004804501b21dcc029892111ae1c2c02140538ede029c025805192421dd2025c0450d421cec1f6835b073a03a40708a130be601342fe86e30d9628f43bd404989fa2402015c8b1006500960158024808b01143b980d514c2106c02440458ef21dbc0228777080a23f449084d709f21dd415283030ef5012601c82d50c260ff414181f4808b1ddc0538779080a147427e873b09f61dd427c877b06921b8c3b781e90281010e14184fd00ce266201ec0210faa000c35a403b8cda1dd201ac3ff0eed00ce37186a1036e161c27e84fb0ef60ad439d402989262512012cab50251008e0d481ad0575000e011803100fe000a011c00308261e6c16f87b8802303a418940038006013c01e80830052009401e88d7002202143974011804a00f43da802911ae008c09f81070006006c0bc804b075a004406f803b0b06175c19881810de500a601488cb007900a601480250fc61d2c3f080b70de500a642d803c804b00f401283e507da24843d34025807a020c0218033005200f4285802311ae00d411c80250f5a1ba43d58aa90e4900960588025141e160440288131392038439840258dba009437a4043806600a401e83ad11ae24840214033807a00a408388d704490046141883f057e0c6c1008011001206a406d8a06805300f4011832700fa01640148179009600cc022871b0e8207bc3a64045809603a416c872505821cc2019c8a301621d243db878d0e5a1e9c3ed804903f900a6193807d00b2228c28580b1075a041c42d827b047200a402280330e82283c2c0881301c21d32022c04b04f203a41b84029820e00a402587490fb61e9c13c8a0f0b7223a201ec023007a0114029806f0baa175c40285830076037c0438051111e0c543b189c90e5e0a0c0b28064810f00f4029802300de175c2c1803b01261d2c25480e90fae0b1c469406f804600f40298045027e0eb40378503010e0142037c023007a04fc1d6806f09fe021e25480870a85014602885d70c821f8c272808a80a3008c058817900960cc43dd87e309ca1c443f0834504a211f428986490c7e15942c4881310de00ec08a88bb117208cc02881570289024e01e804500a601bc2eb8641129e1f8c045c51308fa1f82037c023007a0114029817900960cc44a787e300de1d2a043c40b084101be3dd80b102f21c443f0834504a211f428986490c7e1594409886f0076045445c80e500a101163f2803d804600f4022861707de02c4209850311ee01bc1ce8283011625ea040c41307050116281842d112e104c0378013002a002c26e82b708c900f646e80870eae130c1f78023016205e402284ff0952150c215803d073a23da022c3ef008a104c267808111ed00f6211842b007a23da022c3ef004602c40bc804b06e203a43db878d0fb601143d34087864e016644b842d0a02150c126865300b20c7c0b5829107ba13741d3806e80b3225c1e08319082621ca022c4e907de23d431e8649104a159402281148047008c02c86d0810b048c3f04059804618ba01ac503062a0162011c41d006a008c04286d711ae1adc36382210da5021601180b507de16dc46840358046012c00180310d7a04b416c85b310320212018c41d0c5d008e011872f042e008e01186d10c5e008e20e80230dae1074083885b044a216c35b8277020e00d40184023883a1b1c001841d11a218fc437881307de008c1ce87fb0da5008e01186730da5021601186d30ce61b1a040c0e9010101d62d685b50bfa158403a40838922205a03ec27708ee125c2548973111e15d41cc81f9062e29c418f404984e216b44988825008b012402280f880eb0e742788365079604244ac406781520802018c20504ee11dc01840298a16216c01486f304ee00d2029c3ef0fc9013e02787e68097000c02587e70096000c027c41302b5012e02783e5073a000c025801b05ca142c02980b500ce0ca403a8059010901d600180530096013c0338329010605e4349406780a6013c1f280030096006c172854708460e7405a808d0a1628cc06f8067058a08e4167807680cf013c02980b5073a02341f280030096006c1728547084628cc074807c809f000c025801b05ca013c001801b0a8e225c2184059851601d2025c053016a023403383e500960ca419780590b6e144202cc04b02f20162025c053016a019c1f2808d00960cac16d87170a220aac31f404b80ce014c172804b010e02d41ce808d07ca140c2a384231466037c45983e5073a02d4045c26f1275021e261874a810b08e403bc2731275019e029806700ee0b6c387407780ce1f7402982e500ee04b4402863f111e1f6c47a87a6810704b42d685fd104a09c400d878480ff1b4416f871080cb04c4379405380ca014c397806500a601fc38d850305ca17b44bd407f80ca014c074807f09ee1cd439783e5083a1aec058803b0b02)) (q (ReplayFast.packedGroup 6 0x19ca00cc0170fca014439786ad0596102427d851b08f61ea43e683df0c5e1b443c887bb0de6010c02982a110c626241448a350e96036c00c87e1009a02c41ad83bb077217cc2fd85f7104a159440c82f513ca021a029c6ad05961ea437980430c5e0126016882301b5010e02687cd00a21cbc00b87e513a60aa43a581b90fc200cc049401f85420a8c016882303b6010c03640178c5e005c3bb839100a21cbc0248711003e1d2c4c480b300a6208c0364053810a00e60c280a0803f012437983910f9a1f8435184e90f5225a4289863f102621bc1ad81c71422116200bc7110fc2012437980510e5e00e43a5801f00a61b4402a86ad0722020c06880c3002e018427284e7011603ec3eb40618f9a071c245825500c225a444540618f9a1ab416f8503038e122c12a86850f76077c07380fb0fae15dc030807b0a25020e1c887cd00721d2c028872f00aa1ab400f80530da20b7c281828300921bcc0e3848b04aa1a143dd80830fae15dc27380610a26222c03dc4230c9218fc2ec85a110de0854281848b0a8e150c02e82e50152111c06081e7066201ec0b780988107122c07d81f5057e0f7c0ef87a9041e1304445406189ce0f8c289888b0c7a077c2fe83cf01cd015600182cb0f99014e028872f072a014a00fc0490de6122c19387e70a9a138c051850f003e1ab432487cd0bb2107c3688995024100e619384e900c21b4416f80830fce00e4356899500a9020e03080490de6071c12a8933072201cc210840b00ff01742a1406189d20124379841f0f9a02743d440498092014408d40558a9a0bbc19a85d70c8201fa029c6ad0006107c3e6404980a21cbc43680530eee1ab400187cd00a20124397405380a21cbc43680490f9a02344f9813f0176258c1338343067a014c0b08079011202443f0805505120a840dc80bd0172020c03087a908d21f5c05fc39d043102f6133833d017a01bc42b88d300ba04ec19240bd81821ea202ac0510e5e21b404680bb13e604fc024806d01b6047c02a826500ce01ba05dc05101961cba046c0510e5e0a8c1548289023d01260648017023e0122043c115022205dc41440518596014203fc67b11b5014602887e50fc21c443e6808d03a201fa042c0b3067a0c1c05d407f821a1ea2028c2cb0f9a014435687a9016a1f841ad83ed010a01fc1dd85f71032021a028c7e100a21c42047c2d7053901462d287d7073a07443d483e10696024a023c2ff151e0cfc11f815f011e01e200ec1e9088e09c404680b5003a220c432859f01d203942d685b306ce18742af85e3151606cc0238558800b00140284057800a015a01dc005007502ee002890e8107001404140b9800a090a05bc00510ed02ce0028308815f00141a940ad800a202a055c0050f9102a6002831c814b00143e240a1800a1ef204fc005060101e60028078813b071c086409b85c2089a02cc08d09d218ec002864b0386140c4e7400180b20b2c00040598006016204bc64f07de016600b841b0cb9011622f8058805300a40224025804a011204ac45f043d024e46580448117115c022408788be280a041c8af0089020623c804480ff28f4022407d928a011203ac1f9008901ce27f804480e313e4022406f89260112035c4950089019e22f820280cb11cc022405d89520112007c491008900360268970800b003c002800d0102005a02cc24d095d014602b818f10560c040284057867e0d0c135830080a701ac039819880a3098c19e404981b20aa2022c7e308261d12021c1a9109e212201fc08d04e6149c2b3403b86860cf40c98300800f00ec003803f068606543e6403f84d6098c42f8185067e05ac01f8027804e017201fc4050f99009624884a90959001e201884f1066295c26a800701aa009420d874a804b100c4278a571066135400380c501a6211c0128637082e0052012c83309aa100c427803f14ae001c053802510ba07ec02182310d8e0b84384402588361f82003c363077e001c012403f819e062c475403b80ae0d243e64033888e0d6c24686c511c500260198497001200d627d851a801300cc01a86a111ae002201ac033092e016429040098eea002438f873b006a1dcc05a877300121c7c3b78133007e1de201ac033092e00d429040098ede00cc24b85210012011441089b7147a1a8455987790e761dec0dc879d006a1dca019c8cb0ef61b8c3b780330ef200ec024877510aa1b8c38f81cb011a121c39d866d03d20bac35080530c4500ee02288550a3a1a8439d84fb007500ce4d0876f0066011435080510ef2145c1ef88cb0ef61b8c004877511f20d94336873b140e1e8c06f877707fe05a43b940338ef21b8c38f80590d4208843b980330eed017e24382cd127a084202cc4050eed0146465877b00a21b8a024c447109e1dcc1ad86e3091a1c7c046822103961a8422c804907fa186c39d81e900a709c441e85c10b42220c1598abd0421014629080510e3e01144db86a10e761dbc33689b480a301440e5877880a314843b78133136a1ddc20283ff0d421dcc05a805280131dbc00487768097267c070402b82020fd41b74009814e1de400480450692101438f86e300561cec02188470ef5010e49385b31032157c24681cb088e2194471837308b100ae022871f080a295c021877280130024028802b0ee61de405383c1009613f438588d71312) (q (ReplayFast.packedGroup 6 0x2427e805f001a003c46b86e910aa0f7c01b87b100221a9400380b1016a0012007c0170012007c290800f1162001c008802b0a3a215426b84fb059601e4006803307da02fc37880470e91007e0038017001200441ef806100d6003400f8023005e00ac04980b1006a1bc436f80e114761b2a01ac09306b6208403c84d70066014412c8618806706e40e882a1000500be27e8023003e005c0048061001a01ac1ef8007002200dc285802b0126208455680b10df61bc411c85270129008e00f80170012018400680070022008c01582050442006c0014023800e123400f801700120184006806b002200ac04980b1088e01e40e3804700661d2200fc017001201840068023002e0024003801f002200ac049869300f2071c023401f840a004427e802b0442000c05e801e8047024c01180310d6d008e00b800900c2003403583df000e099c05f80810d9d001e049801100461eac3698007005e147442a84fb009500be3d580170012142c04980230da6001c00886af040a0f7c030806b001a1f6402580b1073a13f400d8aad000608e416b8076800f005c0048093006e1fb427580110d5e1bd402688b104ce235c01a83df00c21d343d587d9001a03a436583650162181403185650082043c111800702e2092c1a04023883225f2002c50b002e002436380050472024c33a800d000601e401386931312274c05980230079009e0e385270902111c0f4827505f209e42dd85bd005e27dc2f482450452069a00dc13f002213f400f4017806e006a008c011002d008601c803b04d6027a00bc50b002e00240108042802f01b404485210686022405084b9004e005a01cc33f007200ea024c86300920c42026c4970de9012e3ec81f70d5d00de27b881714be12c403d8542800f001c111401d816a219401b81cb003900f64438a0880670d6c025401b8a16008400d805f0a3a01b401e402d805a028a015c05305350096041807e800f2284033400381261c9400184970dba001c34d80250e56018442a871b00560822012c003092e1b743988025038e01e2012c7250e620d6c003869b07da000c24b86dd009a111c23f85e706ca1cb4035885500661c6a001c003000e1a6a001c50b00061cdc010871f136e1c6c392873108fe00d4396866d0dba22c413380610c021cac0ef882f0f39000e52f84f700061c7c00388210d360c3436e8019004a01d438d4003800e1a6c00180610e55011e0268032804b081403580c30e4a1cb43368024800f01b442a8006804f01a40c2816d004d001e38d80470a16008438f8521000e0be411c84b70075001e39887250a16008438f85a50a3a1cb403888b1000e1b7403c81c712190236044833e810f1214053408180aa0d0a03cc0530f35008e0568022803f0a0c00f407592f212d440b405f80c2147202ec05d0101015e139808e80a3111c23f8986808f006c28e404580ea0982016c30f014a02dc0488342803302340488078801b024c006800705ca0cf4006800705ca02840c2833e8023125c00c400d801a1aa401680c70faa004437780450e8e0be417e875f000a1b343c7870d04e21e2404d85ad0b6620942af80b90f49011600682e5008a1b3419e833f03060282022c00d00221bbc27e802d10aa01ac3d28aad008a0b5c3af401185ca028a006c00d0dde004436680551441004600686ef092e14841ef86a9005a1e3c410817d09f61f2c008817114410036354802d064e1e943e781cb001a1d1c27e804700a21d7a006c00d12bd014613983050e190116354802d0f1e01440268487005a1e241b283e90f9e072c22385e7053e017c48d835d0b6a079c0f1817701761dc2016c0450f4a125c3778093005a0cf41a182e5000e1aa405687470cda014604c87ca805b00b43af80450f9e125c377847b0e56024c06387d5049e028438681c700ae02cc0284057849e02ac0af883f00a302a43a3402d808a125c3958863050a001402b82a3005a03140508823030a036a022c0450a42014437782670976021c51040518a3613ec3e589b70e8e032404940458a3613ec3e589b70e8e024c06387d5008a028c37780cb0ebe0be400380508197135c02b833d02ba0282064c01900a301443544045818e011404940c789ee146c2588543010a19a2062c33d0122027a061c06b06d9011e3b98a59008e227a060c0530cd102f602a80b28087006c021407f80e601fa028c66d0f490076028801c8177014407140b980a206ea056c091015902a613c82f90f2d0036429800c814f138c41882748003190c009801500160002051c2670679026627d806b0a3901460298050803b120400e409589e20672017c4f3005d0036243800c802f110c00b4091832e005a046c187002d022e21f80168113065400b40878882005a042c42b002d020e216801680f710e400b406d880a005a035c3f9002d01861ff801680ab064400b40538826005a028c0150026002c2e8404391fa005a00cc891002f005c3f28093002e1f94028872f003216943eb87e101fe1bcc021851d10660f7c3e687a9073a1c440e3834a808700643f0844700a21cbc00b87e501fe1bcc24085a50fae135c42882a30f9a029c49687a88033005c3f286ad0032215428e807109f6025445886f2803318bc36886ad05961f3405883df002e1f943d4840909f6146c00c806b0fc20d6c1dd85f71032) (ReplayFast.packedGroup 4 0x14c002804f0002000c3b6800900061db4005800f000e003430f806f04ce0d0c00c809100b60112006c005009e138c4be8079038e0b2c0068668800f002c00a8013001e025c4be8079000e0d140dc81d10c3e25ec13382a90686015416580da801f0b2c334800f07d60a1a007c08900160054009834f000a013c04680b3068600844c984b3096e0904133844f0c3e07fc0438064801b0434143400992fa1224143400580f2001400180530eda25f402980150016004c02c82cb018200b430f809d050d0016002800311b9001600284e5001a002423e85130c7e21bc00780150016004c14382cb0ce61972007c417018219cc408400d859620441f580c08013014c4be400789ca29aa002c079000601cc03f8025010a190c3b6897d002a002c00988f709ce02bc1a7807d00ba00a423d81df050e187c1f38255038e222a001c00f01321e9c01886c7027e003c0028741012600dc3d880110d4a001c00b8009003622c4165800d07ca000a00dc00f000a1d04008813f012600dc3d88007002e00241ef8061001a000c133808b0685000e33a86a50a161ba400e800300f201240138238800b001c0078093088e00dc3d88011002e002428584fd10aa235c02f806b0dd200343d38aad073a08e400280310d8e006c00181cb007e16b402b4005802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862843 : (runProg 6 (evenMask 217) (s1862843,get4 s1862843 0) p1862843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h92 h94 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u102 := (R u118 (R u110 (R u101 Z1939 101) 110) 118)
  have u46 := (R u110 Z2329 110)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have good : Claims4 f s1862843 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z966,Z2262,Z3721⟩,⟨(R u7 Z341 7),(R u57 Z1254 57),Z2651,Z3923⟩,⟨Z540,Z1581,(R u121 Z3037 121),(R Z4001 u86 86)⟩,⟨Z785,(R u101 Z1898 101),Z3433,(R Z4079 u100 100)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1020 u92 92),(R u110 (R Z2377 u102 102) 110),Z3791⟩,⟨(R u65 Z424 65),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2817,Z3945⟩,⟨Z587,Z1603,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4020⟩,⟨(R u1 Z817 1),(R u57 Z2074 57),Z3515,(R Z4103 u100 100)⟩⟩,⟨⟨Z141,(R u71 Z1163 71),Z2479,Z3860⟩,⟨Z467,(R Z1392 u92 92),(R u57 Z2921 57),Z3965⟩,⟨Z653,(R (R Z1657 u92 92) u128 128),Z3236,(R Z4038 u100 100)⟩,⟨Z873,Z2170,Z3579,(R Z4121 u114 114)⟩⟩,⟨⟨Z264,(R u120 Z1215 120),Z2607,Z3900⟩,⟨Z496,Z1517,Z2999,Z3983⟩,⟨(R u71 Z739 71),Z1732,Z3337,Z4057⟩,⟨Z919,Z2225,Z3649,(R (R Z4147 u48 48) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z973,(R Z2271 u100 100),Z3754⟩,⟨(R u71 Z365 71),(R u121 Z1271 121),Z2661,(R Z3927 u114 114)⟩,⟨Z547,Z1585,(R u121 Z3041 121),(R (R Z4005 u86 86) u100 100)⟩,⟨Z795,(R u37 (R u7 Z1971 7) 37),Z3458,Z4085⟩⟩,⟨⟨(R u65 Z64 65),Z1028,(R Z2404 u48 48),Z3823⟩,⟨Z444,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u120 Z2837 120),Z3951⟩,⟨(R Z596 u92 92),Z1609,Z3211,Z4024⟩,⟨(R u65 Z840 65),(R u121 Z2106 121),Z3547,(R (R Z4107 u48 48) u100 100)⟩⟩,⟨⟨Z159,(R u71 Z1171 71),(R u57 Z2493 57),Z3864⟩,⟨Z476,(R (R Z1495 u94 94) u125 125),(R u57 Z2925 57),Z3969⟩,⟨(R Z678 u46 46),(R u37 (R u1 Z1677 1) 37),(R (R Z3261 u125 125) u128 128),Z4042⟩,⟨Z878,Z2193,Z3598,Z4131⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1227 120),Z2619,Z3904⟩,⟨Z503,Z1555,(R u57 Z3003 57),(R Z3987 u100 100)⟩,⟨(R u71 Z746 71),Z1788,Z3353,Z4062⟩,⟨Z926,Z2232,Z3656,(R Z4153 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z994 u28 28),(R u101 Z2320 101),Z3767⟩,⟨(R u71 Z369 71),(R u121 Z1280 121),(R u120 Z2678 120),Z3937⟩,⟨(R Z570 u28 28),Z1590,(R (R Z3075 u28 28) u58 58),(R (R Z4010 u48 48) u86 86)⟩,⟨Z800,(R u101 (R u71 Z1997 71) 101),Z3500,(R Z4089 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1079,Z2420,Z3833⟩,⟨Z453,(R Z1364 u28 28),(R u120 (R u118 Z2886 118) 120),Z3955⟩,⟨Z605,(R Z1627 u28 28),Z3220,(R Z4028 u114 114)⟩,⟨(R u65 Z849 65),Z2132,Z3566,(R Z4113 u100 100)⟩⟩,⟨⟨Z163,Z1184,Z2511,Z3880⟩,⟨Z480,Z1502,(R (R u57 Z2929 57) u58 58),(R Z3973 u48 48)⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1703 65) 101),Z3319,Z4047⟩,⟨Z882,Z2211,Z3613,Z4135⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1239 57),Z2642,Z3910⟩,⟨Z515,Z1562,(R u57 Z3013 57),Z3991⟩,⟨Z758,Z1817,Z3386,Z4069⟩,⟨Z940,Z2243,Z3689,Z4161⟩⟩⟩,⟨⟨⟨Z35,Z1000,(R u126 (R u110 Z2365 110) 126),Z3782⟩,⟨(R u1 Z398 1),(R (R Z1311 u28 28) u58 58),(R u37 Z2712 37),(R Z3941 u86 86)⟩,⟨Z576,Z1595,(R (R Z3099 u122 122) u128 128),(R Z4016 u86 86)⟩,⟨Z806,(R u120 Z2057 120),Z3508,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1137 7),(R u110 Z2462 110),Z3841⟩,⟨Z458,(R Z1388 u92 92),(R u120 Z2904 120),(R Z3961 u86 86)⟩,⟨Z635,(R Z1631 u28 28),Z3232,Z4034⟩,⟨Z864,(R (R Z2142 u46 46) u58 58),Z3572,Z4117⟩⟩,⟨⟨Z184,Z1196,(R Z2565 u58 58),Z3896⟩,⟨Z486,Z1508,(R u121 Z2942 121),Z3979⟩,⟨(R u7 Z723 7),Z1725,Z3328,(R Z4053 u100 100)⟩,⟨Z904,Z2220,Z3619,(R Z4141 u114 114)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1248 57),Z2646,Z3919⟩,⟨Z525,Z1566,(R u121 Z3027 121),Z3996⟩,⟨Z770,Z1843,Z3424,(R Z4073 u114 114)⟩,⟨Z950,Z2255,Z3713,Z950⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z969,Z2265,Z3722⟩,⟨(R u7 Z342 7),(R u121 Z1265 121),Z2655,Z3924⟩,⟨Z541,Z1582,(R u121 Z3038 121),(R Z4002 u86 86)⟩,⟨Z787,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3434,(R Z4080 u100 100)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1021 u92 92),Z2382,Z3792⟩,⟨(R u65 Z428 65),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2824,Z3947⟩,⟨(R Z593 u92 92),Z1604,(R u57 Z3116 57),Z4021⟩,⟨(R u1 Z823 1),(R u121 Z2093 121),Z3530,(R Z4104 u100 100)⟩⟩,⟨⟨Z155,(R u71 Z1165 71),(R Z2486 u128 128),Z3861⟩,⟨Z469,Z1393,(R u57 Z2922 57),Z3966⟩,⟨Z664,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z3258 u125 125) u128 128),Z4039⟩,⟨Z875,Z2179,Z3589,Z4123⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u120 Z1217 120),Z2615,(R Z3901 u86 86)⟩,⟨Z497,(R Z1525 u62 62),(R u57 Z3000 57),Z3984⟩,⟨(R u71 Z740 71),(R (R (R Z1761 u100 100) u102 102) u114 114),Z3338,(R Z4058 u48 48)⟩,⟨Z921,Z2226,Z3651,(R Z4148 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z982,(R u110 (R u101 Z2304 101) 110),Z3756⟩,⟨(R u71 Z366 71),(R u121 Z1274 121),Z2662,(R Z3928 u114 114)⟩,⟨Z557,Z1586,Z3052,(R Z4007 u86 86)⟩,⟨Z796,(R u37 (R u7 Z1973 7) 37),Z3469,Z4086⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1072 u69 69) u86 86) u117 117),Z2411,Z3824⟩,⟨Z446,Z1341,(R u120 Z2841 120),Z3952⟩,⟨(R Z597 u92 92),Z1610,Z3214,Z4025⟩,⟨(R u65 Z843 65),Z2112,Z3548,(R (R Z4108 u100 100) u114 114)⟩⟩,⟨⟨Z160,(R u71 Z1172 71),(R u57 Z2497 57),Z3866⟩,⟨Z477,(R (R Z1496 u94 94) u125 125),(R u57 Z2926 57),Z3970⟩,⟨(R u110 Z685 110),(R u37 (R u1 Z1678 1) 37),(R Z3263 u125 125),(R Z4043 u48 48)⟩,⟨Z879,Z2194,Z3599,Z4132⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1228 120),Z2620,Z3905⟩,⟨Z509,Z1556,(R u57 Z3010 57),Z3988⟩,⟨(R u71 Z748 71),Z1791,Z3382,Z4064⟩,⟨Z932,Z2237,Z3658,(R Z4155 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z995 u28 28),(R u126 (R u110 Z2358 110) 126),Z3775⟩,⟨Z387,Z1288,(R u120 Z2680 120),Z3938⟩,⟨(R Z571 u28 28),Z1591,(R (R Z3076 u28 28) u58 58),(R (R Z4011 u86 86) u114 114)⟩,⟨Z801,(R u101 (R u71 Z1999 71) 101),Z3501,(R Z4090 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1088,Z2427,Z3835⟩,⟨Z455,(R Z1365 u28 28),(R u120 (R u118 Z2889 118) 120),Z3957⟩,⟨Z609,(R Z1628 u28 28),Z3221,Z4029⟩,⟨(R u65 Z854 65),(R (R Z2138 u46 46) u58 58),Z3568,Z4114⟩⟩,⟨⟨Z164,Z1187,(R u121 Z2529 121),Z3881⟩,⟨Z481,Z1503,(R u121 Z2936 121),(R Z3974 u114 114)⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1704 65) 101),Z3321,Z4049⟩,⟨Z883,Z2217,Z3614,Z4137⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1242 57),Z2643,Z3914⟩,⟨Z519,Z1563,(R u57 Z3014 57),(R Z3992 u48 48)⟩,⟨Z761,Z1822,Z3388,Z4070⟩,⟨Z943,Z2250,Z3707,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1017 u92 92),(R u126 (R u110 Z2367 110) 126),Z3783⟩,⟨(R u65 Z415 65),(R (R Z1312 u28 28) u58 58),(R u37 Z2714 37),Z3942⟩,⟨Z577,Z1597,(R (R (R Z3100 u92 92) u122 122) u128 128),Z4017⟩,⟨Z808,Z2064,Z3509,Z4098⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1139 7),(R u110 Z2465 110),Z3854⟩,⟨Z459,(R Z1389 u92 92),(R (R u120 Z2910 120) u128 128),Z3962⟩,⟨Z644,(R Z1632 u28 28),Z3233,Z4035⟩,⟨Z865,(R (R Z2143 u46 46) u58 58),Z3574,(R Z4118 u48 48)⟩⟩,⟨⟨(R Z189 u100 100),Z1199,(R (R Z2566 u54 54) u58 58),Z3897⟩,⟨Z488,Z1511,(R u121 Z2943 121),(R Z3980 u86 86)⟩,⟨(R u7 Z725 7),Z1726,Z3331,Z4054⟩,⟨(R (R Z913 u86 86) u114 114),Z2221,Z3620,Z4142⟩⟩,⟨⟨Z334,(R u57 Z1250 57),Z2647,Z3920⟩,⟨Z529,Z1569,(R u121 Z3028 121),Z3998⟩,⟨Z772,(R u37 Z1885 37),Z3425,Z4074⟩,⟨Z952,Z2256,Z3715,Z952⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z970,Z2268,Z3724⟩,⟨(R u7 Z343 7),(R u121 Z1268 121),Z2656,(R Z3925 u48 48)⟩,⟨Z545,Z1583,(R u121 Z3039 121),(R Z4003 u86 86)⟩,⟨Z790,(R u37 Z1906 37),Z3437,Z4083⟩⟩,⟨⟨Z61,(R Z1022 u92 92),Z2394,Z3820⟩,⟨Z436,(R (R Z1338 u92 92) u122 122),(R Z2829 u56 56),(R Z3948 u100 100)⟩,⟨Z594,Z1605,(R u57 Z3117 57),(R Z4022 u100 100)⟩,⟨(R u1 Z827 1),(R u121 Z2100 121),Z3534,(R Z4105 u100 100)⟩⟩,⟨⟨Z156,(R u71 Z1167 71),Z2488,Z3862⟩,⟨Z470,Z1469,(R u57 Z2923 57),Z3967⟩,⟨Z673,(R u37 (R u1 Z1666 1) 37),(R (R Z3259 u125 125) u128 128),Z4040⟩,⟨Z876,Z2188,Z3593,Z4127⟩⟩,⟨⟨(R u7 Z314 7),Z1225,Z2616,(R Z3902 u86 86)⟩,⟨Z499,Z1553,(R u57 Z3001 57),Z3985⟩,⟨(R u71 Z742 71),Z1773,Z3339,(R Z4059 u114 114)⟩,⟨Z922,Z2227,Z3652,(R Z4150 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z991 u28 28),(R u110 (R u101 Z2311 101) 110),Z3757⟩,⟨(R u71 Z367 71),(R u121 Z1276 121),Z2663,Z3930⟩,⟨Z568,Z1588,(R Z3073 u58 58),(R Z4008 u86 86)⟩,⟨Z797,(R u37 (R u7 Z1974 7) 37),Z3472,Z4087⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1073 u69 69) u86 86) u117 117),Z2414,Z3825⟩,⟨Z450,(R Z1362 u28 28),Z2850,(R Z3953 u48 48)⟩,⟨(R Z598 u92 92),Z1615,Z3218,Z4026⟩,⟨(R u65 Z845 65),Z2117,Z3563,(R Z4109 u100 100)⟩⟩,⟨⟨Z161,(R u71 Z1175 71),(R u57 Z2499 57),Z3868⟩,⟨Z478,(R (R Z1498 u94 94) u125 125),(R u57 Z2927 57),Z3971⟩,⟨(R Z699 u94 94),(R u101 (R u65 Z1692 65) 101),Z3271,(R Z4044 u114 114)⟩,⟨Z880,Z2195,Z3601,(R Z4133 u48 48)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1229 u86 86),Z2630,Z3906⟩,⟨Z512,Z1557,(R u57 Z3011 57),Z3989⟩,⟨(R u71 Z749 71),(R Z1813 u100 100),Z3384,Z4066⟩,⟨Z935,Z2238,Z3663,(R Z4157 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z996 u28 28),(R u110 Z2359 110),Z3776⟩,⟨(R u1 Z389 1),Z1305,Z2682,Z3939⟩,⟨(R Z572 u28 28),Z1592,(R (R Z3078 u28 28) u58 58),(R Z4012 u86 86)⟩,⟨Z803,(R u101 (R u71 Z2000 71) 101),Z3505,(R Z4091 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1098 u54 54),Z2430,Z3837⟩,⟨Z456,(R Z1366 u28 28),(R u120 Z2892 120),Z3959⟩,⟨Z628,(R Z1629 u28 28),Z3225,Z4031⟩,⟨(R u65 Z856 65),(R (R Z2140 u46 46) u58 58),Z3569,Z4115⟩⟩,⟨⟨Z179,Z1193,(R (R Z2562 u54 54) u58 58),Z3883⟩,⟨Z482,Z1505,(R u121 Z2937 121),Z3975⟩,⟨(R u7 Z714 7),Z1723,Z3322,Z4050⟩,⟨Z884,Z2218,Z3615,Z4139⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1244 57),Z2644,(R Z3915 u100 100)⟩,⟨Z522,Z1564,(R u57 Z3015 57),(R Z3993 u114 114)⟩,⟨Z764,Z1839,Z3390,Z4071⟩,⟨Z945,Z2252,Z3708,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1018 u92 92),(R u126 (R u110 Z2371 110) 126),Z3784⟩,⟨(R u65 Z418 65),(R Z1313 u58 58),(R u37 Z2716 37),Z3943⟩,⟨Z579,Z1598,(R (R (R Z3101 u92 92) u122 122) u128 128),Z4018⟩,⟨Z811,(R u57 Z2067 57),Z3510,Z4101⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1148 7),Z2468,Z3858⟩,⟨Z460,(R Z1390 u92 92),(R u57 Z2919 57),Z3963⟩,⟨(R Z647 u69 69),(R (R (R Z1654 u92 92) u94 94) u128 128),Z3234,Z4036⟩,⟨Z866,(R u110 Z2156 110),Z3577,(R Z4119 u48 48)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1205 u56 56),(R (R Z2567 u54 54) u58 58),Z3898⟩,⟨Z490,Z1512,(R u121 Z2944 121),Z3981⟩,⟨(R u71 Z733 71),Z1728,Z3333,Z4055⟩,⟨(R (R Z915 u86 86) u114 114),Z2222,Z3644,Z4144⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1251 57),Z2649,Z3921⟩,⟨Z535,Z1571,(R u121 Z3029 121),(R Z3999 u86 86)⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),Z3427,Z4076⟩,⟨Z958,Z2259,Z3716,Z958⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z971,(R Z2270 u100 100),Z3750⟩,⟨(R u7 Z344 7),(R u121 Z1270 121),Z2657,(R Z3926 u48 48)⟩,⟨Z546,Z1584,(R u121 Z3040 121),(R Z4004 u86 86)⟩,⟨Z794,(R u37 (R u7 Z1962 7) 37),Z3439,Z4084⟩⟩,⟨⟨(R u65 Z63 65),Z1023,Z2401,Z3821⟩,⟨Z440,(R (R Z1339 u94 94) u122 122),(R Z2830 u56 56),Z3950⟩,⟨(R Z595 u92 92),Z1606,(R u57 Z3118 57),Z4023⟩,⟨Z833,(R u121 Z2102 121),Z3545,(R Z4106 u100 100)⟩⟩,⟨⟨Z158,(R u71 Z1169 71),(R u57 Z2490 57),Z3863⟩,⟨Z472,Z1470,(R u57 Z2924 57),(R Z3968 u100 100)⟩,⟨(R Z675 u46 46),(R u37 (R u1 Z1672 1) 37),(R (R Z3260 u125 125) u128 128),Z4041⟩,⟨Z877,Z2191,Z3596,Z4130⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1226 120),Z2618,Z3903⟩,⟨Z500,Z1554,(R u57 Z3002 57),Z3986⟩,⟨(R u71 Z745 71),Z1787,Z3351,Z4060⟩,⟨Z924,Z2231,Z3653,(R Z4152 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z992 u28 28),(R u101 Z2317 101),Z3763⟩,⟨(R u71 Z368 71),(R u121 Z1277 121),Z2667,Z3934⟩,⟨(R Z569 u28 28),Z1589,(R (R Z3074 u28 28) u58 58),(R Z4009 u86 86)⟩,⟨Z798,(R u101 (R u71 Z1988 71) 101),Z3479,Z4088⟩⟩,⟨⟨(R u65 Z71 65),Z1077,Z2418,Z3830⟩,⟨Z452,(R Z1363 u28 28),(R Z2858 u117 117),(R Z3954 u114 114)⟩,⟨Z599,Z1616,Z3219,(R Z4027 u48 48)⟩,⟨(R u65 Z847 65),Z2126,Z3564,(R Z4111 u100 100)⟩⟩,⟨⟨Z162,Z1182,(R u57 Z2503 57),Z3875⟩,⟨Z479,Z1501,(R u57 Z2928 57),Z3972⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1698 65) 101),Z3317,Z4045⟩,⟨Z881,Z2203,Z3603,(R Z4134 u114 114)⟩⟩,⟨⟨(R u71 Z327 71),Z1235,Z2641,Z3908⟩,⟨Z514,Z1560,(R u57 Z3012 57),Z3990⟩,⟨(R u71 Z751 71),(R Z1814 u100 100),Z3385,(R Z4067 u100 100)⟩,⟨Z938,Z2239,Z3665,Z4159⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z997,(R u126 (R u110 Z2361 110) 126),Z3780⟩,⟨(R u1 Z392 1),(R (R Z1310 u28 28) u58 58),(R u120 Z2691 120),Z3940⟩,⟨Z574,Z1594,Z3086,(R Z4014 u86 86)⟩,⟨Z804,(R (R Z2035 u48 48) u56 56),Z3506,(R Z4092 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1135 7),Z2432,Z3840⟩,⟨Z457,Z1379,(R u120 (R u118 Z2898 118) 120),Z3960⟩,⟨Z631,Z1630,Z3231,Z4033⟩,⟨Z859,(R Z2141 u58 58),Z3570,Z4116⟩⟩,⟨⟨Z181,Z1194,(R (R Z2563 u54 54) u58 58),Z3886⟩,⟨Z483,Z1506,(R u121 Z2938 121),Z3977⟩,⟨(R u7 Z716 7),Z1724,Z3325,Z4052⟩,⟨Z892,Z2219,Z3616,(R Z4140 u48 48)⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1245 57),Z2645,(R Z3916 u100 100)⟩,⟨Z523,Z1565,(R u121 Z3026 121),Z3994⟩,⟨Z769,Z1842,Z3412,(R Z4072 u48 48)⟩,⟨Z948,Z2253,Z3712,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1019,(R u126 (R u110 Z2374 110) 126),Z3789⟩,⟨(R u65 Z421 65),(R (R Z1314 u28 28) u58 58),Z2806,Z3944⟩,⟨Z581,Z1600,(R (R Z3102 u92 92) u122 122),Z4019⟩,⟨(R u1 Z814 1),(R u57 Z2070 57),Z3512,Z4102⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1161 71),(R u110 Z2474 110),Z3859⟩,⟨Z462,(R Z1391 u92 92),(R u57 Z2920 57),Z3964⟩,⟨Z652,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3235,Z4037⟩,⟨Z868,(R Z2167 u122 122),Z3578,(R Z4120 u114 114)⟩⟩,⟨⟨Z261,Z1213,Z2594,Z3899⟩,⟨Z493,Z1514,(R (R (R u121 Z2945 121) u122 122) u125 125),Z3982⟩,⟨(R u71 Z736 71),Z1729,Z3335,Z4056⟩,⟨Z917,Z2223,Z3645,Z4146⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1253 57),Z2650,Z3922⟩,⟨Z538,Z1580,(R u121 Z3036 121),(R Z4000 u86 86)⟩,⟨(R Z780 u48 48),(R u101 Z1895 101),Z3432,Z4078⟩,⟨Z964,Z2261,Z3718,Z964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862843 ok1862843)
