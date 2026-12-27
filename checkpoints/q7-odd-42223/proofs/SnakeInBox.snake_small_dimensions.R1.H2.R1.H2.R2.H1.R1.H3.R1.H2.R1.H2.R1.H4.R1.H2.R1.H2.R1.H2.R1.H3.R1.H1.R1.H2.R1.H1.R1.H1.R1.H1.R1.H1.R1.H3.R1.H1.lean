import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2296178 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 62125695639569) (lf 68725718491165) (lf 3506485)) (node (lf 5570256915) (lf 12752224443) (lf 860201) (lf 3539313)) (node (lf 86322065875085) (lf 106115691421873) (lf 9445818464107209818288) (lf 86322065875085)) (node (lf 29139809902597) (lf 12396644407632368042000) (lf 3260675) (lf 29139809902597))) (node (node (lf 40134926016521) (lf 132504104607913) (lf 139103053717661) (lf 3547567)) (node (lf 99516339658901) (lf 139101174472885) (lf 7584194667) (lf 3359103)) (node (lf 6375596059) (lf 11953868503918762827780) (lf 8523833451) (lf 6375596059)) (node (lf 128105521160329) (lf 12544200348022960848916) (lf 3195149) (lf 128105521160329))) (node (node (lf 9887797121270329483268) (lf 1387137825643986964) (lf 140202699612375) (lf 3342675)) (node (lf 2214797333) (lf 69823350956091) (lf 139104396091565) (lf 123156845821996)) (node (lf 18143888220177) (lf 114912455598217) (lf 139104060407996) (lf 18143888220177)) (node (lf 103365905588364) (lf 6510272585) (lf 3490073) (lf 103365905588364))) (node (node (lf 2214731785) (lf 12416622761) (lf 7315431461) (lf 3391845)) (node (lf 10404368998033204142098) (lf 12819325103) (lf 1974385) (lf 139654083887216)) (node (lf 106113677893785) (lf 5167947789) (lf 141304359002305) (lf 106113677893785)) (node (lf 12819243183) (lf 14967070875) (lf 3522857) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 97318524526761) (lf 123709890977949) (lf 3440955)) (node (lf 29138736029715) (lf 12752216218) (lf 7584161865) (lf 3539315)) (node (lf 121506840682637) (lf 7121298999747529801888) (lf 974899) (lf 121506840682637)) (node (lf 3557138469) (lf 132505178579089) (lf 3350935) (lf 3557138469))) (node (node (lf 92919001391241) (lf 8855234388183685070992) (lf 1826911) (lf 3227975)) (node (lf 98966516727957) (lf 103915996946589) (lf 68726792478765) (lf 3473791)) (node (lf 12819112095) (lf 1630279) (lf 2072701) (lf 12819112095)) (node (lf 127555698237576) (lf 14295793812) (lf 3162383) (lf 127555698237576))) (node (node (lf 112711552966797) (lf 12617973941) (lf 1144037465621446814) (lf 3539285)) (node (lf 101715094462613) (lf 69823216705567) (lf 138554371571884) (lf 1474612)) (node (lf 53330676293661) (lf 1044945627757707400) (lf 14093884496544902398014) (lf 53330676293661)) (node (lf 129754989961356) (lf 6510256153) (lf 3277083) (lf 129754989961356))) (node (node (lf 10805715085) (lf 12416524441) (lf 195720049623076) (lf 3359079)) (node (lf 120409073885339) (lf 140200551866527) (lf 111225344864161882050265136) (lf 120409073885339)) (node (lf 123708011454621) (lf 14027432133) (lf 141304224686305) (lf 123708011454621)) (node (lf 26941189365801) (lf 68725987057755) (lf 3326251) (lf 26941189365801)))) (node (node (node (lf 4630683653) (lf 132503030849705) (lf 123709890928845) (lf 3326271)) (node (lf 29139004497941) (lf 103916399665325) (lf 132506789159081) (lf 3219847)) (node (lf 8117414157133615939732) (lf 9445602264933327044768) (lf 1666398940255895602) (lf 8117414157133615939732)) (node (lf 161631296618535) (lf 132506252353681) (lf 3514795) (lf 161631296618535))) (node (node (lf 92369178460297) (lf 3959857203) (lf 69825364451415) (lf 3244363)) (node (lf 47830836387863) (lf 7084401006900703232156) (lf 68727060930637) (lf 1245208)) (node (lf 14966579355) (lf 1753287) (lf 1711436586065690716) (lf 14966579355)) (node (lf 1342130966160048171) (lf 103367511432038389123694614) (lf 3293455) (lf 1342130966160048171))) (node (node (lf 1302673) (lf 12819308695) (lf 12986944728738600452128) (lf 3277149)) (node (lf 828750302635278484) (lf 106115691405487) (lf 8523751535) (lf 1736788)) (node (lf 87046200935750735069642768) (lf 181426532859980) (lf 140203773386943) (lf 87046200935750735069642768)) (node (lf 3288719399) (lf 1549291054145536024) (lf 3490077) (lf 3288719399))) (node (node (lf 14026940553) (lf 106115288604825) (lf 1612353545167503430) (lf 3539303)) (node (lf 1286173) (lf 1581121) (lf 132507192107241) (lf 1286173)) (node (lf 123708011454609) (lf 15906480325) (lf 1157564759124345056) (lf 123708011454609)) (node (lf 62126769446959) (lf 68725718605853) (lf 3522861) (lf 62126769446959)))) (node (node (node (lf 22541666164741) (lf 106114751766673) (lf 123709890863261) (lf 3440961)) (node (lf 29139004465157) (lf 139100906021037) (lf 7449976939) (lf 3441021)) (node (lf 4228128799) (lf 5704851525) (lf 8523849851) (lf 4228128799)) (node (lf 26940786647049) (lf 6107619411) (lf 3178761) (lf 26940786647049))) (node (node (lf 24740957921293) (lf 1387137825643986964) (lf 140202833862875) (lf 3178833)) (node (lf 14429659287) (lf 9298023808193998979228) (lf 7315497005) (lf 131952670539816)) (node (lf 18144022470681) (lf 128106595147973) (lf 140754468831452) (lf 18144022470681)) (node (lf 59926672416781) (lf 14430027926) (lf 3211543) (lf 59926672416781))) (node (node (lf 1187857) (lf 1507478) (lf 1153045214564941984) (lf 3408225)) (node (lf 32437673631771) (lf 12953575583) (lf 8523735087) (lf 138553498501216)) (node (lf 106113677910169) (lf 5436448837) (lf 1153061708313116862) (lf 106113677910169)) (node (lf 7449468971) (lf 6376087579) (lf 3227943) (lf 7449468971))) (node (node (lf 7674638256168252833928) (lf 11585104751532957909018) (lf 1612353545167224870) (lf 3408241)) (node (lf 10478164982626875817996) (lf 175926223028256) (lf 141303419314353) (lf 10478164982626875817996)) (node (lf 8265006124671490523280) (lf 1712209) (lf 3187075) (lf 8265006124671490523280)) (node (lf 35737416605713) (lf 68725987057693) (lf 3375413) (lf 35737416605713))))) (node (node (node (node (lf 872488965) (lf 62126769446929) (lf 105180088500219139439820828) (lf 3522869)) (node (lf 82814444134824463330082835) (lf 104466222637210) (lf 7584161865) (lf 3359091)) (node (lf 103914386186381) (lf 141300197744829) (lf 9445818464106941382832) (lf 103914386186381)) (node (lf 3557105701) (lf 123709085556937) (lf 3285391) (lf 3557105701))) (node (node (lf 40134926082057) (lf 132503030800529) (lf 139103053652125) (lf 3178821)) (node (lf 117108525703317) (lf 106115557073053) (lf 68727060930667) (lf 3383707)) (node (lf 4228112407) (lf 117111747322053) (lf 8523833435) (lf 4228112407)) (node (lf 101166882300040) (lf 14765695172) (lf 3244301) (lf 101166882300040))) (node (node (lf 95118293082253) (lf 169328347742228) (lf 140202699612319) (lf 3375445)) (node (lf 2214797321) (lf 69823350956079) (lf 132507057627309) (lf 131952938975276)) (node (lf 35736342732825) (lf 1044949476249747652) (lf 2089087) (lf 35736342732825)) (node (lf 129754989985965) (lf 6510272537) (lf 3522841) (lf 129754989985965))) (node (node (lf 3288473609) (lf 12416622745) (lf 195720318353476) (lf 3424613)) (node (lf 10404369013426501148690) (lf 12819325087) (lf 62129722499121) (lf 2064508)) (node (lf 123705863938201) (lf 7315628109) (lf 141304358904033) (lf 123705863938201)) (node (lf 16040468655) (lf 122060556427418) (lf 3162411) (lf 16040468655)))) (node (node (node (lf 1409392645) (lf 106114751783085) (lf 139103053766869) (lf 3522875)) (node (lf 29139004465171) (lf 106115557187757) (lf 7584161833) (lf 3252619)) (node (lf 121508719763613) (lf 9445602264933595545776) (lf 1007699) (lf 121508719763613)) (node (lf 3020201989) (lf 132506252353737) (lf 3416479) (lf 3020201989))) (node (node (lf 110511187435657) (lf 8855301943827497320592) (lf 69825498701915) (lf 3342663)) (node (lf 116558702772373) (lf 139100905971885) (lf 8389533805) (lf 3539327)) (node (lf 14966595743) (lf 5839069255) (lf 1711436586065690716) (lf 14966595743)) (node (lf 1044936280432255112) (lf 120960574849172) (lf 3211535) (lf 1044936280432255112))) (node (node (lf 112160656195725) (lf 103366442524820) (lf 1144036915530088606) (lf 3359063)) (node (lf 88520954929289) (lf 11732417495893935505438) (lf 1957999) (lf 1523770)) (node (lf 35736342700049) (lf 1044949476249747592) (lf 14093884496544365527102) (lf 35736342700049)) (node (lf 1062952877965025420) (lf 5704851481) (lf 3326235) (lf 1062952877965025420))) (node (node (lf 11879456909) (lf 106115288703145) (lf 195720318058532) (lf 3408231)) (node (lf 102265185861787) (lf 17114325167) (lf 13577312605488510795824) (lf 102265185861787)) (node (lf 106113677861009) (lf 14832771277) (lf 141304224686273) (lf 106113677861009)) (node (lf 35737416622125) (lf 53332555816989) (lf 3391789) (lf 35737416622125)))) (node (node (node (lf 4630814725) (lf 132504104607919) (lf 139103322218709) (lf 3350935)) (node (lf 46731190542357) (lf 103916399665309) (lf 16108036296) (lf 3375485)) (node (lf 8117414157133615939724) (lf 9445602263833815416992) (lf 1040503) (lf 8117414157133615939724)) (node (lf 1384489) (lf 5839167571) (lf 3522821) (lf 1384489))) (node (node (lf 109961364504713) (lf 3557187603) (lf 69825364418591) (lf 3260747)) (node (lf 1252017190694215698) (lf 9298023808194401697948) (lf 68727060930605) (lf 94568469331996)) (node (lf 12819095703) (lf 1646665) (lf 208915598770268) (lf 12819095703)) (node (lf 1342130966965370923) (lf 14899929286) (lf 3326223) (lf 1342130966965370923))) (node (node (lf 1433745) (lf 12752191638) (lf 123710025212065) (lf 3277151)) (node (lf 828750302635278472) (lf 106115691405471) (lf 7584210991) (lf 1753174)) (node (lf 88521357631641) (lf 1794253) (lf 140754603065566) (lf 88521357631641)) (node (lf 4228259887) (lf 1794139) (lf 3522845) (lf 4228259887))) (node (node (lf 11879587985) (lf 864792845361676440) (lf 1612353545167503398) (lf 3309933)) (node (lf 15944730714125) (lf 35738356162593) (lf 132507192107217) (lf 15944730714125)) (node (lf 7084274890716363292816) (lf 13758931085) (lf 1157564758318907584) (lf 7084274890716363292816)) (node (lf 35737416605737) (lf 68725987057749) (lf 3178801) (lf 35737416605737)))) (node (node (node (lf 40133852209157) (lf 132504104607917) (lf 139103322218653) (lf 3473729)) (node (lf 46732801187861) (lf 139100906021021) (lf 7315742763) (lf 3473789)) (node (lf 6375612447) (lf 4899512325) (lf 8389615723) (lf 6375612447)) (node (lf 10920940892388331929636) (lf 5839151123) (lf 3227913) (lf 10920940892388331929636))) (node (node (lf 24740957888517) (lf 169328347856932) (lf 140202833862871) (lf 3244369)) (node (lf 14429708439) (lf 1564735) (lf 68726792233005) (lf 1376296)) (node (lf 35736342749213) (lf 110514274869385) (lf 140754468831420) (lf 35736342749213)) (node (lf 11068532859376786292772) (lf 6510272597) (lf 3277079) (lf 11068532859376786292772))) (node (node (lf 1140957193) (lf 12752191638) (lf 9445746397716005126304) (lf 3490145)) (node (lf 32437539397651) (lf 17114341567) (lf 140203907735727) (lf 139653010145376)) (node (lf 123705863954585) (lf 6241787981) (lf 140203706269886) (lf 123705863954585)) (node (lf 4228243495) (lf 104576584825608357357961242) (lf 3408169) (lf 4228243495))) (node (node (lf 1812111379) (lf 11585104751532957843482) (lf 1908841) (lf 3441009)) (node (lf 10478164982626875768844) (lf 1441187619047604256) (lf 9445818464107210014928) (lf 10478164982626875768844)) (node (lf 29140078370853) (lf 62128917192781) (lf 3195139) (lf 29140078370853)) (node (lf 62126769446957) (lf 68725718556749) (lf 3391797) (lf 62126769446957))))) (node (node (node (node (lf 1409359877) (lf 91882494582086001678942224) (lf 123709890978005) (lf 3359035)) (node (lf 1220629) (lf 104466222637210) (lf 7584161833) (lf 3391859)) (node (lf 121508719730843) (lf 141300197744817) (lf 9445818463007429755056) (lf 121508719730843)) (node (lf 2751766533) (lf 132505178579145) (lf 3293443) (lf 2751766533))) (node (node (lf 9740205143287027277828) (lf 132504104607889) (lf 8265136760400524181660) (lf 3227973)) (node (lf 117110136316053) (lf 139101174472877) (lf 8389501035) (lf 3408255)) (node (lf 6375858207) (lf 13691846853) (lf 8523833403) (lf 6375858207)) (node (lf 127555698294953) (lf 120960574849172) (lf 3293453) (lf 127555698294953))) (node (node (lf 112710479126669) (lf 103916265447573) (lf 140202699579551) (lf 3424597)) (node (lf 10330320810210796666888) (lf 69823350956063) (lf 139104127393965) (lf 1409068)) (node (lf 53328528777241) (lf 936859236700815496) (lf 14093884496544902529118) (lf 53328528777241)) (node (lf 129754184654988) (lf 5839069209) (lf 3195163) (lf 129754184654988))) (node (node (lf 3288604689) (lf 12953526441) (lf 195720318353444) (lf 3457381)) (node (lf 102815008792731) (lf 17114325179) (lf 13577312605488510992464) (lf 2080894)) (node (lf 106113677893777) (lf 6241755149) (lf 141304358904001) (lf 106113677893777)) (node (lf 16040583343) (lf 1810525) (lf 3195179) (lf 16040583343)))) (node (node (node (lf 2483134469) (lf 132503030849709) (lf 121510733455517) (lf 3244351)) (node (lf 46732801122323) (lf 106115557187741) (lf 7047028777) (lf 3449251)) (node (lf 6936696433977169445004) (lf 9445602264933595545760) (lf 1007667) (lf 6936696433977169445004)) (node (lf 3557072901) (lf 123709085524113) (lf 3449251) (lf 3557072901))) (node (node (lf 110512261177481) (lf 8855301943827497287824) (lf 69825498701911) (lf 3162443)) (node (lf 1237015) (lf 139100905971869) (lf 7584194637) (lf 98966247473176)) (node (lf 10671579287) (lf 179226167279687) (lf 208915598884972) (lf 10671579287)) (node (lf 32438747504683) (lf 1761367) (lf 3244303) (lf 32438747504683))) (node (node (lf 253969) (lf 12349513876) (lf 1843297) (lf 3227993)) (node (lf 88520954912905) (lf 11732696719070832476190) (lf 7584211051) (lf 1572928)) (node (lf 53330676293657) (lf 1044949476249731208) (lf 14093884494345342271550) (lf 53330676293657)) (node (lf 1433647) (lf 6510157849) (lf 3391773) (lf 1433647))) (node (node (lf 10805715081) (lf 106115288703129) (lf 1603340847951675428) (lf 3424615)) (node (lf 119857371906203) (lf 17114325151) (lf 13577312605488242360368) (lf 119857371906203)) (node (lf 123705863905425) (lf 15906513101) (lf 141304224555201) (lf 123705863905425)) (node (lf 35737416622121) (lf 68725718605909) (lf 3440941) (lf 35737416622121)))) (node (node (node (lf 78582687194285503361908741) (lf 97318390276241) (lf 123709890928797) (lf 3375425)) (node (lf 29138736029701) (lf 139100906021045) (lf 16108036264) (lf 3391869)) (node (lf 8117414157133615890572) (lf 1613893) (lf 8523800663) (lf 8117414157133615890572)) (node (lf 26940786663461) (lf 6107603027) (lf 3547567) (lf 26940786663461))) (node (node (lf 109962438246537) (lf 3959840787) (lf 12913153249393756520478) (lf 3293515)) (node (lf 1252047977422446610) (lf 9298023808194401632412) (lf 8389501005) (lf 1277980)) (node (lf 14966579351) (lf 4899512329) (lf 141304224522429) (lf 14966579351)) (node (lf 1417261) (lf 122060220711062) (lf 3391763) (lf 1417261))) (node (node (lf 1433759) (lf 1556664) (lf 1153045214564942032) (lf 3318163)) (node (lf 828750302635262088) (lf 140200686117051) (lf 69826572574767) (lf 131956428636256)) (node (lf 106113677910173) (lf 1786060) (lf 140754603065534) (lf 106113677910173)) (node (lf 7449485359) (lf 6241869907) (lf 3178785) (lf 7449485359))) (node (node (lf 14027071633) (lf 1531963) (lf 1612349146718060582) (lf 3285391)) (node (lf 10477894764999764770828) (lf 1441187619047604256) (lf 132507192074417) (lf 10477894764999764770828)) (node (lf 8265006124671624773784) (lf 15906611405) (lf 1157563658807279808) (lf 8265006124671624773784)) (node (lf 26941055115281) (lf 53332555767837) (lf 3309873) (lf 26941055115281)))) (node (node (node (lf 22541666230281) (lf 132503030833297) (lf 139103053717709) (lf 3506497)) (node (lf 46732801122309) (lf 106115557138605) (lf 7449960491) (lf 3506557)) (node (lf 2080595991) (lf 5704884293) (lf 8389615707) (lf 2080595991)) (node (lf 10920940888539839889416) (lf 12470404365078758055954) (lf 3326217) (lf 10920940888539839889416))) (node (node (lf 42334217805837) (lf 169328347856916) (lf 123710025162911) (lf 3227987)) (node (lf 117658348617879) (lf 35738356244527) (lf 110016824881924623630434348) (lf 138549740404776)) (node (lf 35736342749209) (lf 128107132035271) (lf 140754468700348) (lf 35736342749209)) (node (lf 11068532857727317475340) (lf 5839167561) (lf 3408153) (lf 11068532857727317475340))) (node (node (lf 2214731789) (lf 1556630) (lf 1153045214564843680) (lf 3514795)) (node (lf 50031738724379) (lf 140200686117039) (lf 16108085422) (lf 1966192)) (node (lf 123708011454623) (lf 7315529805) (lf 141304359002353) (lf 123708011454623)) (node (lf 7449468967) (lf 14967087323) (lf 3424553) (lf 7449468967))) (node (node (lf 1812127763) (lf 11585104749883086422042) (lf 925801) (lf 3457393)) (node (lf 88521223397517) (lf 1441187619047604256) (lf 9445818464107210014896) (lf 88521223397517)) (node (lf 24741763391493) (lf 62128917192777) (lf 3227907) (lf 24741763391493)) (node (lf 35737416572945) (lf 51132995575837) (lf 3424565) (lf 35737416572945))))) (node (node (node (node (lf 2483101701) (lf 91882494649641645491191824) (lf 139103322218715) (lf 3391803)) (node (lf 15944596496403) (lf 12617998490) (lf 7047028777) (lf 3424627)) (node (lf 103914654638229) (lf 106115557171361) (lf 1007735) (lf 103914654638229)) (node (lf 29140078338053) (lf 132506252353741) (lf 3326211) (lf 29140078338053))) (node (node (lf 9740205152083120300036) (lf 8855301943827497320616) (lf 9298167940976811278492) (lf 3162439)) (node (lf 117110136348821) (lf 139101174472861) (lf 7315742765) (lf 3441023)) (node (lf 10805829783) (lf 14228750533) (lf 8255135803) (lf 10805829783)) (node (lf 127555161366664) (lf 14765695124) (lf 3326221) (lf 127555161366664))) (node (node (lf 112711552868493) (lf 103366442524820) (lf 1144037465621479582) (lf 3490133)) (node (lf 84122774184073) (lf 69823216705583) (lf 131957301805228) (lf 139649520484396)) (node (lf 35736342732817) (lf 8560226109437932765320) (lf 14093884496544902529086) (lf 35736342732817)) (node (lf 1062952877965025420) (lf 6510256201) (lf 3244315) (lf 1062952877965025420))) (node (node (lf 5436219409) (lf 12953526425) (lf 1603340847951675428) (lf 3539301)) (node (lf 120407194837147) (lf 140200551866543) (lf 13577312605488510992432) (lf 120407194837147)) (node (lf 123705863938193) (lf 7315496973) (lf 141304358772929) (lf 123705863938193)) (node (lf 1450033) (lf 53332555817045) (lf 3309867) (lf 1450033)))) (node (node (node (lf 4630618117) (lf 106114751783081) (lf 139103053766813) (lf 3277119)) (node (lf 15944596496389) (lf 139101174472891) (lf 62129453998121) (lf 3187075)) (node (lf 8117288054694580748428) (lf 9445602264933595480224) (lf 679987) (lf 8117288054694580748428)) (node (lf 3154452519) (lf 132505178546321) (lf 3482023) (lf 3154452519))) (node (node (lf 110512261243017) (lf 8855301943827363070096) (lf 69825498701855) (lf 3195211)) (node (lf 47830433718291) (lf 139100905906333) (lf 7584194605) (lf 131951596797976)) (node (lf 12819095707) (lf 1638599) (lf 208915598884956) (lf 12819095707)) (node (lf 58827831877675) (lf 5839151175) (lf 3260687) (lf 58827831877675))) (node (node (lf 148437157003280) (lf 12617949332) (lf 6510338129) (lf 3359067)) (node (lf 720660063086346376) (lf 12953575611) (lf 69826572574827) (lf 1638472)) (node (lf 53330676293649) (lf 876635) (lf 141304358756543) (lf 53330676293649)) (node (lf 3288719403) (lf 1549291054145634376) (lf 3440925) (lf 3288719403))) (node (node (lf 11879456905) (lf 101716973658265) (lf 7449944135) (lf 3457383)) (node (lf 119859250970779) (lf 9371810785588751483038) (lf 13577312604388730732592) (lf 119859250970779)) (node (lf 123708011454617) (lf 14832738501) (lf 141303419248833) (lf 123708011454617)) (node (lf 62125695688745) (lf 51133398294557) (lf 3457325) (lf 62125695688745)))) (node (node (node (lf 1122313) (lf 132503030833321) (lf 139103322218701) (lf 3408193)) (node (lf 46732801155093) (lf 103916399599773) (lf 15638003880) (lf 3416479)) (node (lf 2214846491) (lf 5167980613) (lf 974935) (lf 2214846491)) (node (lf 26940786663433) (lf 5704933395) (lf 3383707) (lf 26940786663433))) (node (node (lf 1155085) (lf 1482805) (lf 123710025195735) (lf 3342667)) (node (lf 10671562903) (lf 9298010295745849426076) (lf 8389500973) (lf 138548935098396)) (node (lf 1318945) (lf 5436416009) (lf 139104127525053) (lf 1318945)) (node (lf 59926672416811) (lf 14899929238) (lf 3178773) (lf 59926672416811))) (node (node (lf 11678236816) (lf 12752191638) (lf 1013431976714698912) (lf 3342687)) (node (lf 1269787) (lf 12953575599) (lf 8523735147) (lf 1835104)) (node (lf 123705863954589) (lf 1679437) (lf 140754602934462) (lf 123705863954589)) (node (lf 4228243499) (lf 6241869851) (lf 3211559) (lf 4228243499))) (node (node (lf 14027202705) (lf 11585104751532957909034) (lf 1612353544764571686) (lf 3375473)) (node (lf 10478164982626875818004) (lf 175926223028272) (lf 141303419347177) (lf 10478164982626875818004)) (node (lf 8265006124671624741008) (lf 8707854109071898083468) (lf 3162371) (lf 8265006124671624741008)) (node (lf 62125695672361) (lf 68725987057741) (lf 3326257) (lf 62125695672361)))) (node (node (node (lf 40133852274697) (lf 106114751733905) (lf 121510330736797) (lf 3522881)) (node (lf 83418980732527781374738436) (lf 106115557138589) (lf 1941613) (lf 3539325)) (node (lf 4228112411) (lf 5704818693) (lf 8389615675) (lf 4228112411)) (node (lf 10920940892388331913224) (lf 1744981) (lf 3178765) (lf 10920940892388331913224))) (node (node (lf 9887797112474236461060) (lf 1387137825643986964) (lf 140202833862815) (lf 3277139)) (node (lf 1253401) (lf 35738356244511) (lf 139104396091597) (lf 117659287601196)) (node (lf 53330676293663) (lf 114912455614601) (lf 1153060608667254972) (lf 53330676293663)) (node (lf 11068532859376786243596) (lf 5839167513) (lf 3424537) (lf 11068532859376786243596))) (node (node (lf 3288473613) (lf 12953526453) (lf 1153045214430625952) (lf 3375461)) (node (lf 50031738740763) (lf 140200686117023) (lf 17047609518) (lf 138554572243056)) (node (lf 88521223381137) (lf 7315497029) (lf 141304359002337) (lf 88521223381137)) (node (lf 7449600047) (lf 14832853147) (lf 3457321) (lf 7449600047))) (node (node (lf 5570224147) (lf 105016045559963) (lf 860233) (lf 3482023)) (node (lf 103914654638235) (lf 175926222913568) (lf 8892402629997261095088) (lf 103914654638235)) (node (lf 3020234789) (lf 62128917192721) (lf 3252619) (lf 3020234789)) (node (lf 62126769446953) (lf 68725718556701) (lf 3473717) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a373c1fb05ed 0x17ca374c16702ae 0x17ea2f9c5a90d1e 0x88c28146eb8d2e) (w 0x147c29646ed8722 0x1bc62c685fc8ddf 0x18c2379c4130a71 0x41a8857d0d16)) (q (w 0xb6c17282b08deb 0x187e2ca861e8def 0x199237cc2310475 0x1bf62ff86fb8cfe) (w 0x15fc2be46ff88ca 0x16aa2bfc0010afb 0x4027857b0d22 0xec06d80d90e03))) (q (q (w 0x1862381c0fb01ee 0x98c12647058d1a 0x1c2635186688e0f 0x932385c0290345) (w 0x1c3e131870d814a 0x1a52388c39108b5 0x1c4e30b86958d2e 0x1c560a682f90a5e)) (q (w 0xbe238bc6970c2d 0x8c411e47198e26 0x1c7637886988e37 0x1c7e1188531047a) (w 0x8ea390c14d05f1 0x1c9611887238306 0x1e2393c1890475 0x5ec11d47298086)))) (q (q (q (w 0x13c2c485b28e57 0x72a2d9c62b0b13 0x29c127462b8086 0x1cbe34185108e5b) (w 0x14ba398c16d00ad 0x1a8c349473387fe 0x1a0e288852f0d06 0x1cd62fd86970b79)) (q (w 0x1852301c5950c05 0x50c17f47378d46 0x1cee15d82548e73 0x1cf6336868d0d4d) (w 0x19b239fc6a30d41 0x1cdc350466d8d1a 0x19da3a0c5470e6f 0x1a5433c47438e7e))) (q (q (w 0x1d1e30b82fe8e8b 0xbfa32dc65d0cb5 0x104c1d347498e26 0x1d36210853c8e97) (w 0x2f23a7c415074d 0x1d4612a82590266 0xd442d586910c5d 0x1d0417b4753809e)) (q (w 0x198e34686628e83 0x1b223aac38b08bd 0xe2c1a5475784de 0x1d6e14e82488eb3) (w 0x185a3aec6910bc9 0xbd411c875f8dd6 0x1c5e38b86608473 0x17122f5c6970bd5))))) (q (q (q (q (w 0x3ea2e2c5b90d22 0x1a5c330476187f2 0x15a3b2c6790ec7 0x19fc2f74767841e) (w 0x174a3b4c69b0bdf 0x163c2ff45d38b2a 0x1db616b82528ed7 0x4a60f0812900ad)) (q (w 0x11a20f0c2d300ad 0x1dbe11f82d38dfa 0x9623b8c209034d 0x19fc34d477384d2) (w 0x6fc3b4852c8eeb 0xe84285852e8ed3 0x1de628f852e8eef 0x1dee28c84b70a59))) (q (q (w 0x1d1a137c26f0e19 0x90c2fdc5fb0b16 0x1df615582488e8f 0x1dfe1b8836f0a71) (w 0x4ac0b94781864e 0x14123c1c45508be 0x90a3c2c2170982 0x1a5c2e647878ebe)) (q (w 0x1e2616782528b9b 0x1a4a3c5c4910355 0x1d523c6c5490e7e 0xe9a3c7c41b02c6) (w 0xf5c22847918842 0xa9c29e479387b2 0xe0c22f47958842 0x1e66053824c8f2f)))) (q (q (q (w 0x1e6e20d82ad0a79 0x173a3cec41b0a79 0xb9c140479f8de2 0x1e8614d853c85cf) (w 0x90a3d1c0a10495 0x82402b479f8f3e 0x1e9621685488413 0x1e420f0c2d103c1)) (q (w 0x181413c42d18146 0x10ec2ab45978b2e 0xa1a3d4c55f0f4f 0x16442e847ab81d2) (w 0x1eb624f85388ba3 0x15c3d7c2e10501 0xa0a143c28701ca 0xab412447b18522))) (q (q (w 0x9223dac2610f67 0x18bc1a847b784c2 0x1ee626081c28c5f 0x922272c4d109c9) (w 0xfb41d047bb84d6 0xb8c14147bd872a 0x143429747bf81ca 0x284156824e8f83)) (q (w 0x1a6432387768f87 0x17f4300858d0b22 0x164634686448b1b 0x143c29783a10d32) (w 0xfcc2c682410a1a 0x19160c186c88b1b 0x11a4323c6fd0475 0x15223e2c50d0eef)))))) (q (q (q (q (q (w 0x9da3e3c5090a1a 0x141c2a547c98a4a 0x1440bc454b8a9a 0x4bc075417582ea) (w 0x5e63468698825f 0x14b22a6c71d0a59 0x10b42a547cb8a32 0x18b41a847cd89a2)) (q (w 0x78c02b45798af2 0x12fc1aa41e380e6 0x89410980568f9f 0x84610880568427) (w 0x1a8635086a30bf1 0x11523e8c4370765 0xa8429e47d3886e 0x15dc34785b68fab))) (q (q (w 0x15a04fc001013e 0x183a2dbc12b00e6 0xb343ebc5af0cea 0xf7c07647d9809e) (w 0x1f7616782828fb7 0x90a325c6a30c95 0x102c1d547df812e 0x18b4347859e8fc3)) (q (w 0xdec1bf8351007e 0x5343a4852c86ff 0x143428487408c5b 0x198633084648e83) (w 0x1f8e296871305ed 0x9623c6c78d0a59 0x56c39847e58172 0x1f9e118872a8e63)))) (q (q (q (w 0x18ca2e0c65d0b81 0x19442c1c3510b06 0x5f60be819e8c67 0x95a328c0cb0345) (w 0x95a32ec0b904d2 0x12bc23247e98172 0xc64244846c8fd7 0x1fbe05c83b88fdb)) (q (w 0xd423f8c14305f1 0x1c142ee46318c62 0x17723f9c2fd0e0b 0x1c140cf45dd8d1a) (w 0x162e2c586608e0b 0x13c31c868f0b51 0x163e2c785de8cc3 0x3ba3fac0490391))) (q (q (w 0x1bf412041318262 0x1fe619584708fef 0x170a3fdc5ab009d 0x1a342df45958b2a) (w 0x170e255852c8b7f 0x14ac332c7750cc9 0x1ff633284628eeb 0x15a2f9c5f3009d)) (q (w 0x11da10cc2190416 0x1dac2ef47ff8656 0x1dae18c84628bbf 0x14c4400c66508c9) (w 0x11ec0d248038a1a 0x201e15d825c900b 0xf8a404c4150749 0x49c129480b8816))))) (q (q (q (q (w 0x203e24f8540901b 0x20460c1848b033d 0x8f439ac7350189 0x18de31b83509027) (w 0x147c40ac3f90a5d 0x1b40668030902f 0x1db6132876c819b 0x18922cdc68b0b35)) (q (w 0x15dc00046258d16 0x57c08a45778d1e 0x14642a448198086 0x207611882409037) (w 0x207e111802d0355 0x14ba410c429076d 0x9520bcc5fd02f2 0x2dc12d45fd85b6))) (q (q (w 0x208e146828284b7 0xeda412c0b901a5 0xe3422e48278172 0xbac17680569053) (w 0x1d9e10f87669057 0x8ea416c43b0765 0x20c6401882f8dfe 0x15a419c3150685)) (q (w 0xd5241ac2d905ae 0x20e6282883786ea 0x20ca0bcc51902f1 0x9c418948338652) (w 0x20f626185009077 0x16ba394c38f0e51 0x1f5c02745af8cea 0x20fe28c852e8faf)))) (q (q (q (w 0x13c2d4868f0ba9 0x10cc21887528bab 0x210617282808867 0x692143c297050d) (w 0x99c12d48438922 0x211e01780d4908b 0x19a6351866908e1 0x972424c26904a9)) (q (w 0x10ec2ad484b8172 0x213638e82428ab7 0xf742ab484f8a5e 0x214e133825690a3) (w 0x6c242ac0bb04ad 0x16ac2f2c6910bca 0x55402b45ab809e 0x215e10f820f061a))) (q (q (w 0x95242cc4290765 0xe3422b485b84ce 0x42be85c690bb 0xac394457d81c2) (w 0x217e07482848e53 0x218610e820d00ad 0x1152397c6a30e5d 0x219621d88638716)) (q (w 0x17e2433c2e104a9 0x21ae38d88698e5e 0x155a436c5630f4d 0x1cc094486f8872) (w 0x181635186048253 0x9e4305c6210c15 0x181c34b86a490e3 0x15ee2bd80008c0f))))))) (q (q (q (q (q (q (w 0xb2a439c0970e35 0x139c09282010fae 0x151c27381ef0a8a 0x1f5e0c0857e8597) (w 0x16bc02748758466 0x21de21d84588b5f 0x207a43cc4d108e5 0xb3c411481f8922)) (q (w 0x161e2c380009047 0x22c0c5810001 0x164c00a40018b0a 0x16162d6804e802b) (w 0x13a2c9c5a9009d 0x16d4041404f8b62 0xd4631a83508107 0xe722d4c63f0739))) (q (q (w 0x18f41ce45ad8c82 0xf6e32783da873b 0x14422d8c6850a21 0x1a2428845b58d0e) (w 0xf6e35183da8a23 0x19f231ac67f0cdd 0x1a5c041463d8cfe 0x16c634b85b08107)) (q (w 0x17c22dac68d0b69 0x18842f045f18c42 0x5631080148bc3 0x178a310c68f0c4d) (w 0x1a3c2c945e38d1e 0x168634885a08b27 0x18ba2bdc6910af5 0x1a2c31446278d22)))) (q (q (q (w 0x176634585d88c53 0xe72317c68b0c99 0x19d42c0439d8d16 0x169632a85a48b03) (w 0x13a000c6550001 0x19541a8404f8caa 0x1676309859c86a3 0x172a2d3c6130b4d)) (q (w 0x184c2f445cb8c26 0x17de30985f68bd3 0x161a308c6130c21 0x12d431845878c26) (w 0x146c31846138afe 0x14cc29683f10802 0x6860d082548c7f 0x208a320c2330afd))) (q (q (w 0xe3c03c464d81d2 0xb94144464f8056 0xc2412d82188cab 0x19be167828b04ce) (w 0x15c01482150345 0x96412a80b705c2 0x82610a82088ceb 0x19f61c885630a09)) (q (w 0x19fe0f884a30ea5 0x1a161c8856308bd 0x1a1e1fc814901ed 0x8a2344c17f033d) (w 0x7ec277422980a2 0x1a360bf87ea8d17 0x1a3e27785dd0cf5 0x1192348c1f709dd))))) (q (q (q (q (w 0x6b4380469782fe 0x15f61ec857c8d47 0x44a411c1f305ed 0x179c0d8487b81de) (w 0x1fb2000c00110fb 0x25c11e47ed895e 0x185c375872a90ff 0x220e3e786c29103)) (q (w 0x7d60fa8039037d 0x123e011848f033d 0x221615284c10a7d 0x1234443c31908d1) (w 0x144c26885469113 0x1e9628a87a49117 0x223617b87371115 0x11a2447c5250582))) (q (q (w 0x14944454891862a 0x1d963b284e69127 0x1e9244ac73b05ed 0x11a244bc5250582) (w 0x120423248998cce 0xb0c16285849137 0x227e0bd8746913b 0x8fc23886350bfd)) (q (w 0x22863148641065a 0xbe2451c50d047d 0x1c6c0a688a58ebe 0x17ee2fd871a914f) (w 0x22a605880af0e01 0x229638d82c11149 0x1faa455c6250b45 0xb6410c47eb8916)))) (q (q (q (w 0x167a456c313061a 0xfc0d785798af2 0x1fc2457c1bf0376 0x1d7c11d48b18582) (w 0x1d0e3a184e69167 0x157c45ac3c90dad 0x154028822c916f 0x22e62608540845b)) (q (w 0xa8445dc25f0491 0x22fe1648548917b 0x1192460c6ff047d 0x5ec3f548c38942) (w 0x134428985448fd7 0x231e1df86d2918b 0x22b2464c2d90425 0x63423448cb854a))) (q (q (w 0x233e1608892919b 0x1a9a468c0971149 0xc7431345b58b6a 0x151a469c8c308d2) (w 0x235629282c709aa 0x22fe292842f117d 0xe541f3842b07b5 0x7b415e82f687cf)) (q (w 0x4f415f82f88857 0x170430e82f891af 0x157c2ae86d48c3b 0x1b842b486da8dab) (w 0x97c12546d58daa 0x8d41cb85b08db7 0x23660a482f88dc3 0x8cc0c0857f1139)))))) (q (q (q (q (q (w 0x2376320863091b7 0xd5246fc18308c9 0x7fc17b48e1898a 0xe02472c2c111c7) (w 0x139c27781dd0cc2 0x239e11a857e8cc3 0x6c2474c25f0bf9 0x6140cf48eb893a)) (q (w 0x52c2c248ed8032 0x23c609e82f891df 0xc320bec01902f9 0x97c464c3131192) (w 0x18ae315883491e7 0x1e9a47ac1010381 0x12c429548f785b6 0x18cc20148f987f6))) (q (q (w 0x18ce0a582fe8807 0xd4433948fb83fa 0x81e2fa820691fb 0x15ea2fac8e704ed) (w 0x1c6c3fd8089012a 0x23fe0fe875291cf 0x240618f818508d1 0xbda315c62b0611)) (q (w 0xbfa481c1ed0586 0x241e0f98905829a 0x13b208bc11704f1 0x147c39949098702) (w 0xafc08b82f89217 0x2436175825c822f 0x18b2487c4291035 0x3741f3491183e6)))) (q (q (q (w 0x1c561f9871487cf 0x4e606c813901ed 0x18da39cc1ff0e71 0x9e424d80e10b96) (w 0x12dc34b45cb84ee 0x245638e87789227 0x60c296871d0475 0x10b42a249178956)) (q (w 0x1a6c29649198a2a 0x244c25b891b8df6 0x247e3a284e6923b 0x1ac43d49218f96) (w 0x1d263a4853280d7 0x20f610e83891079 0x248e1cc839b0de9 0x1a5a492c26304b1))) (q (q (w 0x24411e44a7894e 0x10441c3845e924f 0x24ae19283a29253 0xcb2496c38b0699) (w 0x11cc238818f0b66 0x1042d087fa8b67 0x24be07b80fb023e 0x922498c3150689)) (q (w 0x88c10849338522 0x24d60c6823e8423 0xbec49bc7130a59 0xbe249cc1fb0966) (w 0x2c020493b827e 0x1c1638282fe927b 0xc9249fc77f0649 0x123a4a0c3a706de))))) (q (q (q (q (w 0x9843a8494383fe 0x251e0f284dc928b 0x87e0b2821f0625 0x139a44ac61f1129) (w 0x60c44d4949895e 0x252e334865e9137 0xe9a4a6c1d70fb1 0x7c417e494f8816)) (q (w 0x80c17f49518586 0x164c2cf803e92a7 0x24fe49f83a292ab 0x14c24abc2190615) (w 0x1a4c12083a108c2 0x144439786030c86 0x190e14e88ba88c3 0x90a45dc31508c5))) (q (q (w 0x7fc17f49598dd6 0x13443fc495b829a 0xcbc3f7495d8a2a 0x258619783b892bf) (w 0x11c243cc47d10f1 0x11f4289896389a2 0x90c43a823c92cb 0x7c405887d890eb)) (q (w 0x146c29649678406 0x7c433f875312d3 0x25a6251896892d7 0x134e24284d309d9) (w 0x1d4a1d5c3150755 0x15ea4b6c2c3058a 0x25be3fd81810466 0x60c23687c51235)))) (q (q (q (w 0x25ce252863092e3 0x5940aa883512ad 0x237e25588de92af 0x60c408858b0bb5) (w 0x22411e458b8956 0x1fec2c2857b0c82 0x25de04a864092eb 0x90a4bcc2430476)) (q (w 0x53c17f47358e6a 0xfa4318497b83fa 0x25f6297852d06c6 0xfa44bfc51d0a5d) (w 0x222c26887429303 0x1d3e053874e8e87 0xe8a4c1c3ed0ea5 0xfdc3134985862a))) (q (q (w 0x12c433f498787d2 0x1cdc390467f8406 0x262e02980329313 0x14b24c6c6650f95) (w 0x25d24c7c51b0952 0x1d8c48949918c06 0x15ec2eb81909327 0x39e07383e28baf)) (q (w 0x265621d85630aa5 0x18e2281c38b0a05 0x60c23646218c42 0x265e045823c88db) (w 0x26660c686410af6 0xeda4cdc5690f09 0xb4c121499d8876 0xe8c04282d3862a)))))))) (q (q (q (q (q (q (q (w 0xd7c190499f874e 0x34a4d0c46908ca 0x21224d1c269016e 0x188c19049a58576) (w 0x22441d149a78aee 0x26ae286852c9353 0x26b60c484b70476 0x14b41f8840112e5)) (q (w 0x26428687c10afe 0x25ce121823b0116 0x1dea4bfc3f112fd 0x62441849af9002) (w 0x12bc0c484649063 0x146c252852c9363 0x8cc044823e9367 0xaa439649b58306))) (q (q (w 0x26e6209892a936f 0x6a24ddc5191029 0x1192037c1a500de 0x47c05949bd8cc6) (w 0x10c41ed83b11036 0x1cfc32585190a2a 0xd601a80d28167 0x1344272844f0a89)) (q (w 0x18f4349873f08fa 0x4b405e40d38d36 0x1b2c16086cc889f 0x1c02272c2950542) (w 0x53c1798277039e 0x1456154824685e7 0x11924dfc51310f1 0x270e25589c188fa)))) (q (q (q (w 0x270a4e2c6031039 0xc9a4c6c4ab131a 0xb9412a49c786e2 0x272e149824a9393) (w 0x1412490c4ab1241 0x13642a349cd86e2 0x95226cc5130586 0x10c08949cf859e)) (q (w 0x12ac48d89c293a3 0x274e17582549237 0x8ae0d2806f0455 0xea2227c44f0ca9) (w 0x199429949419282 0xe9c18a83e508c6 0x251c2a949d58752 0x27660c4824093af))) (q (q (w 0x27023fec7fd0a61 0x1fde25781890fee 0x15524edc3ad1289 0x14642a249dd85ca) (w 0x964099825493bf 0x278601981a88267 0x1ffa4f1c9b312f9 0x85c0d247ff88fe)) (q (w 0x1be03789e093cb 0x9224f0c6950a65 0x215c18549e7852a 0x62425789c090af) (w 0x19b4353889293d3 0x215c10f883493d7 0x18ae151862a843f 0x1ac442bc7ef0da5))))) (q (q (q (q (w 0x11924f6c3cd0782 0x1cc41c49ef88fe 0x27c61c8845d08aa 0x14ca466c31b1199) (w 0x1404f49f38e3a 0x177e2ef823a800b 0x22124fac3730095 0x238444148858ad6)) (q (w 0x1dae23f876a9107 0x20321f3c52707cd 0x11f44ae452785da 0x134e0f784d2901b) (w 0x237a33ac2690ce9 0x99410f48df890a 0x257628b8668843f 0x2ca4abc2a312ad))) (q (q (w 0x80c4b540b38732 0x89c029822e92d7 0x8be245858a844f 0x17f2069c51301a5) (w 0x158c4f8458b84ca 0x27c602984dc8bfb 0xf8a4fbc40b0a71 0x130c1aa49f981d2)) (q (w 0x1a26246868893f7 0x272a0a8c5d502a1 0x25dc4f145d58142 0x1bac34a82430476) (w 0x12d41fb853292ef 0x16bc2dd80b49397 0x12dc18c87fc8b77 0x165e06b859693fb)))) (q (q (q (w 0x27fe25b817f0ed1 0x19024ecc23113b1 0x13443b24a01830e 0x1eae14b87aa9407) (w 0x2274502c0990c81 0xbe4121823b03fa 0x1f0411e4a0785fe 0x282e37586951413)) (q (w 0x1b9436b85630db9 0x14ec1ba853c941b 0x2440a18746941f 0x26ae4d5823c9423) (w 0x284e191841f0745 0xa5c19283710fe9 0x285620f83548feb 0x1fd63d587f50746))) (q (q (w 0x1ae6240847d0d71 0x1eac3fa8a1306a9 0x1eac02483548feb 0x1e9628c87a4942f) (w 0x286636e84ab0dc5 0x70250dc6450d75 0x285c0e44a1d8412 0x25c3584a1f852e)) (q (w 0x231419488589443 0x2166384873f12ca 0x1b8a511c2bb0501 0x287e3d58a1f11c2) (w 0x28962458a031135 0x1d0a3d5c7ab06a9 0x127c36e86e50a32 0x1ae40e081c903ce)))))) (q (q (q (q (q (w 0x1efc50e8841143e 0x71a3a1c297142e 0x287643081c78986 0x1efc50e8a230e85) (w 0x1d0e14b8a170f56 0x1b923d5ca031381 0x285e2738a0389a2 0xbdc50ec7130ef5)) (q (w 0x28a61f98748944f 0x12bc4f4847d0ec9 0x27e2515c1fb0ecb 0x191c44d4a2d881e) (w 0x1bf437c4a2f8306 0x28ce0c1889b1463 0x1d4a51ac7130f95 0xb0417c4a3783f2))) (q (q (w 0x28ee13182469473 0x92a51ec59b0b09 0xa541404a3f852a 0x106c14d853e9483) (w 0x291613182489487 0xbda523c17b0485 0x923a0c7411102 0xa6c14048818b36)) (q (w 0x281650282429493 0xa02525c0a51475 0x6c413e4a4d859e 0x12c62588532949f) (w 0x19fa528c1f112e9 0xbc4a04a5387ae 0x161a4a0c0a501aa 0x95252ac089012a)))) (q (q (q (w 0x53c4a94a5784ca 0x296605183a692a7 0xa0252dc5d91139 0x9843be4a5d8532) (w 0x298614c854094bf 0x1b8c36288b90db9 0x298e20e83549173 0x10843714a658816)) (q (w 0x245a533c6d10d6a 0xbfa534c5070a12 0x67a459c5091166 0x1b3a2efc5090bbe) (w 0x171405a4a6b8796 0xd5205ac07d01c2 0x171620b80e1880e 0x122c2324a6d8a7a))) (q (q (w 0x21418a876e94df 0x29c628483a70746 0x28520bcc1790475 0x1dc0d54a15881a) (w 0x1e4435a4a7380e2 0x1d3253ac0850122 0xa643624a778536 0x29ee4e786ca94f3)) (q (w 0xd521d5c3ab08d5 0x141c40a4a7d881e 0xe8c2628324902b 0x2a063a186ca94ff) (w 0x24fa541c2af0e99 0x7cc2ef4a858816 0x7ec48245df82f6 0x1eb63d68a2e950f))))) (q (q (q (q (w 0x15a544c5070b85 0x15542228a8b89b6 0x1b92546c82b0aae 0x217c1aa4a8f8a26) (w 0x2a4e28b86d29523 0x29c254ac40b06a9 0x8dc322848114ca 0x1b3a54cc6bb152f)) (q (w 0x1fd43654a9b879a 0xfa435a8753022e 0x14bc40a89b307ee 0x7b430286990d8a) (w 0x17e437881fd03e6 0x25dc11d88b30c2e 0x8dc28385090c8a 0x1b3436b86e3029a))) (q (q (w 0x15fc4f149779532 0x25de4bb86ba9533 0x2a7636b83c90da1 0x2614235497792ee) (w 0x8ec24f85ff0df6 0x2a7e28484130de6 0x7fc40880c305e9 0x1bc430c85ff0b1e)) (q (w 0x1152061c509047e 0x1b741c5823f8b8a 0x10ec3d382bb0186 0xf2c36783bf0da6) (w 0x191454f86d1012e 0x25dc54782370abe 0x1b4a061c6cd0d76 0xcbc28b882d905a)))) (q (q (q (w 0x10442028354953f 0x1b4c21d84551543 0x2a7c368838b0a2e 0x29a450686dd151e) (w 0x1aec4bb844d0a26 0x134a551c0c30dc6 0x4dc3a9845706f2 0xbfc08c83e507da)) (q (w 0x238c4b488fb0a5e 0x18f428381ff11f2 0x1bc434c86190bfe 0x13ea269c50910fe) (w 0x72a0f1c50503c6 0x72a084c10b0212 0x424159817300d2 0x26543d384f505ca))) (q (q (w 0x149c0f184b70d8a 0x11741f28531093e 0x1b74506838b08aa 0x1b3c34c843b09a6) (w 0xefc1e586f10da6 0x30c3718aa310fe 0x141c28486bb0d9a 0x2fc11b82730a26)) (q (w 0x30e4bb844d151e 0x14f422c81070151 0x157c21d84130e96 0x14f45078a948213) (w 0x78e3fa86c48217 0x2682159ca690dc5 0x1d8400780411156 0x107c35a8091028a))))))) (q (q (q (q (q (q (w 0x1bec023846906ee 0x17fc19186c50ba2 0x127c25a84b70c02 0x28bc11d844106aa) (w 0x2a342ab8059071e 0x159437183330a12 0x1b7424082370c8a 0xb6c3688a970566)) (q (w 0x2a6c06185130dca 0x1b5c1e486d71526 0x145c47b86d28567 0xacc0618a8f0ace) (w 0xace20887968187 0x1aea269c7a70da5 0x7ec45940c38186 0x299437144f58312))) (q (q (w 0x150415780a88a4f 0xe9c18a8463093e 0x17fc37d85270746 0x11f427a823d0d8a) (w 0x2fc11b850914ea 0x13d636b86e3029a 0x17fc0c486fb08d5 0x8f424f83150d8a)) (q (w 0x29d4282834d0f0a 0x1424248802d071e 0x2a3454d80c30446 0x1b3427a86dd0aba) (w 0x1b8c54785170da6 0x286429644f58dae 0x1e5e37886990a4f 0x14a42838509047a)))) (q (q (q (w 0x286423e89d48feb 0x1fd404286dd0a52 0x2d452747f589ea 0x13403182cd018a) (w 0x17a42fb8611040a 0xd8c25b83e90c6e 0x14bc40a89b303a6 0x1a6448282f90a5a)) (q (w 0x1bc430285c10c32 0x142411e85f90c02 0x30c0c985130a0e 0x10341aa40b5829a) (w 0x24435a8a13074e 0x2a4c1d680b5010a 0x13d43fa8a9b09c2 0x97205ac6cd0dae))) (q (q (w 0x1bf423544f585ca 0x17de1f486128bd3 0x2d4547858b0185 0x103c2118354816b) (w 0x87e153821e8b17 0x154a05ac0b51539 0x1bb441546118abe 0x21bc1aa46ed8ab2)) (q (w 0x1b3c1c6823e8feb 0x1e9c368882b0796 0x2fc11b855f0212 0x144c3728a930876) (w 0x202435a4109816a 0x118c0428091062a 0x1a643018663047a 0x286423e8a890d3e))))) (q (q (q (q (w 0x1b8c05a85090dba 0x84424885029013 0xedc05d88090ac6 0x2a4c21d80c3153e) (w 0x42405a85130dca 0x283424886ec8a07 0xf2c54486cf0dba 0x1b4443f86f10d32)) (q (w 0x113406185090a06 0x144c3728a930876 0x140e08486e3016a 0x15c2fe840508a9) (w 0x158c26d84910716 0x2a7c1db88090176 0x1b94549843b0186 0x140c08480b50a26))) (q (q (w 0x141410b86c48a07 0xf94298849f096e 0x2834248838b08aa 0xf2c54486cf0dba) (w 0x1b4443f86f10d32 0x142408486e30a06 0x10ec22680c30a0e 0x2d428986e51526)) (q (w 0x30e4558320816b 0x42626284230a81 0xbda281c819050d 0x247c29645fd900e) (w 0x202601580568ddb 0x1dda179c13f05e5 0x20ac42447778a12 0x15c41588549033)))) (q (q (q (w 0x140e14b850290ab 0x16240fe814f1165 0x140c365842b022e 0x1b1436886370146) (w 0x12dc1f283f307d2 0x26cc29786b5096a 0x1ac428388150a5a 0x18642fc8605016a)) (q (w 0x142411d86f10d32 0x205654086c48a07 0x1bc430c880711c5 0x1914403c5090476) (w 0x1aec11b855d0dba 0x22ae05a86b10172 0x1b444fb8a6314e1 0x8740af87289167))) (q (q (w 0xaec09f82f48e53 0x63c2cc825d0b26 0x7cc2ef819b004a 0x201c36e87290d8a) (w 0x1bc430c85ff0b1e 0x1b3c02c85090476 0x1b2a2ccc0b50d62 0x126c27a892f04ee)) (q (w 0x19cc23a84bd031e 0x10428085a50996 0x141c28481b5043a 0x11d607d8059093e) (w 0x940c7811f1479 0x7cc2ef819b0472 0x26c07b84750d8a 0x166435a814907ea)))))) (q (q (q (q (q (w 0xe3c01583450652 0x22cc444831f0d9e 0x163c37d8a8d00b2 0x1b7430287090ba2) (w 0xd7c2fc86010bfe 0x8ec4038315093e 0x19142408777145e 0x1ac405c82370a12)) (q (w 0x20a2012c529016a 0xbac415832f0e62 0x1b5c21d87a7076a 0x2e435d88ab004a) (w 0x140a012c0b50d62 0x1b8c35d82370c8a 0x267436b4025804a 0x2a3c54980b9004a))) (q (q (w 0x9636680b50d62 0x9413487e51525 0x14ea012c0b50d62 0x162c35a402b8532) (w 0xed622085528473 0x1e2223ac9fb0d89 0x56402b45038172 0x2004296416b82d6)) (q (w 0xb6c13387e88a0f 0x9454985130dca 0x33a012c0b50d62 0x9a43f240b582be) (w 0x162e05387908a13 0xbca2ccc7cf0a81 0x7cc44f42f3811a 0x24722efc6c50b4b)))) (q (q (q (w 0x27e43e74673891a 0x15cc3df85410892 0x22e2224c4210e9a 0xbfc0ff872994ca) (w 0x1cdc44b474d8dc6 0x1d7c37c473791b2 0x17f60f985fc8eef 0x1c6c17b818105e5)) (q (w 0x13042b942f38df2 0x8ea3c8c53d0a82 0xb1449d47bf940a 0x20a63eb87be900f) (w 0x222609d81470b09 0xbfa44fc1fd1139 0x103c08848ab83e6 0x22e615787909167))) (q (q (w 0x544160806505ed 0x8c451c842b022e 0x1840a848f78a4a 0x1494118872e80c3) (w 0xbe40fe815091f3 0x283c53e491f85ee 0x25de43486f89277 0x24924cec26313cd)) (q (w 0x275636989a18172 0x12440d5c2110355 0x258a4fbc02f0423 0x8240d144838906) (w 0x19a626886688413 0x2d24b1c7771471 0xb8c17080571012 0x14944108548816b))))) (q (q (q (q (w 0x182c17982f893f7 0xbce118861f0c06 0xbce17986ab13f5 0xaec05a86cb0a4a) (w 0xf1c36782630d92 0x2d61dd86d30172 0x1b4c29282c105e5 0x27ee36482f38776)) (q (w 0x1b4c05c80b504b9 0x161205ac6bb0776 0x1f1c32084d9085e 0x8f4121800d0a1a) (w 0x1cfc2e686eb01f6 0x15c30a861700b2 0xaec17182e105f2 0x28161fa825d0292))) (q (q (w 0x1b2c05a86b50136 0x1b4c36480b913f6 0x1b3413183bb0d76 0x1bc430c85fc816b) (w 0x1d0c362817b0486 0x281435a45fd810a 0x2d406480850bfa 0x17f613186c90d76)) (q (w 0x1b242fe82f30d95 0x2d406482630d76 0x8cc00240b58d9a 0x5ec395819f0486) (w 0x1a544dd400583e6 0x111c09580ce85e7 0xe9c1d483dd0676 0x33e1dc832f076e)))) (q (q (q (w 0xa6c224433b8172 0x22ac53c874c888f 0xd7c4d344498a52 0x11a4045809906bf) (w 0x27b4322889b0486 0x1d8c24083310d92 0x52422486170dd6 0x1aec223c4470d6a)) (q (w 0x17f605a86d104c6 0x1aec240891d03c5 0x78e36886b50a32 0x187c3018645140d) (w 0x1d360a489bb0d3e 0x33c2fe86e303c6 0x1b4413186c90d76 0x11bc1d840cf816a))) (q (q (w 0x178439580050a1e 0x1a4c34f864b0c06 0x277c3a186c50ef6 0x1ad4364842d0d76) (w 0x19142408468800b 0x20fc1f283a5062a 0x78e35287630d2a 0x1b8c0f1874d0009)) (q (w 0x2b405c86d30bfa 0x1b2435d80bf019e 0x33e05a86d104c6 0x1bac1d8c6450485) (w 0x214224846f8c2e 0x7f44b744498d92 0x201c17f8243047a 0x1cfc30f860309b2))))))))) (q (q (q (q (q (q (q (q (w 0x14644dd86930d3e 0x1ad40a484490dc6 0x33c04280a30893 0x1b4413186c90d76) (w 0x299c1d340cf816a 0x1b4a2fec6d10a52 0x185439f88970676 0xb0436885fd11b2)) (q (w 0x78c44b45fd8d96 0x17f4371833b0da6 0x192e13186cb0da2 0x225c2a488210da5) (w 0x1ad446c86150e7e 0xb0432580c90146 0x1b4406786cb0a4a 0x2d636680b50d76))) (q (q (w 0x1b4a064c7430d89 0x192e3f280cf8776 0x1b42403c6d1016a 0x192c368496f819e) (w 0xe7c51f844693bf 0x2d43f286bb100e 0x2b40f18004888f 0x1aec1cf80bf01a2)) (q (w 0x1b1450e88aa800b 0x1409b815f050e 0x1aec3f286d301e2 0x143a686b4800b) (w 0x244a002c6bb0d92 0x1a64331874d8902 0xa44362877b13f7 0x111c37180050496)))) (q (q (q (w 0x1640380b50d76 0x28c35d84490d91 0x201c0028085014a 0x17f40f186e2800b) (w 0xcec3698897073e 0x1b4a0f1c24d0d96 0x28c35a87e50e6e 0x1aec36582c103c6)) (q (w 0x1b3405a8807000a 0x2d61fc8a0a800b 0x222417c889f05fd 0x8cc4cb41e39206) (w 0xcee0f1824b9052 0x152a002c0050dad 0x1e1c41144478996 0x180c19d444982f6))) (q (q (w 0xe3c1a5433b8c3e 0x1bac3e3823a8a97 0xbe430a86170e7e 0x1cfc39d87cc8bfb) (w 0x1a9c41088c48e6f 0x1a9e19489650cda 0x25da3e6c50d105d 0x1740a848078462)) (q (w 0xb14161861f05fe 0x12dc3b48a270d3e 0x17628c81f30ef6 0x1bc4302861911ed) (w 0x1b3a3b4c6f90bf2 0x25ba410c32f13da 0xb46002850905a2 0x152a414c5090009))))) (q (q (q (q (w 0xa64085454b8922 0x197c4f4889f8d8a 0x152c2b986dd0e6e 0x1b722a5c86700ae) (w 0xebc0f389650f16 0x187c2d8863505f6 0x225c35586a50d52 0x1b2c29282c10462)) (q (w 0x5243b980b70a96 0x25bc19886d30d6a 0x208401782d11052 0xb46364800504d2) (w 0x1b321d7c4d11455 0x34c3e542d185a2 0x1b3c4fb8a190dba 0x9a43b980b70782))) (q (q (w 0x142436986e30a32 0x14f2069c2d1000a 0x34c36b42d1952a 0x1dcc05b81aa81a7) (w 0x14244b786d68357 0x14134870d000a 0x90a002c6e501a6 0x147c40340d38312)) (q (w 0x16c64c387fa8a97 0x1b3a31ac0e91165 0x187c41146a9890e 0x1c6638c883e8e6f) (w 0x1dce0fe814705f9 0x14f225ec8fd0979 0xde4419478b9276 0x5241fc87189043)))) (q (q (q (w 0x18d614d86349053 0x161e31b80070b0d 0x1224257837d0d15 0x1ad43d186c88d17) (w 0x26643df47578eae 0x5423d1c7fb0b0a 0xbe411e81170136 0x7c430f86030c16)) (q (w 0x233c44786ab0406 0x4ec3d148338a4a 0x22ce30387c890cf 0x38a28ac0a10a29) (w 0x126431848f78b8e 0x24ee1e486b091fb 0x8124b7c4c50a81 0x28043ef42058be6))) (q (q (w 0x186437345f390fe 0x25de43982c10de2 0x23723c5c29b0f15 0x1bac505823d07da) (w 0x12641f6862691bb 0x20fc09e87fb06c6 0xbe448188fb0f96 0x1cfc30c86990a8e)) (q (w 0x126628c85f90de2 0x237238cc3ff0e31 0x151c1fd84d7031a 0x185430b873f1416) (w 0x263c51b49878a32 0x266600286b0932f 0x1a224f6c26113cd 0xf244cc49f783e6)))))) (q (q (q (q (q (w 0x166651685989333 0x2552500c2810d95 0x1edc35d49558006 0x281e3a186b4940b) (w 0x98412a4a138d96 0x2662515c2bb143b 0x9224ccc54305e2 0x281c3624a2d8526)) (q (w 0x1aec52f86c4946f 0x28fe0a587fa947b 0x1eaa4ccc9990dad 0x24823d5c17f095e) (w 0x120a527c4d108fa 0xfb429744838656 0x1ad428a86c494c7 0x1d5e15487568a2b))) (q (q (w 0x6ae01784910355 0x1d62534c6cf0dba 0x15a411f47598922 0x35405b8808847f) (w 0x1daa068c73101a2 0x12dc3b5c6990cc6 0xcc43ac4a718ef6 0xd5420b85388eb3)) (q (w 0x5444c4a7d8f9e 0x5601d818b0036 0x1cca0c5c1ff1119 0x223628c833b0d3e) (w 0x54244cca5b0321 0x240c47182ff058a 0xb044194a5b83fe 0x1c4c39948338462)))) (q (q (q (w 0x1eae24287aa8e27 0x2372544c1430e31 0x247a46ec69512d2 0x247e48182f90236) (w 0x23ec43f88db0fbd 0x282c34f86170c06 0x236e04b85190a5e 0x21fc3de80130c81)) (q (w 0x1a7c34c86030b22 0x213c04b83ed0a5e 0x542427c09707da 0xbe426a811b0406) (w 0x187c2a3881b05ee 0x1464349869f0e7e 0x21fe09e88ee89ab 0x15fa477c11b02a1))) (q (q (w 0x198c2344185830a 0x1464547c52f0d32 0x26cc1fd89829527 0xb0c16288db11f6) (w 0x1bc424c86190d32 0x1e8224cc1830fbe 0x8440847a18836 0x187c2f0833b14b6)) (q (w 0x131429f481183fe 0x6d426348db882e 0x14ec50784c694b7 0x222c39e880c898f) (w 0x20362ec81908e7b 0x1cfc43c88990a8d 0x1a4c10181f10e12 0x12ac28c87cb149e))))) (q (q (q (q (w 0x7c4433487989a2 0x180c17b82f90406 0xff41d048678c3e 0x7c409d8753063a) (w 0x186417b82f90406 0x1484291823d0de2 0x1aac445850d0a16 0xff604d88670c92)) (q (w 0x2132290c13d147d 0xaa291c77b0312 0x7fc52746498982 0x21e244cc6dd0d76) (w 0x2486268892103fe 0x14aa44cc8990dc5 0x20fa51fc3fb096a 0x1b224c1c8fb1306))) (q (q (w 0x21e23abc6b50eae 0x135244cc8990326 0x1f2a26ac69f10ce 0x1b7226ac4d51432) (w 0x2912433c6e31132 0x120c484489989ca 0x7fc4cc844d090a 0x1b4a241c6810ce2)) (q (w 0x13b2425c6b11096 0x134450b848306ba 0x18e434081ff0a86 0x121416282c30b26) (w 0x1b2417f81470676 0x212c0ff86b11132 0x1b2404d846f0576 0x1ad2237c6b11132)))) (q (q (q (w 0xaec23784839492 0x1b12237c2c10d96 0x212e0fd863994ba 0x15c3ed83e110b9) (w 0xa0c39889a301da 0x1cc601782990f5e 0x1cc43edc3af0d89 0x197436983bd0d9e)) (q (w 0x51c17f473181e2 0xaec398899890bb 0xb0436588990d92 0x1f6a398c6bb10ce) (w 0x11bc39886b50e86 0x1ac436588990d92 0xe02237c2c110ce 0xd7627384ed06ba))) (q (q (w 0x8f2398c27304a9 0x1122046c08d0466 0x267435d86c90136 0x1df6131877c8893) (w 0x1df4364809b0761 0x7fc17b86170dd6 0x219c22486bb0d8a 0x1b143be86c88763)) (q (w 0x185c37580d28893 0x1b1404d877d8dce 0x242614a82990d92 0x242412483fd0d91) (w 0x11bc35883b104d2 0x13443a043b190ce 0x1b2450f86c503fe 0x14a435d86b50f86))))))) (q (q (q (q (q (q (w 0xec4433846f0d62 0x1d061b9832487fb 0x70a281c2670a05 0x145c3ff49098522) (w 0x42615781088fff 0x25524cec56914d9 0x144c334495580b6 0x201e01288068cd3)) (q (w 0x522ccc29b0b31 0x9423040158636 0x228601288a088c3 0x1eaa2a5c0250a95) (w 0x23c00a4a1783ee 0xbdc03288ee802b 0x11bc0c548ef85f2 0x13841d886cb0a4a))) (q (q (w 0x20cc364418b8d76 0x113436586c514be 0xbdc0fd818b1332 0x138443383b108de) (w 0x1cfc46786ca8317 0x13841d8818b0c2a 0xec627083fc8317 0x2341fec1210af9)) (q (w 0x1cfc37582790a92 0x185430b81810c0a 0x1b2447287690462 0x1aec35a85250f86) (w 0x138423788670d96 0x62c3588999089a 0x181c08b41818762 0x23bc29282310a92)))) (q (q (q (w 0x1d8c4f4415182a2 0x287c36286e70c2e 0x14a435a87c30d92 0x62c270846f10ce) (w 0x1d5c36243b18d62 0x11bc17b81fb0afb 0x6040c586b109c2 0xbe40a886ca8303)) (q (w 0x113417b820303e2 0x6041d8818b1332 0x1b220a8c4e108de 0x138443386b50f86) (w 0x9e404e83fc8303 0x1494118871b0a92 0x1bac0c0808d0d96 0x185430b86050e7e))) (q (q (w 0x1ac40c583b102a2 0xe820a8c4e108de 0x60621a831d0726 0x10c41d0831907a1) (w 0x6043a9418b872a 0x6060c585890cae 0xd120a8c51302a1 0x144c433418b9012)) (q (w 0xf4652083b189c2 0xff616086cb0576 0x10c636983bf02a1 0x18f4196862106b9) (w 0xbf430a861b0cd2 0x5440ff81430796 0x1eac51b848509a2 0x15c02c844d03fe))))) (q (q (q (q (w 0xeb41e882e305c2 0xd761fe89990862 0x7fc1ae888f0d95 0x27b4365435d8a26) (w 0x279c36543d18582 0x185439f82611126 0x297c36281fb05fa 0x1ecc35a814307a2)) (q (w 0xec41ae86bb04c2 0x177c35d435d82a2 0xaec42543d18d92 0x5440a182ff0762) (w 0xff60a8814305f2 0x3d407d83ef01c5 0x17cc2e3889d0072 0xb1404680930286))) (q (q (w 0xec413a82bb0c72 0xff430b86eb0b9a 0x222c1ae86c902a2 0x1cfc375823d0a1a) (w 0x1b241fe86150c2e 0xe60a8809306ba 0x1f608e807d0b75 0xaec01c84830761)) (q (w 0x1d0c3be86c4823b 0x54436486b5012e 0xe608e803906ba 0x47601c82c10d95) (w 0x17921aec35d0d91 0x23542a38521099e 0x17e4302873f0f92 0x234429289770462)))) (q (q (q (w 0xe40a886cb10e6 0xe61ae8025023a 0x291208ec47b08e1 0x29a20a8c6c50522) (w 0xec6131835d877a 0xe41d8874d0d75 0x54413187e90da6 0x1ccc34c86630576)) (q (w 0x1ac444c86e30a32 0x1ad21f7c2c10d96 0x98c1f783fd8baa 0xb0436586c90d62) (w 0x1a7c39b86ba87df 0x5441fe87330762 0xe413187e90da6 0x21406844318a32))) (q (q (w 0xef431781810d9e 0x152426c81e309ae 0x1cfc30f85910a8e 0x1a4c34f86990d76) (w 0xffc39983b10276 0x98c22680390e32 0x268436980590a32 0xb8417180571332)) (q (w 0x98c1fe86b10862 0x34635883ef0d92 0x34437182951339 0x1b2401c86dd1332) (w 0xc7425a846281a3 0x136426b84330902 0x1cfc33185470a92 0x51c34986990d76)))))) (q (q (q (q (q (w 0xe438c87330762 0x1d8c3a641818d62 0x113448f86170a2a 0xb8635d86b104c6) (w 0x1aac30f88230a29 0x266435d82e10a92 0x1b8c0c086b104c6 0x15f2170c6cb0a4a)) (q (w 0x6041708a6914e2 0x1b24131803907de 0x34436585250d62 0x1ac436489d50dc6) (w 0xb861de86d28303 0xb84367838b047d 0x185439f85490852 0x1b744cc86bb1046))) (q (q (w 0x1b4c1ae85250072 0x1f9435882630072 0x34436581810892 0x1ac436483ef04c6) (w 0x606204835481a3 0x67a068c51301a1 0x120448e423f80c2 0xd762408a8e85c7)) (q (w 0x344358870d0da1 0xd8c2e540d1846e 0xfbe28988788763 0x119a1fec1f3144d) (w 0x5fc25788230e2e 0x1f3c37944318916 0x1ac2237c94f0ad2 0x2f2068c0d104c6)))) (q (q (q (w 0x20043e54127824e 0x60c24584ab0907 0x10cc30c8772899f 0x206c26c84b50de2) (w 0x1aac44d89b312e6 0x9419d86670d3e 0x23342eb45158a32 0x198c3ff84d90736)) (q (w 0x1a64384873f0e5e 0xe6e11880250d26 0x1cfc3ff84d90321 0x21c428841918e12) (w 0x2334309892301b6 0x18c42ec81910cbe 0x26cc118802512fe 0x14641cd87cb096a))) (q (q (w 0x7cc0fe85aa8323 0x1ad43b488148737 0x113428c888d123a 0x150c17886b1000a) (w 0x1b240c180250da2 0x18d43e7451181a2 0x26c35a81631486 0x1be412186cb010a)) (q (w 0x1494403457d8ad2 0x14fc46d80e08b77 0x1b142dd86cb0532 0xd1400b819f03e6) (w 0x15a436983310726 0x1b4401c86dd0716 0x150c17886b1000a 0x38606886c9004a))))) (q (q (q (q (w 0xbd40a388811111 0x66c0c7825d0576 0x1ad436281f3033e 0x37424d84bc8b77) (w 0x1494118827904ee 0x6d401586cb0582 0x1437185690b76 0x942a182f10d62)) (q (w 0xe436e80d10d92 0x1ac405c86b5093e 0xc6436780e10f1e 0x11a424f8315063a) (w 0x1bec30c89011136 0x17fc37886050b1e 0x1b8c2b4857d0bf2 0x120401c86dd0a22))) (q (q (w 0x1436886bb0306 0x1b24012854305e2 0xb82015c6b101a2 0x1b44367832f0fde) (w 0xac13481ab0d62 0x1b4401c86dd0d62 0xbc32e87588057 0x6ae13481aa81c3)) (q (w 0x178419d823f05fd 0x8fe16182c50c3e 0x1d4c01081470e09 0x27c121402192fe) (w 0xc6c11986030676 0x20fc54981790d3e 0x23fc010409f891a 0xfc4200869f1366)))) (q (q (q (w 0x123416182c50676 0x19cc362809f140e 0x1464364802b073e 0x34435d86cf0dc6) (w 0x215a010c2c10d96 0x3443648515065e 0x1da4540409f8d62 0x19cc362809f0d6a)) (q (w 0xbc43588005089a 0x146436480250a86 0x34435d86cf0dc6 0x16e405940218042) (w 0x19042bd84a50c62 0xc5c18d82331006 0x20fc54981790d26 0x1efc47e89ee813f))) (q (q (w 0x1c24301866308e2 0x94349869f0d32 0x212435840b388fe 0x1ac2010c2bb0042) (w 0x19421942e1934a 0x206c26c82f705f2 0x17e4378873f0c32 0x100405989b312e6)) (q (w 0x11fc195809f07e2 0x1b72032c519004a 0x194369409f89aa 0x34436486b112be) (w 0x8601086cf0dc6 0x94002841514b1 0x8435a80658d92 0xac2a182f10d62)))))))) (q (q (q (q (q (q (q (w 0x7f442e402181a2 0x206c08d82f88167 0x240c059896d0ea6 0x26cc4b986f10c32) (w 0x14bc4bf8363004a 0xcec34f86ab0f96 0x1aec37185190d92 0x17406440b381a2)) (q (w 0x2cc35a87690d96 0x1ac4002844d0d76 0x1b8c012854305e2 0x1b7202ec0d10d92) (w 0x1415d80e107de 0x1b24012854305e2 0x2ce358819301a2 0x1ac4002844d013d))) (q (q (w 0x1b24012854305e2 0x2cc0d586e301a2 0x8402e86b10dc6 0x104c2b4893e8043) (w 0x204433389a880bb 0x140108413089a 0x942a182f10d62 0x123406886c90056)) (q (w 0x1402e86dd0d76 0x942a182f10d62 0x1b3c01580d10d92 0x2084234409f8042) (w 0x280c24a896509da 0x1aec24584e10a86 0x2ce34086710cce 0x11340ff848b047e)))) (q (q (q (w 0x150c17886b1000a 0x1b2404f86bb004a 0x4dc1e840e181a2 0x26743aa80850532) (w 0x38436e856908de 0x1ac400280210826 0x1b24012854305e2 0x1b2c04f802b01a2)) (q (w 0x187c05940e18582 0x27c35d81ff11c6 0x10a42fe40b381c2 0x15a43aa8455026e) (w 0x104c05986dd0716 0xbc435880050042 0x27c01580250a86 0x27e07080d10d92))) (q (q (w 0x1ac41d786750d89 0x2ce04f80d10d92 0x2cc36585250e79 0x1ac44af86d30d9e) (w 0x12059c09f05c2 0x386364802500ba 0xbc407080b30db9 0xac35880d10a86)) (q (w 0x56c4d140218042 0x2cc10487da8167 0x150c178800504d2 0xbc06886c9004a) (w 0x84436e80e18d62 0x9a4010802f0166 0x150c1788005013e 0x1ac406886c9004a))))) (q (q (q (q (w 0x19141f786e28043 0x1b4a04fc0d10042 0x1494367895f0e7a 0x298436582c10d96) (w 0x1b1404f841314fe 0xbc4002802b0312 0x34436480250a86 0x1aea04fc0210d62)) (q (w 0x34404f864501c2 0x286c010409f8042 0x19d435840b381a2 0x1b2401081890d8a) (w 0x642070c0b301a2 0x19436986b508fe 0x150c178802b12be 0x1b8c35880d10d92))) (q (q (w 0xb0405981930d9e 0x69a032c0e10d96 0x1b140178491042e 0x1ac432281890d76) (w 0x1b2404f86dd0042 0x266a017c06501a2 0x1aec1c586c50922 0xbc322805d0312)) (q (w 0xac010809f0dba 0x1b243588025000a 0x162a182f101a2 0x2442010c4b7135d) (w 0x12d44b8402b896e 0x100a017c48d062e 0x20bc0bc84a507aa 0x190443440658a1e)))) (q (q (q (w 0x19204fc02512f2 0x2a41d340b3896a 0x12ac51a873881a3 0x46e05f894481c3) (w 0xbe20bcc1f30e09 0x6460a180910f0e 0x7f434f897f12d9 0x1bfa0d3ca110676)) (q (w 0x28444bc809f0166 0x6c00f8205113a 0xfbc16182c50a32 0x120a00dc47f0042) (w 0x184a04fc4ab0912 0x1f2c4d9897f0466 0x2ce3758695047a 0x50c04882f90c2e))) (q (q (w 0xf1400241ab831a 0x8fe26185048423 0x812059c18d0165 0x16f417f80c5003e) (w 0x25e200fc0b30c2e 0x7e434f85850c06 0xb0454042e18ef6 0x1f5c0448874862f)) (q (w 0x23ec44e831b92f2 0xec219dc61f0c06 0x1de409083d90112 0x9e440d871b0f96) (w 0x181439f86eb0d2a 0x9428c86150c2e 0x22921b1c2310582 0xd8c1d8c1430122)))))) (q (q (q (q (q (w 0x84610886d286c7 0x50c1e8c9b70d69 0x1b4a244c6c50907 0x84436744bd878a) (w 0x13b6148828089ab 0x1b8c28c82e30d8a 0x14561e580048a23 0x1aea0bcc17f02f1)) (q (w 0xaec39882bb0a22 0x144600280bf05e2 0xf941d187410391 0x1a543e5883f093e) (w 0x122414882f90c2e 0x1b1436785150da2 0x1b8c002851107fa 0x644503457d8d76))) (q (q (w 0x1b142be86c90c8a 0x1aec371851107fa 0x2a2451b4511800a 0xe8a2bec00514e2) (w 0x2a8423d86631176 0x12dc3bd806f0d32 0x15f436889330d8a 0x1405f82611456)) (q (w 0x21fa037c6e30d9e 0x187c30182ff12f2 0x1dec0c4869f05c2 0x822bec2c3058a) (w 0x6ac0c840218312 0x16e614b8a908357 0x1ad423f80210191 0x6c39a40218356)))) (q (q (q (w 0x24400f80910286 0x15f416182c50286 0x281c012847f1242 0xcbc28a83b9015a) (w 0x13540c9844d0d9e 0x1bc364857d0d8a 0x6e00286e30a22 0x23c200fc0210009)) (q (w 0x1a7c0f582e10c3e 0x863bd8189144e 0x1bc364801b003d 0x6e28886e30d9e) (w 0x258200fca6b0009 0xe9c04280c5015a 0x16fc41f83e50422 0xbe430b86190d2a))) (q (q (w 0x8c00f86d10906 0x141fe86c50d9e 0x6c36582c10dc6 0xec4032880680df) (w 0x1b2432283cb005e 0x1bc24680050a32 0x113437186cf0d76 0x822017c01b0d96)) (q (w 0x95409982ef1316 0x196124874f056a 0x7540e788b30a8d 0x984032406f840a) (w 0x6344c8869e80cb 0x12ac04f81f10f96 0x235c17b814b00de 0xd8c11880211472))))) (q (q (q (q (w 0x27e1608519004a 0x2fc2a182f100c9 0x27c364801f0da2 0x6c365802f0326) (w 0x6e00286cf0dc6 0x6c00fc3cd0dad 0x1e6200dc6cf000a 0x12a431b402f84c2)) (q (w 0x136410240658976 0x10d43c6409f9116 0x16bc2c4865300ca 0xbdc09e814b03d6) (w 0x73e28c871505f2 0x7560fd81891421 0x8460f987f30d11 0x225a170c77f06a9))) (q (q (w 0x1ddc37343b99312 0x6dc4f744838312 0x1bec30c827705ee 0x17e42ff86f10c0a) (w 0xabc36281890df2 0x1b3c00d83b10d6a 0x8c429282c1000a 0x120e1608482836f)) (q (w 0xee226ac1890bf9 0xf2c36843b98582 0x224a288c0050d9e 0x143f886150e7e) (w 0x1ad414a86cb09ca 0x140228ac01b055a 0x11540398429088e 0x1b742b489290f06)))) (q (q (q (w 0xe8c1b483710a2a 0x1cfc28884131372 0x2fc17887f10c2a 0xab435a84e5000a) (w 0x8c10844478036 0x26e41b885408423 0x1b4428ac4130746 0x6c4ce86dd0072)) (q (w 0x14367801f088e 0x10bc3e38278888f 0x2662217c52501b2 0x16642b945af8a26) (w 0x16ee53287908b33 0x17400f45c78d8a 0x144436781d50dba 0xa6c35a82990d8a))) (q (q (w 0x111c36480050036 0x1740db86ca80bb 0x29da02ec4470d92 0x10a435a8a670b32) (w 0xa0415d84d50322 0x14a42a182f10312 0x145436b814d073e 0x1400d805d0a22)) (q (w 0x14542e384470d92 0x144402e854305e2 0x165c08941b78036 0x229435a85f9026e) (w 0x143a083b1047a 0x1b2c11885250582 0xe8c22386c9036e 0x1743a580850826))))))) (q (q (q (q (q (q (w 0x1b3c00f801b0a22 0xa44359401b800a 0x1cfc467401f8526 0x6c42fa405d8c2a) (w 0x69e25a81a6836f 0x254416282030f45 0x187c0a181ab05fe 0x14642e1869f0c06)) (q (w 0x1f244758546888f 0x1f2c4d981a68a23 0x181439f8510834f 0x146401285c30d26) (w 0x14642e145118462 0x165e3af88aa8a2b 0x16664dd80911099 0x25d4482805f0ec1))) (q (q (w 0x63430f86030ba6 0x26ec04885990d3e 0xd2644883488b8f 0x2a2071c0e301e9) (w 0x17c07d45cb8536 0xc8e19183548bab 0x5342e345d78746 0x260a2e3c2c3058a)) (q (w 0x176628c8005147e 0x177e36983bf0009 0xcb4062819708ed 0x78c07b862900fa) (w 0x16542e988fb05fe 0x1a4c34f87090c3e 0x50c399809307fe 0x1424082e3146e)))) (q (q (q (w 0x144c28c801b0666 0x65e50e86ba80fb 0xb0416186cb00fa 0x1f61d686d10576) (w 0x10d41cd83d904f5 0x1cfc2d9881b09ae 0x144c28c86050e12 0x6c19985890cae)) (q (w 0x1a4c4d985d883c7 0x240c17b88d703c6 0x78e240800511f6 0x20fc4d983ed0de9) (w 0x1a543708901147e 0x1b2c0f186170ec6 0x14641fe8481146e 0x142898a89089a))) (q (q (w 0x1aec1308a2c83c7 0x15ec18f87bc84f7 0xe5434182350182 0xbe40e7852107da) (w 0x1a7c34c861f0b22 0x143bd8a2703d6 0x279436241cf8a32 0x98413d86cb039e)) (q (w 0x1ad40f186bb0922 0x1b7400285131512 0x6c1d686d10072 0x1b4437185df00fa) (w 0xb042dc86ca80fb 0x17543d141cf8576 0x187c30185d305fe 0x50c39983ff0d3e))))) (q (q (q (q (w 0x1240e341e3812e 0x78c35a81cf052e 0xb0416282c30d96 0x148c36282170a32) (w 0x1aec01c86dd012e 0x71e00280250932 0x9430b898712b1 0x1c6a0e7c005012e)) (q (w 0x52c365809f0d42 0xbe417b80c9027a 0x71c54486b5039e 0x126404b85230a32) (w 0x1f43648005004a 0x1b442d786d10dc6 0x1b740f3884280fb 0x71e49c82fb013f))) (q (q (w 0x73e36e849113c9 0x29c20a82930229 0xdc09b81430d6a 0xde0f989ff05fe) (w 0x50c1f7809f05fd 0x1aec130874f0d6a 0x1416086cb006e 0x187c03e801b0a32)) (q (w 0xde371877b0d3e 0x50c04fc74f0d69 0x1f4002803705f2 0x1b8c3bd869f0c3e) (w 0xb0427686ca806f 0x13e41a641e38576 0x724018878313ea 0xf9424f8909043a)))) (q (q (q (w 0x1b7441f87cb0716 0x1aec30b80e10d2a 0x12243db80f105f2 0x2fc1788291146e) (w 0x78c371801b000a 0x38603e80370d8a 0x120426c88ed036d 0x185439f86050a32)) (q (w 0x179c31886190bba 0x10044d9897f06a2 0x22c430b8695107e 0xf3a0dbc6e3000a) (w 0x6dc40d81fd0866 0x18c4317851309b2 0x20fc4bf89b30802 0x185430b873f0d2a))) (q (q (w 0x146419980051162 0x1b2c00d844d073e 0xdc36281e301c2 0x1f404f86e300fa) (w 0x22c402e81ce836f 0x1edc13082a90d6a 0x38436581b70d76 0xdc362801b000a)) (q (w 0x862be8020806f 0x191419d869f034d 0x23da070c6c9000a 0x63411983f10c82) (w 0x90c11e80fb01ea 0x137a0d3c6030ba6 0x10a422b817300aa 0x127c27f84cb0a8a)))))) (q (q (q (q (w 0x1aac41f87cb07ca 0x16402f81a70d3e 0x2fc2a182f1040a 0x2440a180250a32) (w 0x85c00d84910716 0x1b1435a84470dba 0x69e35d80050042 0xbfc50880b30c2d)) (q (w 0x50c04880e1034e 0xb0c36587430d6a 0x8436282c1058a 0x1437180370d92) (w 0x1cfc48784568167 0x1c944b185f9026e 0xe2c20a87430d96 0x133c0c886dd0d6a))) (q (q (w 0x9400d807d0c8a 0xdc36480210d8a 0x38605980050dc6 0x7c4290875d0a21) (w 0xd8c17b82f90042 0x235c0a5806f000a 0xd8c11882f905ee 0x6ac35a87430d96)) (q (w 0x9428c80b301c2 0xdc36480210d8a 0x1aea01bc0050dc6 0x1b5c28c802b1456) (w 0x71c00286e3006e 0x1a7c35d861f04c2 0x146400d877b0056 0x1401b86d7029a)))) (q (q (q (w 0x78c362406f8dc6 0x20a41e840b380de 0xdc36b807d0166 0x1be03786c50dc6) (w 0x1b5c16085c71425 0x1b2401086c5006e 0x1f600286e300de 0xbe441483631425)) (q (w 0x1b2401086c500fa 0x1b5c0a686e300de 0x1e12010c005006e 0x62435d86c50922) (w 0xd1201bc6c90c8a 0x1f3c29c406f8652 0x17142b48455086e 0x6c1c583bf0da6))) (q (q (w 0x1401080390dba 0xe636885af0da2 0x15a43e785370fa5 0xb042728a0080fb) (w 0xbf2059c0210576 0x140a180b300ba 0x1aec4c2843080bb 0x1b2a070c2950f6e)) (q (w 0xe420980e100ba 0x139a02ec0b30042 0x1aec24f848b09a2 0x1b141558a5f0a82) (w 0xbf430d863d00ba 0xe420980050286 0x2ec0b30042 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3910916933401425625092),(2,8523358232),(10,3837251554845342769157),(13,13422813249),(15,851283146057285660),(16,16912474177),(18,974901),(21,37783433305396047843237913),(23,117110136447133),(26,60453080139243292447654032),(27,77380587593319437110247461),(28,14228119617),(39,222654191878160),(46,68008755646696853380399133),(48,29015916919841163728584713),(50,1837537374759501869),(53,4462669911486872426976348044763281),(55,936859236566106183),(62,76473450488745644479086781),(65,126033542186047456325828627),(70,169330495365139),(79,123709353795612),(90,15385147560757058314260),(97,9924726655810712150020),(100,12550643756),(102,92369782481033),(103,14362091605),(104,990909028090740888),(105,169328347815956),(113,47193313712719480935624310020183834636),(115,999920078253449373),(132,139101979648157),(133,140754468643004),(139,96725650673923516201844767),(141,117659892260889),(142,1612416767623020614),(147,117658549944471),(148,12819243169),(151,105015843979419),(152,122610177753243),(153,1507487),(156,85837127659277656353087508),(168,102816485154860),(181,106114550341785),(186,1008911880453062808),(188,3837215526049129168904),(190,89464347790447414392070149),(192,123709890855069),(194,218255809880082),(197,62871559102898838361587865),(200,2398355981898612973593),(203,12752166952),(208,128105856704649),(234,4169256923774216019993),(240,106115691405456),(250,90673421170501635002310673),(258,33851730937318615227285520),(259,122105640140007374858846224),(260,828757450534666376),(264,22065294563944483340419097),(265,132504104607902),(268,106114751766686),(271,1153060605781155997),(275,1080969475564863656),(276,8855234388183685071007),(277,72544109330920246917562537),(278,1080969475564830879),(279,4612194954325560467464),(284,16980353052),(287,77380144830929271703077037),(293,1788098380413870109),(301,104465953972377),(311,117110136447129),(323,102815948316816),(345,9445746392767196111008),(357,4259943249667425820696730748161635562193109033),(360,1153060607123620028),(361,887266304753696788),(368,140754468683973),(369,68727664386089),(371,140200350539951),(377,1878070871991263261),(395,779209055721234495),(397,1788098380413870105),(401,119861063262405),(420,107602958140284583661076516),(424,222658218901580),(430,4612235508164025720868),(431,4021768550024430632964),(447,279806488991789448598548226052),(462,14647120165776485146642),(469,13135072689507143614500),(471,572019279445532717),(472,4685765761137155219481),(474,1153061708313092311),(476,4685909891719199416345),(493,124826092304153396034289690),(499,124826276785104381853261853),(513,32040076413534074370097180),(533,1441187618846269481),(535,945881095376780156388046528541),(548,139098488995884),(551,1148535565274251415),(560,309521885453427075529027502100),(566,13134568226420125245481),(567,1139543211977121940),(570,132507057733676),(577,4685981937218206736429),(583,89464679944432381115793433),(595,1603340298195673129),(600,1711436585461579853),(606,14361894937),(611,1153060608935428268),(617,1153061707440439382),(618,38386863053418397889306656),(626,1139514621721305151),(630,104466155479213),(634,17114292374),(641,118210453528729),(643,563017030879215652),(644,14429790361),(650,208915733127281),(659,1711506412973039738),(677,562995037357908004),(678,169882936098924),(685,1148548761964437694),(699,26105495556),(700,147891428212812),(701,26373931012),(703,26642366468),(704,26910801924),(705,220459195646028),(706,217706389553168),(707,3911115109376813318153),(709,139102516584605),(710,37782510914150816641482772),(711,3481897),(712,3449173),(713,213858098855952),(714,3547417),(715,1391648022005620768),(716,38388006895661207014055961),(717,3252489),(718,3350793),(720,3219725),(722,2398315445104255696916),(723,3350797),(724,14757800630218742456338),(725,3910916933401425723408),(726,15052948535398095282194),(728,37782843009601082367393808),(729,7261394825205866711036779169038352),(730,1724945735411712050),(731,122607426191521),(733,76776124606953677032751277),(735,3449113),(736,3514649),(737,208915598884977),(741,9334903784443024179349),(742,3416349),(744,3514653),(745,3547421),(746,85837127614242209835155473),(747,120960910532809),(750,3449129),(752,3547433),(753,3186987),(756,169881794805796),(757,3416365),(759,3481901),(760,3547437),(761,14648101949943415414809),(763,37782953730600123448311812),(765,2398342471100536193044),(769,3547445),(770,3383611),(773,3547451),(776,1148557009174143198),(777,4612176969066927505412),(782,154485746286624),(783,3547457),(786,3252549),(787,216061149134924),(789,71333744629234673265148061),(790,37783433354953237272592409),(791,3252569),(792,217710416576588),(793,1441187618107891729),(795,224307486343244),(798,3481969),(799,1783634368037486621),(800,218256615301124),(801,12953493677),(802,12079931429),(803,196266382737444),(804,1153060609002528941),(805,101165338206293),(806,120409476784285),(807,72845197015620544632070284),(808,6789194545579070529687),(810,17114292378),(813,3514721),(816,500914421643819637894367853433639535886352),(817,3449189),(818,3121509),(822,3449191),(823,869297544030847129),(830,77077913394053208400593041),(831,37783101318059661837344798),(834,9408924968811890999441),(835,85838345315541998721253396),(837,13577312598339336282157),(838,1603343596730556457),(839,10957874945921974403120),(840,111225344855152482161369129),(842,3416445),(843,1603340847951487017),(849,17833316239953692046000132),(851,7932996250492849832049),(852,13422633001),(860,16107503721),(874,1157564200911765600),(877,106115490029716),(883,1441214007528112173),(884,123706736386205),(885,3416373),(886,37783433377478385121165360),(887,208915598770235),(888,3449141),(889,1153060608667295957),(890,477431043624943620),(891,9408699769036628918428),(892,169328750534692),(893,3481957),(894,2924853),(895,169881795100708),(896,207182076741550084),(897,5760432126237656052821739773788176),(898,31434469602905265302405128),(899,12147957908),(900,3383655),(901,828759099802067089),(903,14295670937),(904,77380144799411771899379857),(905,1445724208050642973),(906,37783433305407044301864985),(909,169328750534676),(910,3121461),(911,37783433354950488090910740),(912,1441205211435089945),(913,169328347856937),(914,169328750534697),(915,169328347856941),(916,9335011871380078460972),(917,1387137825644060713),(918,117110606307485),(919,1860053724232826930),(921,1711436586065502237),(924,11806425149668885504025),(925,1507391),(927,3383679),(929,12550774941),(930,3121521),(931,2398315446753187594260),(932,4612172457769041264672),(934,195721458720809),(936,14362804376),(937,3911115109377417396240),(938,9445818456959310438560),(941,106115221594285),(944,85838345315523856779345932),(945,3416421),(946,508967234589556781),(947,106114751733918),(949,209464213545033),(950,106114617516182),(951,3837229041246661804052),(952,1044931332428603528),(954,1607853794636169308),(956,208915598639163),(957,208915733127213),(960,140754468634821),(961,633893310308972270357711093904),(964,106115422945430),(965,140754468429981),(969,12986944727088527310875),(970,1153060607123529885),(971,1391750839429734522),(973,1153060607928737949),(974,1153060607928795293),(975,156683964022804),(976,1153060607928787101),(978,14093884498192760496190),(979,1153061707440644286),(980,1148557008301646014),(982,9445872497394851397673),(983,12617998511),(984,855786745685713050),(986,139100369002653),(987,12617949353),(988,1139543209493790893),(989,106115490029737),(992,208915598639155),(994,553999933335052324),(996,11585127269531094761514),(998,554002134774226980),(999,139104396091610),(1000,123709756727494),(1002,1153060607593291957),(1004,4648863265240255807504),(1006,106115490078874),(1007,1387155418031357977),(1008,1139531116543770772),(1009,4612235516959917588528),(1010,14429913241),(1011,1387141124380270633),(1013,1603343593308004393),(1014,13134590733973237112868),(1015,14430027929),(1018,1153061707440554174),(1019,508935898306813972),(1020,13208400242012188237897),(1021,215507366297616),(1022,4612235516962535080004),(1024,209464213700644),(1025,4612172464367922995236),(1026,101166882300009),(1028,905319193217540233),(1029,1139532766214004890),(1030,218256145448999),(1031,139102986403949),(1033,16020111928430140967780360),(1034,10536566828),(1035,1711436584387567645),(1036,140199075192976),(1038,1387141124380196884),(1039,1085478023464296593),(1041,1441187619047579689),(1042,968375085693083784),(1043,14899929241),(1045,17114325136),(1046,140202833657942),(1048,4612172464367923011629),(1050,12953575568),(1051,15906611418),(1052,77380144830936419401334960),(1053,77378373745322217379725465),(1054,9445818464105129156753),(1056,17114300603),(1058,106115624067225),(1059,7416419872882147139732),(1060,12752068761),(1063,119990499832259561000443929),(1064,1153061707172241598),(1065,106115624018070),(1066,1148536114828918928),(1068,1860104852127826033),(1069,12953567385),(1071,986392784616775837),(1072,132503030833310),(1073,9445818456959444811977),(1074,77380661380305079072645321),(1077,36876591299175193877299220),(1078,1148550411231879358),(1079,1153061707440677054),(1081,1387155418434150425),(1083,9445881507354093740192),(1085,544759510679549847462653173900),(1086,1819512526661320747),(1087,1783461189653897241),(1089,1139541012483276844),(1090,1139543211641413805),(1091,1603338647653392420),(1097,1720444884227702843),(1098,238056615977008),(1101,195720317935657),(1103,1153060607123480620),(1104,8052388990893600416216885798010884),(1105,1387176308752285716),(1106,4685765761137155244052),(1107,29318849481639955775299604),(1108,3209940648153760006148),(1109,1441187617906696224),(1110,9445602263833815392416),(1111,408356786708674301568382375699105685045252),(1114,15033081881),(1115,1157565308945997849),(1116,76776124606957525323325597),(1118,16980123829),(1119,14093884494344469569567),(1120,3984965123422923554836),(1121,1603343596932366372),(1122,1720444884832100446),(1123,14361993241),(1124,9445818439364976771232),(1125,9445872482560236691616),(1126,1603338646847922181),(1129,118790096367881736153636900),(1132,1441205211435089949),(1134,1032479775865217114839263117316),(1135,1603350194404368425),(1136,139104127500461),(1137,1441214007528112169),(1139,93089465064843215211012112),(1140,17114341557),(1142,10920940892388331823109),(1145,9445818439364976746656),(1146,6936768500367501779093),(1148,15237582626913455136821),(1149,1441187617638129681),(1152,1603338647653130245),(1154,1441205211434975257),(1155,11806353092075116109849),(1157,1711436583582261277),(1158,17114194070),(1161,1603350193800323113),(1162,169882935853115),(1163,4612235519707891253289),(1164,14093884496544365551703),(1165,68727664943140),(1169,477429394827739140),(1170,12147957910),(1171,1387137825643929625),(1173,120960574914760),(1174,8892375602350102446216),(1175,386576056485756745253679241136164585996292),(1176,936859236700323909),(1178,1387137825643855877),(1179,176480005865580),(1181,10201342037),(1182,9887797121270665052173),(1183,1153060607593455816),(1184,7859141737248850182297),(1185,89464679944441726964629529),(1186,117659892261016),(1187,16108085439),(1188,13577312605488242098221),(1189,1607849945540132934),(1190,4648863265240054480912),(1191,139102919499924),(1193,1441214009675620369),(1194,2804112281281264459785),(1195,9445602261634053841053),(1197,11806425167262682259481),(1198,1860047126223577158),(1201,4685765761137155276832),(1203,2555863410805523906465913305767959),(1204,208915598811243),(1205,940872212958121492495670321182),(1207,1139531665762648237),(1209,14020912673427523141661),(1210,93089243672380336876158980),(1212,1788098380413829145),(1213,1441205211434917905),(1214,14611532742964030554209),(1215,208915598630941),(1216,208915598680155),(1222,69827377897508),(1223,208915598762029),(1225,1878069771069923369),(1226,1148550412104376535),(1227,7707625161601091245357957453815838),(1230,139104395993276),(1231,990909022989623332),(1232,14429888665),(1235,3099395317541934088196),(1237,14020912673431214268436),(1238,1711537191580508205),(1240,1603343596730621997),(1241,25502392427),(1242,1387137825039917075),(1243,117110136479901),(1245,1711437685778554909),(1246,231454446256164),(1247,196821105123366),(1248,195720653930532),(1249,195721459277860),(1250,1950091077801508884),(1251,15906537669),(1252,17114292408),(1253,208915598680141),(1254,77380144830929271703249072),(1255,12953542840),(1256,66497856833787026402918545),(1257,17114267823),(1259,1153061708447334591),(1260,1387141124380270612),(1261,99517144957015),(1262,140754603065531),(1263,116560581828705),(1264,229256563884124),(1265,1783634368037601377),(1268,195720653479981),(1269,1616862092798181435),(1271,195720318099492),(1272,16108085393),(1273,169882935984220),(1275,10920801290146000740360),(1276,999920078253678749),(1277,209465354068009),(1278,37783433336936091326423085),(1282,12617949224),(1283,12550774812),(1284,14020912673430140526612),(1285,1878069770264682516),(1286,141295700803680),(1287,140754468577468),(1288,2398315446753187569689),(1290,14832803997),(1291,69826572034089),(1292,16913399917),(1296,83568588398613),(1297,12617998399),(1298,4685981960857304039465),(1300,37782916796572980434305056),(1303,59377185079337),(1304,196266785415204),(1305,59377587757097),(1307,12549718044),(1309,103366240968852),(1310,139100367978536),(1315,1387137825308483604),(1317,117110606307481),(1318,12953551035),(1320,6247261952020593130820293993037828),(1321,309519165997558260570410696731),(1322,224853684854805),(1323,12953567401),(1324,120960574529689),(1325,131957301805101),(1327,139100369035433),(1328,1139540462862295213),(1329,1711436586065551445),(1330,16980353237),(1331,121504357056540),(1333,13422469145),(1335,1603343596998959140),(1337,1044950024864473233),(1338,1139527807270068245),(1339,1153060607123480733),(1340,139100906020908),(1341,12953518138),(1342,1153060609002840282),(1344,11611119674),(1345,1153060607123366045),(1346,1153060607526346952),(1347,11806425167262682292249),(1349,1148550412170936464),(1350,1153061708514386064),(1356,14020088513049399541764),(1360,15101305045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296178,get4 s2296178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1740ff81fb1479 0xb435d405d8042 0xd54054894e8167 0x1b143658a61098a) (w 0x1b2404881d5114a 0x50c07880bf00ba 0x8401c8413000a 0xa54177825280bb)) (q (w 0x842a182f1048a 0x38600280bf017a 0x1b2401b85e90485 0x14c1d1831501c2) (w 0x115403e849f0256 0x21437987550f06 0x11bc2b4838b133a 0xbc4209805d0dba))) (q (q (w 0x8401c801b017e 0x175a01bc00501e2 0x2ec075880b14ca 0x144c2a48429076e) (w 0x14941dc873f0da6 0xa5417c86cb0c2a 0xe400d800509ca 0x119a02ec6d70042)) (q (w 0x127c1d183150902 0x29943db86bb0a82 0x5fc17f86170ec6 0x1743db86bb03e6) (w 0x50c07880210072 0xaac2dd405d800a 0x150c178805d0d8a 0x227a02ec0210072)))) (q (q (q (w 0xbc436e857303aa 0x8401c80050a86 0x29942e583a680fb 0x1b2c01c8021017e) (w 0x140a18091114a 0x38601b805d0d92 0x1b2c0c48a230321 0x140a18091114a)) (q (w 0x38401b805d0d92 0x1f427080e10e52 0x1b2404888a50d96 0x140a1803700ba) (w 0xde01c80210a52 0x1d5202ec039013e 0x1b742378569020e 0xabc36586c50906))) (q (q (w 0x6c01c80210536 0x26741d786dc8037 0x1ad402e86c90036 0x14a41cf803714ce) (w 0x202a00dc0210072 0x9e42a480d70852 0x1c6c2fc86050e7e 0x1494118894f010a)) (q (w 0x1d0c08486cb06aa 0x9400d86c5062e 0xdc35a805d0d92 0x258a00dc0210072) (w 0xa6c36486cb0312 0x140a68021055a 0x162c01c405d8dae 0x1f601b86b50042))))) (q (q (q (q (w 0x217c21482bb09a9 0x15042b987cf13f2 0x6244b186cb14ee 0xbc402e807d0d92) (w 0xdc53386b50a86 0x842948039073e 0x6c36b8005029a 0x1445c86c4800b)) (q (w 0xdc35a8a670036 0xe7c294854305e2 0x90a002c0210072 0x61c121401b8136) (w 0x21aa010c57f013a 0x147453140378462 0x1761fd84b08073 0x1b04361886d0d7d))) (q (q (w 0x7c140407d8d8e 0x1ec4362401f8576 0xffc2e680f701ae 0x27e0048026813b) (w 0xb340268123018a 0x160c318860f0b36 0x3dc2e785910742 0x1b143d884b501ae)) (q (w 0xe404982750576 0x1f2026c3ff0a66 0x146c02681ff09da 0x16f41e587330a16) (w 0xefc04e861705fe 0xaec00f80930792 0x17c3ec404d800a 0x3dc07d807d823e)))) (q (q (q (w 0xbfc026869f0ba6 0xaec002809d0c2e 0x9d400f83ff0126 0x386049809c809b) (w 0x185c02681d305fd 0x7e15d801f01c2 0x14ca026c2930d69 0xe44cb80e18976)) (q (w 0x6460268a22820f 0x1b4a0d3ca0d09a5 0x1f620d5c6d70ab6 0x1a7c2e980f7023e) (w 0x6de0e983ff0126 0x1644062809f0741 0x16742e783cb0b7e 0x6e4032812301f6))) (q (q (w 0x1ccc29981070a16 0x9d400281b70072 0x7e40c883ff0126 0x19600f81f303a6) (w 0x7c03284b70e91 0x64200fc19107fe 0x38200fc01f0286 0x11443d406587f6)) (q (w 0x1ba402b83550832 0x12140cb404589b6 0xeb40d584cb09ce 0x7cc0598078813f) (w 0x1d1404f40b383ce 0x158c0ff8a190a5a 0xeb43d38197034e 0x27e2268529000a)))))) (q (q (q (q (q (w 0x1554437843f0089 0x113450686dd0aae 0x147c04f88c6808b 0x7c15d88b50d96) (w 0x97405f80bc803f 0x1b9204fc557087e 0x7e00f80e1800a 0x1743a9896b0c65)) (q (w 0x10fc545410792d2 0x6462b185570aaa 0x65e37484190e21 0x14040dbc4c30d89) (w 0x1d4a0dcc1e703e6 0x1b220e3c35506ae 0x13742aa41c9803e 0x78e22681a6839f))) (q (q (w 0x1ad40c886e90d09 0x94e2b1855509b6 0xaec00283bf03c5 0x9ee34c896a83c7) (w 0x21cc2fd884f0de2 0x142c287d90a3e 0x17cc36242c1812e 0xb3437582870c1a)) (q (w 0xbfc2fd86170d96 0x115c09b82c10406 0xd5c04b80050832 0x1b2c10185fa850f) (w 0x3b40a186550582 0x72404b82870d6a 0xa1e1ab835303c6 0x3b408280ff08ad)))) (q (q (q (w 0xafc36582810caa 0x7340298055050e 0xaec1a9838309ba 0x41a082c1e309c2) (w 0x1832083c6190d32 0x21cc1668479101a 0x1408386f10cda 0xcfc3b84287804a)) (q (w 0x5cc15c8457067a 0xa0432a80e907be 0xca414382bf0d96 0x1f440e6805300aa) (w 0x2fc1aa84dd07a6 0x7c29482bb05e2 0x64c26584e10392 0x78c1e586cf020a))) (q (q (w 0x282c30b41058876 0x6ac08286d28393 0x1cea082c2bb089a 0xbc400f80bf04e6) (w 0x41a00fc3bf020a 0x1b2a082c6990072 0x147c01b410789ea 0xe2410e823e806f)) (q (w 0x7e00f88b4839b 0x78e09e814b1299 0x7e002801f0dc9 0x1b6210ec3f501ed) (w 0x66a11fc6b70832 0x29f2139c48b02fe 0x1e72143c55d10de 0x1ea436b42b98abe))))) (q (q (q (q (w 0xf2437182c18da6 0x13a200fc01f0576 0x2f412e42c38cf6 0xd52166c43f058b) (w 0x283c1aa41098212 0x14e2177c53d10a2 0x7a17dc4bf0846 0x103c3e7401f877e)) (q (w 0xbf62ae853d0a76 0xb0218bc29b1081 0x131429c42c18792 0x382199c417065b) (w 0x24c07b401f803e 0x7ec506433b8286 0x65c0c0433d8d8a 0x149a0c0c6e90e22))) (q (q (w 0xbdc30b81978d2a 0x1b2a19fc6dd03fe 0x1b5c38a851f1082 0x13840224357803e) (w 0xcfe00f833e808b 0x6e617b81b906a9 0x127c1f2806b0a01 0x185c34a852d0a5e)) (q (w 0xe4421c85510372 0xbac41586e90302 0x147c502804505da 0x147c19f85630d96) (w 0x141ab88410d96 0x11635a8a05003e 0x1b8a035c43b13ad 0x158c0c04045808a)))) (q (q (q (w 0x7ec25987e28373 0x10ec42a81b90dba 0x274c4ed86b50da6 0x1b1405f86bb04c2) (w 0x147c38a86d70552 0x7c35a82930d96 0x28344318a6a8373 0x14bc25983e50dba)) (q (w 0x208c30b86950a5a 0x1b5c00286d30876 0xefc00f851f0e2a 0x1b2c15486c50372) (w 0x11437186b50526 0x6e6242868c808b 0x158c1c5843b08b9 0x7c17c8137118e))) (q (q (w 0xcfe2b188648527 0xf9436582e504a5 0x185c3758a0b10e6 0x29ac36480970526) (w 0x1bc44398a8084a7 0x4f40f886c5020a 0x7c17c82f70dce 0x23740c380c8820b)) (q (w 0x1f7c439805d0d96 0x41430b86eb0d2a 0x1b2435a86dd012e 0x11645a804504a6) (w 0x1b8a02ec02d068d 0x1e6c35a4045808a 0x1b2445a80450abe 0x10e40b387108193))))))) (q (q (q (q (q (q (w 0xbec1aa82871056 0x41602286dd0836 0x4dc463841b10ed 0x7c36281fb05ea) (w 0x1b2c43986f10c32 0xae43d082af020a 0x22d435a80c9008a 0xa6c17282ee8193)) (q (w 0x11445b80c8820b 0x32638982f8808b 0x94e07d83670a61 0x7b406e84a5038d) (w 0xbd409c833b0a62 0x19ac30f85d30d2a 0xca435d811d0ce2 0xdbc41c83450922))) (q (q (w 0x24c0a1801f06a6 0x1b120e3c51f07fe 0x19ac3b181c51226 0x476282847b023a) (w 0xa1e27889c71259 0x94440f86bb023a 0xd543e883b70652 0x4a40368069038e)) (q (w 0xf2c22e84550d9e 0x132c02c83910d96 0x1e9c4ca8a8d05ca 0x10ec3718045073e) (w 0x71415a8248823b 0x1a41db8251050e 0x1174367812900da 0x2a3417283910796)))) (q (q (q (w 0xe7c17887a7132a 0x1b2421d804501e2 0x1fd208ec11d004a 0x47446341c585ca) (w 0x13cc22a411d8dba 0x101c21c85390aa6 0x47636e811d14fa 0x6420e3c47b0cf9)) (q (w 0xb9426941919056 0x32428f86cb077e 0x3260a1801f0dc6 0xefc160806b0da5) (w 0x11408e80c909c2 0x155c13f812e80d7 0x14e43e7844107c6 0x1ac45a40c98a7a))) (q (q (w 0x4762b188b480d7 0x12cc36482e50139 0x242c2998a0b0d96 0x1a542af86e307fe) (w 0xbe430b811d0dba 0x22d4049801f0286 0xbe200fc04500d6 0x12ac3a440458392)) (q (w 0x7e00f80e080d7 0x15fa049c44301cd 0xc54235409d831a 0x476044857e81cf) (w 0xbc368418d847a 0xd6c201402f803e 0x14b44b484eb0a3a 0x185c30d86950c7a))))) (q (q (q (q (w 0x239a0e4c74905fe 0x181430f8603022e 0x1a4c34f81f903d6 0x8c428f852d0c5a) (w 0x636320818c8493 0x946318851d12f9 0xcf413fc4cb0ec9 0xeb43d381a70356)) (q (w 0xb9436b86c50a86 0xcac4ae865e834f 0xacc367847f13de 0x132c26d81c50dd2) (w 0xcf40fd85550dba 0xb9436b86c50a86 0x6ec0eb887e838b 0x187c2f882ff05ee))) (q (q (w 0x12dc4d689790d3e 0x78c17b42878312 0x17bc30c81bb05fe 0x71414385ff0de2) (w 0x1b442a181a70da6 0x1b240c484b7003e 0x1b8c13a86c5005e 0x147c2a686f8834f)) (q (w 0x12dc0d381c58d96 0x1b8c01786c90312 0x198c1d541a78d8a 0x26b41218699010a) (w 0x62425b801f0da2 0x214004881283c7 0x18941e683a50642 0x48c2358631062a)))) (q (q (q (w 0x1f64286851d07ee 0x263c29981f903d6 0x1a6448282f90a5a 0x17fc37886fb0c32) (w 0x69c0a6824903c6 0x12dc00f86d10a86 0x1b8c01786c90312 0x1b42017c6bb0d8a)) (q (w 0xbe017801f142a 0x1f3c02984390301 0x1b72029c55f0322 0x17fc37d80531382) (w 0x41424f86cb0df2 0x7c368855f0de6 0xc5402e40538312 0x15c4f7846b0d9e))) (q (q (w 0x13cc27884410662 0x15742aa855709b6 0x2cc367405d8f9e 0x202c08180ff13de) (w 0xbf41da844109e6 0x10842ae85390f9e 0xcc407383468167 0x24fc248802d071e)) (q (w 0x2cc17a40e78aba 0x17415d882b01ce 0x157429c87cf0126 0x1bec30c8a870dba) (w 0x1b2c37c85ff0de2 0x5340c48421062e 0x1ed436480530dae 0x1b72029c01f0da2)))))) (q (q (q (q (q (w 0x127c25785390aba 0x1b14017842100a6 0xbe00f86bb0da2 0x14e0c48a3113d1) (w 0xad202ecaa1067d 0x24e3db82611392 0x1b44416805d065d 0xdac41c405d875a)) (q (w 0x78a059c851084e 0x124405984b713e6 0xbfc0f383cd0d9e 0x282c02286170576) (w 0xbc404986c90122 0x1b5c1fc81430d8a 0x1b8c00f86dd00ba 0x1d40b940b38d6a))) (q (q (w 0x11541db84590176 0xf941fc86d70876 0xbfc30b86950a66 0x2fc05981fb0966) (w 0x1ad40a186c505e2 0x1c7438d40b38dc6 0x1a7450440e78ef2 0x1a1c2e785d10de2)) (q (w 0x7ac07387d9023e 0x11430b82ff03f2 0x24c36480911416 0x150c1788a0d07f2) (w 0x1b8c35a81430d8a 0x2444d540b38166 0x1bac34a80930d92 0x7ec25982ff0c2e)))) (q (q (q (w 0x1b1417886e30166 0x322049c6b50286 0x137430840b394ca 0x1aec13089d30876) (w 0x175c26e83b48193 0x1b441e686cf14ca 0x1b5c13089d3003e 0x1b4404980b30192)) (q (w 0x32601786bb003e 0x32407fc1d50d91 0x1ad436280b30dba 0x1aec049801f0da2) (w 0xce41d940b3805e 0xf342a7822b0d9e 0x9844e983a304aa 0x1b4417887b70a6a))) (q (q (w 0x15742af86d7003e 0x2cc2ae86dd01fe 0x1ad436286bb0126 0x71c4cf4093805e) (w 0xe8c192818906e2 0x10e419140b38322 0x2a8422a83a30166 0x1b440c882230722)) (q (w 0x63431f40b3803e 0x185c0c386eb0d2a 0x32625982ff1422 0x1b5c05986dd03f6) (w 0x2fc4a286c90786 0x1ad40a186c50d76 0x1b8c04986d3005e 0x283419e80c88167))))) (q (q (q (q (w 0x2cc4a286c90786 0x1aec2a180bf0dc6 0xbc35a81430d8a 0x1952059c0930da6) (w 0x299429c87cf07c2 0x42c37b82b10aae 0x3240ea86dc8193 0x1b44178811b0d92)) (q (w 0x32635a86c5003e 0x157436e811b01fd 0x1ad404980b30192 0xbe01786bb0d8a) (w 0x82400b861d0189 0x95409980ad0576 0x1ad4042814304b2 0x1edc13082a9049a))) (q (q (w 0x25437589748127 0x81448285fb0c2e 0x13840da8a8d00b2 0x7c02e86d7029a) (w 0xafc15e80930d92 0xbc35d87430d96 0x1ec04a85f68167 0x1c6c3bc852d0936)) (q (w 0x1bac34a827704f2 0xbe430a86170c0a 0x17436b814d0166 0x1b2c118851f003e) (w 0x1aec04986c90e86 0xf0c36b40b3805e 0x81402c81910193 0x138401781b50bf6)))) (q (q (q (w 0x43a07fc2bf057a 0x10fc021810381de 0x64420a86e910de 0x3242aa84db0aae) (w 0x7c36880ff010a 0x2cc36980930d92 0x1ad43a186cb0576 0x155a07fc02f0d76)) (q (w 0x2543094105859a 0x14b424d807b07ae 0x9dc13c871b0ef2 0x185c30286eb0d2a) (w 0x8c428f82f90c2a 0x10e441e835480f7 0x6440b387110aa2 0x1ea082c415020a))) (q (q (w 0x41436b814d01fe 0x1ad43a186cb0166 0x1b2400f86d1017e 0x2ce01786bb0126) (w 0xe240e681a100f1 0x2a342208355008e 0xfe402282bb0aae 0xbc402e86d702ea)) (q (w 0x322023c0f1042e 0x24402386d3013e 0x24c36480b30286 0x2fc00f802f0d76) (w 0x27c36b405d8576 0x17602e86e2813f 0x1b2c1fc82e5013d 0x244023807b008a)))))))) (q (q (q (q (q (q (q (w 0x24c36480b30286 0x2fc00f802f0d76 0x9ea023c6e300ba 0x17ec37883f707d2) (w 0x40a02ec71b01ce 0x107c02489f102ee 0xafc02e808506aa 0x111436b87430d96)) (q (w 0x15542ab87a70882 0x24c36482f1017e 0x7c36882bb0dba 0x174c343405d8dc6) (w 0x1f64299811f0d3e 0xbfc22881f109c6 0x39c30b865912a6 0x10a436b83f91416))) (q (q (w 0xaec2a185570f4e 0x1b2402e86b50122 0x17637186dd0126 0x14b433f8399006d) (w 0x1c6c2fd86f10d32 0x1c0204fc51f004a 0x1b7450c81c90406 0x3c42aa86e30996)) (q (w 0x25404480c9089a 0x1b2c15e82bf013e 0x24c364801f0e86 0x17436986e30dba) (w 0x113c08340b38576 0x3407140c98d96 0x38e2c186f50b92 0x2432064c0bf0191)))) (q (q (q (w 0xafc04f40ff889e 0x2cc35a80910192 0x1b8c36e80930d92 0x170a02ec05d0da6) (w 0x147c38d86f10d32 0x2ce04a811c813f 0x1b7404986c9013e 0x1b2c15e887f0dc6)) (q (w 0x1740a186b50e86 0x2441fc804480bb 0x10ec35a86d7008b 0x3fc0e740c98e86) (w 0x1b2c17285570192 0x24c36480bf00f6 0x1aec023805d0dc6 0x294c29640c9805e))) (q (q (w 0x186434c827905ee 0x39c2fc86f10c0a 0x3fe118851f0e36 0x10fc1aa80490205) (w 0xbda081c86f0aae 0x1814378861514a2 0x41607f80950c12 0x43c021882b0205)) (q (w 0x214082827901ae 0x1b2c28f823101fe 0x1ad436b84150e86 0x50c09e814b029a) (w 0x1b7402e80c9026e 0x1b8c04986c9008e 0x7c36886bb005e 0x1765328538808f))))) (q (q (q (q (w 0x10e4437812f1015 0xa64541833306aa 0xcb41aa40c98216 0x40e2ab844114ca) (w 0x40c082c3c30da5 0x11c06486d70576 0x229c017801f0da2 0x24436580c90dae)) (q (w 0x42c36486b50532 0xbc0238a5f1506 0x11e00f86d10d76 0x27e3a1809f0d95) (w 0x180c17f820312e9 0xafc293869f0c3e 0x1d0c365851f057a 0x1b2435a809f012a))) (q (q (w 0x10204fc6e30126 0x167c07b80f50802 0x1c3ec8577023e 0x3140f882030466) (w 0x174c17f8243047a 0x24430f86030b2a 0x3d40018040800f 0x7c410187d9023e)) (q (w 0x32419b84ea8193 0x18042d385d1079e 0x18bc409823d0c6e 0x14cc31f850d0802) (w 0x24400f8a190b86 0x1a7c4bf89690d02 0x6d413a86e3000e 0xeb422680930d92)))) (q (q (q (w 0x10041f8827a8193 0xafc07385fb0de2 0x2b406441038e36 0x10ec0d583b70996) (w 0x113415d8543075a 0x27c04881030d96 0x2b637180930d92 0x3260f882030fb1)) (q (w 0x187c003896705fd 0x38a003c0910206 0x185c2e68a0b0802 0x2c406482ff1422) (w 0x2be0488103015e 0x1b8c058c50d0a4d 0x18dc2ce802681c7 0x3dc1e283650006))) (q (q (w 0x8f430085d101ea 0x47c07180911026 0x24408182030192 0x1a7c4b4897f015e) (w 0xe37181b5000e 0x100406282330b0d 0x1bac50585bf047a 0xbfc50886170c32)) (q (w 0x25a44bf80af0006 0x2b436980070d3e 0x158c506809f0122 0x1b240da8543089a) (w 0xbc35d80470126 0x1fc1ce40038dc6 0x18c06289e3006e 0xfa410285c10d32)))))) (q (q (q (q (q (w 0x39c2fd86010de2 0x9400f81b50e36 0xbc35d80930d92 0xbc42ba84e10dae) (w 0xaf4371851f008e 0x1cba003c3ad057e 0x9f2013c5810b52 0x9c1a787930002)) (q (w 0x196c17f820500ce 0x1a7c34e86050c3e 0x9400f81b50d26 0x22404a823109c2) (w 0x1c04a80891532 0x1b5c04986c9075a 0xafc15e86e30a3e 0x15d435a87430d96))) (q (q (w 0x1aec02382f10006 0xc36b8105005e 0x17c08f89748003 0x90c3b08687001a) (w 0x74c04886030ba6 0x1d8403e8686800f 0x1f0411e86010ba2 0xbfc0e980070d3e)) (q (w 0xfe450580e70c2e 0xc36b80010122 0x1aec04986c90a86 0x1c6a000c6e3005e) (w 0x2cc371851f0f2e 0x158c36582bd10fe 0x53435a86d70e86 0x24c36480010286)))) (q (q (q (w 0x601786bb008e 0xe37180b10479 0x1a540018091140d 0xbe436586170dd6) (w 0x1aec04986c900f6 0x158c00086e3005e 0x30407f4003808e 0x4f435a87430d96)) (q (w 0x113450680030286 0x11c04986c90a86 0x4371802f0d76 0x1d0c02286b48007) (w 0x1b5c0a6807b0d96 0x24c36480010006 0x635d802f0dc6 0xba001c4411015))) (q (q (w 0x1e00086bb14be 0xe9a006c2991081 0xc2fd81e711ea 0x299c157854111c2) (w 0xe36885290d6a 0xc07880bf0151 0x534364800d0d96 0x1b441d3801f0dae)) (q (w 0x1b44532855f003e 0x7c3688a75003e 0x41436b40038d92 0x42af80070006) (w 0x67a000c02f008e 0x97c12a40038306 0x185c3b1846a800f 0x360bf84b7120e))))) (q (q (q (q (w 0x244a013c4b708c9 0x7dc139402f891a 0x1161a984c8806f 0x11e0d681e90375) (w 0x174c2f881f50e06 0x12dc28f85310d3e 0x29ba02fc14507f2 0x1bfc45140638cc6)) (q (w 0x7642a340679236 0x20a03dc2c704ee 0x4358407d846a 0x20e0a482fe80ff) (w 0x1522049c2310e4d 0x27e16482790242 0x14ca054c6250c75 0x252c44d40ad8966))) (q (q (w 0x141a057c0250902 0xd8423340b18f9a 0x226a059c4b9037e 0xbcc35240c18dfa) (w 0x12dc3ba40c98f4a 0x3d641a831081c7 0x3fe05b82d910a5 0x1f2406c80db0d45)) (q (w 0x1d32081c52504f2 0xfe405640e381c6 0x43e01288f8820f 0x4c208dc373064d) (w 0xe4318411d87c2 0x18201cc98f00ca 0x67c030c11903b6 0x178430f82f70336)))) (q (q (q (w 0x9a4385881880cb 0x48641582548233 0x4be1348119042a 0x1c1a098c2c9085d) (w 0xc54233413d8142 0x5fc02f414b893e 0xc3416c876680bf 0x7dc0be41758626)) (q (w 0x14741f4852a82ef 0x6062ae853882fb 0x18c20c3c23104f9 0x7fc041409d813a) (w 0xaf42d88778831b 0xfcc3bc4191857e 0x19bc3d7816a8343 0x18c34c41a7854a))) (q (q (w 0x6ae147853c80c7 0x26c20e3c1e509bd 0x19942e141c98ec6 0x1d9c180825a839f) (w 0x75604a893483a7 0x7661b883750745 0x9c4182825b0ecd 0x78e13388c883b7)) (q (w 0x78c18582d702d5 0x5ac328876c83d3 0x4ec17c41eb84e2 0xaac52541f1857e) (w 0x7a40ac821283f3 0x7a60bf87ec82b3 0x27f20fdc9930bb5 0x2dc01a420387fe))))))) (q (q (q (q (q (q (w 0xc840548380806b 0x9ac3ad40a986b2 0x82627b862a840b 0x2c210ac8031181) (w 0x85e255848b0306 0x1b2a070c0e10d99 0x1574070422b94ee 0x8f62b686d6846b)) (q (w 0x1b5a0b4c1690dad 0x157c36b42498ace 0x96e2b486d684b3 0x1b5a135c4130dad) (w 0x59c36b42718ade 0x58e0b186d682cf 0x1b5a139c4150dad 0x105c36b42758ac6))) (q (q (w 0xa1e20886d684f7 0x1b5a149c3870dad 0x10e436b42998876 0xac621f86d68553) (w 0x1b5a159c43d0dad 0xe2c36b42b988a6 0xb1e1c686d68583 0x1b5a166c3910dad)) (q (w 0x101436b416f82de 0xbce20386d685df 0x1b5a17dc4090dad 0x57436b42fd886e) (w 0x56e0ad86d682bb 0x1b5a0abc1570dad 0x5b436b417182e2 0xc1622f86d682db)))) (q (q (q (w 0x1b5a18bc4550dad 0x116c36b432788b2 0xcce22b86d6865b 0x109219bc45d0dad) (w 0x11342b84339889a 0x8d62b582348677 0x5620bac26502e9 0x147c48b415984ce)) (q (w 0x27e292809e867b 0xd5203dc52500f5 0xc1219fc27b05e6 0x9ac29e434782de) (w 0xd4e41a830a869f 0x23cc0ae81710426 0xd66160850486af 0x1d61938075062d))) (q (q (w 0xc5a1adc2ef06a9 0xc5a1b0c293050e 0x16dc18b436386b6 0xb601681a286cf) (w 0x95409988350ece 0x255c456426184c2 0x5660ac81e286d7 0xc120f1c0550451)) (q (w 0x288436842298526 0xc84312863086e3 0x36c04380f686e7 0x294136824c8703) (w 0xd60288034849b 0xafc45780df04f1 0x240d6895500b6 0x6ec0df846d0166))))) (q (q (q (q (w 0x163c2f786fb0006 0x8c42fc85ff0c0a 0x260c187cd0e4a 0x1c7a02dc49106b1) (w 0x211410940df8a3e 0xe0e17e831686b3 0xe1e0ae817100ad 0x1bd21c4c8610a01)) (q (w 0x40a06dc0db01ba 0x5c40ba438b8c0a 0xa840ac438d906a 0x119c05484ee8543) (w 0x14e2054c63d0df6 0x234010438f84d6 0x4c00882428043 0x23612d85388027))) (q (q (w 0x14ca1c8c2c71261 0xb041824399896e 0x12dc0c480b08737 0xeae138838c873b) (w 0x8841d582710615 0x1d9c18543ab84ca 0x8f40ba838d02ba 0x5bc188438d84ca)) (q (w 0x83c0b543af84e2 0x52e0a58538841f 0xed60b682c7066d 0xe21dcc82b0aad) (w 0x15a010c6950042 0x3d201cc16d02b6 0x9a40d181eb0052 0x56e13886dc81eb)))) (q (q (q (w 0x68c01488351091 0x7aa0b6c26903b6 0x74c07a41db841e 0x5b40ed817504d2) (w 0x5b623f888681eb 0xcca0bac16f01a9 0x8c43fb41d38896 0x7ae166849283b7)) (q (w 0x83e08c82231031 0x118a0d4c4930351 0x11f4255851f039e 0x88e28486d2839f) (w 0x24920f5c2c703d5 0x4bc3724333816e 0x1aec07a86cd000a 0x6a627081a8825f))) (q (q (w 0x1b9413488190052 0xf3607a86cd000a 0x9bc04281db0d91 0x1cc36583cd108e) (w 0x1b1436881a31392 0x1b9440c802904d2 0x1ce07a86cd000a 0x1437282691391)) (q (w 0x962137c0f50d9a 0x73c37187810776 0x46403b8345062a 0x206401482690352) (w 0x1cc1cf80050dca 0x3d4366826f0d96 0x1aec11183ad0662 0xde41614029825e)))))) (q (q (q (q (q (w 0x1410786e480e7 0xa436e80f50d9a 0x437240298d76 0x1b3401486b1000a) (w 0x1aec132813280ef 0x46635d80770ece 0x1322096c12d07c5 0x1b440e3850103b2)) (q (w 0x146423d84930406 0x1b1436786e30dca 0x1eec181829f0d6a 0x1c0198071040a) (w 0x22f40d288e904c2 0x46401482650346 0xc8a019c0770d76 0xb0402d8343008a))) (q (q (w 0xada038c2710922 0x924188830b02d2 0x263437282db1392 0xf1436780710dba) (w 0x6d429482650786 0xeb419886c90312 0x201423240718d62 0x4be364818904ca)) (q (w 0x2241ea8a550b59 0x180c34c89d90a62 0x197c33386630e5e 0x1b2c118851f025e) (w 0x1ac425b8071139e 0x1b241cf802504ca 0xb6c44986e480e3 0x12742d5412f8576)))) (q (q (q (w 0x27c13b807b0a8e 0x1de434986050e7e 0x8c43728519004a 0xa1c1ad409f8d96) (w 0xb3c15d809e8267 0xf9441a82db00b2 0x27e02c809e8347 0x59419d82090349)) (q (w 0xfe435a82a306d6 0x1b142948265013e 0x4bc0cb86a4813f 0x1b2c29482710dba) (w 0xb6c3728519059e 0xc140f58a72832f 0x68c04f8171032e 0xaec41a82db059e))) (q (q (w 0x464014807114ae 0x1b2435d807704ca 0x5944e840718066 0x1ad204fc2a50842) (w 0x9e406b809f124e 0x1d8c4f486c50462 0x1aac35286030c16 0xaec37186dd025e)) (q (w 0xb6c3728525106a 0x27e36482cf0d96 0x90400a838b0bf1 0x244118818908fe) (w 0x1b3c35a82a50d8a 0x8d440f821f0216 0x16437286cb013e 0xaec41a82db059e))))) (q (q (q (q (w 0x295c37186c904ca 0x1dc01486b100e2 0x27200ac0330d76 0xe541cb84a5096a) (w 0xc6423087fd0ede 0x1c628f86cf08f6 0x1ad204ec1890edd 0xfcc1ff83ab0546)) (q (w 0x1b1444286e300e2 0x11ec2498319013a 0x994016409f8d9e 0xf94038402d906a) (w 0x1b8c01681a5013e 0xb3c365823104ca 0xa943dc402d8d92 0x11fc18c809d0d8a))) (q (q (w 0x20d4132881f0d9e 0x1c616786cb0462 0x1b1415283c90719 0x1c436e86c903b6) (w 0x295c16786cb005a 0x1b2400a86d106e2 0xa435886bb0066 0xe8a00ac0770232)) (q (w 0x133437640298816 0x4c1af402d8a36 0x8ec23484650466 0xce11e834e8027) (w 0x4a02dc27100b5 0x202441240718ec6 0x27e08d834c80ef 0x18c203bc16b00ed)))) (q (q (q (w 0xe9208cc51b0a3a 0x1a3c247411b814a 0x5c606d8278825f 0x53e09f814f0ff5) (w 0x34a0cbc295069d 0xa9436241a38122 0x6a60e686c4834b 0x71e1fc81490e91)) (q (w 0x1b12020c5790081 0x1d41dc41cd8516 0x86c36241cf85de 0x76e4d9875283b3) (w 0x1b120f5c3f30a55 0xe419b42039196 0xb0413a8316840b 0xd5413d823e8413))) (q (q (w 0x87e2da88c4841f 0xbdc30187e70fb1 0x187c17f813f12f6 0x245437c422383e6) (w 0x146425b85308467 0x8fe16083468477 0x98611f83dd066d 0xc3a132c2fb041d)) (q (w 0x81210dc21b0516 0x6c40c342058582 0x9a614383548363 0x9be13a82990ab1) (w 0x27213bc83d0d89 0x13cc2a9409d8462 0x12fc1aa82a904b6 0x12fc1aa82a9062e))))))))) (q (q (q (q (q (q (q (q (w 0x23619f825b011a 0x14e213cc2fd064d 0x12bc348427b867e 0xa960fb89488517) (w 0x81a155c2ab0d89 0xa3c141404f809e 0xb0e14e8a4a840f 0x26fa0e0c1c10d89)) (q (w 0x190c362430393d6 0xa7614e86c48633 0x1b1214bc2970d89 0xa4436242a38546) (w 0xd1e26086c48523 0xad215bc1b5056d 0x72c36242b5836a 0x70e0e186c48397))) (q (q (w 0x1b121a6c4c50d89 0xabc36240498092 0xd6e0da84c8855f 0x1b12105c20b0d89) (w 0x10c362420d841a 0xd7e43086c48087 0x1b121b5c66f0d89 0x864362438b910a)) (q (w 0xe364db86c48433 0x1b12113c1b5044d 0x238436241098212 0x1160da80448757) (w 0x1b120d3c1a70d89 0x6d40f143ad915a 0xf3632486c483c7 0x1b121e7c96f0d89)))) (q (q (q (w 0x6d426343898712 0x86e10d86c4836b 0x1b12161c2c30d89 0x7fc03541f983f2) (w 0xf4624387f880d7 0xd2a1eac36106a9 0x1e21a5c06d0662 0x28cc3654079813e)) (q (w 0x2d21ebc49f013f 0x15fc12840b58122 0xf6649788d884a3 0x6860d0871d0e49) (w 0x1e7a1f0c0170005 0x47c06286870332 0xbf419140c58246 0x666155834e8247))) (q (q (w 0x1fec01e81af0c4d 0x6fc0dd82bf057a 0x187c2f882f503ea 0x12ac03185c2807b) (w 0x8c375807080c7 0x7fc4ad87050c2e 0x60c245814d003e 0xb5c105830a80e3)) (q (w 0x99c0d2820302d6 0x14a4179820e8417 0xaf60b7836a841f 0xe3a15fc259071d) (w 0xe1c10d434f847a 0x734142421b84e2 0xfbe10c830e87db 0x6ca1fdc7250d95))))) (q (q (q (q (w 0x164c04383eb0272 0x188c4d383730bc6 0x7d419081dd093a 0x119c01b82a50376) (w 0x12bc34588ed0166 0x173400f817f0916 0x177430b87630bd6 0x20c30d863d0c32)) (q (w 0xe3435a403783ee 0x5a60b486b48367 0x8520eec1490b49 0x19a10ac3ff0136) (w 0x1ad2033c47d0956 0xbcc13c427384e6 0xa8e15186b484f3 0x1ad2051c0a30d69))) (q (q (w 0x28dc365437394b2 0x58e0b186b4871b 0xeba09ec13d0d69 0x1e041a143eb8426) (w 0xff647486e48687 0x1ad2201c72d0d69 0x1436640a7814e 0x101e2cb872a880b)) (q (w 0x24da132c0f104c9 0x101e20382ff0a1a 0x20ea010c6eb0041 0x96c13d440982de) (w 0x8a213dc355097e 0x3821b3c29306ce 0x1e5406840e1811a 0x9ec17980e10faa)))) (q (q (q (w 0x8fc54240d184b6 0x96c13d82f301a2 0xef436840d181c2 0x8fc13c86d30d9e) (w 0xbcc07080d102de 0x382208c25b04f6 0x96c13d82f30356 0xe4c1c186d28357)) (q (w 0x21cc2fc82c1021e 0x1f5436481ab0d96 0x9ec12d82f301c2 0x104435880d10da2) (w 0x1b3a046c08d0dca 0x17fc37d808d02da 0x6240d586cb10e6 0x104435886c90da2))) (q (q (w 0x3841c587d501a2 0x23612d827b05e6 0x1ac2068c2fd104d 0xef436980d10796) (w 0x101450640d18d9e 0xe9a0b6c4e104e2 0x73c36841ab85de 0x1b94154816d01a2)) (q (w 0xed41dc41cf880a 0x1014372816d0552 0x1b44177820884b7 0x73c12d86b1003e) (w 0x101437286cd0552 0xcc41918344839f 0xc4358801f0da2 0xd12018c1930d9a)))))) (q (q (q (q (q (w 0x1ad4198809105a6 0xd2c0b3806d08f6 0xe6c18b82990062 0x1014372816d0582) (w 0x12f2018c6b10306 0xc436786b10532 0x1014372807f039e 0x5b41ea40318d9a)) (q (w 0x7c36881cf0062 0x1b4413486cd0d62 0x73c36686b1003e 0x83414383668063) (w 0x12dc1c985010da2 0x1b2c519854b093e 0x5b404686e313ba 0x73c1aa82930da6))) (q (q (w 0x101437280150306 0xac41b7818a80db 0x136c01c82050452 0x1014372816d00da) (w 0x73c1aa82930062 0x2dc12e406d8662 0x14140d4835f1056 0xcac057849f096e)) (q (w 0x27741eb84fa80ff 0x1b3c24b807f0996 0x234371816d00da 0xd5414986d30062) (w 0x1b9400a8193039e 0x4a4137406d880a 0xe41ba84db0a02 0xd541498337062e)))) (q (q (q (w 0x73c018806d0532 0x1b60b684050dca 0x1ad203fc4a70de9 0x99435a40af881a) (w 0x6a620786b48253 0x282a0e7c56b0541 0x712102c09b07fe 0x19142cc86b50c9a)) (q (w 0x68c36441c58d92 0x82612f82568347 0x83612f827106ad 0x1ad2114c48b0d5d) (w 0x98c3254115822a 0x96e38380a50da2 0xef41d083910d9d 0x1b4c19880c70726))) (q (q (w 0x21413187e5124a 0x1a642c880a50da2 0x1b9448582630242 0x29436883ff080a) (w 0x1b2c38380a10d6a 0x8dc22486e302a2 0x27da063c31904b6 0x486366802303f6)) (q (w 0x26cc4bd819105f1 0x1c9437886990c32 0x64612c81d282a3 0x10220e9c091148d) (w 0x1b920fdc22104e2 0x9d437242378532 0x99617286e484b7 0x25fc4d989cb0081))))) (q (q (q (q (w 0x2e005837e8083 0x1b92137c2970d69 0x5bc130427585ce 0x8fa130c16d0582) (w 0xa4c4e6423f82da 0xee01d80da84f7 0xa1e1188a650f59 0xee07b803b01f5)) (q (w 0xf3a07dc2590dc9 0x29e41aa8293883a 0xa661d886ca852f 0x4150c0710db9) (w 0xb4e11a80050dca 0xb4c15f82990dc9 0x107435885390d6a 0x42414b8355069a))) (q (q (w 0x250c47680a88213 0x163c0ff895b0916 0x28bc000429791f6 0x8c424f80050dca) (w 0xa8412c42998d62 0xa643658a790a7a 0x4084840b068e 0xa6635880050dca)) (q (w 0xa640c082a1057d 0x102c00286e50002 0x2fc084c6b10212 0xeda0c0c01f0da2) (w 0x1b9205dc0bb0566 0x31400042998552 0x16f40a680050dca 0x2d430b8721120a)))) (q (q (q (w 0x1c8447d81ed0fb2 0x405a8617120a 0x94a05ac0050dca 0xbc401840c58802) (w 0x85c36e4031817e 0x14372800104a7 0x2018c6e30062 0x1b8c00286e502a2)) (q (w 0x54640a8031029a 0x12ec254869504a1 0x101c30b80950112 0x40f989070b4a) (w 0x53437180050dca 0x39c05a40898062 0x54435a809107f2 0xc637180310112))) (q (q (w 0x60435a809103b9 0x1437280010062 0x1b9403880008113 0x1e2c1fd4071800a) (w 0x1bac03886dd046a 0x53404488ab0c2e 0x1b9401881810002 0x38436e4071800a)) (q (w 0x226018807105e2 0x127c0bd86ff03a5 0x7c36882bf0302 0x424580710062) (w 0x25604480050dca 0x25435a80090455 0x6040f980890916 0xafc24f82590002))))))) (q (q (q (q (q (q (w 0xc400f86d100e2 0x1b42000c0050dca 0xf9417780df0136 0xc6110805a8013) (w 0xa9202dc26700ed 0x122c14540718916 0x22628b83d080ef 0xb204ac2310679)) (q (w 0x644182402d8946 0x386289821e816b 0x1b92073c5610dc9 0x159437241518aba) (w 0x6062a886e482f7 0x1b920c8c4db0dc9 0xb54372421f85b6 0x8ae22286e48443))) (q (q (w 0x1b9211ac4410dc9 0xbac372425185da 0xa2e16e86e484b3 0x1b92150c2df0dc9) (w 0x92437242a585d2 0xaa615886e48493 0x1b92158c5590dc9 0x155c37242b38aaa)) (q (w 0xb4e2a986e4857f 0xcea16ac5430895 0x3f435a42db8a86 0x39607286b481fb) (w 0x1ad2080c1010d69 0x107c35a40e981d2 0x12602486b485bb 0x1ad2050c0a10d69)))) (q (q (q (w 0xa9c35a429f853e 0xab615686b4854f 0x1ad2146c28d0d69 0x58435a429b8536) (w 0x57e0af86b482c3 0x1ad20b2c1650d69 0x55435a40438086 0x54e0a986b482ab)) (q (w 0x1ad216fc2fb0d69 0x55c35a416782ce 0xabe15786b482af 0x1ad2088c1110d69) (w 0x43435a41138226 0x3ae07880ea821b 0x12a076c0f101d9 0x3c4055404b81e2))) (q (q (w 0xade07882b68157 0xce20b9c0f102e5 0x3c415a42e581e2 0xb4c4a382be81e3) (w 0xb9e1328280856b 0x952174c4cb0565 0x39414242eb84ca 0x28c13983a481cb)) (q (w 0x60c323846c85db 0x44e021811285e7 0x14fa17cc237076d 0xf941fa82fb854e) (w 0x102c0a587e085fb 0x4b609a812c8297 0x91a09ac21f0565 0xa7c10640a18142))))) (q (q (q (q (w 0xce610f82be8657 0xac2050c29f0141 0x96c16942b18322 0xa8414580568677) (w 0x1ac400f86cc867b 0x83614e820c8697 0x31c1a582ef0da1 0xd6c1ba820d06aa)) (q (w 0x8321a6c08d06ea 0xd5e1ba808d06b6 0x9c415c82b1070d 0xbbc06886d08563) (w 0x1b2c0e687dc81a3 0x114130837101be 0xf9441b83df05de 0x1b8c1ab86c9093e))) (q (q (w 0x243654261811a 0xd3415f86c904ca 0x5b404686e3093e 0x342004c2df07ba) (w 0xd54004840504c2 0x8dc1d9400986ea 0xb4e11b82d281a3 0xa2e1c3828b0561)) (q (w 0x602158c2590565 0xcdc28083dd05aa 0x13412742df8012 0x9cc05383a6809b) (w 0xb4614982d0849f 0x14f21a6ca6506e5 0xa6c29e435b855e 0x87c124831086cf)))) (q (q (q (w 0x8940bd831086df 0xdc611b82be844b 0x3921b9c2990671 0xa9615280e584de) (w 0x4ba148c29105cd 0x29c36d412f86fa 0x59410c835286eb 0x4521a9c3ad02aa)) (q (w 0xc1216ec2dd0092 0xb343f282df85be 0x56441a82d90602 0xbee10782fa8603) (w 0xd9a1bec1a51499 0x8621b3c20f01f6 0x9d2150c30d0542 0x57c0a9805704de))) (q (q (w 0x884146828082a7 0x99c1ac831082bf 0x8860bd821f02c2 0xeba140c0b905f1) (w 0x2dc3c4428d84ce 0x99c0ac83eb056e 0x56610f8a56816f 0xfaa1acc2a90671)) (q (w 0xba201ac035059e 0x94c35d42e98576 0x19417f425380da 0x4f436440658c3e) (w 0xa9402b413d84a6 0x199c013425384ea 0x9e0bf81f300ca 0x1b54032c20f06b5)))))) (q (q (q (q (q (w 0x18417f435b8dbe 0x18640cf819b11c6 0x7fc2ff86f10b1e 0x10c094811480c3) (w 0x1b2c13a82a500ae 0x60c12186f9010a 0x4a413786ca8253 0x182094c1830df2)) (q (w 0x60c0b18129017e 0xd6c24580c70d92 0x31c364806d0d9a 0x3ec0324061827a) (w 0x18609e80610d7a 0x83c032c2ad0a79 0x4a636486e301f6 0x17fc37d87eb0db9))) (q (q (w 0x1b8c1b386cb0126 0x4a403680610252 0x352030c6bb027a 0x4358409384c6) (w 0xd2c0d986d081ab 0x4f606a86c88253 0x1b22094c6cd0252 0x83c35880650002)) (q (w 0x6cc364416381f6 0x4a603081288367 0x59c02b81910561 0x8a4013415782ae) (w 0x1b720b3c01f004f 0x1a7c34d861f052e 0x83e25b817f0dde 0x29c107804d0d95)))) (q (q (q (w 0x4a40b386d1004e 0x18436680d50d92 0x1aa409086ce804f 0x1340ab839a809b) (w 0xd2c35886d104e6 0x4a4030802702da 0x18436681630dc6 0x9dc1aa40278d76)) (q (w 0xc9c03a8172809b 0xd841aa82ef025a 0xdda030c23705f2 0x1a41aa8323036e) (w 0xb0409581730532 0x99414440698736 0x29e194818a80eb 0x5c19884950691))) (q (q (w 0x1b3c36e81ff0006 0x163c37d86d3077a 0x6c03686b90bfe 0x1b3401386c90306) (w 0x6e0c1801a8243 0x1b3a090c1210da1 0x482094c6a9110e 0x7a433041218502)) (q (w 0x17c4331819b0166 0x1a7c34c85db0cf2 0x2b44c981470276 0x5fc1ff848b00d6) (w 0xbaa035c4b703e6 0x38c28f86cb04c6 0x1b4401380c707fe 0xde419b40ad8242))))) (q (q (q (q (w 0x132c0f284e90072 0x1b4c11b82d3057e 0x7a4331867b077a 0x125403c412b895e) (w 0xe44048057058e 0x1cc1a140398562 0x6e424a83310cc6 0x7cc19980390996)) (q (w 0x31c04686dd095e 0x23436e812b0d9e 0x1ae44d080c703e6 0x31c371808d044e) (w 0x2b409086d10d9a 0x31c03586e28073 0xe407d825b0dba 0x48436886cd004e))) (q (q (w 0x1b34368801f0d62 0x4dc00b80928073 0x185c2ed82ff033e 0x294063817f1326) (w 0x122c0ff82170d92 0x1b2403686dc802f 0x3b403a4017802e 0x2941998a3b01e2)) (q (w 0x5c05280c70356 0x14a401c86cd004e 0x238c17484e6802f 0x127c4de86190cf6) (w 0x60c37180fb071e 0xe400b86c903fe 0x46a035c6cd0916 0x6ac07d826b05c2)))) (q (q (q (w 0x5c03580a50dc6 0x23436e406b8072 0x5c03586e300db 0x1bbc14886ca802f) (w 0x1ce430b86951326 0x4f424584ab0d62 0x49c154833680d7 0x1b3c160825d017a)) (q (w 0x1b4c36e8a0d0112 0xa64134806880e7 0x1ac41e286cf057e 0x283436e80610da6) (w 0x13414c833a80d3 0x13612c825100ae 0x1340c0836106c5 0x94412c8057059a))) (q (q (w 0xe450686dd00d2 0x1ca026c027002e 0xbd415d82b30996 0x197c33387090c3e) (w 0x7cc36e80610e9a 0x1ac40a18a0d009a 0x1b3401c801700d6 0x2a430d404d804e)) (q (w 0xbfc00e80230032 0x122c0f9817f02f2 0x662030ca0d095e 0x1f2034c6e301f6) (w 0x36c49188a9010e 0x5dc0d681af134e 0x17740dd80b308ce 0x186402c85eb0ec6)))))))) (q (q (q (q (q (q (w 0xbd410880570c2e 0xac415982bb04a2 0x122c0f9817f0286 0x16616986d3095e) (w 0x1540f282370589 0x138402c84dd056a 0x1b40cb86cb073e 0x18403486b10dc6)) (q (w 0xe409e839f00d2 0x5c02686b10286 0x5e35d80270d9a 0x52013c26f04a5) (w 0x5e00b80398326 0xd4a026c0c70d61 0x86202ac2a304ce 0x87c187805986b2))) (q (q (w 0x5c12482a302d2 0x1a60af86ca80c3 0x1f7c2ff86fb0e99 0x5c10f885a80d7) (w 0x1b403586b080db 0x62435d86e30da2 0x5c1fe80610d92 0xda41a0832480d7)) (q (w 0x99c176830502ea 0x1b613981690146 0x1894320832105e5 0x6fc1b2803f0b46) (w 0x17b400e80230032 0x7dc41889bd045e 0x1ce25b81890916 0x1b741cd86a90739)))) (q (q (q (w 0x1b8c03686b100e6 0x5a412486c90d76 0x9cc1cf8061002e 0x18600b83fd00d6) (w 0x60c24584ab0429 0xdba036c6dd00d7 0x5bc36e81d904ce 0x852039c0170d62)) (q (w 0xcda03cc4b70902 0x1b4c11b83170516 0xf2c36782c1077e 0x1ac36e807900e6) (w 0x5c12486c90c8a 0xaec00340738d76 0x1cc1fe801680f3 0x1ce03086e30da2))) (q (q (w 0x5bc133805906dd 0x16600b82490d62 0x1b2404880c10485 0x1aec00b83fd0c8a) (w 0x132c04486d280fb 0x125c19784fd01a2 0x1aec00b82490d9e 0xe1c0998304810f)) (q (w 0x21c16085010322 0x1f424f8a1903b2 0x24412185f90e12 0x1641fe86c90c8a) (w 0x1cc03080170492 0xdcc07640598d76 0x2dc15b81e300ea 0x99c10f8311061a))))) (q (q (q (q (w 0x87c003824902de 0x16403080170d62 0x1b2406081a280e7 0x16403984b70d76) (w 0x87c00380610dc6 0x64409a4007802e 0x18610f801680b3 0x44a039c2c105bd)) (q (w 0x5640034075823a 0xae41f74007802e 0x14fa03ec2490552 0xce40d2807d0756) (w 0x924003821f06e6 0xcfc003407d802e 0x1f404681b4810f 0x22600380170492))) (q (q (w 0x24e36983bf0da1 0xd3c52d836d0169 0x22418380870126 0xdc435882a900fa) (w 0x87c133833906e6 0x1c04680170492 0x5e35c8464800f 0x1e030800704a9)) (q (w 0x9c1af80430c9d 0x17441ec402781ca 0xc7418f81ed03fa 0x16343a386010c2e) (w 0x18604d801b040a 0x35436e80270292 0xfcc11986cb04ca 0x85c1e386cf0306)))) (q (q (q (w 0xbdc0eb81ba804f 0x1a7c30b85f10446 0x7cc25b83990042 0x1b8c0c183f3004e) (w 0x8636686d1000e 0x1ac434f82631129 0x1340f983f30732 0x8436486e3004f)) (q (w 0x5436686d1000e 0x7cc25b8a288043 0x1b2c030815280fb 0x1b2409e81830342) (w 0x9c09b807d07e6 0x8400386e30da2 0xd52010c0150d9a 0xa0c16e802781d2))) (q (q (w 0x28c132826f02a6 0x1f6240839c80c3 0x1a1c07c80110081 0x20c0f68753023e) (w 0x174430c897b11b2 0x14bc30086f10f8a 0x5241fc898112e6 0x60c05884b5094a)) (q (w 0x47c09283da8023 0x143428785850c62 0x20c391824b03da 0x187c301897b11b2) (w 0x12d400886930d3e 0xfe40c180b1094a 0x1c03e80610902 0x25ec21581da8023)))))) (q (q (q (q (q (w 0x181430c8699022e 0x17e437883f707d2 0x8c428f87250466 0x1b240c180110d96) (w 0x1b34010813d000e 0x4438780208023 0xcd400940118d62 0x4e375876308d2)) (q (w 0x4635d80110dc5 0x7c36880010365 0x189400783208043 0x1d8c08c81bf005e) (w 0x1d2430b83f70bd6 0x5fc25b8907001a 0x7c010802b03e6 0x443668007029a))) (q (q (w 0x6144008816801b 0x10ac47d81f10b0a 0x1a7c2e983810c3e 0x860a683f9102e) (w 0x37407c893d0d0d 0xfe425284b50ea6 0x168440b869f0ba6 0x1204010402b8ff6)) (q (w 0x23ec0f8842b0056 0x1b2c40b869f0c3e 0x1c364814d0522 0x12dc0e340218002) (w 0x1b34006802103e6 0xfa006c011000e 0x6fc23380b30186 0x7400c85eb0ec6)))) (q (q (q (w 0x464ad87050c2e 0x3635d800d0dc5 0x14ec29e81a91105 0x54436e4019855e) (w 0x234c37e8724803b 0x77c09f814f0fb2 0x254c47182ff09ce 0x26f41e986190cf6)) (q (w 0x1b240c1849f0756 0x1502010c1ff0916 0x1c15780210472 0x8400e80188043) (w 0x16ca00cc6cd001a 0xbd41c481fd0996 0x11c2010c2bb04a2 0x132c0c8822b014e))) (q (q (w 0x8601082b3057e 0xe1417283dd076d 0x120423483150042 0x2e4365853901b2) (w 0x1b7436983cd068e 0x743678149073e 0xf1c1dd818d0d62 0x174437d8619043a)) (q (w 0x18042ff86f10e12 0x52400d809b0bf2 0x1b2401281830032 0x134366800d000e) (w 0xd3408486ac8033 0x1c1400986168037 0x52424581ff031a 0x227c1eb40138306))))) (q (q (q (q (w 0x4c00e86c900ba 0x3436880070d92 0x6436886cd0036 0xaac201401b801a) (w 0x6c0fc86b08043 0x6600680190da2 0x255400181c90bb5 0x6fc09f837b03be)) (q (w 0x208c17f807700e2 0x26f430c867b0bda 0x5fc0f9848b095e 0xae11c800c8037) (w 0x14f424f829b013d 0x6c00e802b0a72 0x3400386cd0032 0x26c0ee401b8d92))) (q (q (w 0xc542f480d28057 0x1f3c4a78029010a 0x1b7402e817f093e 0xac3688013003a) (w 0x3400d80070d92 0x1b72009c6cd0032 0x19429d81a90f9e 0x199a00cc2ad003a)) (q (w 0x33c003401b807a 0x4c36882630fca 0x1ac4009870f0d62 0x4c1e180068027) (w 0x8b402581c08053 0xb9c1f180eb00a2 0x29942a083ab046a 0x8414980290da6)))) (q (q (w 0x3400086c90556 0x1384009801f0da2 0x7c00840218d9a 0x7fc0bf812f029a) (w 0xdc36684af0916 0x4c36680070042 0x86155810a8023 0x1d44122801b0295)) (w 0x14e424f87cf07a6 0x840bf81f314ca 0x120408582950d96 0x37)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4362510361),(1,10920940895137580785672),(2,1040449),(3,1032288),(4,132507057758304),(5,279806488991789448598548291597),(6,138551351378046),(8,864783495888511017),(9,864783495887921176),(10,40),(11,1603413420014403620),(12,1139510219983683612),(13,348491185450998301749821196253923050258461),(14,141304223744112),(15,5704785945),(18,974901),(19,112162736660508),(22,563012083009781808),(24,8892393603553935302752),(25,1139527816666644576),(26,4888555948833337431725373413072992),(28,169),(29,5760466798533500922992092023857172),(33,79724055724060),(34,138554371694637),(35,90673421233555328924459044),(36,112709404557340),(39,33852284353152725176008720),(41,62126366826541),(42,1153027617746944028),(44,1153054008711438462),(45,7933005281334758981785),(47,309514328449389208705161175060),(49,563017031214243876),(51,563012079385346068),(52,106111328272412),(53,4612194971918082056221),(54,8855000152066807373853),(55,936859236566106183),(57,5192893610318710982607586383347808),(58,552187755378171936425761931292),(59,1657386790648389673),(60,12953493567),(61,115464000900497403604779055),(62,68723033874473),(63,881444743363256967667881492484),(70,16980516960),(74,563012079788138537),(78,3837229044545398087700),(80,869295895300218908),(81,117108257234972),(85,116558434312221),(87,121510733455388),(88,563009334028967972),(93,14429708384),(98,940920268202317147510011043860),(99,12147957804),(100,4686035998007800348701),(102,92369782481033),(109,3911052049635644497924),(111,4612172457768638652436),(112,4686022496005481185330),(113,563017029804990505),(115,141304224292990),(117,102265185853469),(122,12953395353),(126,88521089064988),(127,12953313433),(128,85222151528476),(129,6368991071057130144741433542836228),(130,14362091545),(131,14020088508101597437981),(133,140754468643004),(134,6936696432327499284508),(135,1860056470595788853),(136,8117414157133414563868),(138,8117414157133011845148),(145,8228216247905823531104),(148,1603391424211263524),(152,115464000900485858732531741),(154,140753461846142),(156,85837127659277656353087508),(170,106113677910044),(173,141300197097568),(174,106113677910112),(176,106113677860892),(178,106113677795356),(180,106113677393948),(181,106114550341785),(183,106113677860960),(184,6368978704955548550049005117349892),(189,141303418986622),(190,1711436585126076507),(195,11585104749883287748634),(210,139101174472748),(211,1139516821147426860),(212,139103053766684),(216,6369414464686187073494611195691034),(225,129754989985836),(226,4442325602461227898292927740583961),(229,1062952877964754988),(230,106115557187628),(231,1139543209829376153),(233,11363433064927097757721),(234,1387137825643896837),(236,132504104607788),(240,106115691405456),(245,14020088513050138386517),(250,90673421170501635002310673),(253,8892199941621522047072),(257,9445872482560236585004),(259,1139516821349032090),(260,106115624247446),(261,1153060605781024812),(262,1085473625215860780),(265,132504104607902),(267,68727060471849),(268,106114751643692),(269,72844901930780604878290988),(270,85837312243812533516058644),(271,12953575550),(272,1085473623337058332),(274,72844901930778954671726718),(281,563000534916046884),(282,122610245099646),(285,1711437685778513965),(286,141304224292960),(287,8892321545959897243744),(294,117110941851801),(295,117110135848988),(296,12819095678),(304,8892398118149216018528),(312,141303418986592),(313,121510329843740),(316,9445872496855968120928),(317,77380144830927621898764384),(319,1076422436905680941),(323,9445872493546963378217),(326,8892199942721503436896),(334,106115557138476),(335,106115557138460),(336,633883637721715637969776263212),(337,106115556016156),(339,139101174472732),(350,869297542688145452),(351,140752388079742),(352,132505178546272),(353,959372835649953836),(357,4259943249667425820696730748161635562193109033),(358,132505178087520),(360,1153060607123488812),(362,1004422578033639551),(365,1157563658806485089),(366,64382863906313925277614108),(369,68727664386089),(375,121510733455456),(381,9445872506200340037660),(382,77380587570793185656152149),(384,633898145016049983302650765408),(385,572019279244255270),(395,1153043565163184224),(396,12953493548),(397,1788098380413870105),(405,1085473625215860764),(406,9445732885816805687392),(414,106115691053182),(415,16980353120),(422,139102516355100),(424,222658218901580),(427,8892398118148679049312),(430,4612235508164025720868),(437,869297543158374444),(442,959372836119945244),(446,139101174456364),(448,85837127659278206108901395),(451,106114550341728),(454,3892674588),(461,9445818454209255964768),(462,68726456492077),(469,139104127500332),(471,72844901930778955745534048),(496,10921089541963166122025),(499,124826276785104381853261853),(502,869299194237763628),(509,169337273360425),(510,12953493630),(514,1572991),(570,132507057733676),(595,1603340298195673129),(606,14361894937),(641,118210453528729),(650,208915733127281),(701,26373931012),(703,26642366468),(705,220459195646028),(706,217706389553168),(711,3481897),(716,38388006895661207014055961),(724,14757800630218742456338),(744,3514653),(745,3547421),(746,85837127614242209835155473),(747,120960910532809),(760,3547437),(769,3547445),(770,3383611),(792,217710416576588),(802,12079931429),(813,3514721),(817,3449189),(843,1603340847951487017),(851,7932996250492849832049),(852,13422633001),(860,16107503721),(888,3449141),(893,3481957),(896,207182076741550084),(900,3383655),(909,169328750534676),(927,3383679),(934,195721458720809),(944,85838345315523856779345932),(945,3416421),(949,209464213545033),(954,1607853794636169308),(957,208915733127213),(983,12617998511),(999,139104396091610),(1015,14430027929),(1021,215507366297616),(1024,209464213700644),(1031,139102986403949),(1038,1387141124380196884),(1050,12953575568),(1052,77380144830936419401334960),(1068,1860104852127826033),(1086,1819512526661320747),(1097,1720444884227702843),(1101,195720317935657),(1104,8052388990893600416216885798010884),(1118,16980123829),(1119,14093884494344469569567),(1121,1603343596932366372),(1123,14361993241),(1126,1603338646847922181),(1135,1603350194404368425),(1152,1603338647653130245),(1164,14093884496544365551703),(1169,477429394827739140),(1173,120960574914760),(1181,10201342037),(1184,7859141737248850182297),(1242,1387137825039917075),(1245,1711437685778554909),(1248,195720653930532),(1249,195721459277860),(1250,1950091077801508884),(1263,116560581828705),(1264,229256563884124),(1268,195720653479981),(1271,195720318099492),(1277,209465354068009),(1291,69826572034089),(1292,16913399917),(1298,4685981960857304039465),(1307,12549718044),(1318,12953551035),(1330,16980353237),(1341,12953518138)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xafc1f1825101d5 0x299429c87cf046a 0x1b7408582950036 0x1b44008801d0032) (w 0x400f814d0d92 0x2fc00680070d9a 0x601c86bb0026 0x360de80f304f9)) (q (w 0x1b72008c0f50001 0xa9c18640138442 0x4c000401981ce 0x1dc00581be8027) (w 0x7dc033802d02fa 0x99c00a80190dc6 0x17c434c867b043e 0x6244f486670cc6))) (q (q (w 0x11f425781610d92 0x2e00080070026 0x5ac11280ff00ad 0x5ec02c8267043e) (w 0x9fc09a40138dba 0x1aec0fb86e301ce 0x27a43318699020e 0x1c00586c90026)) (q (w 0x2005c0110002 0x2e005801187fa 0x6600080f50d75 0x14ec29e81a90f9d) (w 0xa9c07386dd0037 0x740298068803b 0x1b4200ec0010d92 0x514143803b05fa)))) (q (q (q (w 0x74c30085d10122 0x874368401f8d62 0xa3c103810b01ae 0x12e410f801f0d96) (w 0x1bec2538697093e 0x24430085ff0ba2 0x120435881d3028a 0x4003801d01ce)) (q (w 0x2e00a86c90016 0x2c240839d0dc5 0xcf2005c6c9002a 0x44005401d82ca) (w 0xc2c00e83128017 0x7e1338000803b 0x82a010c8a10c61 0xa600080e70016))) (q (q (w 0xa4368893b000d 0x69416840298dc6 0x1b8c005800101ce 0x58415040298052) (w 0x64358401d803a 0x7e00f86b08033 0x1b74015c0950719 0x4151801d02f6)) (q (w 0x200ec0290016 0x200429940138026 0xfe4009848b0956 0x60c0148007003a) (w 0x6400f86b10d92 0x660e68a4c8027 0x5540b2805900ad 0x87c0bd81d9061e))))) (q (q (q (q (w 0x2c00082a30dba 0x54014800b0056 0x7e07e8284803b 0x36a015c3ed0d95) (w 0x12942408469001e 0x1bec28f80df018a 0x3dc37886990bfe 0x18042e8876107f2)) (q (w 0x1c01481830486 0x3dc06b821f0056 0x60c12186010ba2 0x514000800b002a) (w 0x244014800707f2 0x443648013003a 0x15ac153801a8003 0x1b3437180078dba))) (q (q (w 0x42a005c001000a 0x3e36e86d10ad6 0x1b24005807d0029 0x1bec1cb807e8017) (w 0xc7418f810f07ce 0x207404e85f90bfe 0x120404d81890002 0x1b4c281893a8023)) (q (w 0x5400886cb0776 0x1436686dd011a 0x1b8c364800b0002 0x40c16485848023) (w 0x342bf81f5035a 0x197c33386050be2 0x429281891136 0x3604580990462)))) (q (q (q (w 0x226c00689c50ccd 0xa1c00a400d8312 0x3c2b5828f0d96 0x1436686dd0da2) (w 0x4437186c90002 0x5bc13380348023 0x180c0e986b1047e 0x199c1f283f90d96)) (q (w 0x1b343a680e3001a 0x428c84b7000a 0x4400a81930dba 0x73c005c6c90016) (w 0x3600080050d9a 0x1b8c28c82e30029 0x3636e8001001a 0x1b3400588bd0dc5))) (q (q (w 0x7aa008c001000a 0x4428c84b713f6 0x1b42009c0150002 0x2c14f801306ea) (w 0x4e00080050d9a 0x23c2bd80470ff5 0x514098838100be 0x1a4c39f860507f2)) (q (w 0x12dc0bf81f50ba6 0x43bd869f0be2 0x4c00a825f14f6 0x14366800b0022) (w 0x3600686b10002 0xc41ab80450bad 0x4e006808d0016 0xc200dc4050001)))))) (q (q (q (q (q (w 0x8ea00ec23f04c2 0x425b83ff0ed6 0x2c0fd829f0022 0x76006801d0d9e) (w 0x5bc00e89410da1 0x76005826d001a 0x428c83ff01c5 0x7405080110d76)) (q (w 0x1b4200ec00b04da 0x2c358801d049a 0xcac005401d8036 0x52014c00d0036) (w 0x146401483ff01c6 0xe6a014c0010022 0xae138816904e6 0xb0418b81230745))) (q (q (w 0x2f40f28208805b 0xb416a80450a02 0xc5c0ae83870426 0x14a407183e50736) (w 0x7405f80010a32 0x4c35d82c104e2 0x6c01486d10016 0x9ea005c011001a)) (q (w 0xe8c49580bb0426 0x38c1f284bd04e2 0x146401c86bb092e 0x3400d801d0002) (w 0xa4368800b0d9e 0x52005c6dd0022 0x2e000800b142e 0xca006c301075d)))) (q (q (q (w 0x86a008c6e3034a 0x2c00840138f5e 0x7600a82170037 0x73416780130db9) (w 0x13c0a085d48027 0x21f40c340298272 0x233425280db06a2 0xa420083f113de)) (q (w 0x6740e880130d96 0x17442c786fb0006 0x17e430085ff0c0a 0x1b3c04880230486) (w 0xbc4005801d0d62 0x1aa4000801b0a32 0xb2a001c0150306 0x197c331873f0cf6))) (q (q (w 0x1d4196401b89a2 0xc3c1678835059a 0x740ad86dd03b2 0xc13982a302d2) (w 0xc6436440038016 0x11c2001c00b0006 0xe9426580cd00de 0x11a424f83150a02)) (q (w 0x64c1cd84811136 0x8e1608183004a 0xc541a2802907c1 0x11cc2348329031e) (w 0x140423d84cb08e2 0xf9417780091072 0xbc40ec82c10046 0x17e4384815b004a))))) (q (q (q (q (w 0x1bec2c786010ba2 0x60c04882430bfe 0x4c36580150d62 0xc18c86c9003a) (w 0x1b2400e86dd0016 0x1b22004c00b0632 0x1b74004824f003a 0xe00180090056)) (q (w 0x2c161864500c5 0x32004c0010a32 0x56c36e81d904ce 0x5400580110012) (w 0x4202800302de 0x2611e82028007 0x1b8c11e833f0a79 0x70a006c6c9053a))) (q (q (w 0x1b34005815d0432 0x5c2008c001000a 0x2ec10c830f0576 0x14366800b0da6) (w 0x12b425080010a4a 0x24041df80110dba 0x694046823d0d72 0x18140c9849f0dc6)) (q (w 0x14366800d0462 0x5a008c00b0002 0x1bec00886e3011a 0x60c1fd85f90bfe) (w 0x1b3400586b1001a 0x540c98001000a 0x2ac123400d8d96 0x1b34005829d04be)))) (q (q (q (w 0x460008003000a 0x43c26583950041 0xb0424085011202 0x60c00586dd03b2) (w 0x400286cd02b6 0x4e37d83bf0d9e 0x127c25284b50796 0x37c35885f90bfe)) (q (w 0x1b2404d806b07f6 0x5400683ff0022 0x1b3400580190d96 0x231a006c001000a) (w 0x8f417d83ab04f2 0x1436681690dc6 0x34358800b0002 0x44402480268023))) (q (q (w 0x1e44494017822a 0x1b74365873f0002 0x400286cd041a 0xaec18140198016) (w 0x139c0f381950612 0x122c00084d11386 0x6432f8677003b 0x83412f86dd1432)) (q (w 0x1b340b4800b0546 0x1b2c2948001000a 0xcb403a88348033 0x1b740ec82c1061e) (w 0x1b3c34c851502b6 0x25c38d83cb0de2 0xa8c1f280190d92 0x1b3400681690016))))))) (q (q (q (q (q (w 0x1ac40088001000a 0x7200cc6cb002a 0x278434c86790cc6 0x97c36e8a190a56) (w 0x5a400582a3041a 0x146429480050d9a 0x4a00ec6cb0002 0x127c25584a5096a)) (q (w 0x37c1e585f90bfe 0x7436480970e36 0x4400686cb0032 0x28da008c0150d62) (w 0x36008800d0016 0xb5c16c805b00e5 0x764138828d0252 0x99c00486e300da))) (q (q (w 0x5bc1fd85ff0df6 0x1b2400080050d9a 0x3406380150c8a 0x25437140118016) (w 0x99c02a800902b6 0x5bc36580150022 0x1b2400080050d9a 0xaf4005800d018e)) (q (w 0x3400080050d9a 0xe00186d10016 0x14366826713be 0x163588001073e) (w 0x1600283c90005 0x2bc07740098da2 0xb640218115021a 0xb6c0ec8309106a)))) (q (q (q (w 0x99c1b580090146 0xc000805502c2 0x6c2006c00b0546 0x3435840118102) (w 0x1ac41a68008801b 0x7c0e5400d801a 0x5540b2821903c2 0x2bc1aa40138546)) (q (w 0x72a00bc01705ba 0x5c0ec82850202 0xb3c00982a30dba 0x441e185a88027) (w 0x4118807b021e 0x160c00280030016 0x1cfc30283510bce 0x46318831b0bf2))) (q (q (w 0x129400880130d95 0x144c28c800d093e 0xfdc1f480150002 0x2c18c86c90006) (w 0x71423a80128023 0xc6400180010dba 0x4405840178016 0xc6436481830902)) (q (w 0x6a008c0150016 0x4425588df012a 0xbc400583190d92 0x120400085130a32) (w 0x127c00b4011802a 0x1b2c004800b0026 0x12ac3ba88de8027 0x1b240c182330026))))) (q (q (q (q (w 0x5400483190022 0x3400580010a32 0x26d438040118dc6 0x1cfc30188bf03aa) (w 0x197c33381ef0402 0x191440789c1144a 0x1b241188025002a 0x1c5328319071a)) (q (w 0x400680110012 0x101400582a30006 0x1a9c3f740078002 0x1012004c0010172) (w 0x36005800106fa 0x1c00185990001 0x21440e40118306 0x140c009c3a90d96))) (q (q (w 0xc6436480150306 0x5e0058001080a 0xde41a280cb04ad 0x99c001813708a2) (w 0x4a00cc001080a 0x32415d801906d6 0x5c3698331085a 0xfe428c835d062a)) (q (w 0x196c34f86030306 0xc00389bb0d3a 0x1b2400a80110d62 0x2c00084050632) (w 0x1fbc1e086d28027 0x1ac400986cf065e 0x1b2400a80030022 0x2c00084050632)))) (q (q (q (w 0x149442c85f88023 0x1b2400686cb07f6 0x5400584050632 0x1400781050002) (w 0x4437181a50006 0x360058001080a 0x230c04c84ad1245 0x180c3b182411136)) (q (w 0x246407086ab0d4a 0x8c400486d3085a 0x1c0d386cb0a4a 0x120418c86c90306) (w 0x3c2688003002a 0x2c20281a5000a 0x3435840018002 0x1b4400886e30002))) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h58 h60 h64 h81 h91 h105 h122 h123 h124 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have good : Claims4 f s2296178 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1201,Z2349,Z3569⟩,⟨(R u1 Z405 1),(R (R (R Z1495 u85 85) u89 89) u125 125),(R u51 (R u50 Z2651 50) 51),Z3832⟩,⟨Z683,Z1634,Z2909,Z683⟩,⟨Z878,(R Z2033 u39 39),Z3323,Z878⟩⟩,⟨⟨Z160,Z1226,Z2374,Z3620⟩,⟨Z478,Z1539,(R u50 Z2754 50),Z3880⟩,⟨(R u7 Z720 7),(R Z1734 u33 33),(R u57 Z3116 57),(R u7 Z720 7)⟩,⟨Z1016,(R Z2142 u58 58),Z3373,Z1016⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1313 u30 30) u58 58),Z2420,Z3706⟩,⟨(R u44 Z559 44),Z1557,Z2794,Z4010⟩,⟨Z769,Z1857,(R (R Z3209 u122 122) u125 125),Z769⟩,⟨(R (R Z1123 u82 82) u85 85),(R u44 Z2228 44),Z3437,(R (R Z1123 u82 82) u85 85)⟩⟩,⟨⟨(R u7 Z339 7),(R u91 Z1422 91),(R u50 Z2560 50),Z3776⟩,⟨(R Z621 u5 5),(R u91 Z1590 91),Z2859,Z4164⟩,⟨Z796,(R u37 Z1912 37),Z3294,Z796⟩,⟨(R u71 Z1163 71),(R u101 Z2317 101),Z3515,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1209,Z2359,Z3593⟩,⟨Z443,(R (R (R Z1499 u85 85) u89 89) u125 125),(R u50 Z2659 50),Z3841⟩,⟨Z693,Z1653,(R u57 Z2922 57),Z693⟩,⟨(R u50 Z882 50),Z2053,Z3328,(R u50 Z882 50)⟩⟩,⟨⟨Z184,Z1231,Z2382,Z3645⟩,⟨(R (R Z487 u66 66) u73 73),Z1543,Z2762,Z3884⟩,⟨(R u71 Z739 71),Z1765,Z3158,(R u71 Z739 71)⟩,⟨(R (R Z1020 u82 82) u83 83),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3382,(R (R Z1020 u82 82) u83 83)⟩⟩,⟨⟨Z293,(R (R (R Z1336 u82 82) u89 89) u122 122),(R Z2433 u103 103),Z3715⟩,⟨Z575,Z1569,(R (R Z2804 u114 114) u117 117),(R (R Z4031 u60 60) u124 124)⟩,⟨Z774,(R Z1868 u108 108),(R Z3234 u64 64),Z774⟩,⟨(R (R Z1127 u82 82) u85 85),(R u44 Z2236 44),Z3446,(R (R Z1127 u82 82) u85 85)⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1428 91),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3784⟩,⟨Z635,Z1595,Z2882,Z635⟩,⟨Z800,(R u101 Z1932 101),Z3304,Z800⟩,⟨Z1183,Z2332,Z3525,Z1183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1215,Z2366,Z3612⟩,⟨Z452,Z1531,Z2692,Z3868⟩,⟨Z701,Z1657,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z701⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2057,Z3337,(R (R (R Z938 u3 3) u17 17) u27 27)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u57 Z1242 57),Z2394,Z3665⟩,⟨Z500,Z1547,Z2767,(R (R Z3957 u60 60) u124 124)⟩,⟨(R u71 Z746 71),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R Z3183 u30 30) u58 58),(R u71 Z746 71)⟩,⟨(R (R Z1046 u5 5) u17 17),Z2196,Z3388,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R u71 Z320 71),(R u91 Z1373 91),(R Z2459 u64 64),Z3746⟩,⟨(R Z595 u108 108),Z1581,(R u51 Z2811 51),(R (R Z4137 u60 60) u124 124)⟩,⟨Z780,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3257,Z780⟩,⟨(R u7 Z1135 7),(R (R u44 Z2248 44) u60 60),Z3456,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1437,(R u51 (R Z2615 u49 49) 51),Z3792⟩,⟨Z652,Z1606,Z2886,Z652⟩,⟨Z804,(R u101 Z1937 101),(R Z3311 u124 124),Z804⟩,⟨Z1191,Z2339,Z3534,Z1191⟩⟩⟩,⟨⟨⟨Z155,Z1222,Z2370,Z3616⟩,⟨Z457,Z1535,(R u37 Z2703 37),Z3876⟩,⟨(R u7 Z713 7),(R u50 Z1726 50),(R u57 Z3106 57),(R u7 Z713 7)⟩,⟨Z982,(R u57 Z2076 57),Z3351,Z982⟩⟩,⟨⟨Z261,(R (R Z1309 u28 28) u30 30),Z2411,Z3689⟩,⟨(R u91 Z529 91),Z1552,(R u50 Z2772 50),Z3995⟩,⟨Z759,Z1847,(R (R Z3205 u122 122) u125 125),Z759⟩,⟨Z1092,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3424,Z1092⟩⟩,⟨⟨Z334,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R Z2484 u108 108),Z3759⟩,⟨Z602,(R u91 Z1585 91),(R u51 Z2824 51),Z4151⟩,⟨Z790,(R u37 Z1906 37),(R Z3262 u123 123),Z790⟩,⟨(R u7 Z1145 7),(R u37 Z2291 37),Z3501,(R u7 Z1145 7)⟩⟩,⟨⟨Z386,(R Z1470 u30 30),(R u51 (R Z2620 u49 49) 51),Z3827⟩,⟨(R Z676 u30 30),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2903,(R Z676 u30 30)⟩,⟨Z810,Z2011,Z3318,Z810⟩,⟨Z1196,Z2345,Z3563,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1202,Z2351,Z3570⟩,⟨Z410,(R (R Z1496 u89 89) u125 125),(R u51 Z2653 51),Z3833⟩,⟨Z686,Z1636,Z2910,Z686⟩,⟨(R u50 Z879 50),Z2048,Z3324,(R u50 Z879 50)⟩⟩,⟨⟨Z161,Z1227,Z2375,Z3632⟩,⟨Z479,Z1540,Z2755,Z3881⟩,⟨(R u7 Z722 7),Z1749,(R u57 Z3117 57),(R u7 Z722 7)⟩,⟨(R (R Z1017 u82 82) u83 83),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3375,(R (R Z1017 u82 82) u83 83)⟩⟩,⟨⟨Z287,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2424,Z3707⟩,⟨(R u44 Z564 44),Z1562,Z2795,Z4013⟩,⟨Z770,(R Z1865 u108 108),Z3211,Z770⟩,⟨(R (R Z1124 u82 82) u85 85),(R u44 Z2230 44),Z3439,(R (R Z1124 u82 82) u85 85)⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1423 91),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3778⟩,⟨(R Z625 u5 5),(R u91 Z1591 91),Z2875,(R (R Z4165 u60 60) u124 124)⟩,⟨Z797,(R u37 Z1913 37),Z3298,Z797⟩,⟨(R u71 Z1165 71),(R (R Z2325 u105 105) u125 125),Z3517,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1210,Z2361,Z3596⟩,⟨Z446,Z1528,(R u50 Z2660 50),Z3854⟩,⟨Z694,Z1654,(R u57 Z2924 57),Z694⟩,⟨(R u50 Z883 50),Z2054,Z3331,(R u50 Z883 50)⟩⟩,⟨⟨Z185,Z1232,Z2385,Z3651⟩,⟨(R (R Z488 u66 66) u73 73),Z1544,(R u50 Z2764 50),Z3886⟩,⟨(R u71 Z740 71),(R u51 Z1773 51),(R (R Z3179 u58 58) u64 64),(R u71 Z740 71)⟩,⟨(R Z1021 u83 83),(R (R Z2168 u105 105) u122 122),Z3384,(R Z1021 u83 83)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1337 u89 89) u122 122),(R Z2434 u103 103),Z3716⟩,⟨Z577,(R Z1574 u27 27),Z2806,(R (R Z4062 u60 60) u124 124)⟩,⟨Z775,(R Z1869 u108 108),(R Z3235 u64 64),Z775⟩,⟨(R Z1128 u82 82),(R u44 Z2238 44),Z3449,(R Z1128 u82 82)⟩⟩,⟨⟨(R u71 Z363 71),Z1431,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3786⟩,⟨(R (R Z646 u69 69) u73 73),(R u91 Z1597 91),(R Z2883 u64 64),(R (R Z646 u69 69) u73 73)⟩,⟨Z801,(R u101 Z1933 101),Z3305,Z801⟩,⟨Z1184,Z2333,Z3528,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1217,Z2367,Z3613⟩,⟨Z453,Z1532,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3873⟩,⟨Z702,Z1658,(R u57 (R u51 Z3010 51) 57),Z702⟩,⟨Z970,(R u57 Z2067 57),Z3338,Z970⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u57 Z1245 57),Z2401,Z3666⟩,⟨(R (R Z514 u3 3) u27 27),Z1549,Z2768,Z3961⟩,⟨(R u71 Z748 71),Z1818,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u71 Z748 71)⟩,⟨(R (R Z1049 u5 5) u17 17),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3390,(R (R Z1049 u5 5) u17 17)⟩⟩,⟨⟨(R u71 Z321 71),(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2465,Z3754⟩,⟨(R Z597 u108 108),Z1582,(R u51 Z2813 51),(R (R Z4144 u60 60) u124 124)⟩,⟨Z785,(R u101 Z1891 101),(R (R Z3258 u123 123) u125 125),Z785⟩,⟨(R u7 Z1137 7),Z2276,Z3458,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1446 u124 124),(R u51 (R Z2616 u49 49) 51),Z3816⟩,⟨Z657,Z1614,Z2888,Z657⟩,⟨Z805,(R u101 Z1938 101),(R Z3315 u124 124),Z805⟩,⟨Z1193,Z2341,Z3545,Z1193⟩⟩⟩,⟨⟨⟨Z156,Z1223,Z2371,Z3617⟩,⟨Z459,Z1536,(R u37 Z2710 37),Z3877⟩,⟨(R u7 Z714 7),(R u50 Z1728 50),(R u57 Z3110 57),(R u7 Z714 7)⟩,⟨(R Z992 u28 28),(R u57 Z2080 57),Z3353,(R Z992 u28 28)⟩⟩,⟨⟨Z264,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2414,Z3691⟩,⟨(R u91 Z538 91),Z1553,Z2773,(R (R Z3996 u60 60) u124 124)⟩,⟨Z761,Z1848,(R (R Z3206 u122 122) u125 125),Z761⟩,⟨(R Z1098 u30 30),(R u44 Z2224 44),Z3427,(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 Z335 7),(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2485,Z3762⟩,⟨Z605,(R u91 Z1586 91),Z2841,Z4152⟩,⟨Z791,(R u37 Z1907 37),(R (R Z3263 u123 123) u125 125),Z791⟩,⟨(R u7 Z1146 7),Z2299,Z3509,(R u7 Z1146 7)⟩⟩,⟨⟨(R u1 Z392 1),(R Z1471 u30 30),Z2647,Z3828⟩,⟨(R Z678 u30 30),(R (R Z1630 u30 30) u64 64),Z2906,(R Z678 u30 30)⟩,⟨Z875,Z2025,Z3319,Z875⟩,⟨Z1197,Z2346,Z3564,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1205,Z2356,Z3589⟩,⟨Z440,(R (R Z1497 u85 85) u125 125),(R u51 Z2654 51),Z3835⟩,⟨Z688,Z1641,Z2911,Z688⟩,⟨(R u50 Z880 50),Z2049,Z3325,(R u50 Z880 50)⟩⟩,⟨⟨(R Z163 u3 3),Z1228,Z2377,Z3635⟩,⟨Z482,Z1541,(R u50 Z2758 50),Z3882⟩,⟨(R u7 Z725 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z3118 57),(R u7 Z725 7)⟩,⟨(R (R Z1018 u82 82) u83 83),(R (R Z2165 u105 105) u108 108),Z3378,(R (R Z1018 u82 82) u83 83)⟩⟩,⟨⟨Z288,Z1326,Z2427,Z3710⟩,⟨(R Z567 u28 28),Z1563,Z2799,(R (R Z4014 u60 60) u124 124)⟩,⟨Z771,(R Z1866 u108 108),(R Z3232 u64 64),Z771⟩,⟨(R (R Z1125 u82 82) u85 85),(R u44 Z2232 44),Z3443,(R (R Z1125 u82 82) u85 85)⟩⟩,⟨⟨(R u7 Z342 7),(R u91 Z1425 91),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3780⟩,⟨Z628,(R u91 Z1592 91),(R Z2880 u64 64),(R (R Z4166 u60 60) u124 124)⟩,⟨Z798,(R u37 Z1914 37),Z3299,Z798⟩,⟨(R u71 Z1175 71),Z2329,Z3519,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1212,Z2362,Z3609⟩,⟨Z450,Z1529,(R u50 Z2663 50),Z3861⟩,⟨Z699,Z1655,(R u57 Z2925 57),Z699⟩,⟨(R u50 Z884 50),Z2055,Z3333,(R u50 Z884 50)⟩⟩,⟨⟨Z186,Z1233,Z2388,Z3661⟩,⟨Z493,Z1545,(R u50 Z2765 50),Z3942⟩,⟨(R u71 Z742 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u71 Z742 71)⟩,⟨Z1025,Z2170,Z3385,Z1025⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1338 u82 82) u89 89) u122 122),Z2435,Z3727⟩,⟨Z583,(R Z1579 u27 27),(R u51 Z2807 51),(R (R Z4076 u60 60) u124 124)⟩,⟨Z777,(R Z1870 u108 108),(R Z3236 u64 64),Z777⟩,⟨Z1129,(R u44 Z2241 44),Z3452,Z1129⟩⟩,⟨⟨(R u71 Z365 71),Z1432,(R (R u50 Z2567 50) u58 58),Z3787⟩,⟨(R (R Z647 u69 69) u73 73),(R u91 Z1598 91),(R Z2884 u64 64),(R (R Z647 u69 69) u73 73)⟩,⟨Z802,(R u101 Z1934 101),Z3306,Z802⟩,⟨Z1187,Z2335,Z3530,Z1187⟩⟩⟩,⟨⟨⟨Z61,Z1220,Z2368,Z3614⟩,⟨Z454,Z1533,(R (R (R Z2695 u114 114) u115 115) u124 124),Z3874⟩,⟨Z704,Z1712,(R u57 Z3011 57),Z704⟩,⟨Z971,(R u57 Z2070 57),Z3339,Z971⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u57 Z1254 57),(R Z2404 u39 39),Z3668⟩,⟨(R (R Z519 u3 3) u27 27),Z1550,(R u50 Z2770 50),(R (R Z3977 u60 60) u124 124)⟩,⟨(R u71 Z749 71),(R u44 Z1833 44),Z3200,(R u71 Z749 71)⟩,⟨Z1076,(R (R Z2218 u105 105) u108 108),Z3403,Z1076⟩⟩,⟨⟨(R u71 Z330 71),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R Z2482 u108 108),Z3756⟩,⟨(R Z598 u108 108),Z1583,Z2815,Z4149⟩,⟨Z787,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R Z3259 u123 123) u125 125),Z787⟩,⟨(R u7 Z1139 7),(R u37 Z2281 37),Z3469,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1447,(R u51 (R Z2617 u49 49) 51),Z3823⟩,⟨(R Z673 u30 30),(R (R Z1627 u28 28) u30 30),Z2892,(R Z673 u30 30)⟩,⟨Z807,(R u101 Z1939 101),(R Z3316 u124 124),Z807⟩,⟨Z1194,Z2342,Z3550,Z1194⟩⟩⟩,⟨⟨⟨Z158,Z1224,Z2372,Z3618⟩,⟨Z460,Z1537,(R u37 Z2716 37),Z3878⟩,⟨(R u7 Z716 7),(R u50 Z1729 50),(R u57 Z3111 57),(R u7 Z716 7)⟩,⟨(R Z994 u28 28),(R Z2086 u33 33),Z3359,(R Z994 u28 28)⟩⟩,⟨⟨Z267,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2415,Z3701⟩,⟨(R (R Z541 u67 67) u73 73),Z1555,Z2777,Z3997⟩,⟨Z764,Z1850,(R (R Z3207 u122 122) u125 125),Z764⟩,⟨(R Z1101 u30 30),(R u44 Z2225 44),Z3433,(R Z1101 u30 30)⟩⟩,⟨⟨(R u7 Z336 7),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R Z2486 u108 108),Z3763⟩,⟨Z609,Z1588,(R (R (R Z2855 u103 103) u115 115) u117 117),(R (R Z4162 u60 60) u124 124)⟩,⟨Z794,(R u37 Z1908 37),Z3292,Z794⟩,⟨(R u7 Z1148 7),(R u101 Z2304 101),Z3510,(R u7 Z1148 7)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1472 u30 30),(R u51 (R u50 Z2648 50) 51),Z3829⟩,⟨Z680,(R (R Z1631 u28 28) u64 64),Z2907,Z680⟩,⟨Z876,Z2028,Z3321,Z876⟩,⟨Z1199,Z2347,Z3566,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1206,Z2358,Z3591⟩,⟨Z441,(R (R (R Z1498 u85 85) u89 89) u125 125),(R u51 Z2657 51),Z3837⟩,⟨Z690,Z1644,(R u57 Z2919 57),Z690⟩,⟨Z881,Z2051,Z3327,Z881⟩⟩,⟨⟨(R Z164 u3 3),Z1230,Z2379,Z3642⟩,⟨Z485,Z1542,(R u50 Z2760 50),Z3883⟩,⟨(R u71 Z736 71),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3124 57),(R u71 Z736 71)⟩,⟨(R (R Z1019 u82 82) u83 83),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3380,(R (R Z1019 u82 82) u83 83)⟩⟩,⟨⟨Z289,(R (R Z1335 u82 82) u89 89),(R Z2432 u103 103),Z3713⟩,⟨Z574,Z1568,(R (R Z2802 u114 114) u117 117),Z4016⟩,⟨Z772,Z1867,(R Z3233 u64 64),Z772⟩,⟨(R Z1126 u85 85),(R u44 Z2234 44),Z3445,(R Z1126 u85 85)⟩⟩,⟨⟨(R u7 Z344 7),(R u91 Z1426 91),(R u50 (R Z2564 u49 49) 50),Z3783⟩,⟨Z629,Z1594,(R Z2881 u64 64),Z629⟩,⟨Z799,(R u37 Z1915 37),Z3300,Z799⟩,⟨Z1182,Z2330,Z3524,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1213,Z2365,Z3610⟩,⟨Z451,Z1530,Z2666,Z3866⟩,⟨Z700,Z1656,(R u57 Z2928 57),Z700⟩,⟨(R u51 Z924 51),Z2056,Z3335,(R u51 Z924 51)⟩⟩,⟨⟨Z187,Z1234,Z2392,Z3663⟩,⟨Z497,Z1546,(R u50 Z2766 50),Z3956⟩,⟨(R u71 Z745 71),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u71 Z745 71)⟩,⟨Z1032,(R u44 Z2172 44),Z3386,Z1032⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1339 u82 82) u89 89) u122 122),(R u44 Z2440 44),Z3733⟩,⟨(R Z594 u108 108),(R u91 Z1580 91),Z2808,(R (R Z4111 u60 60) u124 124)⟩,⟨Z778,(R u37 Z1885 37),Z3247,Z778⟩,⟨(R u7 Z1132 7),(R (R u44 Z2244 44) u60 60),Z3454,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1434,(R u51 Z2600 51),Z3789⟩,⟨(R (R Z651 u69 69) u73 73),Z1603,(R Z2885 u64 64),(R (R Z651 u69 69) u73 73)⟩,⟨Z803,(R u101 Z1936 101),Z3310,Z803⟩,⟨Z1189,Z2336,Z3531,Z1189⟩⟩⟩,⟨⟨⟨Z141,Z1221,Z2369,Z3615⟩,⟨Z456,Z1534,(R (R (R Z2697 u114 114) u115 115) u124 124),Z3875⟩,⟨(R u7 Z707 7),(R u50 Z1724 50),(R u57 (R u51 Z3013 51) 57),(R u7 Z707 7)⟩,⟨Z976,(R u57 Z2074 57),Z3341,Z976⟩⟩,⟨⟨Z247,Z1288,Z2409,Z3670⟩,⟨(R u91 Z525 91),Z1551,(R u50 Z2771 50),Z3978⟩,⟨Z758,(R u44 Z1836 44),Z3204,Z758⟩,⟨Z1080,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3412,Z1080⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2483 u108 108),Z3757⟩,⟨Z599,(R u91 Z1584 91),(R u51 Z2817 51),(R (R Z4150 u60 60) u124 124)⟩,⟨Z788,Z1905,(R (R Z3260 u123 123) u125 125),Z788⟩,⟨(R u7 Z1143 7),(R u37 Z2285 37),Z3500,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1469 u30 30),(R u51 (R Z2618 u49 49) 51),Z3826⟩,⟨(R Z675 u30 30),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2896,(R Z675 u30 30)⟩,⟨Z809,Z1957,Z3317,Z809⟩,⟨Z1195,Z2343,Z3551,Z1195⟩⟩⟩,⟨⟨⟨Z159,Z1225,Z2373,Z3619⟩,⟨Z462,Z1538,Z2753,Z3879⟩,⟨(R u7 Z719 7),(R u50 Z1732 50),(R u57 Z3112 57),(R u7 Z719 7)⟩,⟨(R Z996 u28 28),Z2117,Z3372,(R Z996 u28 28)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1312 u28 28) u58 58),Z2418,Z3703⟩,⟨Z546,Z1556,Z2793,Z4009⟩,⟨Z768,Z1851,(R Z3208 u125 125),Z768⟩,⟨(R Z1102 u30 30),(R u44 Z2227 44),Z3434,(R Z1102 u30 30)⟩⟩,⟨⟨(R u7 Z337 7),(R u91 Z1421 91),(R Z2487 u108 108),Z3775⟩,⟨Z615,Z1589,(R (R (R Z2858 u103 103) u115 115) u117 117),Z4163⟩,⟨Z795,(R u37 Z1911 37),Z3293,Z795⟩,⟨(R u7 Z1149 7),(R u101 Z2311 101),Z3512,(R u7 Z1149 7)⟩⟩,⟨⟨(R u1 Z402 1),Z1476,(R u51 (R u50 Z2650 50) 51),Z3830⟩,⟨Z681,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2908,Z681⟩,⟨(R u50 Z877 50),Z2031,Z3322,(R u50 Z877 50)⟩,⟨Z1200,Z2348,Z3568,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
