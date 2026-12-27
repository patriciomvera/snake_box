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
private def s2296182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080414772) (lf 155653) (lf 155653)) (lf 16040583343) (lf 6376054855) (lf 9482770506746634698944)) (node (node (lf 11879587985) (lf 17046683727) (lf 11879587985) (lf 11879587985)) (lf 1581241) (lf 53332690034719) (lf 3391789)) (node (lf 120409073885339) (lf 17114341567) (lf 7315742763) (lf 3457383)) (node (lf 7084274890716363292816) (lf 1794255) (lf 1666398940255895602) (lf 117657945423896))) (node (node (node (lf 581639) (lf 138550948364346) (lf 581639) (lf 581639)) (lf 62126769446929) (lf 6510157849) (lf 3211529)) (node (node (lf 29138736029701) (lf 15033221216) (lf 29138736029701) (lf 29138736029701)) (lf 11585104751532957909018) (lf 8265145767599913156766) (lf 3408193)) (node (lf 8117414157133615939724) (lf 175926222913568) (lf 59930162339885) (lf 3424627)) (node (lf 56628003282983) (lf 15906611405) (lf 8523833451) (lf 116558702215196))) (node (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 7084346957107568115856) (lf 68725987057755) (lf 3178773)) (node (lf 47830433718291) (lf 139100906021021) (lf 1153045214564941984) (lf 3195211)) (node (lf 12819095707) (lf 55531042054213) (lf 69826572574767) (lf 3408255)) (node (lf 127555698237576) (lf 62127843385361) (lf 1153060608667254972) (lf 116559507521576))) (node (node (node (lf 1695903) (lf 138551887888456) (lf 1695903) (lf 1695903)) (lf 103366442524820) (lf 121510733455517) (lf 3178785)) (node (lf 828750302635278484) (lf 1564735) (lf 62129454243941) (lf 3473755)) (node (lf 53330676293657) (lf 4899512329) (lf 13577312604388730732592) (lf 819207)) (node (lf 1062952877965025420) (lf 6107586579) (lf 140203706269886) (lf 117659287601196)))) (node (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 35737416622121) (lf 14899929238) (lf 3227907)) (node (node (lf 5570207763) (lf 14227898452) (lf 5570207763) (lf 5570207763)) (lf 106115288703145) (lf 69825364451415) (lf 3178801)) (node (lf 1286173) (lf 12819325087) (lf 62129722712165) (lf 3309933)) (node (lf 8265006124671490523280) (lf 7315529805) (lf 1684415537855905878) (lf 131951596797976))) (node (node (node (lf 40133852274697) (lf 12885549120) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783085) (lf 6241869907) (lf 3244301)) (node (node (lf 46732801122309) (lf 835684) (lf 46732801122309) (lf 46732801122309)) (lf 104466222637210) (lf 53332690051153) (lf 3522881)) (node (lf 4228128799) (lf 141300197744801) (lf 139104396091597) (lf 3449251)) (node (lf 26940786663461) (lf 647239) (lf 2072701) (lf 10469818396))) (node (node (node (lf 9887797112474236461060) (lf 835651) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3959840787) (lf 68725987057749) (lf 3424537)) (node (lf 118208171548823) (lf 106115557073053) (lf 1603340847951945796) (lf 3342667)) (node (lf 14966841503) (lf 97926090784102505085681668) (lf 140203907735727) (lf 10200743943)) (node (lf 58827831877675) (lf 123709085556937) (lf 69826438225983) (lf 11275124776))) (node (node (node (lf 1140957193) (lf 14362001487) (lf 1140957193) (lf 1140957193)) (lf 12752191638) (lf 123709890928797) (lf 3211559)) (node (lf 1269787) (lf 69823350956079) (lf 62129454243881) (lf 3375457)) (node (lf 106113677910173) (lf 128106595147913) (lf 132507057856721) (lf 17046683655)) (node (lf 3288719403) (lf 6241820741) (lf 141304359002305) (lf 131952938975276)))) (node (node (node (node (lf 2483134469) (lf 12482895930) (lf 2483134469) (lf 2483134469)) (lf 26941055115281) (lf 5839167561) (lf 3326211)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 12416622761) (lf 123710025195735) (lf 3473717)) (node (lf 10478164982626875768844) (lf 9371810785588751483038) (lf 68726792478765) (lf 3375473)) (node (lf 29139809902597) (lf 5167947789) (lf 2097336) (lf 94568469331996))) (node (node (node (lf 79791760533807327459983364) (lf 123158187999296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751766697) (lf 6107586587) (lf 3244303)) (node (node (lf 117110136316053) (lf 16107044966) (lf 117110136316053) (lf 117110136316053)) (lf 106115557187757) (lf 6510321745) (lf 3227973)) (node (lf 4228112407) (lf 9445602264933595545760) (lf 138554573168844) (lf 3391869)) (node (lf 10920688686960707141640) (lf 1695943) (lf 1711436586065690716) (lf 94569274638376))) (node (node (node (lf 112711552868493) (lf 13422420040) (lf 112711552868493) (lf 112711552868493)) (lf 169328347856932) (lf 68725718556749) (lf 3277083)) (node (lf 1253401) (lf 139100905971885) (lf 1603340847750348836) (lf 3342673)) (node (lf 35736342749209) (lf 1630279) (lf 62129856946225) (lf 12080021511)) (node (lf 1417261) (lf 123709085524113) (lf 14093884496544365527102) (lf 98967589650476))) (node (node (node (lf 5435957257) (lf 819279) (lf 5435957257) (lf 5435957257)) (lf 12752191638) (lf 139103053717709) (lf 3408169)) (node (lf 50029725442067) (lf 11732417495893935505438) (lf 57731139051561) (lf 3375461)) (node (lf 88521223381137) (lf 1044945627757707400) (lf 9445818464106941382832) (lf 98966247473176)) (node (lf 3154468903) (lf 121510330671253) (lf 141304358904033) (lf 105565196386356)))) (node (node (node (node (lf 4630814725) (lf 123157785346106) (lf 4630814725) (lf 4630814725)) (lf 62125695672337) (lf 5839069209) (lf 3482023)) (node (node (lf 46732801122323) (lf 131955757547606) (lf 46732801122323) (lf 46732801122323)) (lf 12953526425) (lf 140202833862815) (lf 3522875)) (node (lf 103914654638229) (lf 175926223028272) (lf 68727060930637) (lf 3482023)) (node (lf 55528894341157) (lf 15906513101) (lf 8523849851) (lf 10469531676))) (node (node (node (lf 110512261177481) (lf 138551351017536) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607917) (lf 14967070875) (lf 3457297)) (node (node (lf 116560313385109) (lf 139654083887216) (lf 116560313385109) (lf 116560313385109)) (lf 103916399665309) (lf 123710025212113) (lf 3227975)) (node (lf 10805829783) (lf 581699) (lf 62129856929895) (lf 3506557)) (node (lf 10920940892388331913224) (lf 62127843418185) (lf 141304224522429) (lf 11274838056))) (node (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 169328347742228) (lf 105180088500219139439820828) (lf 3440925)) (node (lf 84122774184073) (lf 9298023808194401697964) (lf 13208364209916567142438) (lf 3424597)) (node (lf 35736342732817) (lf 14362984647) (lf 13577312605488510992464) (lf 1695751)) (node (lf 130304812916909) (lf 6107603027) (lf 140754603065566) (lf 109962706092076))) (node (node (node (lf 82209907429036952849055752) (lf 16107044943) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12416622745) (lf 8265136760400524181660) (lf 3162411)) (node (lf 50031738740763) (lf 106115691405471) (lf 132506789159081) (lf 3539301)) (node (lf 123705863938193) (lf 745549) (lf 974899) (lf 109961363914776)) (node (lf 7449468967) (lf 14295793812) (lf 141304224686305) (lf 13893009460))))) (node (node (node (node (node (lf 548869) (lf 12080431156) (lf 548869) (lf 548869)) (lf 1450033) (lf 6376054807) (lf 3162371)) (node (node (lf 14027071633) (lf 17047347326) (lf 14027071633) (lf 14027071633)) (lf 12416524441) (lf 69825498701911) (lf 3440941)) (node (lf 102265185861787) (lf 140200686117039) (lf 7449960491) (lf 3539303)) (node (lf 8265006124671624773784) (lf 14631420108) (lf 8523800679) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 139650460008506) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 1549291054145634376) (lf 3227913)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 11585104749883086422042) (lf 9371954918371161129118) (lf 3440961)) (node (lf 8117414155484147122316) (lf 106115691421873) (lf 68726792233005) (lf 3539315)) (node (lf 1324083581899038726) (lf 15906480269) (lf 8523833435) (lf 117658213859356))) (node (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (lf 8855301943827497320592) (lf 53332555816989) (lf 3227927)) (node (lf 47830836387863) (lf 106115557138605) (lf 9445746397716005126304) (lf 3244363)) (node (lf 14966579355) (lf 55530236715013) (lf 69826438324327) (lf 3441023)) (node (lf 1044936280432255112) (lf 62128917192721) (lf 139104060407996) (lf 117659019165736))) (node (node (node (lf 1695919) (lf 139651399532616) (lf 1695919) (lf 1695919)) (lf 12349513876) (lf 139103053766813) (lf 3178789)) (node (lf 828746454143238280) (lf 35738356244527) (lf 57731273498697) (lf 3277149)) (node (lf 53330676293649) (lf 99135754491495030974873608) (lf 132507192107241) (lf 835591)) (node (lf 129754989961356) (lf 102157552558725185994768402) (lf 17249067261) (lf 123156845821996)))) (node (node (node (node (lf 2483101701) (lf 105565599039546) (lf 2483101701) (lf 2483101701)) (lf 62125695688745) (lf 14430027926) (lf 3252619)) (node (node (lf 1812127763) (lf 14227914836) (lf 1812127763) (lf 1812127763)) (lf 106115288703129) (lf 52232909938719) (lf 3375413)) (node (lf 10477894764999764770828) (lf 17114325179) (lf 68727060930667) (lf 3342701)) (node (lf 29140078370853) (lf 5436448781) (lf 17248886969) (lf 138548666662936))) (node (node (node (lf 40134926016521) (lf 13893107776) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849709) (lf 6241869851) (lf 3326221)) (node (node (lf 83418980732527781374738436) (lf 16107044964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12617998490) (lf 6510338129) (lf 3547567)) (node (lf 6375612447) (lf 141300197695649) (lf 139104396091565) (lf 3187075)) (node (lf 22542605918217) (lf 778319) (lf 1711436586065690716) (lf 131951865233436))) (node (node (node (lf 9887797121270329483268) (lf 16107044931) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 53332555767837) (lf 3490073)) (node (lf 14429659287) (lf 139101174472877) (lf 1603340847951945764) (lf 3178833)) (node (lf 1318945) (lf 117111747322053) (lf 131957436039342) (lf 10469212167)) (node (lf 1342104577880981547) (lf 132506252353741) (lf 14093884496544902529118) (lf 131952670539816))) (node (node (node (lf 3288473613) (lf 14362992726) (lf 3288473613) (lf 3288473613)) (lf 1556664) (lf 139103322218701) (lf 3227943)) (node (lf 32437673631771) (lf 69823350956063) (lf 57731273269289) (lf 3408225)) (node (lf 123705863954589) (lf 128106595131529) (lf 9445818464107210014928) (lf 85772107743256)) (node (lf 3288719399) (lf 6241820693) (lf 17249067249) (lf 138550008840236)))) (node (node (node (node (lf 4630618117) (lf 13893058618) (lf 4630618117) (lf 4630618117)) (lf 62125695672361) (lf 5839167513) (lf 3350935)) (node (node (lf 15944596496403) (lf 123159664394326) (lf 15944596496403) (lf 15944596496403)) (lf 12416622745) (lf 140202833862875) (lf 3506485)) (node (lf 88521223397517) (lf 1581121) (lf 68727060930661) (lf 3408241)) (node (lf 55528894308389) (lf 7315628109) (lf 1900728) (lf 98966515908636))) (node (node (node (lf 79791760605864921497911300) (lf 12885721152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 117110136348821) (lf 16912449638) (lf 117110136348821) (lf 117110136348821)) (lf 106115557187741) (lf 6510321697) (lf 3293509)) (node (lf 6375596055) (lf 9445602264933327044768) (lf 131957301805228) (lf 3416479)) (node (lf 10920940892388331929636) (lf 1827023) (lf 1711436586065690716) (lf 98967321215016))) (node (node (node (lf 112711552966797) (lf 13893173320) (lf 112711552966797) (lf 112711552966797)) (lf 169328347856916) (lf 51132995575837) (lf 3326235)) (node (lf 2214797333) (lf 139100905971869) (lf 13134568226422339960868) (lf 3227987)) (node (lf 53330676293663) (lf 56630687899719) (lf 62129856913457) (lf 12482723847)) (node (lf 11068262641749675245580) (lf 132505178546321) (lf 14093884494345342271550) (lf 102266124582956))) (node (node (node (lf 3288604689) (lf 1695844) (lf 3288604689) (lf 3288604689)) (lf 1556630) (lf 121510330736797) (lf 3424553)) (node (lf 50031738724379) (lf 11732696719070832476190) (lf 62129453998121) (lf 3391845)) (node (lf 106113677893785) (lf 1044949476249747592) (lf 9445818463007429755056) (lf 102264782405656)) (node (lf 4228243499) (lf 14765695172) (lf 17249050865) (lf 12080144436)))) (node (node (node (node (lf 73735) (lf 12483067962) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 6510256201) (lf 3514795)) (node (node (lf 15944596496389) (lf 138552827412566) (lf 15944596496389) (lf 15944596496389)) (lf 12416524441) (lf 140202699612375) (lf 3277119)) (node (lf 6936696433977169445004) (lf 175926223028256) (lf 68727060930605) (lf 3539313)) (node (lf 55528894275589) (lf 14832738501) (lf 8389615723) (lf 109961632350236))) (node (node (node (lf 110512261243017) (lf 139650862661696) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833297) (lf 122060556427418) (lf 3490065)) (node (node (lf 116560313417877) (lf 139654889193596) (lf 116560313417877) (lf 116560313417877)) (lf 139100906021045) (lf 141302345490653) (lf 3342663)) (node (lf 12819112095) (lf 680003) (lf 69826572574827) (lf 3539325)) (node (lf 101166882300040) (lf 62128917192781) (lf 140754468831452) (lf 109962437656616))) (node (node (node (lf 1433745) (lf 13422592072) (lf 1433745) (lf 1433745)) (lf 103916265447573) (lf 123709890978005) (lf 3490077)) (node (lf 88520954929289) (lf 9298023808194401632412) (lf 13208400238713586106406) (lf 3539285)) (node (lf 53330676293661) (lf 1646665) (lf 13577312605488510992432) (lf 14227767303)) (node (lf 103365905588364) (lf 5704933395) (lf 140754603065534) (lf 11543371820))) (node (node (node (lf 10805715085) (lf 16107823216) (lf 10805715085) (lf 10805715085)) (lf 1515701) (lf 9298167940976811278492) (lf 3195179)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 15638012073) (lf 3359079)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 1007699) (lf 10201194520)) (node (lf 7449600047) (lf 120960574849172) (lf 17248952545) (lf 116560312827956))))) (node (node (node (node (node (lf 1161964988953313284) (lf 131953475846196) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 35737416622125) (lf 14899929286) (lf 3187075)) (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (lf 1515689) (lf 53332690001951) (lf 3457325)) (node (lf 119857371906203) (lf 140200686117023) (lf 13355992209000642732074) (lf 3359083)) (node (lf 8265006124671624773776) (lf 1679437) (lf 8523800663) (lf 10201366552))) (node (node (node (lf 22541666164741) (lf 12885450816) (lf 22541666164741) (lf 22541666164741)) (lf 91882494582086001678942224) (lf 1794139) (lf 3178765)) (node (node (lf 29139004465157) (lf 138553498501216) (lf 29139004465157) (lf 29139004465157)) (lf 12752224443) (lf 1843297) (lf 3473729)) (node (lf 8117414157133615890572) (lf 141300197744829) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 1324114368627269638) (lf 1695823) (lf 8523833403) (lf 123155772080156))) (node (node (node (lf 24740957888517) (lf 15033172035) (lf 24740957888517) (lf 24740957888517)) (lf 3959857203) (lf 68725718605909) (lf 3277079)) (node (lf 10256777031044682629126) (lf 106115557138589) (lf 1153045214564843680) (lf 3260747)) (node (lf 12819095703) (lf 55531042086981) (lf 69826438291503) (lf 3473791)) (node (lf 1044936280432255112) (lf 101553310987325458780586000) (lf 2089087) (lf 123156577386536))) (node (node (node (lf 113261375897744) (lf 14227767375) (lf 113261375897744) (lf 113261375897744)) (lf 12617949332) (lf 123709890928845) (lf 3309861)) (node (lf 828750302635278472) (lf 35738356244511) (lf 57731273498665) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 128106595147973) (lf 132507192107217) (lf 16107044871)) (node (lf 1062952877965025420) (lf 1744981) (lf 141304359002353) (lf 11543543852)))) (node (node (node (node (lf 4630585349) (lf 12482797626) (lf 4630585349) (lf 4630585349)) (lf 62126769446959) (lf 122060220711062) (lf 3285391)) (node (node (lf 5570256915) (lf 131955623329876) (lf 5570256915) (lf 5570256915)) (lf 12953526453) (lf 69825364418591) (lf 3391797)) (node (lf 10478164982626875818004) (lf 17114325167) (lf 68726792478821) (lf 3162479)) (node (lf 24741763391493) (lf 6241755205) (lf 2097384) (lf 139648178307096))) (node (node (node (lf 40134926082057) (lf 116561118134336) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 6376087635) (lf 3162383)) (node (node (lf 99516339658901) (lf 16912449636) (lf 99516339658901) (lf 99516339658901)) (lf 12752216218) (lf 6510338081) (lf 3178821)) (node (lf 4228112411) (lf 7121298999747529801888) (lf 132507057627309) (lf 3219847)) (node (lf 26940786663433) (lf 909391) (lf 208915598884972) (lf 138548935098396))) (node (node (node (lf 9887797121271134789636) (lf 16912449603) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 29140480991253) (lf 68725987057741) (lf 3522841)) (node (lf 14429708439) (lf 139101174472861) (lf 13134568226422339960868) (lf 3211601)) (node (lf 18144022470681) (lf 13691846853) (lf 1974385) (lf 11274616839)) (node (lf 1342130966160048171) (lf 132505178579089) (lf 14093884496544902529086) (lf 138549740404776))) (node (node (node (lf 2214731785) (lf 15033172047) (lf 2214731785) (lf 2214731785)) (lf 12752191638) (lf 123709890863261) (lf 3309863)) (node (lf 50029859676187) (lf 69823216705583) (lf 62129454227529) (lf 3490145)) (node (lf 106113677910169) (lf 1044949476249747652) (lf 8892402629997261095088) (lf 92369177608216)) (node (lf 4228259887) (lf 51132995510293) (lf 17249067233) (lf 139649520484396)))) (node (node (node (node (lf 2483200005) (lf 116560715481146) (lf 2483200005) (lf 2483200005)) (lf 35737416605713) (lf 6510272585) (lf 3416479)) (node (node (lf 29138736029715) (lf 14362116182) (lf 29138736029715) (lf 29138736029715)) (lf 106115288604825) (lf 140202833862871) (lf 3522869)) (node (lf 121506840682651) (lf 35738356162593) (lf 62129722662989) (lf 3441009)) (node (lf 55528088969221) (lf 7315496973) (lf 17181769912) (lf 102265050841116))) (node (node (node (lf 92919001391241) (lf 12885737536) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833321) (lf 14967087323) (lf 3293455)) (node (node (lf 98966516727957) (lf 17046683750) (lf 98966516727957) (lf 98966516727957)) (lf 139101174472891) (lf 6510223393) (lf 3162439)) (node (lf 6375858207) (lf 9445602263833815416992) (lf 138554371571884) (lf 3441021)) (node (lf 89464347790445215167578120) (lf 1958095) (lf 208915598770268) (lf 102265856147496))) (node (node (node (lf 112160656195725) (lf 116561655005256) (lf 112160656195725) (lf 112160656195725)) (lf 1387137825643986964) (lf 68725718556701) (lf 3375389)) (node (lf 2214797321) (lf 139100905906333) (lf 13208400242012188368966) (lf 3277139)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 62129856716849) (lf 12885426183)) (node (lf 11068532859376786292772) (lf 132506252353681) (lf 141304358756543) (lf 105564659515436))) (node (node (node (lf 5436088337) (lf 835663) (lf 5436088337) (lf 5436088337)) (lf 12953526453) (lf 139103053717661) (lf 3457321)) (node (lf 32437673615379) (lf 12953575611) (lf 16175145161) (lf 3424613)) (node (lf 123705863938201) (lf 1044949476249731208) (lf 1007735) (lf 105563317338136)) (node (lf 7449468971) (lf 120960574849172) (lf 17249050849) (lf 109963242962996)))) (node (node (node (node (lf 188423) (lf 12483084346) (lf 188423) (lf 188423)) (lf 62126769446953) (lf 6510256153) (lf 3547567)) (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (lf 1531963) (lf 140202699579551) (lf 3350935)) (node (lf 8117288054694580748428) (lf 1441187619047604256) (lf 68726792429645) (lf 3359091)) (node (lf 10773132750418941878276) (lf 15906480325) (lf 8389615707) (lf 10469629980))) (node (node (node (lf 92369178460297) (lf 13422362691) (lf 92369178460297) (lf 92369178460297)) (lf 106114751733905) (lf 1810525) (lf 3358995)) (node (lf 1237015) (lf 103916399599773) (lf 1153045214564942032) (lf 3424585)) (node (lf 14966595743) (lf 1613893) (lf 69826572574823) (lf 3359103)) (node (lf 127555698294953) (lf 62127843418129) (lf 140754468831420) (lf 11274936360))) (node (node (node (lf 1695889) (lf 13422608456) (lf 1695889) (lf 1695889)) (lf 103366442524820) (lf 139103322218715) (lf 3522845)) (node (lf 101715631349909) (lf 9298010295745849426076) (lf 108203214782563847118569510) (lf 3211609)) (node (lf 35736342700049) (lf 5436416071) (lf 13577312605488510795824) (lf 14362001415)) (node (lf 129754989985965) (lf 6107619411) (lf 140754602934462) (lf 13892943916))) (node (node (node (lf 10805715081) (lf 16912449615) (lf 10805715081) (lf 10805715081)) (lf 12953526441) (lf 1826911) (lf 3309867)) (node (lf 10404369013426501148690) (lf 12953575599) (lf 131957033337000) (lf 3408231)) (node (lf 106113677861009) (lf 1695949) (lf 1007667) (lf 13892780056)) (node (lf 12819243183) (lf 120960574849172) (lf 17248952513) (lf 117659824472116))))) (node (node (node (node (node (lf 872488965) (lf 138550545711156) (lf 872488965) (lf 872488965)) (lf 62125695688749) (lf 122060220711062) (lf 3195139)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (lf 1515673) (lf 69825498701855) (lf 3522861)) (node (lf 119859250970779) (lf 12819325103) (lf 1941613) (lf 3195245)) (node (lf 8265006124671624741008) (lf 5436448837) (lf 7986798679) (lf 10201382936))) (node (node (node (lf 22541666230281) (lf 109964048269376) (lf 22541666230281) (lf 22541666230281)) (lf 97318524526761) (lf 6376104027) (lf 3195149)) (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (lf 104466222637210) (lf 6510338141) (lf 3506497)) (node (lf 2214846491) (lf 141300197744817) (lf 110016824881924623630434348) (lf 3277175)) (node (lf 1384489) (lf 663631) (lf 8255135803) (lf 10469802012))) (node (node (node (lf 42334217805837) (lf 819267) (lf 42334217805837) (lf 42334217805837)) (lf 3557187603) (lf 68725718605853) (lf 3408153)) (node (lf 10671562903) (lf 139101174472885) (lf 1153045214430625952) (lf 3293515)) (node (lf 14966579351) (lf 55531042021381) (lf 110621361578709332567638062) (lf 3539327)) (node (lf 32438747504683) (lf 101553901283135817486237712) (lf 69826975096895) (lf 11275108392))) (node (node (node (lf 1187857) (lf 14228774996) (lf 1187857) (lf 1187857)) (lf 12819308695) (lf 139103322218709) (lf 3162407)) (node (lf 828750302635262088) (lf 69823350956091) (lf 62129454243913) (lf 3342687)) (node (lf 88521357631641) (lf 128107132035271) (lf 141303419347177) (lf 16912449543)) (node (lf 1433647) (lf 46734814781461) (lf 141304359002337) (lf 11543560236)))) (node (node (node (node (lf 1409392645) (lf 109963645616186) (lf 1409392645) (lf 1409392645)) (lf 35737416605737) (lf 6510272597) (lf 3293443)) (node (node (lf 82814444134824463330082835) (lf 138552693194836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101716973658265) (lf 105784551419033653416149022) (lf 3424565)) (node (lf 10478164982626875817996) (lf 17114325151) (lf 59930565189677) (lf 3285391)) (node (lf 55528357437477) (lf 7315497029) (lf 17181769912) (lf 92369446043676))) (node (node (node (lf 79790579942186610048679940) (lf 117660629778496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030849705) (lf 6376087579) (lf 3211535)) (node (node (lf 117108525703317) (lf 17046683748) (lf 117108525703317) (lf 117108525703317)) (lf 106115557187765) (lf 53332689952801) (lf 3195205)) (node (lf 6375596059) (lf 9445602264933595545776) (lf 139104127393965) (lf 3375485)) (node (lf 26940786647049) (lf 1712335) (lf 208915598884956) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 17046683715) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 68725987057693) (lf 3162395)) (node (lf 117658348617879) (lf 103915996946589) (lf 1603338648727093284) (lf 3244369)) (node (lf 35736342749213) (lf 14228750533) (lf 62129856946257) (lf 11543085063)) (node (lf 1342130966965370923) (lf 132506252353737) (lf 14093884496544902398014) (lf 139649252048936))) (node (node (node (lf 3288473609) (lf 15034081376) (lf 3288473609) (lf 3288473609)) (lf 1507478) (lf 139103322218653) (lf 3375401)) (node (lf 32437539397651) (lf 69823216705567) (lf 62129454227497) (lf 3514795)) (node (lf 123705863954585) (lf 936859236700815496) (lf 9445818464107209818288) (lf 94568200896536)) (node (lf 7449485359) (lf 12544200348022960848916) (lf 17249067201) (lf 102266661453876)))) (node (node (node (node (lf 4630683653) (lf 117660227125306) (lf 4630683653) (lf 4630683653)) (lf 62126769446957) (lf 6510272537) (lf 3449251)) (node (node (lf 29139004465171) (lf 14362132566) (lf 29139004465171) (lf 29139004465171)) (lf 12953526441) (lf 123710025162911) (lf 3359035)) (node (lf 121506572230805) (lf 1441187619047604256) (lf 62129722662957) (lf 3457393)) (node (lf 29140078338053) (lf 14832771277) (lf 17181769912) (lf 105563585773596))) (node (node (node (lf 110511187435657) (lf 131954281152576) (lf 110511187435657) (lf 110511187435657)) (lf 106114751766673) (lf 14832853147) (lf 3326223)) (node (node (lf 116558702772373) (lf 138554572243056) (lf 116558702772373) (lf 116558702772373)) (lf 103916399665325) (lf 12986944728738600452128) (lf 3211591)) (node (lf 86441664369572614550798358) (lf 565315) (lf 1957999) (lf 3473789)) (node (lf 10920940892388331929608) (lf 1712209) (lf 141304224653501) (lf 105564391079976))) (node (node (node (lf 9961593105864873607174) (lf 117661166649416) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387137825643986964) (lf 68725718491165) (lf 3391773)) (node (lf 10330320810210796666888) (lf 7084401006900703232156) (lf 13208400242012188368934) (lf 3391829)) (node (lf 53328528777241) (lf 13826064583) (lf 62129722499121) (lf 13422362631)) (node (lf 11068532859376786243596) (lf 5839167571) (lf 140203773386943) (lf 11543273516))) (node (node (node (lf 5436219409) (lf 1695846) (lf 5436219409) (lf 5436219409)) (lf 12416622761) (lf 139103053652125) (lf 3522857)) (node (lf 50029859659795) (lf 106115691405487) (lf 16175145129) (lf 3457381)) (node (lf 106113677893777) (lf 630851) (lf 974931) (lf 10201096216)) (node (lf 4228243495) (lf 14765695124) (lf 17249050817) (lf 12080242740)))) (node (node (node (node (lf 319495) (lf 131953878499386) (lf 319495) (lf 319495)) (lf 62125695639569) (lf 5704851481) (lf 3178761)) (node (node (lf 46731190542357) (lf 15033204832) (lf 46731190542357) (lf 46731190542357)) (lf 11585104751532957909034) (lf 9371954918371161194702) (lf 3375425)) (node (lf 8117414157133615939732) (lf 1441187619047604256) (lf 68726792429613) (lf 3391859)) (node (lf 10773348923201055662084) (lf 13758931085) (lf 8389615675) (lf 13892812828))) (node (node (node (lf 109961364504713) (lf 1695811) (lf 109961364504713) (lf 109961364504713)) (lf 132503030800529) (lf 53332555817045) (lf 3490067)) (node (lf 17044108140563) (lf 139100906021037) (lf 1013431976714698912) (lf 3162443)) (node (lf 10671579287) (lf 55530505183301) (lf 62129856897071) (lf 3383707)) (node (lf 127555161366664) (lf 62128917192777) (lf 140754468700348) (lf 13892911144))) (node (node (node (lf 1433759) (lf 131954818023496) (lf 1433759) (lf 1433759)) (lf 12617973941) (lf 139103053766869) (lf 3440927)) (node (lf 101715631349897) (lf 9298023808193998979228) (lf 1908841) (lf 3359067)) (node (lf 53328528744465) (lf 44535120437257) (lf 13577312605488242360368) (lf 15033171975)) (node (lf 129754184654988) (lf 5839151123) (lf 1153061708313116862) (lf 116559775957036))) (node (node (node (lf 11879456905) (lf 16913129596) (lf 11879456905) (lf 11879456905)) (lf 12953526425) (lf 69825498701915) (lf 3326251)) (node (lf 102815008792731) (lf 12953575583) (lf 7449976939) (lf 3424615)) (node (lf 123705863905425) (lf 1794253) (lf 679987) (lf 116558433779736)) (node (lf 16040468655) (lf 1761367) (lf 17248821441) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19245ec2170631 0x7820b5c17902d6 0x1cac34448bf857a 0x1ccc34646898c5a) (w 0x230e2cf85ac9183 0x16ea30bc6170d1d 0x1c9436148c588ce 0x231e002837b0c12)) (q (w 0x11ac1c148c9868a 0x1ccc36b48cb88ba 0x1aa630e86a88daf 0x1bda466c24504a1) (w 0x234634888cf8e32 0x182c30448d38996 0x3bc3148609800a 0x182e088810d0096))) (q (q (w 0x1cb431748d580ce 0x235e00280570c0e 0x163a46cc7290d45 0x9e413148db89ee) (w 0x237e39f86fa91bb 0xa442c748e18de2 0x239613d858e91c7 0x98a473c0350375)) (q (w 0x23ae13c88e98162 0x1642476c3d50985 0x1ccc39848ef850e 0x16bc478c6a10e63) (w 0x23d60b0831b11e7 0xc6a47bc7330d41 0x11941c148f991e2 0x91412948fb88b6)))) (q (q (q (w 0x238e27b88e291fb 0xc6a47fc6170e69 0x2b4131490182c2 0x24160c982509207) (w 0x6641284907848a 0x242e0c582509213 0x184e02b86130c6d 0x2cc13246378d76)) (q (w 0x243e07f82a6921b 0xcc316872b0c3d 0x1c742c0403380ae 0x24460bf80648c3f) (w 0x1cba489c4550b5d 0x16bc38e89158e7e 0x1ccc323471d8b02 0x187434a49178d1a))) (q (q (w 0x1a7a48cc2530d2b 0x141c2de491b8e7e 0x247e0aa8320923b 0x9b2490c53d0ab5) (w 0xb841354923817a 0x1bfc3948742924b 0x24a639f873c924f 0x1bfa495c15b0639)) (q (w 0x246c39e46ff8e52 0x1c42496c5cd1237 0x156c2e5892f9252 0x24ce39887129263) (w 0x1bb249ac6a10641 0x23c419046ed8dde 0x24e623383f6926f 0xfda49dc4750b7d))))) (q (q (q (q (w 0xcf41fc493d88d2 0x9bc0a280ce927f 0x9ec131494184d6 0x18bc39686c09287) (w 0x14e44a2c05706f6 0x1cfc38849478a7e 0x252e0a181049293 0x16424a6c91b0639)) (q (w 0x24b418c494f84f6 0x225424a85d892a3 0x22424a9c89f115e 0x201a4aac8870bda) (w 0x1bd24abc7f10bee 0x133434186f58e52 0xf3c263468383ae 0x256e433806492b3))) (q (q (w 0x165a4aec5f70b2d 0x17cc2cb495f8bea 0x258e47b865692c3 0x19ea4b2c2c304bd) (w 0x2304350467b8e5a 0x93e18b824f12cf 0x1a0247bc8f70de5 0x113c08846818e66)) (q (w 0x25ae29585bc92d3 0xa3c4b6c4fb0b25 0x25c6163825e92df 0x97a341c51f0d05) (w 0x1ccc3794973851e 0x1924bbc71312eb 0x1c643424979845a 0x197630e865c8d0b)))) (q (q (q (w 0x25ee1d783b106e5 0x9a24bec6190d21 0x4ec032497f85fa 0x1bbc39c41fd83fa) (w 0xbe617c80649303 0x76c0ee83a300a9 0x260e46884ce80ab 0xc042ed498584aa)) (q (w 0x26262fb8590930f 0x1cda4c5c28304dd 0x167c2d7498d8e32 0x166428f85ac931f) (w 0x264e14181c09323 0x16ea4cac28f11d1 0x185449a49978a56 0x266612c868d8d1a))) (q (q (w 0x164a4cdc5f50b19 0xa442c9499d850a 0x2686168825e933f 0xe6c2dd49a38ede) (w 0x8d40e249a5873a 0x131c09e8180934f 0x259c12c49a9897a 0x195e39986569357)) (q (w 0x9b24d6c2cb0b7d 0x178c2c649af8616 0x26ce17a82689363 0x1924a4c9490df5) (w 0x1cba4dac303060a 0xb8413449b79252 0x26ee23a83f69373 0x26f629484930705)))))) (q (q (q (q (q (w 0x267a1e4c3c9098d 0xb8418e499f89f6 0x27060598262937f 0xa4412f49c38522) (w 0x271e16985be938b 0x16324e4c46f0b7d 0x14040e749cb89ea 0x19624e6c1d303ae)) (q (w 0xb042df46598c2e 0x196632c8258939f 0x173a4e8c22700c9 0xbdc17c49d38906) (w 0xbe605789ba85ef 0x179c4eac4950bb9 0x27662f185be93af 0xe0c4edc1010555))) (q (q (w 0x186e30d865a93bb 0xa9232dc5070b75 0x3fc03289df860e 0x1b041bd49e18556) (w 0x278e4bb85608d83 0x25c24f2c53d0ab1 0xa2412f49e78512 0xf6422283ee93d3)) (q (w 0x3fc18482a693d7 0x27be2be85ae93db 0x2b4132c2d304c9 0x1b6639486d893e3) (w 0x27ce0b981751061 0x133c4fac8d104a1 0x173a4fcc57d13ef 0xa7a4fdc5790afa)))) (q (q (q (w 0x15d42e849fd8b4a 0x10e425145d18ba6 0x1640c441438286 0x1ca439a41838306) (w 0x174e47f85ac8313 0x15824ffc5990b59 0x1742500c2210786 0xdea501c53d0906)) (q (w 0x192502c6050d7e 0x1920ffc08103fe 0x1cfc345422f845e 0x245434b473d8e7a) (w 0x281e0a5831a922b 0x16fa504c4910809 0x1cac3204a0b858e 0x2ae00280ab0c06))) (q (q (w 0x1906319870f0d35 0xf12179c05705e6 0x19843658165005a 0x7dc02b862d0c0a) (w 0x181603a81b30372 0x41234dc2af04bd 0x28c12c4a0d886e 0xff623383fc941f)) (q (w 0x12435f872b0c49 0x1afe1dd83c306f6 0x28460b089370b59 0x25462be857912a1) (w 0xc62379c6f30995 0x137c2644a1391e2 0x285e065826e942b 0x242a488c16f1221))))) (q (q (q (q (w 0x1bbc3254a19848a 0x287609f81069437 0x1b1250fc05303c9 0x1b8c306c37b0c1a) (w 0x6360c681b88d8b 0x9b206dc0db0375 0x1642371c0cb0506 0x32c1364a218532)) (q (w 0x2896143826a9447 0x6e2513c5170995 0x13b42694a298046 0x137c2654a2b8682) (w 0x28be065840a945b 0xc6a518c9750ce1 0x1b0c1bd4a3382aa 0x236646c86728d87))) (q (q (w 0x17d44534a35863e 0x28e62f988e2946f 0x6e2339c7290ce5 0x18543794a3b91b2) (w 0x1b2c395862c8c2b 0x186433a46f380ae 0x28f630a86a08c33 0x14c0f14a3f89de)) (q (w 0x290e0b088a69483 0x95a522c0b304c1 0xa6c2c84a4791a2 0x292e1a984d49493) (w 0x1932317c62f00ad 0x1ca4324461d8c3a 0x193628985ac8c93 0x1bda325c9810c95)))) (q (q (q (w 0x26062d586f7931a 0x16b44c6c6f70991 0x1a263448056949b 0x8a403242238446) (w 0xd4c26d4a4f846e 0x294e28988ae94a3 0x16b452ac9330ac1 0x13dc52988b894af)) (q (w 0x296e0c988ae94b3 0x164252ec5fd11b5 0x25f433a4a5f8bfe 0x103623e840c8ceb) (w 0x13224bec2cf04bd 0x13d42ca4a618682 0x299629c88c694c7 0x299e27d803b06e1))) (q (q (w 0x16cc534c6f70995 0xdac01f4a6b8afa 0x29be162825c94db 0x9a221dc45f0875) (w 0xb4c4e24a718272 0x29d613d826c94e7 0x29de0c984ef0371 0x29e62c884f50c01)) (q (w 0x245c06b4a7b8b26 0xdea53ec253122f 0x113c2d746c98d92 0x2582540c59f14ff) (w 0x237c337496189ee 0x25fe13e897e8cdf 0x2a0e27d803b06e9 0x1ac2311c7250c45))))))) (q (q (q (q (q (q (w 0x180c00246b18e4a 0x16642e746038e56 0x2a1e1228256950b 0x62634781890b5d) (w 0x66444f468f84a6 0x2a2e180826a9513 0x9c2546c3bf0ac1 0x146c4554271818e)) (q (w 0x6643c24a8f8a3e 0xed41d785709523 0x2a5606580e49527 0x2a5e186830f00c9) (w 0x10124bcc23d12f1 0x62c3e34a99892a 0x234c1284a9b8332 0xbfc17e8064953b))) (q (q (w 0xe6c1cb836c85fb 0x2a8621a8404953f 0x2a8e2b983a10705 0x1f920c4c5990311) (w 0x1c3c3194aa58326 0x190632080568c67 0x16ba387ca050d59 0xebc2624aa78b32)) (q (w 0x14dc2af4aa98766 0x1a3e053868e9557 0xb2403282f7121d 0x1982114c2370452) (w 0x243e02b862d0e56 0x2512556c5370ab1 0xa92557c48d0912 0x13c45f4ab18616)))) (q (q (q (w 0x278615e89e0917f 0x206a559c1931155 0x64c3c24ab58326 0x1cd42d74ab78eda) (w 0x1cfc37d84d49573 0x2aee28381dc8df7 0x96255ec28304d5 0x2b062d78abf91fe)) (q (w 0x9b2561c4350bb9 0x3341364ac584fe 0xcc40b48064958f 0x1012564c23d045a) (w 0x2b362e58acb88fa 0xa92567c1010551 0x26446b4ad1857a 0x8ec115806495a7))) (q (q (w 0x187e39f861e8457 0x1a2a56ac30704d5 0x2b6647e8ad78c3e 0x7f256dc4930bb9) (w 0x1cfc34b40818102 0x1a5e355869883fb 0x3a439d86998542 0x233c26940e9931e)) (q (w 0x2b7e17a832c95bb 0x23f2303c6070009 0x19041784ae18146 0x172c2ad8135043e) (w 0xbc62e6855b0416 0x91c320c1910c11 0x1a3e22a868e95c7 0x1e9a319c63300ad))))) (q (q (q (q (w 0x12542604ae58326 0x2ba651187a295cf 0x50a575c53d09ad 0x45c50641438766) (w 0x127e1d9849e822f 0x128a250c3b30941 0xed42a544a38766 0x7fe1da81fe8a97)) (q (w 0x1782506c5fb14c5 0x740624a638616 0xf161d383c4818b 0xba1aac02106a9) (w 0x6c018402f8036 0xd2619b83488063 0xf1a247c3ab091d 0xeb42a343c7874e))) (q (q (w 0xf8e19d83e28a8f 0x6920d1c01f0345 0xa644ae41a5803e 0xce00d803292bb) (w 0x2a8a35fc3a70d7d 0xe9c3024a939526 0x184630880048c0b 0x15a002c60f0009)) (q (w 0x18b402b460f8c62 0x15e31a80568c5b 0x1e2318c63b00f1 0x18fc04740798c72) (w 0x23e31e808e8c6b 0xdea09bc65f026d 0x1b541f1437b8d8e 0xf8e36983e28c73)))) (q (q (q (w 0x10ca31dc6df0865 0x1c1428244338dc2 0x18f638f85808a0b 0x160231fc7210b01) (w 0x1c9c2c445818e46 0x23e39f808e8b13 0x141231dc73f0c75 0x1c6438045058e7e)) (q (w 0x1b1e38c87168cbf 0x18c203cc71900f1 0x1bbc31a46318dde 0x18f6399863c8c6b) (w 0x18fa35ec7290d79 0x1aac343463f8e52 0x19de35586768d0f 0x193a355c72b0d69))) (q (q (w 0x1cac333464f8e56 0x19e639586788ccf 0x18b235ac72b0e19 0x1cb4313462d8e56) (w 0x1abe39686ae8c4f 0x181a369c72d0e0d 0x1cb436046078e5a 0x1ae639286b88d83)) (q (w 0x19aa321c7250c85 0x1c941f1466b8e4a 0x1ace37286b287c7 0x15a002c6e50009) (w 0x1b941bd40578dca 0x18ae34e862a86f7 0x19fa329c69d0ca5 0x1a74308467f8d3a)))))) (q (q (q (q (q (w 0xea419c83548c23 0xd5e1d8835686ab 0x18121acc3b106b1 0x14740cf46058252) (w 0x180c30486630d86 0x198e572878e833f 0x1b0a34ec4370555 0x16b422384570b36)) (q (w 0x144c3e546d58b6a 0x91c30446df8f8e 0x1b9618582ac8dc3 0x1bbe11882950659) (w 0x9fc1968271149d 0x6ea380c2f50562 0xc1c03280350466 0x1c16137826b018e))) (q (q (w 0x12fa383c23313a1 0x1b9a386c4c70baa 0x142c4a247178c26 0x17c42634719841a) (w 0x1ee446b471f87aa 0x56c08647218f7a 0x63c0dc4723889e 0x1c9e28384ca8e4b)) (q (w 0x289a394c2170ac1 0xa34402472b831e 0x19cc38a472d906e 0x84c2b047338ac2) (w 0x27460c784ca8e7f 0x2a8e2fb85f51061 0xc7a572c20f0631 0x1f8c3f48161043a)))) (q (q (q (w 0x125444c4aed95ca 0xedc2b485611172 0x137c28384c70982 0x1433e81cc95df) (w 0x2bce1dd894495e3 0x28aa57ac9a10ffd 0x28c1294af78a2e 0x1a84460890a95f3)) (q (w 0x17dc2f1883a95f7 0x2bbe577858c95fb 0x846108804303ad 0x2bfe01684f30371) (w 0x2c0623f84871289 0x2c0e165852b0b81 0x13c4582c341099d 0x160c29e85cc960f))) (q (q (w 0x274e2c289d29613 0x24a4585cb090f0d 0x268a587c69f161b 0x1b1c2ad87850a2e) (w 0x14f42748b090e8a 0x1e2410e878d04f6 0x17cc2f187870eea 0x1e342d282e70bee)) (q (w 0x1dcc2fb85e30eea 0x2c464a787709347 0x268e3b889a3129d 0xb9c10e8b0f0631) (w 0x1dd43c687890b4a 0x2c3e2fb85e30be6 0x2b4e0b1819115a5 0x2c4e18c891b1611))))) (q (q (q (q (w 0x132a58ac5a505ce 0x1e1c2728b178cb6 0x2adc4668691119e 0x1dcc4d18b0f0f0a) (w 0x2c3e19e84ce9347 0x2bd258cc27b04bd 0xc7c0b087ff04f6 0x2bb62f985f515da)) (q (w 0x169417385cd1236 0x202440185830a7a 0x2c2257ac21d0bc6 0x2c764508b1b8b4a) (w 0x229a58fc41d1141 0x2c7c58d8b21883a 0x17d4576869f1252 0x9ec492821d0bc6))) (q (q (w 0x9ec2c94aed95ea 0x22540c787e095eb 0x2c962d289d29647 0x1012576caed1345) (w 0x156a593c0cd0946 0x145c2658b2992ee 0xb443ea8213031e 0x14f427488331632)) (q (w 0x255c57e85f7106a 0x145c30a4aed95da 0xc843e986a1031e 0x13a440d8b1905a2) (w 0x20640b0821d103a 0x1fbc2fb880b0bea 0x228a576c9a315da 0x17cc5768b2b883a)))) (q (q (q (w 0x1e92576c9a30bea 0x2022596c16102aa 0xb8417387ff13aa 0x2cbe190831902c2) (w 0x2cc610e8b151005 0x16ec20e8aef0ffd 0x2cbc35286c71662 0x2cce10e83ff129e)) (q (w 0xe0a59ac9250631 0xb9c4e94b378ff2 0x104c3fe4b398b4a 0x268c599894f1677) (w 0x2cf64a787ee9667 0xa042c84b339666 0x253c5a0c7f1167f 0x2cba599caed1666))) (q (q (w 0x2cbe107818f1476 0xb459789970fa1 0x137c27a87f51002 0x25d42674b2f8b1a) (w 0x132a5a2c6711687 0x2cbc59d4b4789ca 0x253c3f78b41100a 0x2bb64d18aed1666)) (q (w 0xc6419082e71485 0x290e47e88c10d42 0x2cbe17482eb0c1d 0x1a42599c18b1331) (w 0xd5412a84d50cbe 0x9525a4c6b90dc2 0x107440c4b4b8afa 0x17d4051821d1486)))))))) (q (q (q (q (q (q (q (w 0x10745514a438bc6 0x2c9e593840a969b 0xc6a521ca431699 0x23f40b08b4d92ce) (w 0x20dc4518b4f85ce 0x17cc52188b9103e 0x28c2fb85f50bc6 0x2d4634688fc9487)) (q (w 0x16fa577caef1125 0x19d40dc4b5385aa 0x206c0c9899896ab 0x290c2c64b5796a2) (w 0x254c0c98a2c96b3 0x104c577495387fe 0x141c2ad853712a6 0x1a8418c82e70b76))) (q (q (w 0x1a4446088cf0d8e 0x137c10e80a311fa 0xc641c8860492a7 0x1a840eb8a150ac2) (w 0x186434288cf0d8e 0x283c28b86911182 0x1e540c98b530fa6 0x5544a987531036)) (q (w 0x2d6426f8b5702c2 0x254e52180a3043a 0x28b627584f11151 0x235a552c18b1549) (w 0xc62577c0c30182 0x64c4694b5392ce 0x14ac40f88ab11fa 0x2d6e26f80a30a0e)))) (q (q (q (w 0x2d3647e82e71699 0x203a5adcb5b0b75 0x6e25aec81f09ea 0x186426f8b5701aa) (w 0x28c5528a0f0d22 0x13d458387d896af 0x2d5c10787e90fca 0x2a945078691119e)) (q (w 0x290c4a98b5916b6 0x64c26f8b1692a7 0x2be434888cf16af 0xb2c4058833048a) (w 0x2d66521858d0b7e 0x163a5adc82b0705 0x2d863ea8b5f8502 0x9ca5b1c6b10c51))) (q (q (w 0x13bc5134b65817a 0x233c5af818b1066 0x2d840c58a0f0d22 0x2cfc5ab8832944f) (w 0x96434888cf144e 0x290c4a98b59154a 0x293a513c9a30146 0xa0419a833105fe)) (q (w 0x2c0c165887b16af 0x2d664678b069607 0x13d412a88270d22 0x20cc41b82450326) (w 0x28c2c68b031016 0x72450286249607 0x2d860eb81d50092 0x1a444138b591065))))) (q (q (q (q (w 0x20dc50c818b09ea 0x9ba5acc80b0faa 0x2cfc5ac4b678502 0x254c5138b030b1a) (w 0x254e4d18aed1486 0x1a7c4948b1b1115 0x584173821d063e 0x20b44438891111a)) (q (w 0x17dc2fa85e30be6 0x289e38783489347 0x20543bf89a3129d 0x87458a888a9347) (w 0x17cc4168891111a 0x2d42521c5f70bc6 0xb543d0809d02aa 0x5543024aed8b7e))) (q (q (w 0xc8418c839102c2 0x1a840eb84d30ac2 0x186434288cf0d8e 0x145c48586911182) (w 0x1f7c0c5888909de 0x9143ad821d15da 0xb9c5194aed8ff6 0x16ec4de85dc9607)) (q (w 0xb9c0b08891110e 0x83c572832105c2 0x265e43389970fbe 0x64c4dec96704a1) (w 0x2bb44468889132e 0x20543fd82450efe 0x1a444678b16932f 0x62c444825115db)))) (q (q (q (w 0x2d7c4d684df0fbe 0x9145218997105a 0x254c40a89a30ff6 0x265e497855a92a7) (w 0x24c6274853d1261 0xb1c4d1c27504bd 0x2c5e27789d09487 0x9525acc2ef0b9d)) (q (w 0x14242ad4b6991a6 0x14242654b6b8a76 0x14f42c185ca96db 0x2dc633581a496df) (w 0x17fc5b9c41d1149 0x2d4a5bac78b111e 0x20e410e88fd05ce 0x201c051882116ea))) (q (q (w 0x2d425a9c78b111e 0x22945bac21d02c2 0x22ec2f785ed1072 0x201c051882116a6) (w 0x29da5a9c78b111e 0x1a4430c88ad01aa 0x20e410e88fd16a2 0x201c0518b53167e)) (q (w 0x2d4e410878b111e 0x9ec13583251631 0x20e458a88b2864b 0xb0c58c4325864a) (w 0x8743f5883916ef 0x2dca192c3250426 0x1e2c19288bb0bda 0x223c5a9827b0b22)))))) (q (q (q (q (q (w 0x13d45af43259042 0x233c0c98b0710c2 0x17f45708691115a 0x22ec5a788a496a7) (w 0x2c1a5bcc5eb0bf6 0x2de44e54b078326 0x22b25bcc8b70146 0x233c5bc8861160e)) (q (w 0x2d4c41c88fd0d22 0x164a5a9c8b70146 0x107c4304b7989ea 0x201c13d8b7916f7) (w 0x208419288b716a6 0xc964a9888f0f16 0x1f3a4a9c5f7167d 0x17d42f187c5169e))) (q (q (w 0x2d4e0cd84ce969f 0x2ab25bec2e71635 0x2a5c2dd85db0a0e 0xedc1e88b7d0f9e) (w 0x1f2420e87c5098e 0x24a43df858d09be 0x23f434886c70d16 0x28c4a987b7169e)) (q (w 0x2ab620f87ba87a3 0x196c26443d187a2 0x163426f87c70682 0xf443e589cb0f76) (w 0x23f434888cf169e 0x1db405189530f6e 0x145436143d18f82 0x17d420e87c4969f)))) (q (q (q (w 0xf444a787b296ff 0x1ed43e0876d16fe 0x2dfe2f9859087a3 0x1d0a5c0c0a31699) (w 0x197c26a4b838c7e 0x1efc1c14b858e8a 0xc941e887cc970f 0xbb42a085cc864b)) (q (w 0x121c5ac43d18b4a 0xf0c3184b598b4a 0x187a318c027043e 0xeac2e54b898676) (w 0x4ac2e74b8b875a 0x11fc31d4b8d8252 0x18c221fc3d9087e 0xb8c18c463182be))) (q (q (w 0xb9418d463b8412 0xb845844b8f82a2 0xe9c1d6855e9723 0x2e5613a82609727) (w 0xc6a5cbc2e715c9 0x2c6c3c34b9982b6 0x2e763048b2e9737 0x2e725cfc19304b1)) (q (w 0x1b0a5cec2470322 0x64c2654ba18dc2 0x84c10e87d49747 0x14bc43d8382974b) (w 0x2adc1284ba78a56 0xb543b54ba9848a 0x2eb643383829757 0xc625d7c6b10c1d))))) (q (q (q (q (w 0x2ece1738bb1843a 0xf125dac87f0705 0x92430446f38de6 0x2ee613a8a8a976f) (w 0x22b25ddc515118d 0xd142934bbd8326 0x2f0628181cc977f 0x2f0e01281950371)) (q (w 0xc6a5e2c15d0c1d 0x9d45374bc782a2 0x636012818c84eb 0x1ec2537c53909a9) (w 0x1f5c4a24bc9842e 0x22225e5c7db0e9e 0xeb42ac4bcd8a26 0x14642d54bcf874e))) (q (q (w 0xb0c3c84bd188a2 0x1b1422c4bd3858a 0xcb45638a4e88b3 0x1e9416787e28d8b) (w 0x1eac16787e897ab 0x86c0ae832097af 0x1d7c422894497b3 0x1d94425894497b7)) (q (w 0x2f7e39888c297bb 0x1496292837b0e11 0x2512384cbb7053d 0x6542674bb78436) (w 0x7ec4a24be1868e 0x166c2ce845102a2 0x16b42da83210632 0x2f8e10e855b17b2)))) (q (q (q (w 0xc625f2c67b0c5d 0xc6a5f3c20905d2 0x2f9c4a2815105d6 0x2fae0b0832097d3) (w 0x144c40d4bed841e 0x1d2c3cc894497df 0x49e09382a097e3 0xc6a5f9c59f1225)) (q (w 0x2fa2093c2e5024e 0x83c5084be997b2 0x2f6e4368bda97eb 0x284221fc0f3087d) (w 0x16ba5fbc59f043a 0x58410e8bf9926e 0x112447a4bfb8b3e 0x156c0d484d691eb))) (q (q (w 0x251a5fec53d0b06 0x15842ad83c30776 0x3ac0a6810c928f 0x247e10e891e829b) (w 0x22825ffc2cf1631 0xa0452f4c0194be 0x146c1098a569807 0x301e2f68ae6980b)) (q (w 0x140407d86530d91 0x2562329c29f0542 0x147c4e849598bf6 0x302e47f898e9813) (w 0x9425fbc51317ed 0x64c606c5ad11fe 0x24cc2ac4c0f8a26 0x120c2e54c118b5a))))))) (q (q (q (q (q (q (w 0x1cdc2d64c138b0a 0x302428f8c15919e 0x1a8439a8be2982f 0x1a4446086170d8e) (w 0x2f8e2898193141e 0x27fc60cc9330ab5 0x1b1c5fe84ca9837 0x1cd439b88df0dea)) (q (w 0x207428985ab0e5e 0x2ff62cc84df1036 0x16d260ec2c50f29 0x122c3074c1f926e) (w 0xf7c463448b8d86 0x143c4e84c2187ba 0x116c24984c08a1f 0x11941e584c69847))) (q (q (w 0x309e1a683f2984b 0x135231bc63706a9 0x181c35b4a6594ca 0x135a532ca6506aa) (w 0x133c26481ab0a9e 0x13540d086368a9f 0x13d45bd463789ae 0x30ae4a788069853)) (q (w 0x133c616c8d1141d 0x18ba617cc2b0326 0x4b4618c04b0c4e 0xfa4619c10d0222) (w 0xc5c01381a10a2e 0x1a8c53b81b30996 0x185c30d8619119e 0x87450786930d22)))) (q (q (q (w 0x201c41c819302aa 0x1d9c2c8827b0502 0xd141a3809f10fa 0x30a445b84df185e) (w 0x64446b4c2f9166 0x30be61788ac986b 0xc7a61bcb19100d 0x87432486a3124a)) (q (w 0xc7c32f86a49873 0x153c19e836e9877 0x13542af8351076e 0x1a9446f89750d8e) (w 0x247c011869f0d42 0x30e413780bd01ae 0x160c20f8861013e 0x22b40aa821d0a7a))) (q (q (w 0x17b441c88bb1166 0x137c617858b0bfe 0x153e61488b716e6 0x97a614c91b16f9) (w 0x13ec5bd4c2f856e 0x16422a7c54f0f9a 0x13d41ab4c39850a 0x8ba61ec5fb0b1a)) (q (w 0x66c12a422f847e 0x30fe2f68590847f 0x16b2620c291185d 0x1b1c3524c4391e2) (w 0x311e18e8561188b 0xc6a624c14b01cd 0x18fc39a4c4b82a6 0x16c4499855c8c7f))))) (q (q (q (q (w 0x3136007804a8b63 0xd3251dca3b0641 0xe6c1a64c4f934a 0x31141904c5187ee) (w 0x315610e8afe98a7 0x16fa62bc5e30b21 0x316e2338c598bea 0x176a62ec2930b21)) (q (w 0x318629b8c5f8bc6 0x35a631c2771281 0xa143da4c65817a 0x31a6143877298cf) (w 0x1e52635c5f50b21 0x145c3e982d5123e 0x185c46786a30996 0x64c05182590d22))) (q (q (w 0x107c6344c6d98d2 0x31b440f84f5101e 0x16f4636cc6709be 0x9ec3f74c6f8bea) (w 0x266c6358c6f18e3 0x2052637c81b1016 0x31be2fa8c6f118a 0xe641fe8119098d)) (q (w 0x31ce23385f5073a 0x14ca63ac1191271 0x31cc63a84c70ad2 0x119c63785f505ae) (w 0xcf456e869098e7 0x1e5404e83f304b2 0x31bc2838c7305aa 0x1fbc0c9846709be)))) (q (q (q (w 0x16fc13d87b51036 0xa1463485f508ce 0x316440988ca95bb 0x13ec4e887b49197) (w 0x137c50a8341101e 0x283c6344c598fa6 0x1be434a8c710332 0x31bc28387d318b2)) (q (w 0x316656e88151036 0x31641688c6d0fdd 0x206c56e88151196 0x232e4cd8c6b1016) (w 0x2be256ec2010a95 0x2cfc4654c5992ce 0x118c1c148cb8bea 0x5dc11e833498d3))) (q (q (w 0x31b62108818847b 0x1352637c2970b21 0x23bc3b949499292 0x31d60b0831e98e7) (w 0x208c2ed82e118e6 0x1c542ad85370a7a 0x274437c86f50d52 0x232c40c881b103a)) (q (w 0x31de4a9880b043a 0x1fbc63cc2d11631 0x1a844ba84cb0326 0x208c2ed82e118ea) (w 0x314c2ad85370a7a 0x20640b0881b103a 0x254c405821d1196 0x31de6398c770fa6)))))) (q (q (q (q (q (w 0x27412c491d923a 0x1fbc3ca819318f7 0x145c3e982d105aa 0xc8435088c11036) (w 0x58463b821d123a 0x254c40588cb1032 0x31de3548b34923b 0x206a48ec91d18e5)) (q (w 0x247648e8c7389de 0x94a63ec5170ab5 0x13cc2af4c7f92ce 0xa142c74c81877e) (w 0x25242af4c8389f6 0x164448e8c66990b 0x321e4e5880e923b 0x141c5a3c193168d))) (q (q (w 0x207c2108c869913 0x20644778773123a 0x1bec378491d9196 0xc7c25a855e8df7) (w 0x1d1435486c7190f 0x322e29e8a030e8e 0x322a579c3c315e5 0x20743da821d124a)) (q (w 0x205c20a880f09f6 0x322e26f88231032 0x137c646c35109a9 0x28bc3b94c8f903a) (w 0x168c2e54c918842 0xc7c25a8c849927 0x1c0c3da86a9043a 0xd441ab8c8f09f6)))) (q (q (q (w 0x321a642c81d09be 0x1ed435486c7043a 0x174427d87470e8a 0x1014648847d101e) (w 0x207429e8583190a 0x117c1fb4c8589be 0x208c6428818990f 0x207c2c98c8b124a)) (q (w 0x202c48e85e30be6 0x6ea642c8cb12a6 0x1aa418c4c8b8406 0x18da647c21d0e8e) (w 0x8741e184af1876 0x30ee2d18944895f 0x2c242e885a11601 0x10f41f94c958a7a))) (q (q (w 0x32661a186e0992f 0x2d3a64dc0cb102d 0x83418f4b4f8a12 0x168461d4c9d85d2) (w 0x327e11083209877 0x328631686250091 0x1dca651ca771035 0x32141438819082e)) (q (w 0x3212652c8171196 0x121c2574ca798ce 0x14f42c185d10abe 0x1a9449486c7103a) (w 0xa1c3b98c750d3e 0x232c40c87531022 0xffc64285e31046 0x207c6528ca7043a))))) (q (q (q (q (w 0x254c405891d0be6 0x14f41e18636895f 0x9c6514ca98b06 0xffc3a988110c6e) (w 0xa1c3b982eb043a 0x207c29e86ff190a 0x19cc40e85830be6 0x329c4a9880b095e)) (q (w 0x24742f18823194a 0x182404a8b489947 0x19dc55a81b9004a 0xf0c654860f0e06) (w 0x204429e85830abe 0xbac1ff8753101a 0x1dcc651871505d2 0x178c41184af050e))) (q (q (w 0x87464288cb1032 0x17cc40f8ca5194e 0x20744a9880b123a 0x207a257cc8518e2) (w 0x12bc48e85f318e6 0x1dca257cc8518ce 0x12bc40c82870842 0x2402257c8cb190a)) (q (w 0x313c1f948cb98fe 0xcba55ac467123b 0x159c2e14b49949e 0x113c3ca45678b7e) (w 0x3943da817317fa 0x208c1ab836909f6 0x300c2f788190816 0xa042578821167e)))) (q (q (q (w 0x64c5bb87ee989f 0x208460484cb0fa6 0x16641784c67895e 0x2a2c4114c718a7a) (w 0x1bd4494871518e2 0x20444058c670de2 0x13ec3da84df0ea6 0x20842c3881b0a26)) (q (w 0x16d2638c287095e 0x12c62b087350962 0x1aa432e8c330639 0x56c22785b50e76) (w 0x2c6404882cf0f2a 0x640c987ef1286 0x132460484cb0fa6 0x12c2639c7531022))) (q (q (w 0x28041dd8c730dea 0x8742ad853f0ac2 0x176c0a589be8963 0x17b42da843d098e) (w 0x14dc29e83b71046 0x1cd438a855b0ac2 0x14f460d4c858d46 0x9ec2c885ed1046)) (q (w 0x1bd426581930fde 0x321610e84df190a 0x1216241848505e5 0x962651c2930b25) (w 0xfdc35080911182 0x1074220881517d2 0x10f440f85fb1032 0x16bc289850d0a3a))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c40688110b5a 0x64c25788210b32 0xc6c5ec8b2e97d3 0x94405080d30dc2) (w 0x1cec354869504b2 0x2034408819317d2 0x2cbc18d4be98ea6 0x28406986e1194b)) (q (w 0x3292653c25904a2 0x34e04a80d30c12 0x183c5978b8d0635 0x34c12985790dc2) (w 0x2f645f38ca70322 0x1cec49486a90d2a 0x2fa440d40d38e5e 0x9ec3f782850f6a))) (q (q (w 0xa0440582870ee6 0x2fa604883f6971b 0x307c2be843d04a6 0x1a844608bef1422) (w 0x58420e8321102a 0x17b440f8819043a 0x1dcc5c688230bd6 0xa1c3da880b0fde)) (q (w 0x2084142828104f6 0x17541354b8d895e 0x164c1b28ca7880a 0x205c40a880f07e6) (w 0x180420b841d0842 0x10f45c684af1032 0x14f456688169953 0xd5c40e84190b06)))) (q (q (q (w 0x20842cc84fb101e 0x1ed42c98acd895e 0x27fc39780d31252 0x32a42f688230b32) (w 0x1d4c40688110a9a 0xc4c5c684af1042 0x10845bc880e8ea7 0x2cd2655c5fb1032)) (q (w 0x2b343da8b35843a 0x1cbc39d89290d52 0x1fbc4118af513fe 0xc4c65487530bda) (w 0x32ac40f84af1042 0xcf450a4753971a 0x1bd41f985931036 0x27fc20e8735102a))) (q (q (w 0x17bc2ff88231032 0x10f45c684af1042 0x28543a9880a942b 0x2b345fe87b48ea7) (w 0x32ac40f85ed1046 0x16d43978929171a 0x285625788210ea6 0x2b360b0821d0641)) (q (w 0x206c3da8c671016 0x2064210880f09f6 0x32ac40f84df142a 0x1bd439d86a9171a) (w 0x20843a985b50e6a 0x2fbc5c68593095e 0x32ac40f84af1042 0x31c464d4753971a))))) (q (q (q (q (w 0x164c405881d16ce 0x207c3a98773171a 0x164a50ac80b0bfa 0x105440b80cb189e) (w 0x1d4c3b98b8d101e 0x17fc40c85fd103e 0x31ca50ac80b142a 0x28042ad83450a7e)) (q (w 0x1cdc37a86c70992 0x144c10e85b50e6a 0x13ec40d87b5103a 0x2084224841b101e) (w 0x9b25b3c4df095e 0x2ff606584090baa 0x642cd859d144d 0x132c2d685b5071a))) (q (q (w 0x1c4c4ba87310992 0x1ed440e85130962 0x105440784fb1036 0x137c5b38bfd102e) (w 0x204425286010b26 0x1d4c3b98b8d101a 0x12bc4108a150626 0x144c642438d8a9a)) (q (w 0x207440d87b50963 0x2036257882109f6 0x289e2c2853d1495 0x1cbc46f84df103a) (w 0x2fbc257882113fe 0x12bc41085ed1046 0x20642c9880d101e 0x2d9e5c68a15071a)))) (q (q (q (w 0x205c5f7c357145d 0x20343a9877316ce 0x28541c688190b26 0xd5c205438d971a) (w 0x20362708aea8ea7 0x13842c1853d09a9 0x10546488816942b 0x164c27a880f06ae)) (q (w 0xe3440f85fb1032 0x26dc4ff438d971a 0x2d9e5848aeb8a26 0x2e8a5c6c33d192d) (w 0x13b452b4bfd89de 0x2444a14c4f8a26 0x31c647b831c98cf 0x31ce1df84e713c9))) (q (q (w 0x942642c2851281 0x24a45424c918d2a 0x96457182529937 0x150429d89449953) (w 0x83406182f29957 0x166c2d64cad8442 0x83438c8945195f 0x32be2858cae9963)) (q (w 0x25121fdc33d07f5 0x9aa659c2e905d6 0x64c0d94cb584f6 0x27e460a4cb789de) (w 0x16424fcc19309a6 0x144c5ae4cb9871a 0x1a4446784cb160e 0x12bc4108193141e)))))) (q (q (q (q (q (w 0xa143da881b09be 0x2c1e65c82870ee6 0x16325aec4ef17c5 0x187a583c38d160e) (w 0x14343614be38dc2 0x295652a85b49977 0x5dc0b482fd1691 0x32f61c68b3e9693)) (q (w 0x137c5d1c5131745 0x1a844ba858d1036 0x20841c681610642 0x8741438773095e) (w 0x202c65c82850f6a 0x12c440d4cbf997a 0x202c2578821103a 0x32e414287b5197a))) (q (q (w 0xe3465f88190b1a 0x1b8404a8252895f 0x18bc30786070963 0x330605086e0997f) (w 0x2304661c25904a2 0x24421e83f6998b 0x332614288da998f 0x309a665c3570809)) (q (w 0x554612879508d2 0x245c12c4ccd8296 0x27449e8794922f 0x2f466689170122) (w 0x106440b4ccd8816 0x202c40d8193199a 0x23bc3b9802d197a 0x20544e5880f06ae)))) (q (q (q (w 0x203c636838d160e 0xe3447787731396 0x2c1e1758cbe901f 0x12be40784af103d) (w 0x12bc3da82851971 0x203e1098a54895f 0xe361c684af1679 0x12be10d81630641)) (q (w 0x1b0a59ec1631289 0x16bc2d683930882 0x32e62ce85ae98db 0x2bc0704cbd8882) (w 0x17b462e4ccd82e6 0x33462f588e2999f 0xfd22c7c5eb0b1d 0x14f44cb4cd3815e))) (q (q (w 0x24406b4cd59612 0x3366059893c99af 0x336e06b80930c11 0x132266ec4451289) (w 0x173266fc74112ea 0x17ec2c64997932e 0x131421a8a9299c3 0xf403e807f12b2)) (q (w 0xf62fd83cf06e6 0x16ba549c33d07e5 0x1b02663c253198e 0x1c62671c441089a) (w 0x240238cc2210a32 0x13dc2c74ce59236 0x33a637b89fe99cf 0x1632675c4e119a9))))) (q (q (q (q (w 0x13ec1ab4ced8bda 0x33c654c8ced19df 0x33ce2cd85110b59 0x68a67ac9751811) (w 0x7fa67bc6070cd2 0xc04198832f14e2 0xc0611a8a1e83ff 0x287e23b85290b85)) (q (w 0x94a538c19309a5 0x1b843038cf9812e 0x7ac26b4cfb8336 0x19ac30741eb83de) (w 0x33fe24a840899fb 0x24419e898304b1 0x119c680c3f707e6 0x132c1c783489a07))) (q (q (w 0x4e40714d05899e 0xb8455e40e381ce 0x180c35683489a0f 0x342e58783f29a13) (w 0x944686c57d0b59 0x32ea687c1990a3e 0x18242d6844708ae 0x25c052857d13de)) (q (w 0x32e265dc25904a2 0x29a44c84cb9888e 0x145c0cc84ca9a23 0xfee04883fa9a27) (w 0x34562cd850d0b59 0x64c123809504a9 0x2436167890c9a2f 0xf044948aaf0b9d)))) (q (q (q (w 0x16b4627872f0772 0x13b44cb853b0a82 0xee62cc85850a26 0x16ca3cfc79f0705) (w 0x230439882510afa 0x346e2cc8a7e9a33 0x3476053809d0efd 0x1fe0de807f0381)) (q (w 0x2c2268fc6f50995 0x12ac2e54d21924a 0x24a4270853d13ca 0x12ae39b86c70e5e) (w 0x235a09fc13f019d 0x58c18a829f03d2 0x1e0c207878083d3 0x104c44948d78efe))) (q (q (w 0x105c4424d23883a 0x235c691cd23110e 0x349627084d691af 0x14f4693c72f11be) (w 0xed41d985d89a53 0x34b6167825c9a57 0x16ac694c5831a51 0x20b42fe888c9a5f)) (q (w 0x20c42fe88a29a63 0x17bc2fe88b89a67 0x34de2c1880c9a6b 0x34be28985991a5d) (w 0x132a69cc38709a1 0x34f62898d3b89c2 0x229269fc695150d 0x14743644d419546))))))) (q (q (q (q (q (q (w 0x20b42fb888e9a87 0x20bc2fe88989a8b 0x22c42fe88349a8f 0x20cc2fe88aa9a93) (w 0x17ec2ff88369a97 0x20ec2f588369a9b 0x17cc41c4d4f9a6a 0x17dc45b4d51906e)) (q (w 0x34f26a8cd510bfa 0x1f926a9c51319d2 0x1f9a6aac833042e 0x1f7a6abc835042e) (w 0x1fb26acc82d042e 0x20e26adc7eb0bc6 0x35766ad821715fa 0x357e41782170fc1))) (q (q (w 0x358644785f31119 0x358e45b85e31171 0x228a6b2c44f0ed5 0x9aa6b3c8a50be6) (w 0xae41304d698616 0x35b628b88ac9ad7 0x306a6b7cbff0fbd 0x167c1c64d718a26)) (q (w 0x16642898cea9ae7 0x35d627d81bc99d7 0x160c17485450b99 0x35de2f98cc88a8b) (w 0x35e631e87411825 0x33aa499c9330b55 0xbd41354d7b924a 0x35fe28d89fe9afb)))) (q (q (q (w 0x16526bcc53d1af1 0x4fc1364d818bda 0x144c60a8d3c9b07 0x6f403f8242982b) (w 0x4fe09f86e48487 0x16d2628cc5107f1 0x10f42648d858dee 0x361e1fc83f7067a)) (q (w 0x1e026b9cd730b59 0x29826c4c47d080a 0x15626c5c4491b0a 0x2b742ec49499292) (w 0x36364c685b295bb 0x145c0cc8a471a75 0x5841df8c46948f 0x363e186854a988f))) (q (q (w 0x176a6b9c2b91ae5 0x16642e54d918616 0x9bc0a2826a9b27 0x70601f81c09b2b) (w 0x365e19f8343118d 0x29426cccd1518d9 0x160c3c34a5189c6 0x7026cec78d1b37)) (q (w 0x138c26d41c180fe 0x368615d825e9b3f 0xcba4dbc9b71635 0x10d46134ac99592) (w 0x368e2028b2706fe 0x145c69d4da586ae 0x3444a04da78332 0x369c4bb89e49b53))))) (q (q (q (q (w 0x8f417e4dab8a2e 0x138c2654dad9592 0x36c628989f89b5f 0x36ce42d84151129) (w 0x36d63fa84150ff9 0x2d4a6dbc8830705 0x17ec2ca4b538686 0x2bf42df4db989ee)) (q (w 0x36f6048893e9b77 0x312619080231891 0x25aa33ac67504a1 0x8740d94dbf8be6) (w 0xf6c5324dc189d2 0x58c3074a6587b2 0x370e18c832105c6 0x2a2a6e2c8130705))) (q (q (w 0x35346994dc78532 0x37262fd89ca9a67 0x10fa530c4e314c1 0x13d401e443f8b4e) (w 0xc062968300807b 0x1c82513c4e1144d 0xa0c38247218e9a 0x372e0d383248e0b)) (q (w 0x2f725f8c79d17e1 0xcec6104bdd90f2 0x308619b8d088677 0x36b25d1c4e91745) (w 0x9f46be4d0984fa 0x2c061d58b009b5b 0x122a557c3ab155d 0x160c498448b8756)))) (q (q (q (w 0x2bbe00e8aee9263 0x32aa579c3a715e5 0xb245a44cab875a 0x12161d584849693) (w 0x365a6c5c4e31b15 0x2e4c4a34d97866e 0x32c61108cb0928f 0x12aa178cb8b05e1)) (q (w 0x9f454544ab8b06 0x373e22f85ba9b9b 0x2ed26e8c29b1b71 0x1f40df4dd38a5a) (w 0xdd41018a28837f 0x133c283833d0ae6 0x64c30c88cf168e 0x1a4412c437589ca))) (q (q (w 0xe6c21a8bb49453 0x101404883f907ee 0x2ed423980b49bab 0xcf41fc83f3086a) (w 0x375451488cf099e 0x223c20281930496 0x137c456878b083e 0x1f3427a835710c2)) (q (w 0x1644143858d09ee 0x13c43924a299856 0x243e48781648e4b 0x3662615c0ad1ad5) (w 0x1cc412c82511982 0x11044a24dd59182 0x27fc2d78dd78a3a 0x1e826ecc5991a2a)))))) (q (q (q (q (q (w 0x347440a8ddb95a2 0xb840688259119a 0x2b4440a4ddd8326 0x11043d0894505ca) (w 0x16b42d7851d089e 0x377430b87351a2a 0x2f64104820f0fbe 0x1d6c6ea86a117d6)) (q (w 0x64c170884110ca 0x113c68e810c95a3 0x376e170812d1bb6 0x14746eec44d0b69) (w 0x1f7c6ed89451bbf 0x2fac5ec8209041e 0x185c30d86a30e6a 0x167412888150d26))) (q (q (w 0x1d6c2be859f0b36 0x584068884110ca 0x35a40acad10326 0x401280a1018a) (w 0x22346b089ca95a3 0x1f1c06985ae9bb7 0x21c44238761115a 0x326c34f4de18f0a)) (q (w 0x19140624c9b9202 0x2a1c47f85b2818b 0x16ce28f81990b3e 0x191628f83411b19) (w 0x2c026c6c53d1651 0x276a6f1c21f0416 0x2943704de5857a 0x1cc44f782529bcf)))) (q (q (q (w 0x17ac4554de99182 0x17b43c64deb915e 0x17b44184ded8f06 0x17b43af4def9076) (w 0x15d42d64df18ed2 0x37d62f687ec9be7 0x37de2de83a10b7d 0x5544cc4df98bc6)) (q (w 0x34341294dfb813a 0xd2c23983f29a1b 0x134e28984d29bfb 0x37fe45584f110bd) (w 0x37fc27784f310b5 0x380646882589bff 0xaf41a6839d1481 0xfcc23983829483))) (q (q (w 0x1f22520cde51482 0x380e3e387cb09c2 0x381627284ef1161 0x381445484e91155) (w 0x2c244014e039c06 0x37f41c14e07900a 0x1f0a520cde51482 0x1f14704c7bb082a)) (q (w 0x383629783829c17 0x20c4707c415104d 0x225c6a9889c9c23 0x384e44d8899112a) (w 0x38566f280530705 0x218c70bc4210f19 0x1f1410e88a29c33 0x385411581da9c37))))) (q (q (q (q (w 0xaf415282ab0282 0x201410e87b29c3b 0x22bc2cc8b089c3f 0x1a8449489751746) (w 0xdba710cbb10d3e 0x33ac3e44e2386b2 0x38963e387cb0f9e 0x1f2c3e78d530f91)) (q (w 0x20ca713c7c70f9a 0x1d0410e89751a7a 0x38a62cc8b0919aa 0x38a441d8e211011) (w 0x1f2c55988049c53 0x38ae38381da9567 0xc62716c53d1ae1 0x23ce45c859911e6))) (q (q (w 0x28f62778a3d1761 0xaf470a822903b5 0x38c629e88b29c5f 0x38ce3e689ed1c55) (w 0x78a5b8cb71165d 0x374a71ac2bd1c2a 0x285a0f1c1e31c1a 0xd445654e37850e)) (q (w 0x237c4948a1516de 0x38e617082a49597 0x22cc55889211175 0x64c26586f50e2a) (w 0x22dc15e8c3709de 0x141c7198203115a 0x379470a8e351c1a 0x36345a34921857a)))) (q (q (q (w 0xa046be4c3789de 0x385449081da9afb 0x379415e81e3057a 0x10f44c041e39c2a) (w 0x38ce2c287fc9243 0x24b62cc892d1761 0x13bc0ca834709a5 0x38a451e88a89c6b)) (q (w 0x64c4014a3d8626 0x33ac4044e3b9152 0x38f671d8e211002 0x8a441981930fe1) (w 0xe0a71fc2bd03b6 0x144c4544de59bca 0x380c7108a3d1c83 0x3892721c1a70a9a))) (q (q (w 0x20da712c2030456 0x2d1a714c8351c52 0x22e44028ce999d2 0x38a451e88ab1162) (w 0x28f670185a91c4e 0x80c7128e3d1c7d 0x389615e8ab303b6 0x38a62898e431001)) (q (w 0x94412c80a90dc1 0x1b0c18c86a11182 0x2014479850d088a 0x1d9442588ab111a) (w 0x20da479ce2910f2 0x20cc41a883b19d6 0x141c0f0820311e6 0xaf47128e27147a)))))))) (q (q (q (q (q (q (q (w 0x29047178b190b52 0x2ac46f2838503c6 0xaf470a89ed1c56 0x8ac29681e0870b) (w 0x2234595878883c3 0x78471c838491e7 0xaf470a8de513da 0x22240518784870b)) (q (w 0x2cae6c68d3a947b 0x200440188090a26 0xc64478899099d7 0x365456a80649b1b) (w 0x32561dd8c949bcb 0xacc11e82f71591 0x369c2708b28847b 0x2ca615c89c49593))) (q (q (w 0xc2c45d853d1591 0x20e270ac517042e 0x22b41528e1505ea 0x21fc1c287eb1166) (w 0x2b22712cb29100e 0xa141354ac98a2e 0x20e44568e151c53 0x1fac4038e250566)) (q (w 0x2ca443f88b3070a 0x15841df88a69c2b 0x13ec6fb88630bea 0x4042a682431b6e) (w 0x145c37a87150556 0x20243f682171b4e 0xa1456a826b0616 0x138418982c11652)))) (q (q (q (w 0x14cc2de41019c2a 0x40445a85e31bf2 0x40670a82c10a9a 0xecc44185e30bb1) (w 0x31a42df4243876a 0x90c16085e31bf2 0xe1408088af18d3 0x2772080ce150486)) (q (w 0x36cc44f42438582 0x36ce20a87d893bb 0x389618982171abe 0x2b24715cdb30fc1) (w 0x389629e8db51c4a 0x1f8c717c2171591 0x389629e8e250ffe 0x28ac27683bf13c5))) (q (q (w 0x222c450885d0332 0x278e3f388031aae 0x1fec71eca610fe9 0x1f7c53087d89c7f) (w 0x1c4c4ba8e3f1592 0x279271fc4e10ab6 0x1bd438a87e3077e 0x85c6ac87d914c2)) (q (w 0x278c270853d1c7e 0x2040df49e38626 0x2a0c05c8125030e 0x10144ee408189f6) (w 0xc4c040835713c6 0xaac07f814307e6 0xe8c1ce8399054a 0x11dc2fa85c30a0e))))) (q (q (q (q (w 0x17141608b291bee 0x2722040c243070a 0x25b442941bf8bea 0x101443584150487) (w 0x21bc1d883b3050a 0x40404082c1037e 0x17dc11e40819c2a 0x24a464a4101852e)) (q (w 0x2b246d586f1040e 0xb8441984e11b4e 0xa146f2826b00ce 0xb040df88310a7a) (w 0x1d541c287d5106a 0x4043f888251052 0x31a441d41bf9652 0xcd2080c101037e))) (q (q (w 0x14cc11882ab022a 0xa5c2fb85bd0b7e 0x204080837d1056 0x2062a68e150582) (w 0x4060c989f5168d 0x2d1c08ac8d11199 0x23c44ff41bf8326 0xe8e14281bc847b)) (q (w 0x278e107818b03a9 0x2a7208bc11704c1 0xc4413549f58332 0x32562f28d2a98d3) (w 0xdf429a8d7710f5 0x38fe10a89449c2b 0x1efa4bdc03b12f5 0x34ac4414e159c2a)))) (q (q (q (w 0x371453188829c87 0xdf41da859f0b32 0xe8a6e2c3810766 0x1efc70a823509ee) (w 0x2ce4435423590f6 0xb0c20288131056 0x21dc5a387f9056e 0xc6a1d1c3b10766)) (q (w 0x1bd41d14e1585ce 0x27fc39787351252 0x52c10d831c8747 0x10144358aa9155e) (w 0x17342648543067e 0x1aa437a8545150a 0x1cbc39d87351252 0x204c41582e713fe))) (q (q (w 0x33a43fc82b70586 0x13d443b88530b06 0x21bc2fd857109be 0xecc1da85990746) (w 0x20fc3ac83b1075e 0x220c2f58d2a8747 0x141c0ec83a31a57 0xcba0ecc3811ba6)) (q (w 0x33a469543a38502 0x34ac58c87f89a57 0x17f45af4d2b8a0e 0x76469588769c8b) (w 0x21ec1c08ba71ba6 0x2d7c12041d9846a 0x1741d783b50ae2 0x14d42f981a700c6)))))) (q (q (q (q (q (w 0xb04082405d86fa 0xe0403082a5055a 0xbd4572882a8483 0x28641c6824105c2) (w 0x2d1c37c86a90d2a 0xaaa2b8c8770ff2 0x45e15d8567022e 0x31a22b3c97514c1)) (q (w 0x9ec08b8b19058e 0x14d402e8c950ae2 0x1841be81d90fba 0x8d4283887b00c6) (w 0x119c25e405d90e6 0x18e056827480c3 0x16f208bc0b304e9 0x190463641d9856a))) (q (q (w 0x77615881dc846b 0x2b412ec27904b9 0xec41d9840484eb 0x15c615d82a48a6b) (w 0x9625afce390631 0x14d44354c698316 0x2b8e5718a0e992b 0x34ae202841510d5)) (q (w 0x34026e9c2b71631 0xecc6954e47887a 0x21ec2fd886f0762 0x39245bc88529c93) (w 0x21aa724c59110f6 0x297c4374e4b8832 0x39361408e4894bf 0x13d442985351c95)))) (q (q (q (w 0x21ec1d783b50ad6 0x375449a456b80ba 0x20fc3ac83a50326 0x17cc43f859910e6) (w 0x15b410185eb1106 0xebc1da8e490b16 0x17ec437816100ba 0x3934415887b0ad6)) (q (w 0x17413d87f880bb 0x15ae1428e4880bb 0x39242b5805d0f7d 0x174143877c80bb) (w 0x11fc5dd405d9c92 0x27ec12380090996 0x29dc5b5825104b2 0x20fc3ac83a50326))) (q (q (w 0x25d4460869f1252 0x1b1c35186730d42 0x17410e83190d4a 0x172c21385ae8ad7) (w 0x1c4438989290e62 0x35c4439456d8b32 0x21dc29e84e9043a 0x2d1c439458b80ba)) (q (w 0x21ee15f85bd0a0e 0xe342c5824110fd 0xc62120c2e105ce 0x21ea2c5c95115f6) (w 0xc641c686a112ea 0x160c496887f162a 0x87429e858b0fba 0x390c43b824100ba))))) (q (q (q (q (w 0x21ee6be838c8483 0x24d663680950c81 0x20aa57dc41710dd 0x250a120c241167e) (w 0x253c3fc4b6b8166 0x13bc60b42418482 0x1743ee88731777 0x220c2fb887f0b32)) (q (w 0x390e5bb82410bde 0x39261d983b514c5 0x14fc18e8c671865 0x1e7c2ad844f02b6) (w 0xb3c354865d0d8e 0x1cec39b83c30776 0x16b452b87dd032a 0x204c2cf8c17182a))) (q (q (w 0x220c2f6886f1c92 0xe041be85131c5a 0x8741208759074a 0x13a458c8e431056) (w 0x1f76439805d10ee 0x319e173894d1635 0x21bc441881302b6 0x17d42f182bb0f3e)) (q (w 0x21dc3ee887f05a6 0x390c415821d1632 0x90402e838106fa 0x16842d18af28fbb) (w 0x280c60982e905d6 0x14f42af840510d6 0x1d641d883b309d2 0x24a42f18883107e)))) (q (q (q (w 0xc8435286c70d3e 0x21bc0ad805d043a 0xdf41c0879f0bea 0x21dc12085f71056) (w 0x234c5348cba9c5b 0xe9427781930a26 0x21fc02e883f0eb2 0xdf41c0879f1c5a)) (q (w 0xdf643987dd0ff2 0x95a1c0c43d154d 0x354c43b4e2d94d6 0x1fe4439819300ba) (w 0x69465b4e438fba 0x393616082a49c97 0x15ac17082e7071a 0x21bc41584df10e6))) (q (q (w 0x21fc2fa85f70b26 0x1f743fc82411c86 0x21ca1bec28706fa 0x204c6e28245181e) (w 0x220c2f18a6310fe 0x1741d983b506fa 0xdf63ee87f90482 0x2bea2b5c2d50b85)) (q (w 0x21cc289887f0bea 0xdf43be824100ba 0xdf420b877c95f7 0x371406985aa9c87) (w 0x17fc43f88831056 0x390c43785f50bda 0x20fc3ac83a515f6 0x1fe41be877d0482))))))) (q (q (q (q (q (q (w 0x144c43940d38fba 0x1a8439889ff0fbb 0xecc25f814b0642 0x17b4441843d075e) (w 0x17fc415805d043a 0x90443785f510fe 0xdf43be841701a6 0x94a069c53510d6)) (q (w 0x90632086e10132 0x9721becde704b1 0x5cc196425d8162 0x10431844bf84fe) (w 0x18c628d85ac8083 0x2bee28c84570b69 0x16d213ac2cf04e9 0x14646ee4de78a32))) (q (q (w 0x390e58488769bbb 0x1d0439887dd0b59 0x1f76441859900ba 0x220c2cc805d1c86) (w 0x38a43df4e439c92 0x390e72182e101a6 0x17444187dd16f9 0x214a3eece431026)) (q (w 0xebc1d98a831a56 0xcf406987bf0762 0x16b439a86f50992 0x390c409859f0a26) (w 0x32fa541c05d09c2 0x1df45f58d2b841a 0x1d641d28a011506 0x30540cd84e1107e)))) (q (q (q (w 0x49c39b86c70d2a 0x7f4122873b0d52 0x167c28985ad0e5e 0x1fe402e8e431026) (w 0x2aa41708a06874b 0xe9443785ed0bbe 0x1aa43ee83b3076a 0x167c28985ad0e76)) (q (w 0x21cc02e8e431026 0x177e4a183a590ee 0xecc20280b118c5 0x1d6606987bf0762) (w 0x1d6443383410485 0x177c43b84e10992 0x34c3df83a504ee 0x144c2d687350dea))) (q (q (w 0x90e439805d1b8a 0xe9610b851b1835 0x672069c0d30f7d 0x34820cec0050cca) (w 0x27fc39785df9252 0x220c2f785d88ccb 0x144c27084c88eb3 0x25d41b6833d10e6)) (q (w 0x304c429874109f6 0x14f429a886b082a 0x34c1d883af0b32 0x1d6202ec05d10ee) (w 0x90c41583b3076a 0xec402e8a5e8763 0x34c121882b052e 0x90e0b986ee80bb))))) (q (q (q (q (w 0xfda1d8c163193d 0x19ac59743b5815e 0x1bbe15f82a48a6b 0x170a3acc2771341) (w 0x17dc0ec47bf857e 0x1f7614280d283b3 0x1fe653089770ab1 0x204e06984fb12f5)) (q (w 0x214c415c4fb1339 0x20fe64a80d3082a 0x214c233841110cd 0xebc1d98813097a) (w 0x204e02e887f0bea 0x34c27d841f10a5 0x21fa069c8130efa 0x21bc069805d12be))) (q (q (w 0x34e3ee8c95107e 0x17d4069806110cd 0xebc1d9883f10de 0x22c202ec05d10fe) (w 0x11c43cf406189ee 0x2ed2069c47508be 0x223c3d6847308c2 0x50e0a182a6875f)) (q (w 0x303a1d9c3f71115 0xc823bec5750af2 0x16f23eec579137a 0x204e6b087df174e) (w 0x20fe04883f71479 0x378439d81931921 0x69c2ba85790b5e 0x64c41f48538b52)))) (q (q (q (w 0x20fe2bc825104a6 0x34545e5838517e1 0xe3410782eb1152 0xc845ec8be71202) (w 0x185c35187351c2a 0x1134220844f107e 0x160c0688853087a 0x16ea41fc05d02c2)) (q (w 0x133c2838e050be6 0x95434888cf09a2 0x15e471d88b31152 0xfdc19e80910496) (w 0x214e41f858307e6 0x190c3138ad10095 0xe2c1e386cf0d9a 0x186c3768111096e))) (q (q (w 0x83c10e821b1436 0x161412a87dd0d26 0x171c175842102c2 0x190e2bc809d1196) (w 0x6bc619801d01ad 0xc845ec838b074e 0x1bb43518111096e 0x1a4c30b8a1b0c36)) (q (w 0x94c174818b0322 0x27446585c70c86 0x22ca2e3c1610af2 0x10f42e387a908ea) (w 0x222c41f858310a6 0x247a2e3c583083a 0x190e2bc809d18fe 0x1b362e385831141)))))) (q (q (q (q (q (w 0x19d62bc86750371 0x223241fc41f1115 0x37244584853883e 0x190c3d4486790ba) (w 0x11bc2c1883f10ce 0x17ec514486788ce 0x1b3443388b290d7 0x28c462a46cd8b06)) (q (w 0x24405183b290cf 0x64c576825490df 0x17d42c684df0af2 0x160c43785c71142) (w 0x22cc36685831152 0x1df445446cd8b06 0x21746e488739162 0x1b342e385831142))) (q (q (w 0x171c2c1883e8b8f 0x185c21e8ab8907f 0x21fe0c98d0090ef 0x185c68087350701) (w 0x38ec454825109e2 0x20fc2c1824b0af2 0x2c5a2e3c6cd0b8e 0x13bc26546cd8a2e)) (q (w 0x220e429885e907f 0x25ee42b841f1109 0x281e20f841d10b1 0x2da2518c5831069) (w 0x15e40c984ef0a26 0x2a0e4a988b294bf 0x9b2554c9891165 0x20d2568c32b0652)))) (q (q (q (w 0x171c2c18a839506 0x2c5e49083f695db 0x144c43789210995 0x38ec4548e0314be) (w 0x160c12585750a9a 0x2612437caed034e 0xfdc1f98091067a 0x62412849218af2)) (q (w 0x28c46a48b3e8313 0x171e2e3858310de 0x1f24437c82b10b9 0x26141ad8da4930b) (w 0x160c2e38585112e 0x23fc4ff4a318b8a 0x17d4459851304a6 0x1f2445482850b22))) (q (q (w 0xfdc04885791462 0x2c9a518c5830b8e 0x10142c884350976 0xd6c3e48357050a) (w 0x171c44b85c5130a 0x261651885830b0a 0x160c3e480611339 0x21624c2c9850b8e)) (q (w 0x10744454a31883e 0x2bb62c188a1130a 0x15e44ff88ff15f1 0x22c463588b30a26) (w 0x22a41428aed1b72 0x171c2c187c91116 0x1a3457c45c7930a 0x2616160893a8d1b))))) (q (q (q (q (w 0x36da576c067165d 0x11743cf4bb588c6 0x49421b81069797 0x13bc54e41078236) (w 0x14ac45788b90326 0x10de2bc85bd0a0e 0x296e10e8a5b0fb9 0x17cc45388b902c2)) (q (w 0x22e25f8c5c70bea 0x386427a8c7f8c86 0x32462e387cf01a2 0x16ec235845d1b6d) (w 0x229c45781010a0e 0xb543d7858d1922 0x15e445a8bf1086e 0x10de2e3883b0f9e))) (q (q (w 0x16b42d78d151bad 0x86c0fe8735024e 0x1a2c30b86a10412 0x64c4668dd50fba) (w 0x213c3b485750af2 0x32460b085c71102 0x5aa1c2c05d0709 0x174032416b80ba)) (q (w 0xbde02e82f680cb 0x24424f0c05d13c1 0x174115491180ba 0x26d602e89b48457) (w 0xbf254bc05d152d 0x17438042fd80ba 0xe0e02e83828e03 0x1c12114c05d0451)))) (q (q (q (w 0x174383470580ba 0x293e02e8a4e8e0f 0x8ba362c05d0d89 0x1745ab422f80ba) (w 0x2d2602e8b4896af 0x290264ac05d1a11 0x1740f14a4180ba 0x23ee02e88fa83c7)) (q (w 0x3832684c05d1c39 0x1744bc4d2180ba 0x78602e81e092f3 0x22ba02ec05d1bc9) (w 0x229c1c2838d1922 0x171c45d883b1923 0x22e43be88ae9b8b 0x22ec6e285fb1baf))) (q (q (w 0x171c21b87cf0b8e 0x1cd453f88a69b8b 0x94c45c86170bf6 0x37143d7809d0c86) (w 0x20ec3e785750af2 0x37162e384371176 0x2482648c5c71921 0x137c23488af0326)) (q (w 0x22e46e488629bc3 0x22bc5ae8de5883e 0x32442c68de11122 0x20ec440884f0ed2) (w 0x15d453f4c918b8e 0x171c63f883a94ff 0x29f405e840a98ff 0x372461e8863005a)))))))))) (q (q (q (w 0x22d42c3889d18fe 0x185c39a8a7f114e 0x1ebc04e815504a6 0x10dc45d8dc51922) (w 0x171c41d87cf0af2 0x22e221bc2850502 0x17d42fd88bb0c62 0x1cd43ee8161114e)) (q (w 0x242c41d8617041e 0x15e43e782810316 0x171c21b87ed0aea 0x2fb441d4c7f850a) (w 0x242c30b86a30502 0x171c21b87ed0af2 0x371614287ce9923 0x22ba648c5c71922))) (q (w 0x141c2c684df13a2 0x1b346f24de1918a 0x378444888af0b8e 0x15e44858691119e) (w 0x324445384370fda 0x648cc7f0b8e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994134176776196),(23,9740061028098951421956),(24,9740205143287027277828),(25,193140408490553001469529890820),(30,8892344063958369763480),(32,129662496644457852039274513),(42,846773498580009104),(43,14942214005766452543494),(46,12550865040),(48,128104446951526),(49,106115020071065),(50,11678236816),(60,128451320029296518781566984),(63,127555698237585),(64,842266049587937393),(71,124824616366432827151122451),(85,207993874909093293629307404292),(98,1801487131961647122),(105,139103053717532),(109,6789194545579070529687),(113,828749752879448200),(116,46850487745575044143079474),(128,3984960646211776692265),(131,56826376431345803499569292),(138,196266785415204),(139,117110941851805),(147,96725650673923516201844767),(155,126940679326662691903455254),(159,1148535565274251415),(161,9371954918369281933499),(166,85837127659277656353087508),(181,123706736386205),(193,1008911880453062808),(196,4686035995256739479588),(198,89464347790447414392070149),(206,163423802844818829279664062468),(207,1393944955634238029669111417719568725748793348),(209,161631296618535),(210,161635054764071),(223,3984960646212179370025),(224,1044945077062148248),(236,139104060186811),(238,1062955627482316973),(240,8892253984817318969484),(241,102815948316796),(244,234973840262091569683185329389895085646608710825459716),(245,13208400238713585934383),(254,3383611),(255,9445881515048862974136),(264,90673421170501635002310673),(273,1582186420220897410657437207363590),(276,869297544299389085),(277,132503030833310),(279,132503030800542),(282,4237311749177155977445416408010090299873443846),(286,176480140107884),(287,11363649242107861958661),(288,8052879209406021828298318966472708),(289,58337681405925716353327257),(295,160950945412883540674370338836),(302,117110606307481),(306,139100368904340),(312,104465953972377),(314,99517413433497),(376,34897455101275552323147618288940118525485949198342),(377,311984466277949301900057903110),(379,106115691405456),(380,139102516387993),(382,12953575568),(384,8892253984817319059613),(402,66498742336053757865033852),(413,32039744327098153717252100),(420,11953868503918762827780),(426,179226167279687),(427,1638599),(428,1753287),(442,70620430169689414883485036387135561769),(445,14942340130748496445506),(446,983017480915911201266231123974),(448,208922041376893),(449,1786060),(450,12550774941),(454,1523770),(465,1153027620231151792),(466,38388006967750141697073197),(471,1135028610454421532),(472,1441214009675620369),(473,120956212002900),(474,120960574529689),(476,172884213875433254147497424774968233033734),(482,12396644407632368042000),(483,12396716465226405969936),(484,9445746396615486808224),(488,14093884494345543311407),(497,14647120165776485146642),(509,120960573808661),(510,1139534415078654100),(518,118210788769887),(537,128150638308093626264731674),(539,9371779250491257954329),(541,1139532766214004890),(543,124826276785104381853261853),(556,2150173130585465956269840052797468),(578,240189082819596848264240037894),(581,8032096675049588280127517135863814),(583,12913153249393756520478),(591,1144037465621479638),(592,1008928926708973726),(593,1144037465621479582),(597,943348697831747054072993980513),(599,1441205211434917905),(600,983017480915911186971438923780),(607,7121298999746992775321),(617,107599010140684363212816420),(642,15237560104519016996906),(647,13134563722822712401961),(658,2271899778577775274351287710793772),(666,89162965020890133151481862),(674,14093884496543895527471),(675,13503584177088541573166),(677,16108085422),(679,9298208420038216753177),(691,15385071002865149583433),(693,1139540462862180509),(694,13614269152277721628763),(696,139100973129909),(704,1945622117152866354),(708,1801509128167538774),(709,314470017836881974026100383785),(711,140203907678392),(728,309521886228302930911781584944),(729,37782658519623655907237908),(739,69826974752793),(744,1720444884026638398),(745,169882936098924),(751,15237839337042702377063),(769,1751936540138848260),(770,3300651862799550348130901652447504217611141126),(771,1769950938648330244),(772,1787965337157812228),(773,3166831054731380136533392319818619277612728324),(774,14794766178158820032578),(775,14610172612439680614406),(776,1842008532686258180),(777,15089787958356128956422),(778,1878060425221546020),(779,3449141),(780,3481897),(781,3514653),(782,3547417),(783,1860053724232826930),(785,3252489),(787,3219725),(789,3350797),(790,14351918195407746891782),(791,14462598659850004201478),(792,1711436586065731629),(793,14794640053176776130566),(794,129660319644891343849947155),(795,3991994022093162792972664185696610467493052422),(796,14757800630218742456338),(797,1441187618846269481),(798,1878068122742308914),(799,1715938536156971058),(800,119988322805682997972582406),(801,35969712390458991895093273),(802,309521885896220996391800479789),(804,3449113),(805,3121433),(806,1711436586065731685),(807,3186971),(809,28683330126454147512456834814838538996538088325138),(811,3416349),(812,156683964022804),(813,140754468700269),(814,3547421),(815,3481959),(817,756690502862282780),(818,55615273738284695477387367),(819,3186983),(821,3252519),(823,2941225),(825,3449129),(826,35969380295019720815706120),(827,3547433),(828,3186987),(829,3219755),(831,3350827),(832,3416365),(833,309516445619203623138613297164),(834,3481901),(835,3547437),(836,11252865191024542220294),(838,25692071982258723467034649),(839,4612235504314728464413),(842,3547445),(843,3547451),(844,15975429841075831193626),(845,106115422945461),(846,121510733250747),(852,3547457),(853,3187015),(855,3219781),(856,3252549),(857,3318085),(858,3187055),(860,3252551),(862,3449161),(863,2292174757820739162940198795452420),(864,14499618272979467206722),(865,14610298737421724516418),(866,64986884103286065670234272),(867,3481969),(868,15053020595190753755202),(870,1603343596529229865),(873,3219821),(874,119697676230353639839383581),(875,3416405),(876,3449173),(879,1080956277935153192),(880,14647012061241271173124),(881,118210252054681),(882,17114292378),(886,3514721),(887,139100973129901),(889,1947311891813782304172406491709446),(890,3449189),(891,3121509),(893,13171506753864769265734),(895,3449191),(896,869297544030847129),(898,102815948415129),(899,97318390276254),(900,8052894075869057124839230208524292),(902,9408852908468268949664),(903,11990861078954968186946),(907,12949965645805820968966),(908,20771479616322655426023469252228661254),(910,4612235522459287830578),(911,9408924968811890999441),(912,50776581704429685593735172),(913,85838345315541998721253396),(914,89464237222574612355031048),(915,1603411766451937316),(916,111225344855152482161532973),(917,13134590744420476624937),(918,1080965622911205428),(920,3416445),(921,10957874945921974403120),(926,3137845),(927,111225344855152482161369129),(937,14430044310),(940,139100369035433),(958,4612222008912230391849),(975,119860458913820),(991,1139540462862295213),(1006,4390617852658932023328),(1020,2292184664666116057855129167724617),(1030,108203546859990918712041510),(1031,309519165960714326864380141609),(1033,626463554157837648549011685420),(1034,35227077439593934576872123788106735641),(1045,1646761),(1055,13134590746619499847716),(1065,1080980466318254105),(1075,107900798693564821878898713),(1077,1135039612349767804),(1079,11342233672),(1081,8855000170761793478697),(1083,169889378574458),(1085,1581114),(1087,8117526716334215700521),(1089,1080980472224153625),(1118,1441214007528112173),(1119,8707705472689861009553),(1120,3416373),(1121,208915598770235),(1122,1153060608667295957),(1123,262470492037476332790507159556),(1124,17614319690375003757726382730969661444),(1125,29318849481636657039089684),(1126,169328750534692),(1127,3481957),(1128,2924853),(1129,1391671665465532452),(1130,3166903197251826208489209282301500629522104324),(1131,123159665344664),(1132,2629929),(1133,140753663099049),(1134,12147957908),(1135,3383655),(1136,2941285),(1137,140753663074473),(1138,17181769909),(1139,828759099802067089),(1140,117110337872025),(1141,14295670937),(1142,77380144799411771899379857),(1143,2097305),(1144,3121473),(1145,1080987070099554416),(1146,37783433305407044301864985),(1147,2924865),(1148,209461327675424),(1149,15101305045),(1150,169328750534676),(1151,3121461),(1152,1441205211435089945),(1153,101167217746073),(1154,1387164214124494889),(1155,1387164214527172649),(1156,1387164214124494893),(1157,1387137825644060713),(1158,117110136479901),(1159,1947304454500553425822304321011718),(1160,123706736386201),(1161,1711436586065502237),(1162,3121467),(1163,16019595419596077100335112),(1164,238047824592916),(1165,3137857),(1166,1153060607593455816),(1167,11806425149668885504025),(1168,66498778927765541917990948),(1169,12752191511),(1170,1507391),(1171,3137895),(1172,3383679),(1173,11806353092076257017885),(1174,314474553264290115616936280105),(1175,3137905),(1176,314473646385435442063478226985),(1177,1661896990164615260),(1178,34712057849259261767232851214418659736563721871366),(1179,209461327560736),(1180,139103322153108),(1181,1153060607123488925),(1182,123709353599124),(1183,14295400517),(1184,14362804376),(1185,1482900),(1186,2150158270771006118235229424582662),(1187,500914421643819640010762882085025894088710),(1188,292188005484524000307753648198),(1189,122610177507483),(1190,1724914395571945504),(1191,2097333),(1192,4685968426419525935152),(1193,2072769),(1194,1157541660923265108),(1195,1157524068602740788),(1196,1085491220020011168),(1197,954858789118541908),(1198,139103791751321),(1199,139103792013496),(1200,139104395657385),(1201,2629917),(1202,106115221594285),(1203,2629941),(1204,85838345315523856779345932),(1205,1153060609002537133),(1206,13490389161),(1207,110513066680473),(1208,139101174431925),(1209,103366241099929),(1210,3416421),(1211,3023205),(1212,106114751733918),(1213,963886881912307737),(1214,101167217877149),(1215,106114617516182),(1216,1607853794636169308),(1217,1391669466240679972),(1218,1153060607123480733),(1219,140754603065537),(1220,16980123832),(1221,11342651542),(1222,1715930838636208196),(1223,208915598639163),(1224,1711437685778587693),(1225,127554691473544),(1226,117110136447129),(1227,2576168112700828914875934930616368),(1228,2398315446753187594260),(1229,16980443361),(1230,1900713),(1231,13490364585),(1232,139100570427565),(1233,12953551029),(1234,140754468577477),(1235,8892375579808234807432),(1236,633893310308972270357711093904),(1237,176475173322772),(1238,1153060607593291949),(1239,140200283406486),(1240,17114833128),(1241,106115422945430),(1242,140200686117008),(1243,14056991003448674074683),(1244,12349259839),(1245,139102516387988),(1246,176475173437476),(1247,1441256888481480736),(1248,117110337872029),(1249,117110136447133),(1250,12617949353),(1251,1153060607593193629),(1252,1153060607928795293),(1253,17181843657),(1254,742854090684827965437199548428),(1255,1153060607593242781),(1256,13134568226422339772457),(1257,14093884496543493054526),(1258,1153061707440644286),(1259,1148557008301646014),(1260,140204712886460),(1261,120409141239965),(1262,123159665246308),(1263,12617998511),(1264,102815948316816),(1265,90673421260580225223573545),(1266,111225861386506744800010320),(1267,139101174407337),(1268,106115490029737),(1269,12544348970109400285204),(1270,103366643671197),(1271,208915598639155),(1272,139100368904345),(1273,725165861937872960),(1274,3984965149811404062765),(1275,3837377668280903680036),(1276,37782916828106974120288297),(1277,1720444882952634419),(1278,11585127269531094761514),(1279,208915733127276),(1280,111225344855152483302383633),(1281,115457101755155197662519358),(1282,14352044320389790793794),(1283,123158724780057),(1284,123709756727494),(1285,1153060607593291957),(1286,132506252288184),(1287,1387155418031357977),(1288,37783433354953237272592409),(1289,209461327675440),(1290,13208440776058035019846),(1291,14429913241),(1292,1387141124380270633),(1293,3514649),(1294,119859250946199),(1295,1139543210634739869),(1296,17181450393),(1297,118210252177561),(1298,1556633),(1299,108203546837467422882717769),(1300,1153060059246944380),(1301,107598567396306945705582628),(1302,7047028777),(1303,14430027929),(1304,1008916274136915993),(1305,1441187619047448601),(1306,1337604827618082848),(1307,1157564759190519904),(1308,139104395632809),(1309,31434469602905265302405128),(1310,954846690597576725),(1311,11843318661459831234596),(1312,117110539133085),(1313,16980123829),(1314,959370087072440477),(1315,34155954888285161131450388),(1316,17181253785),(1317,108203214782563847118708809),(1318,4612235516962535153732),(1319,106114751766686),(1320,108203214751036999385817126),(1321,1143983582974189677),(1322,37783101313563760603562032),(1323,37783433377477285340905520),(1324,9371995421074818834541),(1325,628911625511125072506209509408),(1326,132504104665257),(1327,37783322697008991370027028),(1328,13134568225872584286281),(1329,140203706269883),(1330,267898183950914175001258628602374615798462124728041476),(1331,905332389907341465),(1332,1715930838636208164),(1333,37782916828106975730884644),(1334,1049447025274388617),(1335,108203214796076295335501894),(1336,107598382910851808959569961),(1337,139100369002653),(1338,12752167062),(1339,89464680070535919931039752),(1340,76776087754003974177947832),(1341,9372081019709342351544),(1342,16020111928430140967780360),(1343,1711436585864273949),(1344,1711436584387567645),(1345,8322334784),(1346,14093884498194169839678),(1347,1387141124380196884),(1348,1008859096646262821),(1349,17114341560),(1350,111225344855152483302449200),(1351,131949784834093),(1352,684576283438653464),(1353,14765695045),(1354,968375085693083784),(1355,17114325136),(1356,140202833797318),(1357,92362533871653),(1358,3984965149811404062756),(1359,1044956623343788230),(1360,121510733471942),(1361,141304223498304),(1362,94561557094437),(1363,208915733127260),(1364,106115221127270),(1365,13577880060690558484528),(1366,900812290155413529),(1367,2576128491667288936085706539925510),(1368,17114300603),(1369,1080962877890625573),(1370,1153060607929000136),(1371,756688303839027224),(1372,230905831440476),(1373,103365905588333),(1374,12752068761),(1375,209460522156052),(1376,4612235508163019046932),(1377,1153061707172241598),(1378,106115624018070),(1379,118210252177567),(1380,34156213151735780800331821),(1381,124829523547186387865100389),(1382,11806425167262682259481),(1383,986392784616775837),(1384,141300197499030),(1385,8861301564168602421879240508575940388307591143430),(1386,12550865071),(1387,1391679362986295346),(1388,36876591299175193877299220),(1389,1153061707440677054),(1390,1153061708447334591),(1391,7121289991998519247008),(1392,1387155418434150425),(1393,8052879209406021828303816793202694),(1394,1441187619047579689),(1395,9445881507354093740192),(1396,7010591496113241112604),(1397,1724948484660797541),(1398,119689006269629702058008582),(1399,215425143324316050159313223684),(1400,262463237301822896465588043780),(1401,2292174757820739162940200003551238),(1402,1900725),(1403,107598567364772951415431204),(1404,1387155418031472665),(1405,1711436585461456925),(1406,141304223744064),(1407,89464679944432381115793433),(1408,2576128492272046993798200480104454),(1409,11806488200064876650521),(1410,13134550210373489336356),(1411,3434487636977423559423958423668939653919064068),(1412,14093884496544566927422),(1413,115458024155419724357287960),(1414,124827199257433100461260824),(1415,1603389776219381796),(1416,140747689328664),(1417,38387896287281848531796016),(1418,4685981958109330366512),(1419,13171934616721499832428),(1420,1540277),(1421,14093884491596093177915),(1422,115460680486561389589545019),(1423,123152148111385),(1424,1144037459110830105),(1425,963864884028973093),(1426,14093884482798926413883),(1427,1144037465285910726),(1428,102816485286045),(1429,314470926117855854012699901988),(1430,1008892082800304153),(1431,119688341966159519812812806),(1432,54406347864595531068506153),(1433,19647000139807061178581012),(1434,1441253043412148265),(1435,119860459110452),(1436,14093884482798926438459),(1437,963869282008465433),(1438,144295842289536806560234485344763241545734),(1439,2097345),(1440,140749568475188),(1441,1878058225996693540),(1442,1337626270712234020),(1443,13134568225872584024105),(1444,9445602261634053841053),(1445,1387176308752285716),(1446,4685765761137155244052),(1447,119687825596956837415600194),(1448,2398342471100536193044),(1449,13134550210372683866117),(1450,11400556238304780255240),(1451,1153027620096811168),(1452,14093884494344469569567),(1453,119860459208768),(1454,170159960854643537020378042922129953071110),(1455,1441255247401459760),(1456,27404360062709763976092039114932252269254893764612),(1457,2662669),(1458,1556503),(1459,38388007008284187544035390),(1460,32644834507255022082097172),(1461,14295670941),(1462,13134590746069945851940),(1463,14093884496544566927454),(1464,2576118583008228204384299392303110),(1465,1135030259721871385),(1466,279803767727964067984755073044),(1467,12953493677),(1468,16174883000),(1469,1135017065582338073),(1470,14093884491596093202491),(1471,16980517048),(1472,38386531012023421849829401),(1473,1724945735411712050),(1474,14130737445697665949766),(1475,119860459012136),(1476,1860053724232704050),(1477,1720444884832141391),(1478,14294949957),(1479,1441187618846138393),(1480,14094172729670101770343),(1481,1657386792259280944),(1482,106115490029716),(1483,11806488200064876781609),(1484,1441205211435089949),(1485,115458024155414773132386328),(1486,172876403707595627457809703618777637322758),(1487,1387164214124421140),(1488,2150158270771006118239079124484100),(1489,107599010140683813456879657),(1490,864785694038827049),(1491,1139541012483776624),(1492,11363951037709325606936),(1493,9334903776744562720792),(1494,119860996178004),(1495,11990734953972924284934),(1496,1441214007528112169),(1497,11806488226453558616105),(1498,9372085521659903320190),(1499,144294678971646624732516993322805027389446),(1500,17114341557),(1501,4612235519711112437801),(1502,1134975279375392805),(1503,7383104138712895625479751568236588),(1504,1342133714939117611),(1505,89464348029139843910148101),(1506,980472087565787576298069237766),(1507,1441187619047464985),(1508,6346436628220253446184),(1509,9335065932722917834780),(1510,954831848063475796),(1511,1657386792527921231),(1512,14020088513050473832525),(1513,869298644078395420),(1514,8264992624863697272860),(1515,8855288435223476666396),(1516,1441187617638129681),(1517,554629177676250378731163729936),(1518,594245072691046850945888796688),(1519,229256563884091),(1520,13134550210373489074181),(1521,8377618127575923776207526853394436),(1522,11031504262140027600902),(1523,1441221704109383721),(1524,14765694997),(1525,1441205211434975257),(1526,11806353092075116109849),(1527,14430044313),(1528,636377956316819455641118908441),(1529,1711436583582261277),(1530,309521886043776919736875819033),(1531,309519165702428369790238531609),(1532,4612235508163824451616),(1533,309519165554831899202425266201),(1534,13134590746619499946025),(1535,12148121757),(1536,106115220947040),(1537,1843393),(1538,37783433377475084706750505),(1539,1148541614803312800),(1540,13134644787616005070889),(1541,169882935853115),(1542,4612235516959112183844),(1543,37783433377473433627410473),(1544,37783433377478385121165392),(1545,14093884496544365551703),(1546,4612235519711247114276),(1547,4612235514763310112809),(1548,14056927951404959334448),(1549,38388006967750141965828144),(1550,7121294495048188510236),(1551,4612172457769041264672),(1552,25390246441303524050518020),(1553,9445881507354026614944),(1554,9445818456958840709280),(1555,120960574914760),(1556,11843381714603527905339),(1557,842274297536028825),(1558,1607831799772512281),(1559,102816686710957),(1560,1582216129875072045033178003456004),(1561,25942680003083386629978382538154258800297690316804),(1562,12961311729172319095035640455412973574),(1563,314470926117851349310339678249),(1564,2097321),(1565,2576170576490284032236265043787782),(1566,16175079623),(1567,17114603704),(1568,102816485318825),(1569,176480005865580),(1570,3023169),(1571,2292179711696774707174586888618009),(1572,96720854660121570302099465),(1573,1441205211435089951),(1574,9887797121270665052173),(1575,37783433377473435439538224),(1576,14295826580),(1577,202864257794080),(1578,89464679944441726964629529),(1579,17114833080),(1580,1445702213187289113),(1581,139103322153148),(1582,17181352089),(1583,140204713033918),(1584,140204712640623),(1585,117659892261016),(1586,10330856742414945779720),(1587,38387564200831634362466336),(1588,1387137825308483604),(1589,16980385976),(1590,980563363679120083354257047618),(1591,17181450409),(1592,1607820805260312608),(1593,111225861386506744732852297),(1594,11806353092076257017881),(1595,238056615977008),(1596,16980025517),(1597,1387137824704405529),(1598,111225344864159682825420845),(1599,9482770469904873594905),(1600,111225344864155832655675433),(1601,17181515945),(1602,14362681496),(1603,139102919499924),(1604,13135149190224514818089),(1605,101166412267569),(1606,13208765037980454551655),(1607,1724940784052453417),(1608,76776124431261605189459993),(1609,14093884494345342271579),(1610,1153027620096778397),(1611,14295793757),(1612,982954919263072627079889969158),(1613,314474553264218049226805329945),(1614,11806488226453558517792),(1615,1441214007527866385),(1616,1582216129874555527191914881269764),(1617,15570739353),(1618,980545229865414659283519406086),(1619,1157565306396786872),(1620,119997251088368065889599494),(1621,2576145827663652890332513010057222),(1622,171521090038356221333438534353362356461574),(1623,208915598811243),(1624,517249969199395741771411336494911381028870),(1625,21103644591356310488466182758950109190),(1626,1556661),(1627,89464680070535919931039782),(1628,208915598630941),(1629,63144577091456966753701091441725644806),(1630,208915598680155),(1631,51176860029092451087105306344711831556),(1632,119988322805688494725439494),(1633,119997251088368065554096134),(1634,126045163706886331727814662),(1635,114859317017074624975249458),(1636,17181843625),(1637,14899929288),(1638,7859182271293958594710),(1639,140202833518745),(1640,140203907260585),(1641,990909029164490905),(1642,314473646385435442613838135344),(1643,10330847735215691055112),(1644,123709353795741),(1645,65968618528933230322821002277857312772),(1646,170158797617887948390144828080598986915846),(1647,1724938037890949188),(1648,16175136993),(1649,118781573940590636859768898),(1650,1724931987959431193),(1651,140203907285161),(1652,38388006945228295068098601),(1653,628927946231050820324992352292),(1654,17114661089),(1655,15637995689),(1656,140202833797289),(1657,208915598762029),(1658,15385147564608570368041),(1659,19948973304261589440970756),(1660,1387137825643929619),(1661,8053089726611606117099180201844742),(1662,10883930309550351187974),(1663,140202833797270),(1664,8117526716334215700516),(1665,76472860084782366611382308),(1666,881511234799957217769599303684),(1667,11342651455),(1668,132503701921949),(1669,13135072689504190767140),(1670,14020912673431214268436),(1671,14020912673430744506413),(1672,38388006945228844823846948),(1673,13134590744420476690477),(1674,208915598762085),(1675,11363649242107258019859),(1676,15385147566806989709348),(1677,1711437685778554909),(1678,954846687443263509),(1679,1896074823731028004),(1680,139104127500461),(1681,123159665344537),(1682,108203214796077944535818278),(1683,115154538258862062290378790),(1684,14056991003448674394150),(1685,3434468581164875986866982012495876718248116228),(1686,828761848849604756),(1687,38388006967746293205270566),(1688,1157541659983642688),(1689,141294761148480),(1690,141300197212272),(1691,13208440776058035019814),(1692,13134568224771730415652),(1693,13134590746619634556964),(1694,13134644792563942072356),(1695,1950091077801508884),(1696,1157548257858814016),(1697,1010196855010600906639956099138),(1698,1157541660788949056),(1699,1157542759495286848),(1700,141294761197632),(1701,141294761181248),(1702,141302344581184),(1703,141295700803648),(1704,141295566585920),(1705,4686036006804967432228),(1706,864785694039244849),(1707,864785694039261233),(1708,7822284272946888998961),(1709,1157519670690938924),(1710,77680568234652642405392433),(1711,7896071249241727221809),(1712,1157541660789178452),(1713,1157557054086283376),(1714,5756068766866727477272),(1715,1157548257858945120),(1716,17114292408),(1717,842274297536028820),(1718,1134975283402481709),(1719,954862637341638700),(1720,38388006967750141697368112),(1721,14020376775865171681388),(1722,110513268064425),(1723,16980517033),(1724,2576168112700828883344689084383282),(1725,55615273738279747003916336),(1726,1581243),(1727,1711437685778685997),(1728,140203303641272),(1729,963874786211225752),(1730,196271215050844),(1731,7858979576871845167205),(1732,891796295479115800),(1733,37782916823603376439337033),(1734,38388006913682204338290733),(1735,140203840626879),(1736,140754603065531),(1737,14093884498194169970782),(1738,1507487),(1739,262473817026211141840734928902),(1740,980563363679120080605477978178),(1741,83571407511576),(1742,139648178249752),(1743,108203214751036998446268454),(1744,139100771778741),(1745,9371954913972779024582),(1746,1144037465084567752),(1747,13134590743870720876589),(1748,14362804249),(1749,314470925970277396722475245613),(1750,12953542825),(1751,13134568225872584187940),(1752,37783101295547711215804457),(1753,900814489984360492),(1754,963880283500453940),(1755,139652608131198),(1756,132506252148905),(1757,1139531664621289536),(1758,14294753301),(1759,139104395690157),(1760,89464680079549715785760804),(1761,8032626513990533241755717719015430),(1762,139650392899624),(1763,17114341529),(1764,16175079625),(1765,66498742336049359281422377),(1766,17114341545),(1767,1153060608667246805),(1768,132506252026009),(1769,12550840493),(1770,567611759686263561220191520715571594469382),(1771,76775644550206613690425385),(1772,517250301749810843667535316035428029693958),(1773,954873630243553364),(1774,1711436585461620813),(1775,1711436584656314445),(1777,21103786607843360405955800021114101766),(1779,1711436585461579853),(1780,1878069770264682516),(1781,141295700803684),(1782,1157508675574431768),(1783,1157530665806987328),(1784,141295700672519),(1785,208915598860396),(1786,1157548810836099116),(1787,140754468577468),(1788,140204712763580),(1789,2398315446753187569689),(1790,117111747322013),(1791,131954817966121),(1792,196266382622740),(1793,16107503721),(1795,115461271021070226872057908),(1796,963880282695147560),(1797,1008923977698312232),(1799,900825485100638272),(1800,1008916280579383360),(1801,9372081028506306920484),(1802,1441221704109482016),(1803,1143997876692328521),(1805,8855446054062535483441),(1807,8855247895676850700337),(1808,628911323058264203968731586601),(1809,963884682957062280),(1810,37222724812863249621064071310218141761),(1811,9372081028503219535908),(1812,1556649),(1813,963880282963583020),(1814,6247291675579370342920940937314324),(1815,34156213151735781605679149),(1816,1134976933408153711),(1817,963869284827586612),(1818,107599010140682712871411717),(1819,1761433),(1820,12617998399),(1821,98962891939877),(1822,881473760903485799113733873716),(1823,144294678971646624732516993322805295824902),(1824,68727060930662),(1826,16175136961),(1827,7858781405293094281252),(1829,6004321185579912243887040643842089),(1830,139100973129885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296182,get4 s2296182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d26f0cc09115d 0x16326f2c89d0b0e 0x22ec4678de109be 0x1f3c4858c910d22) (w 0x10dc3f68c7f050a 0x31b221bc5c70af2 0x2fac28586a10e62 0x1f7263fc21d1422)) (q (w 0x22dc456821d0326 0x1624272887e9923 0x37ac68a860d082e 0x113422088791096) (w 0xc842d7821d087a 0x15d430b86a30e6a 0x17ac0b08c910b8e 0x31fa2c4c4370bc6))) (q (q (w 0x21c43b088470c12 0x28404a81931566 0x15d42bc825304a2 0x32442c4887f8496) (w 0x10dc2f585e302c2 0x31fe3be889e8b13 0x178c2c488a51146 0x162621b85ed0bd6)) (q (w 0x49c6f0c3850719 0x28404e8663197e 0x1aa434a825304a2 0x1cbc39d87b103fa) (w 0x37cc1108217041a 0x1f2c3e686df1422 0x1ef43dc874d0f8a 0x178c2ba85790b12)))) (q (q (q (w 0x162621b85ed0bd6 0x20e46f5cc0f1065 0x15e42c487b71a9e 0x17bc2f185c70aea) (w 0x8743464589886e 0x94a346c8b7111e 0x1a844608731126a 0x28445f587dd0a16)) (q (w 0x874432875b1082 0x58434688f3083a 0x1a3606885750af2 0x20b249ac41d0f81) (w 0x171c6f78e05883a 0x1a3634689349c1b 0x24d64518c7f0f89 0x383463fc68d114a))) (q (q (w 0x17ac2f785e30b12 0x162614284370bda 0x16ec706c43d096d 0x136270cc5070aae) (w 0x1aac33383550346 0xd243e486ad0b0e 0x132c1dd83bf0032 0x11f470c85590992)) (q (w 0x1f3462f85dd0a6e 0x163414284df0f8e 0xc6c10e820d05c2 0x233c36386a30642) (w 0x1a4430b88df0dda 0x162421b868b0d26 0x1ec2333c16107ca 0x24ea70cca9b154a))))) (q (q (q (q (w 0x32443e64e1d85aa 0xa143318e191c3a 0x199c1298251013a 0x5842a685890af2) (w 0x2b6c2978b868ccf 0x85c17088c50f62 0xc8418d8e1b043a 0x11d45964e438a9a)) (q (w 0x3182724c5bb118a 0x318618c855b05c2 0x85c3d88e1d0f1d 0x39242838c61043a) (w 0x2eba721ce4302aa 0x54462a8d0503ee 0x2ec40c98bc3196e 0x22b4648821d17b2))) (q (q (w 0x390c3b3887d0f9a 0x1b1c351858d09be 0x1a4430b8619119e 0x15341f28589086e) (w 0x387433146678cce 0x161c4594baf9c32 0x2ebc5de87cc9923 0x199c1298251013a)) (q (w 0x199e14285890af2 0x10f461980130221 0xe3c3d585bb013a 0x132c2678e1d0a0e) (w 0x1d944558ab30fd2 0xe0a5dec24b10f2 0x16ec6e78e4388e2 0x2ef2727c58d0ac6)))) (q (q (q (w 0x393c3e5820f17b2 0xc6c17081ed18be 0x186c46786a30642 0x199c34986910c2e) (w 0x163426f843702c2 0x2745d74bbd8b12 0x2ef45d7c25304a2 0x1f9a5dec5890af2)) (q (w 0x1f22728c7e10b0e 0x226a729c7bb1b5e 0x22dc5148c919922 0x2acc39388c49453) (w 0x1f12393c8a31156 0x34c728870d041e 0x55472485690a56 0xc6c18c840b0296))) (q (q (w 0xd5c62f82e104ce 0x1a8c39389cb1c9e 0x137c3488617119e 0x92c2bc8baf0b1a) (w 0x28a45de84370b12 0x15a614286670b12 0x199e2c48579175d 0x1c3644a85871151)) (q (w 0x1f0a393c5871125 0x227a514c7c90b0e 0x161c44c4baf8326 0x99c62f4bbd9162) (w 0x2172724ce4f0816 0x1f22727c4f109ca 0x394672787bb09c6 0x395642e8419112d)))))) (q (q (q (q (q (w 0x15e44608731198d 0x106444a4e578aea 0x246272dc85b1cb3 0x37cc6c3873b0122) (w 0x1c326f9c6df1233 0x2b9a72eca290efa 0x2fac0a5889f08d2 0x87432187a70642)) (q (w 0x37cc3e34e5f8efa 0x395c3508e5f1be7 0x15e42c684df1cba 0x15a42a68589086e) (w 0x21dc4904e5f850a 0x22ac559887784a2 0x398612585750af2 0x398e42e858710ad))) (q (q (w 0x1cd42678b8d0b5d 0x9443488617119e 0x15d42bc870d0326 0x64c43b4b8d89be) (w 0x227a43bc5750af2 0x21dc42d8e658842 0x10dc5c68405092a 0xd5c2c684df0ad2)) (q (w 0x1f125c6c5891396 0x101424a8e678842 0x2e343dd8a291cd3 0x10dc73089cb06ae) (w 0x163426f8e5f0ad2 0x209a2b4c2850b12 0xa043db4b8d8502 0x39ae14088309cbf)))) (q (q (q (w 0xa0441785871069 0x39be2388b5a9cdb 0x4c079870f1a09 0x2740ab8111021a) (w 0x233c3cb838d099e 0x10f423a82bf0c36 0x1a4c34887d51cd6 0x145c68189210b7a)) (q (w 0x199c28385150a12 0x20cc41c81010326 0xa045418829104a 0x15a426f83e50af2) (w 0x16342a684fd06b6 0x144c08046678b12 0x1c3e2bc8833106a 0x199e2b486670502))) (q (q (w 0x39aa541c281106d 0x2e3420284950842 0x199c54189cb06ae 0x15a47368589086e) (w 0x15a614285691cbe 0x12544ea8267080d 0x534307466790b2 0xe340d086b1013a)) (q (w 0xafc65b8d050f42 0x1864467843d05aa 0x16ec2de87df0c36 0x141c28b86930d22) (w 0x222c0c9810104a2 0x15e444788651112 0x2e3601280270036 0x132c28385bb1921))))) (q (q (q (q (w 0x1a32682c70d0326 0x318272fc54d094a 0x1b1c10e85bb0a0e 0x318630b86a30d22) (w 0x12e4738c33d1c45 0x341446b8193099e 0x30cc3d244b98e1a 0x1f8c0fb85bd05aa)) (q (w 0x369c65b85070a2a 0x227c436843d0202 0x12e44ea8c611142 0x1a4c30d85790bba) (w 0xb8434888cf0c32 0x185c351821d062e 0x226c4ea88a48973 0x35418b82e10972))) (q (q (w 0x185c351841d0826 0x945c680a315f2 0x15e400d8023004e 0x137c2b4843701a2) (w 0x153427e835b043a 0x131225cc5890b1a 0xc5c203814b06ce 0x12544ea82e104ce)) (q (w 0x107430b889f0d46 0x28f4444870d04a6 0x13f425c86750326 0x3442bc854d043a) (w 0x163426f8569086e 0x53461844b98b12 0xe3c04e81550222 0x2d4c26787a1071a)))) (q (q (q (w 0x1f7c21e82d5057e 0x16ec2de861b119e 0x1a4410d820f0412 0x94433a85070d26) (w 0x222c0c9802d0202 0x1d6c6ed888910aa 0x15a42bc888f10ca 0x19d62c4858d09be)) (q (w 0x2b7624a8add13a9 0x2e365de841d1146 0x107c4bd841d0ccd 0x2e3427a83570826) (w 0x15a421b84b90cea 0x221225cc5890b1a 0x222c44385871532 0x52c21e8ae68ccf))) (q (q (w 0x1a8c39a83210b5e 0x227c51e82530c2e 0x397410e8e5f181e 0x16a406885750af2) (w 0x2054351831a8ceb 0x944333861702c2 0x222427a819306ae 0x2ef2333c579111a)) (q (w 0x28f627a88f315ba 0x281a573c41f1cc5 0x28f41ab8ae71532 0x34425c86750cce) (w 0x16242c68569086e 0x1f1456e8a288973 0x107c3dd84f5083a 0x15a421b84b90f82))))))) (q (q (q (q (q (q (w 0x251225cc5890b1a 0x19c26c80f303e2 0x2a5c29b82a1053e 0x27542ec835105c2) (w 0x53441884951532 0xafc3cb838d083a 0x16ec2de843d05aa 0x1b345b688390faa)) (q (w 0x39b441a8a830e1e 0x133c27a8507068a 0x107c0c988270996 0x237c30d88cf1066) (w 0x1a2c349869103fa 0x1d543db80a315f2 0x12e44168829104a 0x10dc2ba85790502))) (q (q (w 0x16242c684df0ad2 0x222c2c38884886f 0x136610b8bea8973 0x10da2b4c65b0201) (w 0x178c4474437850a 0x11d449045899122 0x2bf40c986430f5e 0x171c3e788bb115e)) (q (w 0x64c1d789208cb7 0x20e43e688ad0c86 0x137c32d85e30bde 0x16245bc85931ac6) (w 0x10dc2c946438b8e 0x2e8c0488b168ccf 0x22bc45a851314be 0x15d43e788911172)))) (q (q (q (w 0x8746f946758b8e 0x398472b86a117d6 0x16a425285790d1a 0x353c38787b68d1b) (w 0x13d433a85ef0d1a 0x171c321866709be 0x2fc457e4643886e 0x1a362e387cf1176)) (q (w 0x2292321c41d0c85 0x196c366c5e30bda 0x227a32dc5c71ac6 0x19d42f687c510ee) (w 0x2de42c984df0cb6 0x22ea32dc5c712aa 0x22ba33ac6cd146e 0x20ec45c86cd96ba))) (q (q (w 0x1f3c45385ff0bf6 0x19d46f8884f1102 0x17b463f8dee8e1f 0x16a438785ef0bd6) (w 0x190c32d83e50cea 0x2182321c4370b8e 0x1a342f1865b8842 0x1a3632185c70cea)) (q (w 0x1c3e26f8877115d 0x248645c8c0f115d 0x1c3e2e3870f0ccd 0x1f3c387841d1121) (w 0x1eda387c68d0b8e 0x21fa514cd4f1bd6 0x21fe10e8beb12ce 0x21fc51bc42110bd))))) (q (q (q (q (w 0x28f621087ba90ff 0x15d42bc8a2910fe 0x17ac34686430b8e 0x2482321c70f0bde) (w 0x15e43e788a70bf6 0x190c34685c70aea 0x21fe607889e8e1f 0x1c3c2f585ed1269)) (q (w 0x229a321c68d0c86 0x3792346c5ff0bde 0x25b433a84a51b4a 0x25b41ab8ca68e1f) (w 0x22cc2c3889b1243 0x10dc321870f0bc6 0x107433a470f8b8e 0x1c3c2c485c7126b))) (q (q (w 0x296448c470f8b8e 0x22d42c984e7115e 0x25b4431870f0af2 0x28a62e38643086e) (w 0x22e452fc4f70b25 0x190c21b8a291507 0x294c2d64a298b8e 0x185c2fd87351172)) (q (w 0x224420e8af9114e 0x171c2ba85791452 0x144c48c4a298e1e 0x137c210885b1233) (w 0x25b438785790cce 0x227a333c4370c86 0x216445084e71232 0x1c3c2f685790cce)))) (q (q (q (w 0x10dc3218a2912da 0x199c51b88a28ccf 0x190c21b8ce712da 0x2152333ca290bda) (w 0x10744b689198842 0x28de32184370cce 0x294e2d68513113d 0x255457c86170e6a)) (q (w 0x15e433388f3146e 0x34438785c70aea 0x17b4321843719ce 0x17b444f45c79452) (w 0x1a346f74643915e 0x1c3e4b587d88ccf 0x3754350496b90c2 0x118c5d64a298636))) (q (q (w 0x1eba56ec5bf146f 0x1e82573c8a708de 0x198a58bc88708de 0x29844504b8d870a) (w 0x107c4484bf1913e 0x218c27d87ce9863 0x2d265a48b5698c3 0x16420ffc1ff130d)) (q (w 0x193221bc4370b8e 0x30c443145c78aea 0x324472e8bbc930f 0x31fe2a480649863) (w 0x2a5c2ee85db093a 0x34161428db8994f 0x20ca6dcc21d0fb9 0x46405a4ddb8326)))))) (q (q (q (q (q (w 0x119c49c85bf0982 0x8d249cc5e7092a 0x1ec0c34235995e 0x47e08f81230272) (w 0x7fa091c30b04e5 0x179c2ec41398bd2 0x7fe5b18348830f 0x17a629784770b85)) (q (w 0x2d8e21b82871b39 0x37942c18585112d 0x22c471d8db89bcb 0x36e612587c9106a) (w 0x20ec3e78a5b1171 0x3940a58db90b06 0x164c20584fd06d2 0x17cc6ce8de50196))) (q (q (w 0x225252dcb63086e 0x2de41ab4db98326 0x36746f280cb0816 0x10dc5b18a5b0c02) (w 0x37ae21b8d9c94b7 0x296e52d8b630b21 0x37be52d8b6318d5 0x160c45988730f91)) (q (w 0x21ce52d8def0bf6 0x21cc3e78dd70ce9 0x164452d85fb094a 0x56c5a6487396c6) (w 0x102c677899c94b7 0x37946f58b638196 0x56c3ee487390e6 0x1e243be87848fbb)))) (q (q (q (w 0x1df621b876d0f16 0x16b2640c21d1901 0x5c40734c199832 0x37ae01b80649baf) (w 0x375a0f4c15303d1 0x105442a4dd7806e 0x106c42b4def910a 0x27da6f7cdef081e)) (q (w 0x161c3c349f78af2 0xa1c62b4df18f02 0x395e21b8df11be7 0x23ba55cc4491571) (w 0x395c6188e5d8bd6 0x1dba618c4371be2 0x87428b87dd1756 0x392462b47dd886e))) (q (q (w 0x1de41a0877f0bc6 0x1f743c484f506ae 0x13944fb85070b7a 0x1e1455b89b10202) (w 0x37cc3b687830f0e 0x30c421b85790bc6 0x185c55c877e8fbb 0x2adc272825110ee)) (q (w 0x1e0c3c3878b0f0a 0x10dc2ba85790eda 0x27de02d818490ef 0x30c43ee8e3710ed) (w 0x1f7471b87748fbb 0x1f7643984371862 0x17b421b88ef1be1 0xc5a43bc8730fba))))) (q (q (q (q (w 0x52c1288ab992ce 0x1e24262821d156e 0xb8461e835706ce 0x27543b687751532) (w 0x10dc2bc899b1be6 0x2a625d5c4950bda 0x1df65d5877d187a 0x21dc3be85ed11dd)) (q (w 0x94a3bec8730fba 0xd0425c83f90122 0x13ec2648e63067a 0x1a5437a859309be) (w 0x171c289873b0e6a 0x2ef414285790e1a 0x12e62f18c910bd6 0xe0a386ca971579))) (q (q (w 0x12e452447dd88c6 0x293225cc4371be2 0x1de243bc5130682 0x361a526c41b12da) (w 0x1a541298bab8122 0x144c20d873b0efe 0x13ec3bc87850b8e 0x37b43c4899d09be)) (q (w 0x171421b85790f16 0x12e45b185e30bd6 0x16f42318d208973 0x1642231c2d50b7e) (w 0x21cc3be82850972 0x15e623a8cd28973 0x29fa2e3c2bf0b79 0x228a3bec15b126e)))) (q (q (q (w 0x192439c5eb0bda 0x161444d493782e2 0x32c4d94a7f9176 0x22ec2c188b29367) (w 0xbf401b80e4977b 0x102c1ab8ac515a2 0xa046ce8de50196 0x10de25c84370bde)) (q (w 0x2b4645c85851131 0x10de25c8437167d 0x131425cc36706ad 0x5f40b68064898b) (w 0x324653485ac9863 0x334e3f582c90f59 0x348621b8e331011 0x161644885851109))) (q (q (w 0x2e5a6f6c0b31375 0x2a126f8c8cd12ce 0x18243178b2f090e 0x96404380a90c0e) (w 0x1a54397892904a2 0x166422485af0e76 0x38ce15e838c810f 0x2cca6f8c18b1be1)) (q (w 0x13c460b4b33841e 0x2e6448d8b389c93 0x397e4b388cc9caf 0x2d0c3a04e619766) (w 0x7a60f483189cc7 0x2d7a569cad311f9 0xdf41284b5f841e 0x39b61758c4a86fb)))))))) (q (q (q (q (q (q (q (w 0x183a739c64106f9 0x2cba73ac14f02b2 0x83c1904e778436 0xb9c03983189cf3) (w 0x385431d8127121e 0x1f8a039c5a5048a 0x91430f4e7b870a 0x2cf473c4e7d8b4a)) (q (w 0x39fe1c287e0967b 0x242a206c40d0b9d 0x1a8449488c113f6 0x3a0610783190d3e) (w 0x2ed2741c91b1c29 0x1f72742c5bf1bee 0xb546df4e879bee 0x228c70d8b149d13))) (q (q (w 0x3a3656b88cc9d17 0x1cec0fe86a900e5 0x39fc3d14e8f8e5e 0x3a4647488869cff) (w 0x2c02749c8e91121 0x2c062e685450a86 0x70a206c57b0819 0x168c65941c3845e)) (q (w 0x277c0324e958b42 0x24de0b389369d2f 0x3a6644a8e251131 0x4ee09d89f70621) (w 0x228a0e1c4f70385 0x27de27b889f144e 0x3a6e45c8da70fd9 0x385274ec7070375)))) (q (q (q (w 0x2b4c4664e9f9cbe 0x1a5470a8be71cda 0x2b4e59c87470d52 0x183a256c4ad0635) (w 0x27ec3708545090e 0x94c12c80110afa 0x24a432b88c10222 0x19434f86a100ce)) (q (w 0xb8418483070636 0x86c3074ea182b6 0x3a961c78c209d47 0x11342208b3d0a49) (w 0x2f9c2cc8aa70b5a 0x11d42b54b3d9cda 0x3a9e2728c088ad7 0xc82754c44f1bd1))) (q (q (w 0x2f9c73a831b1cee 0x39cc1238cf89d57 0x2062739ceab19f3 0x21d47394ead870a) (w 0x1a5435487631092 0x1d6c4208e729d5f 0x3ac634a86a910ca 0x3ac4759c73b1a35)) (q (w 0xadc3f54eb5911e 0x1fbc59c87fc9d6f 0x22cc7578eb29d73 0x26ac5724eb39006) (w 0x1a547394ebb8316 0x3af639d8e738d52 0x117c7374ebf9a36 0xfe404882589cdf))))) (q (q (q (q (w 0xb045af4ec18d2a 0x2d7e7158b97071a 0x83c0c586730371 0x2d7c71580230d46) (w 0x137c1c28dd701ce 0xc1c03281710b26 0xa1c16089ed054a 0x1f8420787de860f)) (q (w 0xc1c0488ebb070a 0xc1e16082a505c2 0x2d7e3fd840f0ff9 0x87458a4307860e) (w 0x212c43c8ad2972f 0x2e5c6b088990eca 0x1f82569c38d16be 0x112c5998ea10dde))) (q (q (w 0x1d74421815b014e 0x1bbe3d1888510d2 0x304c1e183891d29 0x1d1c2ad855f1406) (w 0x14f410e8eb10e36 0x21044328d610f42 0x16a4377840f0eb6 0x2b4c1838b5f09be)) (q (w 0x16442f985930b52 0x103c44b4307850e 0xc1e71b83071116 0x1f0471b840f0f85) (w 0x38dc6f74307860e 0x2b4e10e8d7a8ddf 0xc1c1438a790ddd 0xf4e1e98372860f)))) (q (q (q (w 0xc1e14383070b25 0x164a53cc4150f35 0x23bc2f9828709fa 0x25444de8bb096bf) (w 0x26f615f82a505c2 0x87429e8ac90fc2 0x225c44a88990326 0x3a5a715c8ef0be6)) (q (w 0x2bc16089ed1bae 0x24946478a0293db 0x61457689fa991f 0x39c0718cf904a2) (w 0x1a8404880231182 0xc844cc8a3b0e8e 0x38ec3d4815b1d5e 0x323c3b1884910ea))) (q (q (w 0x38e2418287043a 0x24a446089fb04a1 0x61618d869f0d42 0x1eac576c15b124a) (w 0xa1c24180e31566 0x17cc26f8e2b13da 0xa1c2c98b5f11de 0x225c5cb889881c7)) (q (w 0x2ecc55988cc96bf 0x2c943a386a90d2a 0x38c1c682e716be 0x280a071c8ef0be6) (w 0x1f42501c929124a 0x145c1528b5f857e 0x1c4418e855b05c2 0x1e4c0ad8a030d3e)))))) (q (q (q (q (q (w 0x387c3fe84df13da 0x36d440088050a7a 0x164c47785f31006 0x24ac3c94c8f850e) (w 0x141c28b87d10ad6 0xb9c3a389310d52 0x323c1c68eb90b4a 0x387c40284831002)) (q (w 0x17cc07188030ffa 0x64c73040e391de 0x38dc071492b9132 0x38342e140e3860e) (w 0x39c2498c5070aae 0x24c44f284c9076e 0xb84184831d1bd6 0x1ec415f89df054a))) (q (q (w 0x1bc4388815b1b4e 0x280c3c7869f0dd2 0x120c3e584df13da 0x38dc70587c70f86) (w 0xa1c2c988ef0be6 0x66c5b643098f92 0x19a433d8607039a 0xf7c69281f10346)) (q (w 0x18f432f829f1b4e 0x1d043a2869712ea 0xb9c1228b250e8e 0x1f1c184838d0b4a) (w 0x164c26f87c90a7a 0x1ecc3a687b9050e 0x38c3e58e370f86 0x38e18388ef0be6)))) (q (q (q (w 0x166475f8e491cfd 0x1d74421889510ae 0xd5c517889b10d2 0x120c7408db28613) (w 0x18f65208287124a 0x1d844238ebf0f4d 0x29e2374c8ad10e2 0x18f4374819315da)) (q (w 0xc2614383090906 0x58c4948b011509 0x14744668e9f0d16 0x210c44a81010326) (w 0x169444d88970eba 0x2cf231ec24505ce 0x1d8442389ff0a02 0xa7c48288ad10e2))) (q (q (w 0x1aa434a86970e62 0x18f459287470e82 0xe342d282e7048a 0x36d41ab8a2f0612) (w 0x28bc7048357145e 0x18042a68b7906ae 0xa1c18388ef01c6 0xc1e207882e81c7)) (q (w 0x20b4184c287142e 0x28bc417463d81c6 0x170a498c3571c22 0x1f544efc2bf1cde) (w 0x1bc469d8da70a0e 0x20d43db81931406 0xfe4048825693db 0x25d4501c4cf067a))))) (q (q (q (q (w 0x2dbc3a387410d2a 0x27b440585a5048a 0x1edc41a88330326 0x16442d48d510fe2) (w 0x120c143859309be 0x38c31e8e37105e 0x20e460b87d48c7b 0x28bc20a882e93db)) (q (w 0x18045bc8357104e 0xa1c071863d11de 0x18f615d8b1881c7 0x2df410e815b1299) (w 0xb9c44b88990f46 0xda409d80e4929b 0xa1c0658a2f14ea 0x25343e1413b95ea))) (q (q (w 0x290620787a0929b 0x103c3e0821d1ac1 0x1aa4520815b063a 0x4ec4a689d30e8e) (w 0xe342d282e70dde 0x17cc4f885a90c7a 0x253614380e30b22 0x20b4498813b060d)) (q (w 0x27c4475863d129a 0x23a46f7413b81c6 0x180427a8357145e 0x38c57a85910276) (w 0x19bc26e40e3850e 0xc1e2be8a9c8277 0x2b2440c89bd0fc5 0x227c29e8b970326)))) (q (q (q (w 0x359c10e87ff1142 0x20c42d482870b22 0x224a26ec0e30f8a 0x21641ab8a2f1496) (w 0x18b2337c8a10a7a 0x227c3658d250342 0xe24337835b078a 0xc742af8159029e)) (q (w 0x1d14354865f0d8e 0x14f45be8cd50e8e 0x137c3af886d1142 0x206417385a5043a) (w 0x13744f887a50c7a 0x16a42c885931ace 0x38c41887c5050e 0x11641ee861e89bb))) (q (q (w 0x263c68a868b0a3a 0x91474788cd037e 0x3440848d091032 0x16643af884510da) (w 0x2f8a32fc7ff0326 0x1474361868b0676 0x2d4c65c8cbb1a2a 0x39cc37c873b1b5e)) (q (w 0x10443f1865f0f4a 0x180444f8193182e 0x211443682870b22 0x1ffc41885990ebe) (w 0x1f1427584dd114a 0xd5c517889301c6 0x197e07188a110b2 0x197a337c2451d19))))))) (q (q (q (q (q (q (w 0x197e26e828714f6 0x28bc44984111d21 0x197c53d885906ae 0x38e14380e309ba) (w 0x13760ad89250635 0x38ba1e9c4f907a5 0x117c1c1465f8a7a 0x3a7474c46cb8b7e)) (q (w 0x33bc2c9494d912e 0x27c674e8e24937b 0x25b42c984f71299 0x27c442f494d8506) (w 0x31c4a6841510ba 0x2d8c27b89dd1316 0x38c141859312da 0x253401d86ee929b))) (q (q (w 0x36462846ef81c6 0x253401d86ef04de 0x36d2377c0e30506 0x25361418b6312da) (w 0x20624d3c4f7134d 0x1bfc3a18b7d0e0a 0x216445189f71c4a 0x22842c9896d09ee)) (q (w 0x2d8c4498283113e 0x24c2377c0e30dde 0x38c377828312da 0x1bf44ba8bf08ddf) (w 0x1f8c6b389f70a2e 0x228444388591126 0x27742d489a11bde 0x164427b8a2f0c02)))) (q (q (q (w 0x26544cf8af506ae 0x38e07182830dde 0x388a377c63b1869 0x141c0df4931876e) (w 0x278416a88230b86 0x39e447b8da693bb 0x52c0b889dd0fda 0x38dc207889c93bb)) (q (w 0x27c60718891114e 0xd5a4fbc59f0cdd 0x1054453436986d2 0x27744574a4181c6) (w 0x2de453d88b908ea 0x20240738a4110c6 0x2bc071883b050e 0x105443149dd93e2))) (q (q (w 0xa1c50b889d114e 0xdac2bc4a4181c6 0x22744ee8a4114f6 0xa1c2c987cf142e) (w 0x15e607188b513e2 0x30824eec4151139 0x25d469d84cf0a2a 0x26643508009012e)) (q (w 0x8740c983211476 0xd6c5bc88b9115e 0x15e43d7815b1482 0x1f3c1f28769116a) (w 0x164c26f88a71076 0x38c40489f1050e 0x2906671862e8af3 0x15e64f888eb0af1))))) (q (q (q (q (w 0x15e4141896d18a1 0x31c46d34a7993e2 0x36474e87ed1aba 0x9ac1378d9505c2) (w 0xbe43d7815b14f2 0x22d445c86010b52 0x23bc2c984f7115e 0x15e414189951012)) (q (w 0x38c453883b13e2 0xbe61a28aae81c7 0x15e62cc8bd11955 0xc7a53cc8f9154d) (w 0x390a557c21b02b2 0x16941c64aed88be 0x2c966d38e4a9603 0x2f8e05682931ad5))) (q (q (w 0x1a543078241010d 0x16bc39d86a917ce 0x1f42120c5990892 0x20125f8c2d305aa) (w 0x2fc43e88c359b7e 0x16fc6fb8a3698e3 0x22a42cc8c0e946f 0x5040824c8f9166)) (q (w 0x32ac61d85cc820b 0x2e6448d8b1a8283 0x56c2278a789237 0xa9408282aa9977) (w 0xaae29e8ac8820b 0x33561d683ab0ba1 0x1cf6466873d1671 0x385211fc0a9047d)))) (q (q (q (w 0x1e6a0f4c5a503d2 0xefc3944ce392da 0x7a2394c4ed0a2e 0x2c520f4c6a90d2e) (w 0xb0416a838d1ab2 0x101c4424d09905a 0x1aa42568a849a4b 0x12b6397873b1252)) (q (w 0xdf26aec4f70c01 0xdf6317860f19f6 0x33ee1bf845f184d 0x101420581470946) (w 0x16426b5c9bd12da 0x26426aec5931aba 0x243a6d9c90911fe 0xc6c1298127014e))) (q (q (w 0x83435486950d2e 0x2df458a87470442 0x53c1be46978b4a 0x37be22a87a49baf) (w 0x1a541908cf91d45 0x2b46964e098d52 0x78e2d481e29a5b 0x16fa705c52f0b85)) (q (w 0x1f762f98a1f0fba 0x24a4128857d1615 0x22f435088c10d3e 0x1dbc3ee87891522) (w 0x1db41428a4c8fbb 0x2a4668e8ebb143f 0x38c3b787dd0ed6 0x85c58a87868fbb)))))) (q (q (q (q (q (w 0x2c2c6bb87889617 0xb043b98df10eda 0x1dbc548876b0fba 0x78e0f187dd81c6) (w 0x11fc29d83910d91 0x27ec2e683ef0c22 0x442be857f048e 0x1b5c088825904a6)) (q (w 0x1a8449486571182 0x56c2258b990d3e 0x1e240f1876b1a3a 0x1d243bb877b1b7e) (w 0x7a20f1c7dd01c6 0x1d1c5cd41e9848a 0x1dec054809903d2 0x2e6a0f4c7490eee))) (q (q (w 0x7a447e868b1252 0x1b5e68e8a5a83d3 0x1dcc0f48dbf0f11 0x78e3ee80e303c6) (w 0xafc3b586d70ee5 0x1f7407181e305aa 0xb9c152838c83c7 0x2ccc50f41e985c2)) (q (w 0x1dbc3b58d1d02b6 0xe340f482bf0582 0x78e07181e305ce 0x78a112c6890449) (w 0x20ac3e241e3883a 0x216473d8ebb0d13 0x22823eec0a3083e 0x230457c857d1612)))) (q (q (q (w 0xc6c34f86a11252 0x24a458e4a1f965a 0x1f7440c8ae10d16 0x38c0f18783143e) (w 0x272c42c47dd83d2 0x228c3c18a5b883e 0x78c3ee85a91ace 0x1a8c45e47dd81c6)) (q (w 0x2a4657082e70c2e 0xb043d28a891bf5 0x1f8c10b8a91071a 0x20641738a1e9523) (w 0x287e54882bf05aa 0x2a461ec83db01f5 0x83c0c589ab062d 0x359c52d88a29617))) (q (q (w 0x1f742d48783143e 0x222a0f1c0e303c6 0x1f7c6ac858b0a7a 0x1f76584888a8b17) (w 0x20ac42a4a1f8afa 0x221c2c587c10842 0x7a407181e30efe 0x2c7635883488b17)) (q (w 0x222a2c5c3850b15 0x385434f892916fa 0x5842c58b9b871a 0x78c44380e30efe) (w 0x24a450f82528b17 0x2e6435088c10d3e 0x38e43d0809d0f42 0xe3250fc8870efe))))) (q (q (q (q (w 0x162c3d08a1f0dae 0x162e0f1888701c6 0x37ec36bc1991111 0xb043ef8d590f42) (w 0x5842c58b9b057e 0x78c44380e30efe 0x287e1608a368b17 0x1f7c5998cc90f81)) (q (w 0x2740b08dbf146f 0x28da5cdca1f0f42 0x1e8404e8b9b057e 0x287e4438161143e) (w 0x66c04a819915e1 0x1d6c44488fd119a 0x17340fa85031082 0x7f449488c113fa))) (q (q (w 0x91470a869f0d42 0x287c1c685a505ce 0x5842c58d61111a 0x16a40f1877f110e) (w 0x2c3439741e381c6 0x1e2c2cc8449154e 0x2d9c450458b8f06 0x10744528599113e)) (q (w 0x162e0f180e30b16 0x21e04381910481 0x1aa4714876d0762 0x1e2c2248aa70e76) (w 0x1dec3bb87490f06 0xba420e824181c6 0x78c2c582e105d6 0x2f446578cdc943f)))) (q (q (q (w 0x185c0ae8735154e 0x16640518a0f1332 0x94c2228ba0946f 0x2a9a586c8c11bd2) (w 0x251430b84450e6a 0x2c343508bd9197e 0x2d9e05185190a16 0x1aa434a8bd9197d)) (q (w 0x6445b389ff0e76 0x1f1470d8b9b946e 0x1d7c422886d0a9a 0x287c12088a51c52) (w 0x162c17082eb05d2 0x12b4553424183c6 0x12bc04344ad8892 0x1d243bb877b0eda))) (q (q (w 0x1124553873b0d52 0xb8417582e91c52 0x38c3c1878b095a 0x162e0f1841d010f) (w 0xe4c27f84450d81 0x27fc55381510c5e 0x173418d8be717b2 0x185c49486a30e6a)) (q (w 0x22fa50fc5990d16 0x29e245fc9e10476 0x1e9459689e188aa 0x287c5d78a0e99bb) (w 0x35863af884510da 0xe4c27f844517b5 0x2a9c0f7815d02a2 0x173418d831913fe))))))))) (q (q (q (q (q (q (q (q (w 0x185c49486a30e6a 0x283a0f7c5990d16 0x2c326bbc1ef1512 0x11442a185250336) (w 0x37a42e689ff088a 0x1a7c35089290e62 0x141c45f4e118b32 0x15143a0873113fe)) (q (w 0xc640ae8151044a 0x1f8c4508e110636 0x2b84507838d1aee 0x28c66e8d6103de) (w 0x228c3af884510da 0x345444f41ef8b32 0xe4c17482eb17b6 0x1cd4553844513fe))) (q (q (w 0x248c06b48bf8c2e 0x26643e2806f050a 0x1a8c45f815d17b2 0x283c34986171436) (w 0xe0a037c2e10146 0xaf418088bf959e 0x35c6f486469247 0x248c3d28b2d08aa)) (q (w 0x2f405189a70046 0x1f8a491c28504da 0x2ebc3e289231512 0xb84173838d00de) (w 0x162c45288a303de 0x1be0f18241010e 0x1492043c5990fb9 0x232a0f7c1930316)))) (q (q (q (w 0x67c120c6e1012a 0x7bc36185250336 0x65c120861083df 0x1b0c661808703de) (w 0x2a9c27f83930d92 0x230439885cd13fe 0x1a7c350847f1252 0x21043ad89011936)) (q (w 0x31b2043c59910ca 0x142c46087311986 0x7be5f58a110d42 0x90630b87351bb1) (w 0x8845978cc31112 0x2194420875b03de 0x7be17482eb0b32 0x1cc463684b10c81))) (q (q (w 0x2844350850b1182 0x12c610e819117d6 0x7bc2588e290f81 0x166443288410eb6) (w 0x221c447808705c2 0x1bc0f180e30efe 0x172c254807883df 0x113467984ff009a)) (q (w 0x24a43988aa718da 0x1a7c35086a51422 0x2845ec821b004e 0x330c12c8629165e) (w 0x172a026c59902c2 0x2a9c59e84ff094e 0x24a4351873513fe 0x2054026868b0c2e))))) (q (q (q (q (w 0x2194420875b1d6a 0x235a03cc88f0b32 0x2cbc0338065158e 0x2194420875b1986) (w 0x192258c2e10efe 0xaf4033811f01fe 0x21943ad87df044a 0x162e6798e3e823f)) (q (w 0x11042c580b9023d 0x2a9c3d0843d089a 0x1a8c39a8beb1a36 0x2b5413684b10c2e) (w 0x1d6c03c87c1050a 0xbac17088651082 0x21c173838d05d2 0x1dfc443824b111e))) (q (q (w 0x223c40a888880f3 0xc045678bac823f 0x192c06b4301857a 0xc043d0809d1a36) (w 0x9b405e89a70046 0x1b5c3ef4301850a 0x1e408f87c10602 0xb9c1c681ef111a)) (q (w 0x223c0b0808705c2 0x78c037877f110e 0x3814418406f81c6 0x1be03780e30eea) (w 0x2d6a03cc9cf0f2d 0x2043db40878a5e 0x47e0fb84d68103 0xe320f1cddb0f6d)))) (q (q (q (w 0xaec3c3876b1236 0x1e0c3b88b1905a6 0x32d20f7c06f01c6 0x1dc40f7830185c2) (w 0x1de20f7c0e300de 0x1e0c20d84b19396 0x38c0f787890be6 0x162e6d0877283df)) (q (w 0x1bc308c41d0ffd 0x83c392464b83de 0x1f7620e81ee8daf 0x205619089630219) (w 0x123a465c0071941 0x27143e247178e2e 0x248e63c87e29237 0x192c3d282d31631))) (q (q (w 0x32ac45149638fba 0x3cc021804709ea 0x20540a6811111ca 0xc942e6843d0b72) (w 0x24a43af88450b52 0xc5c35086570d3e 0x16940aa87c5041e 0x216458c82bb1032)) (q (w 0x27c4918043883e 0xb9c2b8838c808f 0x18f41c6457185c2 0x22844518217162a) (w 0x20563ac8a390fc6 0x4240c18571008e 0x7bc32587dd12c6 0xe143b7404781c6)))))) (q (q (q (q (q (w 0xe143d641ef8ed6 0xb8413b826a8c97 0x38c20e87708fbb 0x1e9c1c287e49247) (w 0x1bc180892292c7 0x171418983e5095a 0x248e20e878a895b 0xf9402384ad01c6)) (q (w 0x2492256c5c50626 0x11545fc49a7850a 0x1f8c3d28b2d041e 0x166458c82b70572) (w 0x38c3c18047114a 0x12b43ff82e71032 0x171418983e500de 0x1bc58c87fe808f))) (q (q (w 0xc4c2e284ad07ca 0x2cf66c6889e958f 0xb441678cdd1149 0x2ebe0ae862e975b) (w 0x2eb43f1820f1679 0x38c3c18047158e 0xf9403784ad0ffe 0x10a59ec5c50626)) (q (w 0xb4c3d28183013e 0x1f8c0d38b3d114a 0x1ffc0238ac7175a 0x38c3c183e500de) (w 0x10e25683130b8a 0xadc5d682e71031 0x35c20f8032808f 0x854022826d017a)))) (q (q (q (w 0x187432e83210222 0x27c2d7873b0d52 0x1e94596859908aa 0xaec15c8277114a) (w 0xb9c17482eb1032 0x1f8c3e2886d05c2 0xa440de4033808e 0x80c10b88a309ee)) (q (w 0xcc02387e30632 0x38c3c180430f8a 0x1bc25687ff158e 0xce2e2831307ca) (w 0x1a843988991113d 0x2b1c02387e30066 0x1bc3ff80e30f06 0x12b42e2831307ca))) (q (q (w 0x10c40a87c48067 0x1bc3ff8033114a 0x12b42e2831307ca 0x1dcc15b876e8067) (w 0x11615d8eb68087 0x7540e7801b17c9 0x11e0c7850f036a 0x2caa0dac4e513a1)) (q (w 0x2982256c18f0a2e 0x13846b848158a26 0x17ec2c84ac78a7a 0x2eb66358032967b) (w 0x6f25edc4450b5d 0xd5426a422f845e 0x2fe619c84d497cb 0x31e63d38d2d0fc9))))) (q (q (q (q (w 0x1e6c4c88d2d0fb1 0x17ec27e4cab90b6 0x285c2088896996b 0x2abc17c83ee99bb) (w 0x24a435486d9150a 0x244c397873b0e6a 0x24405687a908aa 0xf5c42487630b32)) (q (w 0x265c29d85411286 0x137c458821d0a26 0x225c42e8593141a 0x166401987c91152) (w 0x39c0638dea85f3 0x1642488c91101c2 0x2c22557c593196a 0x85c63e4b85970a))) (q (q (w 0x145c2b38712996b 0x1bd45304567996a 0x264428f8d618e6a 0x368623585ba9aef) (w 0x8ba6edc4ed10ed 0x2b4c3c2422f89f2 0x1e2c27cc7890f0e 0xcc1ad8aae95a7)) (q (w 0x2c4e10e8b129c23 0x12242a1834517b9 0x27ec2a285cd07de 0x53c0ac89290db2) (w 0x29e439787350c3e 0x226422a891307ae 0x2c4c2cc88ab0f56 0x2c6217cc59905f2)))) (q (q (q (w 0x12b41c68e25808a 0x22cc456821d162a 0x9ac17082f9116e 0x24456980ad1c6e) (w 0x2c2217cce031c22 0x68c494866b165e 0x83422a872f1a5e 0x35ec3c789130442)) (q (w 0x1f243e380ad0b32 0x1d343de87cd0f96 0xbe64a182f90eda 0x1664739873b1225) (w 0x20044928e2095a7 0x38462e2821d1af6 0x7f435180730719 0x9643458617070a))) (q (q (w 0x1eac43c87650122 0xf5c4fb8de080e7 0x38840658e129c43 0x1fa40ba807301c2) (w 0x2acc5698c170f56 0x21e442588051156 0x171470887890eca 0x380c17c8033094a)) (q (w 0xfb412c40738b32 0x323c2898a6b11a6 0x22c44548e3b1b62 0x380c17c80731006) (w 0x185c3518b3480e7 0x2441f6c19304b2 0x244656a8910966b 0x285c709841110c2))))))) (q (q (q (q (q (q (w 0x64c730838d166a 0x1e2c40388b7115a 0xbe42e2803300e6 0xbe629a81a280e7) (w 0x237c494880d1612 0x27fc110820d0e5e 0x1f1c2cc86df158e 0x1ef43e687cb0f92)) (q (w 0x243a039c0730e9a 0x2f9c5d8832105d6 0xb9c34b4535843a 0x23c44894697848a) (w 0x35ec4b14c8f923e 0xe942cc8c8f043a 0x2d9a4b1c4e90a7a 0x12b25b3ca370322))) (q (q (w 0x38944568e1189d2 0x28c1f688ac9c43 0xe344b18e21100e 0xfb6039821d162a) (w 0x258e7018c171155 0x38966e98e218fd2 0x38824f0c15513c1 0xb9c4f087ab17fe)) (q (w 0x38862cc8e25071a 0x2f642d7844517b9 0x143428e82e905d6 0x234c50f86a30e6a) (w 0x22ac55982590c2e 0x212c43c87651c06 0x389640280a30b32 0x1cc1f688b71c42)))) (q (q (q (w 0x2b944788d7e87db 0xb3c1c687e705ce 0x38863d48b190572 0x38ae3988caf1619) (w 0x38844018b5d1151 0x22cc4588599191e 0xfb43b188751092 0x1b7c332407380e6)) (q (w 0x2c221f6c7cb0b32 0x1cec4948695160e 0x66c110820d0e5e 0x1f1c7138c1b13fe) (w 0x1d342e28e030dbe 0x1f342cc87bd0f72 0x1ecc3e487cb0a7a 0x1f341f687c8960f))) (q (q (w 0x264715407380e6 0x6e41f6c1910c82 0x1c4c2b686770d86 0x1d4036855f0e36) (w 0xcc25283210a6a 0x306c28c850b15a6 0xfb451d406d843a 0x32cc361807500e2)) (q (w 0x1b1c2d7855f088a 0x1b435086a50e62 0x1dc43a487770ef6 0x146428585991626) (w 0x874274853d1836 0x1d844238b6680db 0xba4175821d1002 0x14f460d85991626))))) (q (q (q (q (w 0x1c610e8ac709d2 0x6c00f813b036d 0x24bc5c940758042 0x1c4036413b9716) (w 0x166410e84e90276 0x157c01386f280db 0x19c43898aff0372 0x9ec143806c80e3)) (q (w 0xbac5cd406d80e6 0x2c3209dc21d05d2 0x1a840c8873117a2 0x24b45d88a0f0a76) (w 0x1e1c051813b143e 0x1d8c43a88491006 0x1cc13d828700da 0x2e74507406d8b32))) (q (q (w 0x1a8434a8bd915f2 0x16642d78de90e76 0xf6c56b413b8146 0x6de32086e1197e) (w 0x9ec1438e250f11 0x1db2036c07300da 0x6437043ed850e 0x1a5436c8af913d6)) (q (w 0x11142d7873b0e6a 0xf142ae45358146 0x306c39b84e70d8e 0x14d4659850b195e) (w 0x166459786130da2 0xbac1748a370a7a 0x104c06280d68abb 0x400584450c1a)))) (q (q (q (w 0x38ac6f48649195e 0xc8435086a30e62 0x28dc051855d02ba 0x2dba000c2eb05d2) (w 0x104c3a083bd0e2e 0x114428c8de90b62 0x14f42cc800106f2 0x617582e90146)) (q (w 0x28c22285351581 0x1cbc0e58504818b 0x19ec10b8cb10d82 0x72e38c82210c5e) (w 0x24a4209848f16dd 0x31438c89ff0e5e 0x88459786130dce 0x166417482eb0002))) (q (q (w 0x8340a881ca8003 0x2b84062cbd1088a 0x1cc46f483190636 0x1d1c3a086a90d2a) (w 0xfb405180011612 0x1f2429e827b0f66 0x1d343dc87bd0f96 0xcc252859900da)) (q (w 0x2304038406d80e6 0x6dc597407184b2 0xba417580710322 0x874274853d0146) (w 0x35a038c033094a 0x9c351864916ca 0x2be20dbc15d17b2 0x30ec03841cb95c6)))))) (q (q (q (q (q (w 0x1b1c2ad855f0712 0x6dc59781cb0d22 0x87417082e905d6 0x1c6051853d09d2) (w 0x1c418c895118b1 0x1e2c038c53d043a 0x22cc13d8287100e 0x1d9c426887d116e)) (q (w 0x1b6039806d0f9a 0xcdc42384ef1b61 0x4ac110890e80e7 0x2a1418c831b0a82) (w 0x1cec49486a90b9a 0x1e9a0dbc5990e5e 0xcdc26441cb97fe 0xe261c287aa86f3))) (q (q (w 0x283a1decb4518a9 0x2f121f6cbb112ce 0x9ec59e444582a2 0x1dc2282c033091f) (w 0xcc2fd850511de 0x125c0f0450580da 0xf2c2368053097a 0x1fd20f0c2bd166e)) (q (w 0x123c036446d883e 0x11b6282846d0066 0xe3415e8acf03c1 0x7862fd82e105ce) (w 0x25d426d81ab099d 0x139434f86a111be 0x14d661e803c8357 0x344019806d08da)))) (q (q (q (w 0x654304446d8a0a 0x157647787788a0b 0x1cd412c83eb154d 0x133c37c86f50d2a) (w 0xfae55b87850682 0x16bc39a86f5099d 0xfaa2d8c5990adb 0x338426f855d11de)) (q (w 0x16521f5c0330bf6 0xfac036455d850e 0xfa426743eb88da 0x1a4450f88cf0276) (w 0x216c0c98e51141e 0x107c428883d0eae 0x2f9c246860e8277 0x24a43548a8517b2))) (q (q (w 0xfaa373c72f0e76 0x256209dc46d0276 0xdcc06f834f153e 0xf3c27a8a0d06da) (w 0x4ec6e4803281bf 0x17ec477413b80da 0xdb6019876d069f 0x1b21b9c2871419)) (q (w 0x2ab21b6c13b06da 0x1b409d836d1b92 0x104444d413b8066 0x1b409d886110d6) (w 0xcc03683730066 0xdce435889a86db 0xdb43c5853516f5 0x1b6019806d0276))))) (q (q (q (q (w 0x23bc3b8827b1759 0x4ee019806d0bea 0x1dba1b6c46f139d 0x29c457b85070b8e) (w 0xdb43b543eb8682 0xfac37c8e7308db 0x1e1455b8e61071a 0x1d243bb877b0ef2)) (q (w 0x23bc6ff85f50f12 0xcc036813b0bea 0xfae24787708277 0x37dc379c45d0705) (w 0xfac09d47178b7e 0x17d4477413b8066 0x4ec036803307d7 0x3474236838c8277))) (q (q (w 0x260c2fa8259119a 0x1e1455b84f10682 0x1de4019806d07ca 0x1b42fa88ef0276) (w 0x11b620f813b8066 0x1706235852f0b81 0x1fd438cc5f5129d 0x4ec019806d083e)) (q (w 0x1eac5cb87a8921f 0x24be2378324925b 0x37ec1c6836d0f35 0x25462fa821d1766) (w 0x4ec48780a31665 0x25ac15f87d892b3 0xdb43cd815512b2 0x254442f85f50b52)))) (q (q (q (w 0x64c50786170d46 0x1b409d890f10b6 0x2efa4b5c46d0066 0x39440df84cf0a02) (w 0x184c385819310ba 0x256412782090436 0x28c2d4815501d6 0x1a44467875710a2)) (q (w 0xa8430b86a312a2 0x16941738245053e 0x1a2c0fe896b071a 0x11b442d8193141e) (w 0xcc036890f0276 0x1944548866e849f 0x71c0a8815d0c66 0x1d5c42880a31616))) (q (q (w 0xb9c122829f0542 0x283c34581fd0b4a 0x1c3a319c85b0326 0x1e6c31987d905aa) (w 0x217c4b5838d049e 0x283c30b86a312a2 0x4ec2fa885b0326 0x11b4019806d121e)) (q (w 0x13bc25688028277 0x20044028e1f0fa2 0x17d438b82bb057e 0x11b64778788849f) (w 0x1f9a319cb311009 0x1e1a385c7e9172e 0x31743c4470f98ba 0x2c92387c70f172e)))))))) (q (q (q (q (q (q (w 0x2e4c5f38eab0cd6 0x83c0c581b3003e 0x1e1238bc5f508da 0x25462fa890f91de) (w 0x233c36386a30e2d 0x96434886170c32 0x1ea238bc18b014e 0x83c38b87ab095a)) (q (w 0x188c5f08030895b 0x2f9c00d81591cea 0x87453b89991726 0x1a4436388cf0c32) (w 0x29c12c86170d46 0x32242e347178326 0x233c38b87e91162 0x64c05382590d22))) (q (q (w 0x8742838c368e2f 0x1e443d587a90b8e 0x93c4a884ad0e2e 0x12b670185f506da) (w 0xe342fa870f0c65 0x64c730846c8e1f 0x12b41c6870f12a2 0xcc2fa813b06b6)) (q (w 0x30f406f446d80da 0x4ec1f2846d0a6a 0x2e5c45540df8066 0x1c64319446d9152) (w 0x14d4127838d0066 0xcc09d80df01a2 0x37ec3d3424f80da 0x12b610e818b1c22)))) (q (q (q (w 0x37ec28385c70f21 0x1c3e10e8193186e 0x1c3c423887100e1 0xdb429e8075095a) (w 0x1c610e80330bea 0x1c471d8dfb0f51 0x17d41b6824b043a 0x2ccc3f440718066)) (q (w 0x233c5a385070b8e 0x1eac50781550d22 0x1c445588b11566 0x34429a8e0306da) (w 0x28c12585f50276 0xcc036824f01be 0xf641ed88c880e3 0x14043378be1099e))) (q (q (w 0x1d9443c88b10202 0x2e244678e6113fa 0x1a2c348819303fa 0xb9c1228ae108da) (w 0x93c038838d0b4a 0x37c06885351c06 0x2e1a038c0330276 0xafc2e085bf08ba)) (q (w 0x17d4477876c80eb 0x37e038803300da 0x4ee5848927144d 0x93e019871900d9) (w 0x283c1c680751c31 0x37ea1ecc5f515c2 0x1e3c3d88e19042e 0x1e3a03ac36d00ea))))) (q (q (q (q (w 0x2e04581814b125e 0x16a41f28075071a 0x185c35180d10bea 0x14d455643d987b2) (w 0x93c3d983d90f96 0xcc03680df01a2 0x35dc3c3406d80e2 0x1e2c3bc87850ede)) (q (w 0x37e273856680e3 0x166448985131ac1 0x37e29e80df0fd6 0x37c45683a50fc9) (w 0x1e4206fc53d09ce 0x37c3d687a71aee 0x1f6410b8ac681bf 0x37e06f886110b6))) (q (q (w 0x37c127ccdd10b9 0x22c46bb87e887b3 0xf6445b885f1156 0x310414880711856) (w 0x19343c54071933e 0x144c5b1889a87b3 0x25d4173813b14c2 0x2df43a0873107b2)) (q (w 0x2fcc655413b8b4a 0xa441ec813b10c2 0x1d0439885a500da 0x2fcc63c413b96fa) (w 0xf6645687851afe 0x1cc41ec899f0275 0x1b41488b7d0e82 0x1e1c4cf824e8277)))) (q (q (q (w 0x4ee09d806d0522 0x53c2a282250631 0x29e449486a902b2 0x2fcc22a872f0e76) (w 0x35dc3f48d2d0f56 0x1e244cf885f1162 0x22dc3b288791156 0xe342d282e70276)) (q (w 0x1b414881a700e2 0x2ca44cf80de80e3 0x376c42e40df9882 0x37c4cf88b30b32) (w 0x35fc63b873a81bf 0x37c45687e51aaa 0x37e14883131882 0x19343f5897d0f59))) (q (q (w 0x1cc43638b03196a 0x1d1c3a087450d52 0xa4429e8b7d09c2 0x217209dc38d0b4a) (w 0x154c10188771aea 0x24a435485cd0632 0xa44326872f0e76 0xe3417385a500da)) (q (w 0x4ee036813b1166 0xc4c58a81cb1aa9 0x22b445482e713c2 0x1b406f838d0276) (w 0x20ac42f40df80e2 0x4ee458806d1aee 0x22ac0368c410fd2 0x4ec5eb89c48397)))))) (q (q (w 0x72c1c682e713c2 0x1c406f88b71156 0x7c17c407180da 0x237c494880d0b9a) (w 0x1cbc110820d074e 0x16644ff8ac71822 0x37e270853d0a26 0xd04437413b834e)) (q (w 0x1a3c053857f07de 0x341c0db41cb88aa 0x1e1c3b188030396 0x1b640368033094a) (w 0x1cbc4948b8b0e6a 0x4ec2cc851313fe 0x1b780da 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11602063196713695683219805953114116883454923841542),(2,1823994134176776196),(23,9740061028098951421956),(24,9740205143287027277828),(25,1008876143438897217),(30,8892344063958369763480),(32,129662496644457852039274513),(33,6973684494961540956184),(34,851283146057941036),(35,2182498163883504433427194617798907834436645486766785282064),(38,1888129550448538295785748846166393662984109738498493456390),(42,846773498580009104),(43,14942214005766452543494),(46,12550865040),(48,128104446951526),(49,106115020071065),(50,11678236816),(54,756674564306149441),(55,76775054641742657115570229),(56,76171181888098378053230657),(57,563012080325009449),(58,42540427871876572964642143464057012249),(60,77380587498735047901970460),(63,127555698237585),(64,58035339130919086560116776),(67,9335119974268373672000),(71,124824616366432827151122451),(85,207993874909093293629307404292),(98,2329486769366150368982999693470235895860005094840055570438),(105,139103053717532),(109,6789194545579070529687),(111,314474553264290111771061526568),(113,1144037463540572278),(116,46850487745575044143079474),(128,3984960646211776692265),(130,119859385426076),(131,56826376431345803499569292),(138,196266785415204),(139,117110941851805),(143,108203214782563847118512175),(145,17114292374),(147,96725650673923516201844767),(155,126940679326662691903455254),(156,1148557006153941176),(157,418462121285448802704938541121),(159,1148535565274251415),(160,34894767849227468224415885537433830870050612051974),(161,9371954918369281933499),(166,85837127659277656353087508),(181,123706736386205),(193,1008911880453062808),(194,38386863053418397889232928),(195,1148557009174143198),(196,4686035995256739479588),(198,89464347790447414392070149),(206,163423802844818829279664062468),(207,1393944955634238029669111417719568725748793348),(209,161631296618535),(210,161635054764071),(213,794793172333376949279894347785),(218,13134568225872583958569),(219,3651148203210564966421175707639832),(223,3984960646212179370025),(224,1044945077062148248),(225,1085468676608737416),(236,139104060186811),(238,1062955627482316973),(240,40047557447550037234949336810322911284),(241,864783491727269925),(244,103362616369215),(245,13208400238713585934383),(247,842256696155013144),(254,3383611),(255,9924726655810712150020),(264,90673421170501635002310673),(273,1582186420220897410657437207363590),(274,2271823009066154195719340926566406),(276,869297544299389085),(277,132503030833310),(279,1085478023464296606),(282,4237311749177297954312641969703057930632445958),(286,176480140107884),(287,11363649259700249575429),(288,420610109544264320043936927524805857640454),(289,58337681405925716353327257),(302,117110606307481),(306,139100368904340),(312,104465953972377),(314,99517413433497),(341,38387564200851425169113133),(376,34897455101275552323147618288940118525485949198342),(377,311984466277949301900057903110),(379,106115691405456),(382,12953575568),(384,1482815),(387,4538385488073688784932),(388,864775247604916288),(402,66498742336053757865033852),(413,32039744327098153717252100),(420,11953868503918762827780),(423,16175079577),(426,179226167279687),(427,1638599),(428,1753287),(436,15637995657),(438,1153060607928787101),(441,1135039612349022294),(442,70620430169689414883485036387135561769),(444,1603340847951945795),(445,14942340130748496445506),(446,51177326554227825285614408649511403526),(448,208922041376893),(449,1786060),(450,12550774941),(452,1080966726516867100),(454,1523770),(465,1153027620231151792),(466,38388006967750141697073197),(471,1135028610454421532),(472,1441214009675620369),(473,120956212002900),(474,120960574529689),(476,172884213875433254147497424774968233033734),(478,2292169807268880593187878209880089),(482,12396644407632368042000),(483,12396716465226405969936),(484,9445746396615486808224),(488,14093884494345543311407),(489,8892235975916099084424),(497,14647120165776485146642),(501,16980385945),(502,279800140950518734896113156121),(509,120960573808661),(510,1139534415078654100),(518,945851177082421079301067268158),(537,128150638308093626264731674),(539,974901),(541,1139532766214004890),(543,124826276785104381853261853),(546,119686534126683053747281926),(556,2150173130585465956269840052797468),(561,140754468315293),(566,8855009167513204777001),(578,240189082819596848264240037894),(581,8032096675049588280127517135863814),(583,16175079605),(591,1144037465621479638),(592,1008928926708973726),(593,1144037465621479582),(597,943348697831747054072993980513),(599,1441205211434917905),(600,1153054005959131160),(604,15638077639),(607,7121298999746992775321),(610,9445782428162425675936),(617,107599010140684363212816420),(620,11806425167262682292249),(622,1441253042338406429),(636,594266835053067029177835003928),(642,119989614136314952797011974),(647,13134563722822712401961),(658,2271899778577775274351287710793772),(666,1085491218744672408),(674,14093884496543895527471),(675,13503584177088541573166),(677,16108085422),(679,9298208420038216753177),(686,17181769881),(692,633901772789236644766368022569),(693,1139540462392418461),(694,37783433336941039598469156),(696,1139510220050407487),(700,517250301749840558460161341250384785702918),(704,1945622117152866354),(706,1144031967324332116),(708,1157541660923494484),(709,9334881263144472625176),(711,140203907678392),(728,38388006927212796443131940),(729,37782658519623655907237908),(739,1153060608666984621),(744,1720444884026638398),(745,169882936098924),(751,15237839337042702377063),(756,1139523418284466333),(769,1751936540138848260),(770,3300651862799550348130901652447504217611141126),(771,1769950938648330244),(772,1787965337157812228),(773,3166831054731380136533392319818619277612728324),(774,14794766178158820032578),(775,14610172612439680614406),(776,1008905278282170393),(777,15089787958356128956422),(778,1878060425221546020),(779,3449141),(780,3481897),(781,3514653),(782,3547417),(783,1860053724232826930),(785,3252489),(787,3219725),(789,3350797),(790,14351918195407746891782),(791,14462598659850004201478),(792,1711436586065731629),(793,72542190576737176684757033),(794,129660319644891343849947155),(795,3991994022093162792972664185696610467493052422),(796,14757800630218742456338),(797,1441187618846269481),(798,16980074677),(799,1715938536156971058),(800,119988322805682997972582406),(801,141295700705376),(802,309521885896220996391800479789),(804,3449113),(805,1135009922045411356),(806,1711436586065731685),(807,3186971),(809,28683330126454147512456834814838538996538088325138),(811,3416349),(812,156683964022804),(813,1135017065582436377),(814,3547421),(815,38387564200851425974460461),(817,756690502862282780),(818,55615273738284695477387367),(819,141295700672576),(821,3252519),(823,4501537023825096908836),(825,3449129),(826,141295700901984),(827,3547433),(828,3186987),(829,3219755),(831,3350827),(832,3416365),(833,309516445619203623138613297164),(834,3481901),(835,3547437),(836,123158791979048),(838,141300197212256),(842,3547445),(843,172882219830603100732315565182195807223814),(844,15975429841075831193626),(845,106115422945461),(846,121510733250747),(852,3547457),(853,3187015),(855,3219781),(856,3252549),(857,3318085),(858,3187055),(860,3252551),(862,3449161),(863,2292174757820739162940198795452420),(864,14499618272979467206722),(865,14610298737421724516418),(866,64986884103286065670234272),(867,3481969),(868,15053020595190753755202),(869,1153060607123620028),(870,2832366163297796848858528081568491725721378822),(873,3219821),(874,119697676230353639839383581),(875,89464237222583958203867144),(879,1080956277935153192),(880,14647012061241271173124),(881,118210252054681),(882,17114292378),(883,4416066160740280918708532627948238704124043270),(884,623968932592720037102611767337),(886,3514721),(887,3568225410830828503389053222119651370225238022),(889,139103322218700),(890,3449189),(891,3121509),(893,13171506753864769265734),(895,3449191),(896,869297544030847129),(898,102815948415129),(899,97318390276254),(900,8052894075869057124839230208524292),(901,72541895428831997331865641),(902,140199075192976),(908,16980385973),(910,4612235522459287830578),(911,9408924968811890999441),(912,50776581704429685593735172),(913,85838345315541998721253396),(914,89464237222574612355031048),(915,1008923972261961824),(916,111225344823623436009480237),(917,13134590744420476624937),(918,1080965622911205428),(920,3416445),(921,10957874945921974403120),(926,38386973832963681618927652),(927,111225344855152482161369129),(937,14430044310),(940,139100369035433),(958,4612222000113721409565),(975,119860458913820),(991,1139540462862295213),(1006,12148088895),(1020,2292184664666116057855129167724617),(1031,309519165960714326864380141609),(1033,626463554157837648549011685420),(1034,107599010140683813457141833),(1045,1646761),(1055,13134590746619499847716),(1065,1080980466318254105),(1075,107900798693564821878898713),(1077,1135039612349767804),(1081,141304357847136),(1085,1581114),(1087,554634921033227833839655993385),(1089,1080980472224153625),(1118,1441214007528112173),(1119,918838790206218397),(1120,3416373),(1121,208915598770235),(1122,1153060608667295957),(1123,262470492037476332790507159556),(1125,1582216129874555527191914881294342),(1126,169328750534692),(1127,3481957),(1128,2924853),(1129,1391671665465532452),(1130,3166903197251826208489209282301500629522104324),(1131,123159665344664),(1132,2629929),(1133,140753663099049),(1134,12147957908),(1135,3383655),(1136,2941285),(1137,140753663074473),(1138,17181769909),(1139,828759099802067089),(1140,117110337872025),(1141,14295670937),(1142,77380144799411771899379857),(1143,2097305),(1144,3121473),(1145,1080987070099554416),(1146,37783433305407044301864985),(1147,2924865),(1148,209461327675424),(1149,15101305045),(1150,169328750534676),(1151,3121461),(1152,1441205211435089945),(1153,101167217746073),(1154,1387164214124494889),(1155,1387164214527172649),(1156,1387164214124494893),(1157,1387137825644060713),(1158,117110136479901),(1159,17180688408),(1160,8301940159511086178452),(1162,3121467),(1163,16019595419596077100335112),(1164,954873078675570713),(1165,1008909682771492904),(1166,1153060607593455816),(1167,11806425149668885504025),(1168,1157565306396672169),(1169,1134990677303369813),(1170,1507391),(1172,3383679),(1173,4868308181600336446917668801781801),(1174,72541305133021638626189340),(1176,963880834330329169),(1177,1661896990164615260),(1178,1157494381788962841),(1179,95668317429913),(1180,77078356066362034874646680),(1181,1153060607123488925),(1182,123709353599124),(1183,14295400517),(1184,14362804376),(1185,1482900),(1186,2150158270771006118235229424582662),(1187,500914421643819640010762882085025894088710),(1188,292188005484524000307753648198),(1189,122610177507483),(1190,810740851927687220),(1191,2097333),(1193,2072769),(1194,1157541660923265108),(1195,1157524068602740788),(1197,954858789118541908),(1198,139103791751321),(1199,139103792013496),(1200,139104395657385),(1201,72541747845903548038881321),(1202,106115221594285),(1203,2629941),(1204,85838345315523856779345932),(1206,13490389161),(1207,110513066680473),(1208,139101174431925),(1209,103366241099929),(1210,3416421),(1211,3023205),(1212,106114751733918),(1213,963886881912307737),(1215,106114617516182),(1216,1607853794636169308),(1217,1391669466240679972),(1218,1153060607123480733),(1219,1144030867007455257),(1220,16980123832),(1221,11342651542),(1222,1715930838636208196),(1223,208915598639163),(1224,1711437685778587693),(1225,127554691473544),(1226,117110136447129),(1227,2576168112700828914875934930616368),(1228,2398315446753187594260),(1229,16980443361),(1230,1900713),(1231,13490364585),(1232,139100570427565),(1233,12953551029),(1234,140754468577477),(1235,1384511),(1236,633893310308972270357711093904),(1237,176475173322772),(1238,1153060607593291949),(1239,140200283406486),(1240,17114833128),(1241,968380035307602073),(1242,140200686117008),(1243,14056991003448674074683),(1244,12349259839),(1245,139102516387988),(1246,13356171433),(1247,1441256888481480736),(1248,117110337872029),(1249,117110136447133),(1250,12617949353),(1251,1153060607593193629),(1252,1153060607928795293),(1253,17181843657),(1254,742854090684827965437199548428),(1255,1153060607593242781),(1256,13134568226422339772457),(1257,14093884496543493054526),(1258,1153061707440644286),(1259,1148557008301646014),(1260,140204712886460),(1261,120409141239965),(1262,1144031961552789577),(1263,76473265913200372505485376),(1264,38388006841624610300207129),(1265,90673421260580225223573545),(1266,111225861386506744800010320),(1267,139101174407337),(1268,106115490029737),(1270,623979814585402618441552625705),(1271,208915598639155),(1272,9371954912322101911670),(1273,725165861937872960),(1274,3984965149811404062765),(1275,4612217488267354218532),(1276,37782916828106974120288297),(1277,1720444882952634419),(1278,11585127269531094761514),(1279,208915733127276),(1280,111225344855152483302383633),(1281,881506403118082487465038725156),(1282,14352044320389790793794),(1283,123158724780057),(1284,123709756727494),(1285,1153060607593291957),(1286,132506252288184),(1287,1387155418031357977),(1288,37783433354953237272592409),(1289,209461327675440),(1290,13208440776058035019846),(1291,14429913241),(1292,1387141124380270633),(1293,3514649),(1294,119859250946199),(1296,17181450393),(1297,118210252177561),(1298,1556633),(1299,108203546837467422882717769),(1300,11419342024594984124177329595921059681764060110854),(1301,107598567396306945705582628),(1302,7047028777),(1303,14430027929),(1304,1008916274136915993),(1305,1441187619047448601),(1306,1337604827618082848),(1308,139104395632809),(1309,31434469602905265302405128),(1310,900812290960719897),(1311,11843318661459831234596),(1312,20771337609745775615846075549136060422),(1313,16980123829),(1314,959370087072440477),(1315,34155954888285161131450388),(1316,17181253785),(1317,108203214782563847118708809),(1318,6789163011031534575640),(1319,106114751766686),(1320,108203214751036999385817126),(1321,14020534371063455162464),(1322,37783101313563760603562032),(1323,37783433377477285340905520),(1324,9371995421074818834541),(1325,9445818456401232175129),(1326,132504104665257),(1327,16174743721),(1328,13134568225872584286281),(1329,140203706269883),(1330,267898183950914175001258628602374615798462124728041476),(1331,905332389907341465),(1332,1715930838636208164),(1333,37782916828106975730884644),(1334,1049447025274388617),(1335,108203214796076295335501894),(1336,107598382910851808959569961),(1337,139100369002653),(1338,12752167062),(1339,89464680070535919931039752),(1341,9372081019709342351544),(1342,16020111928430140967780360),(1343,1144052858179518583),(1344,1711436584387567645),(1345,1144015471764291696),(1346,14093884498194169839678),(1347,1387141124380196884),(1348,1008859096646262821),(1349,17114341560),(1350,111225344855152483302449200),(1351,131949784834093),(1353,14765695045),(1354,968375085693083784),(1355,17114325136),(1356,140202833797318),(1357,92362533871653),(1358,3984965149811404062756),(1360,121510733471942),(1361,141304223498304),(1362,94561557094437),(1363,208915733127260),(1364,106115221127270),(1365,13577880060690558484528),(1367,123708481405096),(1368,17114300603),(1369,1080962877890625573),(1370,1153060607929000136),(1371,756688303839027224),(1372,1391648023146528800),(1373,103365905588333),(1374,12752068761),(1375,209460522156052),(1377,1153061707172241598),(1378,106115624018070),(1379,4686036006804967432240),(1380,34156213151735780800331821),(1381,124829523547186387865100389),(1382,11806425167262682259481),(1383,986392784616775837),(1384,1144046261109710960),(1386,12550865071),(1387,1391679362986295346),(1388,36876591299175193877299220),(1389,1153061707440677054),(1390,77380587462712848020643924),(1391,7121289991998519247008),(1392,1387155418434150425),(1394,1441187619047579689),(1395,9372085521654668328988),(1396,7010591496113241112604),(1397,1724948484660797541),(1398,16980353237),(1399,215425143324316050159313223684),(1400,262463237301822896465588043780),(1401,2292174757820739162940200003551238),(1402,1900725),(1404,1387155418031472665),(1405,1711436585461456925),(1406,141304223744064),(1407,89464679944432381115793433),(1408,12483289211),(1409,11806488200064876650521),(1410,13134550210373489336356),(1411,623994321990593077395828572185),(1412,14093884496544566927422),(1415,1603389776219381796),(1416,140747689328664),(1417,38387896287281848531796009),(1418,4685981958109330366512),(1419,9335047913369357680668),(1420,1540277),(1421,14093884491596093177915),(1422,14647093138680357363716),(1423,123152148111385),(1424,1144037459110830105),(1425,963864884028973093),(1427,1144037465285910726),(1428,102816485286045),(1429,314470926117855854012699901988),(1430,1008892082800304153),(1431,119688341966159519812812806),(1433,2398315445104255696916),(1434,55616085340969195075444777),(1435,119860459110452),(1436,14093884482798926438459),(1437,963869282008465433),(1438,16175079608),(1439,2097345),(1440,140749568475188),(1441,1878058225996693540),(1443,13134568225872584024105),(1444,9445602263833815392413),(1445,1387176308752285716),(1446,4685765761137155244052),(1447,119687825596956837415600194),(1448,2398342471100536193044),(1449,13134550210372683866117),(1450,11400556238304780255240),(1451,1153027620096811168),(1452,14093884494344469569567),(1453,119860459208768),(1454,170159960854643537020378042922129953071110),(1455,9334903784443023360044),(1456,27404360062709763976092039114932252269254893764612),(1457,14429790361),(1460,32644834507255022082097172),(1461,14295670941),(1462,13134590746069945851940),(1463,14093884496544566927454),(1464,2576118583008228204384299392303110),(1465,1135030259721871385),(1466,279803767727964067984755073044),(1467,12953493677),(1468,16174883000),(1469,1135017065582338073),(1470,14093884491596093202491),(1471,16980517048),(1472,38386531012023421849829401),(1473,1724945735411712050),(1474,2576168112700828914873735840317502),(1475,119860459012136),(1476,1860053724232704050),(1477,1720444884832141391),(1478,6899861498665441206300),(1479,1441187618846138393),(1480,14094172729670101770343),(1481,1657386792259280944),(1482,106115490029716),(1483,4685981958109330366505),(1484,1441205211435089949),(1487,1387164214124421140),(1488,2150158270771006118239079124484100),(1489,107599010140683813456879657),(1490,864785694038827049),(1491,1139541012483776624),(1492,11363951037709325606936),(1493,7858875984734298349589),(1494,9334881233455377195073),(1495,970568567251504534098876243974),(1496,1441214007528112169),(1497,11806488226453558616105),(1498,9372085521659903320190),(1499,144294678971646624732516993322805027389446),(1500,17114341557),(1501,4612235519711112437801),(1502,139654889177207),(1504,1342133714939117611),(1505,89464348029139843910148101),(1507,1441187619047464985),(1508,6346436628220253446184),(1509,9335065932722917834780),(1510,954831848063475796),(1511,1657386792527921231),(1513,869298644078395420),(1514,8264992624863697272860),(1515,8855288435223476666396),(1516,1441187617638129681),(1517,1711436586065551445),(1518,594245072691046850945888796688),(1519,229256563884091),(1520,13134550210373489074181),(1521,102816485187737),(1522,886463599936557923641493995592),(1523,1441221704109383721),(1524,14765694997),(1525,1441205211434975257),(1526,11806353092075116109849),(1527,14430044313),(1528,1139514620110077996),(1529,1711436583582261277),(1530,309521886043776919736875819033),(1531,309519165702428369790238531609),(1532,13208400242012188368963),(1533,309519165554831899202425266201),(1534,13134590746619499946025),(1535,12148121757),(1536,106115220947040),(1537,1843393),(1538,37783433377475084706750505),(1539,1148541614803312800),(1540,13134644787616005070889),(1541,169882935853115),(1542,4612235516959112183844),(1543,37783433377473433627410473),(1544,37783433377478385121165392),(1545,14093884496544365551703),(1546,4612235519711247114276),(1547,4612235514763310112809),(1548,37783433377478385121165360),(1549,38388006967750141965828144),(1550,7121294495048188510236),(1551,4612172457769041264672),(1552,25390246441303524050518020),(1553,9445881507354026614944),(1554,9445818456958840709280),(1555,120960574914760),(1556,11843381714603527905339),(1558,1607831799772512281),(1559,102816686710957),(1560,106114550341785),(1561,25942680003083386629978382538154258800297690316804),(1562,9334899276994636021812),(1563,314470926117851349310339678249),(1564,2097321),(1566,16175079623),(1567,17114603704),(1568,102816485318825),(1569,176480005865580),(1570,3023169),(1571,2292179711696774707174586888618009),(1572,96720854660121570302099465),(1573,1441205211435089951),(1574,9887797121270665052173),(1575,37783433377473435439538224),(1576,14295826580),(1577,202864257794080),(1578,89464679944441726964629529),(1579,17114833080),(1581,139103322153148),(1582,17181352089),(1583,140204713033918),(1584,1144042406913048616),(1585,117659892261016),(1586,10330856742414945779720),(1587,38387564200831634362466336),(1588,1387137825308483604),(1589,16980385976),(1590,980563363679120083354257047618),(1591,17181450409),(1592,9334863235549139206188),(1593,111225861386506744732852297),(1594,11806353092076257017881),(1595,238056615977008),(1597,1387137824704405529),(1598,111225344864159682825420845),(1599,1148550412170936464),(1600,111225344864155832655814697),(1601,17181515945),(1602,14362681496),(1603,139102919499924),(1605,101166412267569),(1606,13208765037980454551655),(1607,309521886228190317278174355481),(1608,4612235516962535153700),(1609,14093884494345342271579),(1610,1153027620096778397),(1611,14295793757),(1612,982954919263072627079889969158),(1613,314474553264218049226805329945),(1614,11806488226453558517792),(1615,1441214007527866385),(1616,1582216129874555527191914881269764),(1617,15570739353),(1618,980545229865414659283519406086),(1619,1153061708514386064),(1620,119997251088368065889599494),(1622,171521090038356221333438534353362356461574),(1623,208915598811243),(1624,517249969199395741771411336494911381028870),(1625,21103644591356310488466182758950109190),(1626,111225344864159682825560109),(1627,89464680070535919931039782),(1628,208915598630941),(1629,4686035998006323953693),(1630,208915598680155),(1631,51176860029092451087105306344711831556),(1632,119988322805688494725439494),(1633,119997251088368065554096134),(1634,126045163706886331727814662),(1635,114859317017074624975249458),(1636,17181843625),(1637,14899929288),(1638,7859182271293958594710),(1639,140202833518745),(1640,140203907260585),(1641,9298028311789867204636),(1642,210015244378174),(1643,10330847735215691055112),(1644,123709353795741),(1645,65968618528933230322821002277857312772),(1647,1724938037890949188),(1649,828755250638290972),(1650,1724931987959431193),(1651,140203907285161),(1652,38388006945228295068098601),(1653,628927946231050820324992352292),(1654,17114661089),(1655,15637995689),(1656,140202833797289),(1657,208915598762029),(1658,15385147564608570368041),(1659,19948973304261589440970756),(1660,119997251088368065889673222),(1661,139102919499976),(1662,10883930309550351187974),(1663,140202833797270),(1664,8117526716334215700516),(1665,76472860084782366611382308),(1666,16175079593),(1667,11342651455),(1668,5131974574335942536392242470117460),(1669,13135072689504190767140),(1670,14020912673431214268436),(1671,14020912673430744506413),(1672,38388006945228844823846948),(1673,13134590744420476690477),(1674,208915598762085),(1675,11363649242107258019859),(1676,15385147566806989709348),(1677,1711437685778554909),(1678,954846687443263509),(1679,1896074823731028004),(1680,139652339499127),(1681,123159665344537),(1682,8191309240709761646676),(1683,115154538258862062290378790),(1684,14056991003448674394150),(1685,3434468581164875986866982012495876718248116228),(1686,828761848849604761),(1687,38388006967746293205270566),(1688,1157541659983642688),(1689,141294761148480),(1690,141300197212272),(1691,13208440776058035019814),(1692,13134568224771730415652),(1693,13134590746619634556964),(1694,13134644792563942072356),(1695,1950091077801508884),(1696,1157548257858814016),(1697,1010196855010600906639956099138),(1698,1157541660788949056),(1699,1157542759495286848),(1700,141294761197632),(1701,141294761181248),(1702,141302344581184),(1703,141295700803648),(1704,141295566585920),(1705,4686036006804967432228),(1706,864785694039244849),(1707,864785694039261233),(1708,7822284272946888998961),(1709,1157519670690938924),(1710,9372081019708738306217),(1711,7896071249241727221809),(1713,1157557054086283376),(1714,5756068766866727477272),(1715,1157548257858945120),(1716,17114292408),(1717,76776124606954777953632425),(1718,1134975283402481709),(1719,954862637341638700),(1720,38388006967750141697368112),(1721,14020376775865171681388),(1724,2576168112700828883344689084383282),(1725,55615273738279747003916336),(1726,1581243),(1727,1711437685778685997),(1728,140203303641272),(1729,963874786211225752),(1730,196271215050844),(1731,7858979576871845167205),(1732,891796295479115800),(1733,37782916823603376439337033),(1734,38388006913682204338290733),(1735,140203840626879),(1736,140754603065531),(1737,14093884498194169970782),(1738,1507487),(1739,262473817026211141840734928902),(1740,980563363679120080605477978178),(1741,83571407511576),(1742,139648178249752),(1743,108203214751036998446268454),(1744,1153060608667295949),(1745,9371954913972779024582),(1746,1144037465084567752),(1747,13134590743870720876589),(1748,14362804249),(1749,314470925970277396722475245613),(1750,12953542825),(1751,13134568225872584187940),(1753,4686036000204541804589),(1754,963880283500453940),(1755,139652608131198),(1756,963817602814386213),(1757,1139531664621289536),(1758,14294753301),(1759,139104395690157),(1760,89464680079549715785760804),(1761,8032626513990533241755717719015430),(1762,139650392899624),(1763,17114341529),(1764,16175079625),(1765,66498742336049359281422377),(1766,17114341545),(1767,1153060608667246805),(1768,132506252026009),(1769,12550840493),(1770,567611759686263561220191520715571594469382),(1771,419244659132234348366789020977510809206790),(1772,517250301749810843667535316035428029693958),(1773,4612235519711112765513),(1774,1711436585461620813),(1775,1711436584656314445),(1776,11611119674),(1777,21103786607843360405955800021114101766),(1778,17047404663),(1779,1711436585461579853),(1780,1878069770264682516),(1781,905319193217540233),(1782,139102516584605),(1783,8264843975289668870229),(1784,4685765761137155350569),(1785,17114833049),(1786,1157548810836099116),(1787,140754468577468),(1788,140204712763580),(1789,2398315446753187569689),(1790,117111747322013),(1792,196266382622740),(1793,16107503721),(1794,954868680628895769),(1795,115461271021070226872057908),(1796,589382020818824303714407374620712511971334),(1797,1139531665762648237),(1798,12987503176741796053024),(1799,900825485100638272),(1800,38387564200851424833544233),(1801,9372081028506306920484),(1802,1441221704109482016),(1803,1143997876692328521),(1804,94569274712101),(1805,8855446054062535483441),(1806,1153060607123366045),(1807,8855247895676850700337),(1808,448172682228275405254516088860),(1809,963884682957062280),(1812,1556649),(1813,567611759503682254963597924585465068961796),(1814,6247291675579370342920940937314324),(1816,1134976933408153711),(1817,103915459944506),(1818,107599010140682712871411717),(1819,1761433),(1821,98962891939877),(1822,881473760903485799113733873716),(1824,68727060930662),(1826,16175136961),(1827,7858781405293094281252),(1828,4612235513112163622953),(1830,139100973129885),(1831,109958210035753),(1832,109962437927013),(1833,107601777399995598173962276),(1834,117661166780441),(1835,38386973832963681820303389),(1836,117654455656473),(1837,117661166764057),(1838,17114734745),(1839,176475576115236),(1840,38387564029691549584793636),(1841,1724935838666096676),(1842,123152013795353),(1843,1008898680406999065),(1844,77076953992189395090079769),(1845,123157718237248),(1846,1441221706257014815),(1847,1139532216055365696),(1849,8782597818727640525625098340900870),(1850,119686534126683053747314694),(1851,980486897386778786308777385990),(1852,1441187617906696224),(1854,15237582626913455136821),(1857,1724948480633823264),(1858,9445877019145481199742),(1859,1153060607660359837),(1860,139104395567261),(1861,594278924901558973735740383291),(1864,8264970106869386051668),(1865,9371774751291959394388),(1869,881490083615948128473408380981),(1870,828757450534666376),(1871,4685765761137155276832),(1874,32946327961800135745257476),(1875,13134644787066249257001),(1876,15385147560757058314260),(1877,980545229865414659284123492358),(1878,1008901434823671866),(1880,1072120151775430226237511245853),(1881,623976186147646732076914647069),(1885,2398355981899217051668),(1886,7727912519337753663579841274028038),(1887,21104029974469940051260169932947824646),(1888,1950175749793554468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6c110820d1bad 0x72e35486950632 0x25141a2845307dd 0xc6c110820d029e) (w 0x94c30b86a30632 0x15f42bd85a10b46 0x72c36d87471612 0x24941c287ad014e)) (q (w 0x201c459865f0fd6 0x6dc3b3884d10fa 0x1b20dbc06d050a 0x111464f413b8276) (w 0x2be40cd86e1197e 0x1d8c4248803141e 0xbe617482eb049f 0xc6c2a0812b049d))) (q (q (w 0x2e2c17c85cd150a 0x1cec49486a90d2a 0x144c2cc89ff0e5e 0x93e0db813b8276) (w 0x192a17cc151175d 0x197c3f5899d0a9e 0x93c40388b300da 0x104442d41b7836e)) (q (w 0x1e145b1882b112a 0x4454424f80da 0x21c44238761094a 0xc64062831a8003) (w 0x1d0435487311bd2 0x166429e8b090e8e 0x93c00088a90146 0x1d8442388711002)))) (q (q (q (w 0xcc14e81b7115a 0x193c330400180e2 0xa840b2842f01f6 0x23f41228099014e) (w 0xc6c09582211006 0x1aa434a8a850632 0x1cbc39d81fd1252 0x129428980df0b5a)) (q (w 0x169403681a70066 0x1a5c45940c585ce 0x3143b3887d100e 0x22ca062c033094a) (w 0x1a2c095c92916fa 0x31409d880715c2 0x129434b88a8818b 0x15e209dc8710ec2))) (q (q (w 0xa842e68a85085e 0x185c0fe89290e6a 0x2b840a8815d0d16 0x2004122813b1702) (w 0x3144568761108e 0x41c685a505ce 0x217a000c0710066 0x1c641588990822)) (q (w 0x316036878916c6 0x20ac09dc41f10bd 0x4062806d02cb 0x31627684c88003) (w 0x341403641b78682 0x200a000c0010066 0xce27b85fb11ca 0x93e14d82910ee1))))) (q (q (q (q (w 0x403682851759 0x1b62fa8c388003 0x37a1ecc29b12bd 0xf6e29e8d71043a) (w 0x9e41f7c0cb1371 0x12b650b889a88a7 0x35fa2a9c2771a59 0x2c222b3c2171426)) (q (w 0x88418f457999be 0x9dc131415d82ba 0x89e1138064863f 0xc822d1ca171131) (w 0x11ac37945c182b2 0x193e009804a8c97 0x264330c24704a5 0x1a5e2358bca8d1f))) (q (q (w 0x94a36cc2bb16bd 0xe7c1a646db8afa 0x9fe13f89b2873f 0xf4a2c3c58714a1) (w 0xb542f440398072 0x17a61738e5687a7 0x232a379c4e11b55 0x204c447470f80d2)) (q (w 0x1fe627387f88e2f 0x1032337c4370cdd 0x1384595440d8aee 0x50666a8140901b) (w 0x1c3a2bbc57714c9 0x10dc4fb470f8036 0x21be1098e109027 0x1e422bbc3d70aed)))) (q (q (q (w 0x132243bc2c1057e 0x2464c3450a2a 0x38dc6f248cb9b36 0x232e46580010b8a) (w 0x17145de8c8f1c41 0x232c00085830aea 0x21746ed88a891cb 0x17145de87c912da)) (q (w 0x9ec00085830aea 0x144c0db48e591ca 0x160c4728802836f 0x372a472c001086e) (w 0x31ac58f49138296 0x232c000827b0b06 0x2f2419048cb91ca 0x200a472c155123e))) (q (q (w 0x24be21b89278b06 0x249c00049518002 0x2465c8cb12b3 0x232e465895f886e) (w 0x25ae44d80cb0f15 0x2fba4bec51d0991 0x36746f28af509ea 0x160c46585c51162)) (q (w 0x42c188030002 0x8400f84da9367 0x146c49289969373 0x265e29e85830b32) (w 0x3622021c0431631 0xb9c4948a8513a6 0x305c2d780430e5e 0x113c2c185990f0a)))))) (q (q (q (q (q (w 0xd5c2758b3d0f06 0x10e27c8b790ef2 0x13e610784e9132d 0x1de42758c170f09) (w 0x1dbc27c878916f2 0x10c3b58a45059e 0x166412589b30efe 0x8746bd88888087)) (q (w 0x10c4a180b1111a 0x305a4e9c24b1366 0x13942b649eb89ca 0x38c1a789d28adb) (w 0x171418985830086 0x194e1c986528087 0x222a4e9c0430f0d 0x10c12589b311d2))) (q (q (w 0x319c2c5404393a6 0x8746f6876b02b6 0x1e222c5c7190f06 0x1e2c3c3858b16fe) (w 0x92c4d980430efe 0x31ac474888e8b17 0x1714189858301c6 0x274c475888a93a7)) (q (w 0x162c021824b1366 0x162e2c180de8087 0x1e144e9c7890f0e 0x27de3b68af509ee) (w 0x1e0c6b584150f01 0x27dc3c587191427 0x1dfc3b6896d0ef2 0x10c12589b30b8a)))) (q (q (q (w 0x22342c5888893ef 0x222c2c180e31ba2 0x23a42e283130f82 0x92c4d989f70086) (w 0x222c2c189f08087 0x23ac2e2888f18d6 0x92c4d983130086 0xd7c2b0404393ee)) (q (w 0x19cc36384cd0372 0x1a8435186a512ea 0x13321afc517031e 0x63c28b8ae511ee) (w 0x9ec02148e989de 0x23de53489fe8087 0x1daa4f8c4ef0a26 0x10f423485af1d7a))) (q (q (w 0x16643bd87770e92 0x345428e8ba093ef 0x16042658b531972 0x10dc73986f90e76) (w 0x340250fc4f10b32 0x14d43bc8a3789e2 0x1e1455b89f10f12 0x43bf89f7034e)) (q (w 0x11841c149f7886e 0x3404532c47314a3 0x69c3c28ab709ca 0x1dec3c18ebf0ed6) (w 0x1dfc3c387490eee 0x1dc44fb84370002 0x69c55b8d0093ef 0x1dfc2338a798f0a))))) (q (q (q (q (w 0x163426f84370002 0x29e43bf4a918bea 0x1e1427284370002 0x25c0528c2094f3) (w 0x87429e89991902 0x2c9c3c04a9f82b6 0x272c3bc8357082a 0xe3c54f87890be6)) (q (w 0x1be438d8b47099e 0x117c23a876b1ce6 0x17143c384e514f2 0x1dfc3bd87770e92) (w 0x2a443c184370002 0x1e2c3c281a7156e 0x274a4fbc77113ee 0x27dc3b6899d09ee))) (q (q (w 0x284c3bc49d38f0a 0x1714415828518d6 0x27dc3b689d30f16 0x1dc421b80010efe) (w 0x26cc3fd49d38086 0xd3c44649b38086 0x223c3e0819313e2 0x171418980e318d6)) (q (w 0x27de21b8001050e 0x69c6e8858b1119 0x31ac447888b13ee 0xc4c14385c501c6) (w 0x27c24fbc4370002 0x27dc4444a138326 0x274c4d984370002 0x20146bd88029367)))) (q (q (q (w 0x27de143834f1c3e 0x3744401858b1009 0x201a4fbc9f7034e 0x249c07189f707d6) (w 0x249e40085c50626 0x11a42d78ebd0f55 0x2acc68089f7887a 0x21e442587650f96)) (q (w 0xc4c0718e0307b6 0x249c2cc84370b8a 0x171418980e3069e 0x274c4d98927086e) (w 0x27c44584a798086 0xd8a548c9270326 0x134c0cd802f0802 0x504307833f0c46))) (q (q (w 0x12242a085550442 0x2a142e683b9091a 0x1f22017c599086e 0x38c53c834f1522) (w 0x249c21b85c50626 0x2c4a0a0c04313a6 0xa1c2fd88ab124a 0x22a43e3859911de)) (q (w 0x171418980e30282 0x10c4e98927086e 0x2f7419f897c8283 0x1234244805d00ce) (w 0x13542a28a850a86 0x1cd446f89290dea 0x1761a985990e5e 0x1744c887050fd1))))))) (q (q (q (q (q (q (w 0x10dc0d380df124a 0xf7c5a98cf680bb 0x187c37a85870a8a 0x1cbc39a88df1252) (w 0x68a1a7c245086e 0x237c49485870a8a 0x2a1c1fd84ce86c7 0x16021dcc6f10d16)) (q (w 0x67c19d80ef0d32 0xd8c3788b530772 0x10dc65c86c30cd6 0x147468a8991048a) (w 0xd3c553843d13fe 0xe7c08e43638b32 0x262c21283f5143a 0x1eac22c8175015e))) (q (q (w 0x345428e843d06c6 0xe341a789ff154e 0x226426f892500ba 0x20ac5b1899d10be) (w 0xa6c2cc84a507ca 0x37c3b2884b10f2 0xc4c0718dd1034e 0xba02ec4370b8a)) (q (w 0x217444b84df124a 0x69c4158b63133a 0x212443a87630536 0x1bd435e872f1252) (w 0x22c428989ff0e6a 0x171418980e31ba2 0x50402e89d3086e 0x10c4e989b3124e)))) (q (q (q (w 0xd4c6838b84805f 0x267442d889509be 0x14f42cc882b16c6 0xc4c0718dd11156) (w 0xbc45484370b8a 0x10c4e989270282 0x208459a8910805f 0x1f3445b81931cc2)) (q (w 0xa1c2fa85fb155e 0x171418980e311de 0x10c4e98927086e 0x26945c3405d805e) (w 0x37e2fa8c8707fa 0x1d0c5be87050719 0x289c32f86ff0fd6 0x218444d88b3116e))) (q (q (w 0xa6c4158b6318d6 0x171418980e31ba2 0x274c493805d086e 0x22b202ec02f0086) (w 0xc4c071802f07d6 0x274c49384370b8a 0x27da017c05d0086 0x1d9442588790b32)) (q (w 0x1762d2866e8087 0x28ea0a0c2e916e1 0x32e44a2802b02b2 0x115c39d8d15176e) (w 0xba41758e73088e 0x2b94292402b89e2 0x33e430b86a31762 0x17341c984ff0d86))))) (q (q (q (q (w 0x1d1c4ff85af1972 0x166421b8e730e76 0x5d610d85c082b3 0xe7c1a6839d03bd) (w 0x16144658ad0869f 0x1cc44ff43638b8a 0x22342898c550ce2 0x215444788890f82)) (q (w 0x219c41f43938002 0x223c44487c10a26 0x160c45888cb10aa 0x310c48f43938726) (w 0x144c3ef8bff0f42 0x1f044468599031e 0xee63fd888f1112 0xe4c1dc88cb0275))) (q (q (w 0x424787fa8277 0x200a1c9c02f0276 0x4ec1c98583091e 0xf6c445413b805e) (w 0x13b4000888f111a 0x442a8889111a 0x222c46580608727 0x2012030c2910b26)) (q (w 0x160c03087fb1196 0x3442030c13b0726 0x238c3fd43938a3e 0x160c01943b98bf6) (w 0x4ec03083b90002 0x4ee48c802e80c3 0x221a1dcc51f17e9 0x281c017413b8276)))) (q (q (q (w 0x221a030c0610276 0x25643fd413b8842 0xcfc28e89f887f7 0x10a422c43fd89e2) (w 0x15fc54e81890a1a 0x287c2bf8a7c8803 0xb40c98155013a 0x2f6417c8ca4884b)) (q (w 0x182449486a90a8a 0xd0c397873b0c0e 0x6242d88aa7048e 0x123e27881930b32) (w 0x10dc66186e115ad 0x28ec73b818489a7 0xf5424b895a830b 0x111426384c103ce))) (q (q (w 0xc4c03781850296 0x21943ad84370b8a 0x1a444678b5283cf 0x109c0f38cc309a6) (w 0x2f420641e788b2 0x287c212802b0e8e 0x2104432875b1d62 0x10040f3440d8326)) (q (w 0x10f420c897b081a 0xd5c674850d091e 0x2104432875b094a 0x17ec278802d0b32) (w 0x1bc0c989f1111a 0x22241fe85c50626 0x222c21b800110aa 0x79e21b8001005e)))))) (q (q (q (q (q (w 0x17141898d0500dd 0x1f042c5888d086e 0x79c44584370002 0x10dc000888f1112) (w 0x10643fe406180c2 0xfe430e8cd683cf 0x15b4553833d0e76 0x2d41fb440d8b32)) (q (w 0x103424bc43d084b 0x134e068810902aa 0xfcc542833d1cc5 0x134c3c9846903c2) (w 0x102c20280bd08fa 0x1f44402802d03ce 0x69c557827b0fea 0x13941ed859913d6))) (q (q (w 0x224a0f0c3570b06 0x326a269c4210832 0x105c42b45258906 0x1606269855590b2) (w 0x17140f085859b46 0x9ec0f341e186ae 0xbc26981a7155e 0x187466d8eaa8b0f)) (q (w 0x16ba311c1550d52 0x188c24bc73b092e 0x188e2cc80d10212 0x1e4c234834f07e5) (w 0x1f44402822b0c46 0x9ec3a887f30fee 0x368c55780bd019a 0x171401685870816)))) (q (q (q (w 0xf6c2cc89eb034e 0x6541ab858309ca 0x786017806103c2 0x21641c685e910ad) (w 0x2cf415b879b1b46 0x1f6413d8b19121a 0x17140f0885f0fea 0xf6c2cc89eb00c2)) (q (w 0x7861ab858309ca 0x8f6289823d123d 0x3442c3c27b1281 0x200c34cc02f0c47) (w 0x9ec55746bd83c2 0x200c6d286ff834e 0x78403086bd0b8a 0x201466c87aa83c3))) (q (q (w 0x201468287b28d7b 0x162c26985870e87 0x1f22433c02f01a2 0xbc43380d1190a) (w 0xd3c3f4486783c2 0x1cc418e89910406 0x2a143a387410d52 0x12ec1f9826b05c2)) (q (w 0x368c13d8591167a 0xd5c202847d0b8a 0x2cf40aa86bc91c7 0x368c3a1827b11c6) (w 0x17142c1858b06ae 0x27fc19e898c8d7b 0x137c25d851307e6 0x267420285911162))))) (q (q (q (q (w 0x1f241ab82850066 0x1d0e0aa878e8067 0x171435e80331b49 0x219c34c87f48067) (w 0x784030802f0066 0x78616789c48067 0xba34cc2b91489 0x265a35ec85b1cb2)) (q (w 0x219e18987e51aaa 0x9ba471c0d118c5 0x19244a1809118ca 0x22ac0aa891f0d46) (w 0x369466c8b3d0f4e 0x171442d802d04f6 0x244603086bd005e 0x3104188805b14d9))) (q (q (w 0xfcc433826b1d3a 0x102c20280cd0976 0x137c67788a91156 0x35742c98591167a) (w 0x1af448887c70522 0x171418980331002 0xce030802f01a2 0x1af601986ff100d)) (q (w 0x28ea433c417005d 0x219c44d4911841e 0x1af4493c8a51233 0x238c01746bd8066) (w 0xcc40386bd0f9a 0x80c0ef87ea8d7b 0x1aa4363831d196a 0x17441ce87470e8a)))) (q (q (q (w 0xfcc170839f069a 0x14f423e84bb04d6 0x1f3467788b3080a 0x22dc3d681550dfe) (w 0x16441b98cd909be 0x171413d8da515ea 0x201c35e83ff115a 0xce030802f0066)) (q (w 0x210c3ae802b091d 0x64c72a841910d2 0xe762348d008057 0xac20c85d18f46) (w 0xae01784f10326 0x55404e89ab0635 0x1af427885d08d7b 0xbc20c802f0326))) (q (q (w 0xae03080330056 0x86c39d8cb91965 0x1e6a2e8cdfb1ce6 0xbc2e886ff873a) (w 0x1d5c41e88510326 0x33a4286851d1c9e 0x1af437f474590ba 0x1840158e4f0e8a)) (q (w 0xae0198193005e 0x1d74026c2410099 0x64c21b88691086 0xba120c2e905d6) (w 0x39b402646ff89a6 0x1a8464d8bd917ce 0x21646ea84831d7e 0x214441e875710ae)))))))) (q (q (q (q (q (q (q (w 0x10dc0c9802b0dfe 0xae0198599005e 0x6e42228cc50ce1 0xac72d404d9476) (w 0x10dc292402b805e 0xe261c487e88a4b 0x238e28984ed11ed 0x23de3b28d050e99)) (q (w 0x22c42fd8cc90f91 0x2cf42c5889892b3 0x256e3e18285112e 0x262e3dc8d051095) (w 0xf0611083c1189d 0xde41e08763197d 0x24a434a86f51716 0x27fc397873b0e6a))) (q (q (w 0x10dc289858b09da 0xf0617482eb0b32 0x345465c8247033d 0x2304398825313fe) (w 0x27418d86a1132f 0x26ae0cd819902aa 0x17ec6648b8d0f61 0x106401749b38712)) (q (w 0x217a4adc95b13a7 0xa1442e8b3d0b16 0xac4ad89f78f76 0x3754350890092b7) (w 0x27e62cc875d1126 0xbc4ad86ff0aa9 0x1bfe5c4868a8aab 0xba296c52d0ae5)))) (q (q (q (w 0x1f1c4adc2851b52 0x123a015c02b0aaa 0xe743a587a91c8e 0x1742247c4f10326) (w 0x286c28680d7003a 0x27412c869311a6 0xff40c9848f02aa 0x16c200ec4f1005a)) (q (w 0x1e722aac3371c8e 0x1d1c1c2869518f6 0x155400e8b8b0fb6 0x166421b8e4909e2) (w 0xe3401787450326 0x762e28da505ce 0x13c42aa86bd091d 0x2a4a247c02f0326))) (q (q (w 0x2e2c3ce8e6308d2 0x166421b84f1091e 0x123e01781930d7a 0x1e6c2348e4f1a01) (w 0xbc0c986bd091e 0x762e2801d1b4a 0x2a9c19e8ec10e75 0x138c680843d0b62)) (q (w 0x265a247c8e312b2 0x8922aac19b0332 0x191c19080d70052 0x102c05e85550d42) (w 0xbac2c5835711ee 0x554247819905d2 0xf044ac4029813a 0xa6247819b0052))))) (q (q (q (q (w 0x66401483c11365 0x262a014c48f0336 0x38a43de42258782 0x123c0cd82250052) (w 0x330a014c9f705c2 0x85439d860f0d2a 0xa46d242159322 0xbc2e282e7071a)) (q (w 0x26cc1c64029803a 0x27fc0aa82450a26 0x1a54398831b198e 0xbc3a387410d52) (w 0x332a112c1990b32 0x10dc11285cf08fa 0xac014801d0b32 0x27da014c0610066))) (q (q (w 0xac00e8029091e 0x17146d280610066 0x32fa00ec0610056 0x35a014c2eb05d2) (w 0x1a4c3d38a1b013a 0x6143f28cc3070a 0x2f423e820f062a 0x13ac2058405009a)) (q (w 0x211c3b088a906ae 0xba442d802d10e2 0x1e9c7398496809b 0xe340268aa5070a) (w 0x166412580d105ce 0xbc43888470ec2 0x17ec0a58c24809b 0xe141c6846d169a)))) (q (q (q (w 0x2441a68ebb0fca 0x1e9c234893d07e6 0x211c3b0804d02b2 0x184015801d10e2) (w 0x7442d8e650066 0x23f41c6404d805e 0x24405a8695070a 0x172c1fb87e50e8e)) (q (w 0x14f423e84bb074a 0xd5c26f88ab080a 0x35742c88b3d1152 0x1343e38285133a) (w 0xc4c2cc802b003a 0x92c03080d10b8a 0x760178033086e 0x342a015c2e71bc1))) (q (q (w 0x19c43d6897508d2 0x22dc10e8c551bf6 0x64c01789d306e6 0x1084452404d89e2) (w 0x21840178061009a 0x136019801d115a 0xe143d689250d79 0x22cc45b865f0fd6)) (q (w 0x22da030c285167a 0xa1459e88b31612 0x2334345892902b3 0x1841c682e70b4a) (w 0x230436d4061805e 0xc6c3a386a102b2 0x22dc0aa809d0396 0xa141c28b3d0f5a)))))) (q (q (q (q (q (w 0x269c3b3884d10fa 0x1840cc87eb005e 0xcc456804d0f9a 0x2e3c6954185803a) (w 0x1aa434a8b1502ba 0x2cf44598747116e 0x213443e828502b2 0xe342d282e70ece)) (q (w 0xbc030819b030a 0x1343e68033115a 0xa146ae4033803a 0x1f3401985c50626) (w 0x200ec01d009a 0x2bfa019c7fb1a42 0x87448f885511b2 0x254654404d9196))) (q (q (w 0x2cbc030ccc30c82 0x1aa434a8bd902b3 0x42c188b0830b 0x10dc03741cb9196) (w 0x10bc04a8652844b 0x23f44ff898f025e 0x230439882a1150a 0x1a7c35081fd1252)) (q (w 0x91417384370b32 0x55404e8b4c862b 0x1842a18c6c869b 0x24a446087310b9a) (w 0xc521b9c69f0d42 0x10dc2cc869f1712 0x29fa18ac34d048a 0x232c00088b710d6)))) (q (q (q (w 0x63c48843a58b8a 0x10be46080608783 0x1a541908cc30889 0x66439d82150d52) (w 0x123e17482eb1322 0x1af21c9c1990725 0x1aa45e344979356 0x363439d8205042a)) (q (w 0x1d4a102c9910332 0x17d44494215817a 0xf043d18161130a 0x13c4016820f1bf6) (w 0x22543e187fd1646 0x1e4a2aac1d1110a 0x17d41e0836d02aa 0x20043ff84f1005a))) (q (q (w 0x17d455a45b18f66 0x13c401683c08c83 0x1552329c7b31002 0x171469080010832) (w 0x58432945558ae2 0x37ec3cd45b18b62 0x1fd41078aa51c9a 0x15c417085550f76)) (q (w 0x1064442455583a2 0x171469080010db7 0x224c15f8c5a8e8b 0x1d1421084190fc2) (w 0x217c10e8dfa8e8b 0x393415f8dbf0f36 0x1fd442d87d90326 0x15c42aa87450f76))))) (q (q (q (q (w 0x2ad43e2455585c2 0x1f4436c8c348e8b 0x16c63fd85b11196 0x220c3ef82bf1b7d) (w 0xb40aa804d0782 0x1f043d084df0326 0x17d41b6899b1112 0x16c421b806f0002)) (q (w 0x3692026c5c50626 0x1342e285b18c82 0x2152026c5550ae2 0x1fd421b80010b62) (w 0x17142aa8571009a 0x3324446404d934e 0x232c4b088048aab 0x1ba3a9c7fb050a))) (q (q (w 0xc4c3a9843700da 0x6646fd47538b8a 0xa146b547a3842e 0x220e04e8b3290d7) (w 0xbc173804d0719 0x1b6c42a404d803a 0x171431e8d210002 0x18f432085808c7b)) (q (w 0xd8c000888c8c7b 0x83c51a872486c7 0x1b6e38c85808c83 0x1c9644a892b0ff9) (w 0x37a46cc6db0832 0x23de5a688e38122 0x1d1c34a88e311f9 0x52c260847d0b9e)))) (q (q (q (w 0x1ecc3e0846711ee 0x42d285f511b2 0x23662e286db1a42 0x228c55981611d3d) (w 0x23642c048e3900a 0x2c5c4898e9e8b03 0x1fec444834d0326 0x28da46cc5a901a2)) (q (w 0x244644a87fd0326 0x2442489cc710f25 0x18f446c84670832 0x171436d8d210002) (w 0x26941c148d9894a 0x13c45aa89069223 0x1bc3fd492b8326 0x194c48949598b8a))) (q (q (w 0x194e3fe87ff0bd2 0x241c44a8b39113d 0x1a7c35089291182 0x1f8a329c6531c2a) (w 0x2cb43ff8e891be2 0x23642a6865302c2 0x1d12329c5810db6 0x2ce246cc5f3094a)) (q (w 0x23643e2891399ca 0x160432987c30f82 0x171436d8d210002 0x119c7288d008b03) (w 0x21540c9873d10b2 0x1eec3fa885b10ae 0x1b6c69080010b02 0xbc2e2863d071a))))))) (q (q (q (q (q (q (w 0x1eaa2c0c04d003a 0x226445185e91bda 0x2154465885e8bd3 0x7427e899a8c7b) (w 0x214c465813a8ca7 0x17142d8813b8c7a 0xbc2c0801d0ca6 0x18f638c801c8b63)) (q (w 0x194e3fa895f10a9 0x1c5a36dc41f0ff5 0x55432087df057e 0x10dc00088890f42) (w 0xb42d4836d0db6 0x2342188d968c83 0x27f415084cf0a02 0x1a2c34881fd119e))) (q (q (w 0x241c12281bf00ba 0x1d6c432888b0326 0xe342d288890ff6 0x13400e86530c82) (w 0x24bc0008ab5005e 0x30f426f8a090c7a 0x17cc2a685811336 0x253a026c01d0b62)) (q (w 0x17600e85b10be6 0x2562218c41f110d 0x107c2d8c7fb086e 0x13401783130ca6) (w 0x17140268da500ba 0x2ad43e0404d8b02 0x1c643d984370002 0x160c3e4405d8bea)))) (q (q (q (w 0x399c3dd45818002 0x134017801d00ba 0x18f451c813a809b 0x1d4c026801d005e) (w 0x321202ec04d003a 0x256c026413b81a2 0x225c61489008c7b 0x1b443546419126)) (q (w 0x1714026805d0c7a 0x397c45e401d803a 0x319a026c2e70332 0xb9c489405d842e) (w 0x121c4fd82a080db 0x2232075c5a501d6 0x223c3e08889047a 0xb7c4cf8dc90396))) (q (q (w 0x7401783130212 0x37240e587a08c7b 0x18f41fd801d0572 0x1e4231ec3fb056e) (w 0x1f42329c2b9056e 0x1b6e3298793057a 0x18f631e82bb07f5 0x14d21d2c9e10749)) (q (w 0x193238bca0d0522 0x1d4e350873d8e62 0x2c0c4478889111a 0xe962d282e7074a) (w 0x34400e87170395 0x159c3ef41cb805e 0x223c3d0888d059e 0x34438b83a50396))))) (q (q (q (q (w 0xe34173801d005e 0xfec38c83fb0c7a 0x9ec27c88a88397 0x32d21d2c9910f8e) (w 0x22b43e684ef1c62 0x1b1c3508731074a 0x20ac10b83210d4a 0x258c3e543a5803a)) (q (w 0xe9445b85991056 0xbc068801d0e2e 0x8f441587b0874b 0xe9402287e50fd2) (w 0x34400e871702aa 0x1ea2022c2b7005e 0x1eb43d58217158e 0xae402286530f4e))) (q (q (w 0xbc068801d0e2e 0x74466c82da808b 0x22a211ec0450626 0x24a43988b7d0c9a) (w 0xbc581869f0d42 0xb3c3d843a58b4a 0xb3c3d344f98f1e 0x1a84398864d0fca)) (q (w 0xe9427c821d0632 0x744cf85a505ce 0x2c0c095869e874b 0xe943f582cf0f5a) (w 0x8f4022838d005e 0xe960e687088257 0x26c06b84030845 0x15142e783a5004a)))) (q (q (q (w 0x741ad88b10b06 0x1d9442585a505ce 0x1a7c49481fd02aa 0xbc58186a30c92) (w 0x1b7433f882b0f96 0x147436086c90d86 0x1cc468a85ad1972 0x2f5c4558b030d42)) (q (w 0x4ac45b884b10f2 0x1141c685a5047a 0x7438b83e5094a 0x1f42022c02f01a2) (w 0xbac0158141008e 0x2b1c18c879305ce 0x247c2778bd917ce 0x1fdc01787b31c3e))) (q (q (w 0x1aa4289854d0ea2 0x1bd439d86770d0e 0x1664400864d0e6a 0x11e403801d1056) (w 0x11c402882b0a69 0x11e00e802f01a2 0x2c52022c1cb008a 0x11204dcb971792)) (q (w 0x3114472412b8e32 0xb0436c8793196a 0x1ecc319838d057e 0x1384415854d005e) (w 0x4ac40188010a7a 0x2012022c01d008a 0x7409580451b92 0x1aa40c28bb0808b)))))) (q (q (q (q (q (w 0x4ac2c5888a8257 0x21943ad864d0e76 0x166421b80011082 0x1a8421786c28283) (w 0x72e657891f1972 0x17420a0c1411111 0xaf43d3423d8a3a 0x35fc28c87e50396)) (q (w 0x21c4095873b13fe 0x100e0398a130ec2 0x3274175822106f9 0x1aa40aa84970642) (w 0x1664326873b0d2a 0x1ec424785668847 0x1f1c211878f057a 0x100c3de874d0f72))) (q (q (w 0x2ecc43883148807 0x2f042e644239426 0x7f4494867b13fa 0x574397820d0c5e) (w 0xc543268b8f0632 0x108c3de874d0f8e 0xb64173824503a2 0xc4c2cc8403071a)) (q (w 0x57601784370496 0xaf43f5886f1165 0x39846fd838d0f5a 0x22b43e68193043a) (w 0xbc022815d82ba 0x27fc68a823c85b3 0x614247873b0712 0x100e425876510f2)))) (q (q (q (w 0x100c35e82050711 0xe26425876510f2 0x27fc68a842b1a85 0x184c0fe87350542) (w 0x2f9c5c7868b0c2e 0xc54483818917b2 0xe241c682e7048a 0x1f2c4558ab30b32)) (q (w 0x22dc425876510f2 0x14d4022824b05b2 0x62600e802f01a2 0x1d0216cc0610dcd) (w 0x16645c588710e7a 0x7441581888713 0xd3415f838c8313 0x342432f87a10fbe))) (q (q (w 0xbc189888b1112 0x62402284370002 0x1e9c32f87a8869b 0x100e10e8dfb10ee) (w 0xafc16080751c32 0x22a402687e680eb 0x37ec496404d8136 0x153410e846d0326)) (q (w 0x108c3a188f68847 0x1d41c6804d05aa 0x6242fa802f008a 0x13842bc404d869a) (w 0x74415804c80eb 0x223468188aa809b 0x34429a8e031566 0x10dc000802f0496))))) (q (q (q (q (w 0x13400e8189008a 0xf3c01c89a8808b 0x7441580448073 0x1e4c3be83da808b) (w 0x201c4008e1f1006 0x1362a68e030ffe 0x1320c4c5990c99 0x17141898601129e)) (q (w 0x63c675404d8a9a 0x201c40087b31c3e 0x13408482b90db6 0x1362a68e030b8a) (w 0xe344a786330f65 0xc4c2a68601009a 0xbc0ae85c5008a 0x2026c01d1056))) (q (q (w 0x5762e2888f14fe 0x2bd21a6c6110ff5 0xf6e189860109ea 0x1141a6801d0b8a) (w 0xbc1a6894f005e 0x17141898225008a 0x1141ed434d808a 0x34e21edc01d0b8a)) (q (w 0x136c1e381a90a3a 0x17243688355096e 0x3aac31b86130d72 0x1bd43768beb17b2) (w 0x1cd439c88df0d52 0x346c227872f0e76 0xbac174838d0db6 0x58400e835b05ce)))) (q (q (q (w 0xbc2cc83b910ce 0x2a9a1e3c4e50b06 0x326c3508731094e 0x160c1e384239202) (w 0xbc3a887f71006 0x20043d980450ffe 0x201a1e3c04d07b6 0x180427a83c715ea)) (q (w 0x171400e80450626 0xf6e43387fc878f 0x1344a789cb1009 0x1e921e3c3c7003a) (w 0xaf44ff8d15047a 0x6141c687e30e76 0x1d7c01782e7091e 0x8f60c9886d108a))) (q (q (w 0x1f5a217c6a1095d 0x39e2253c799057a 0x105c3e1456792ce 0xaf4409838c8af3) (w 0x14743f187a50802 0x33a427289eb0d7a 0x227c450823d0326 0xbc3e2884510da)) (q (w 0x27455f423d8b32 0x1cec1c044019a36 0x13940c283819a02 0x162e0c987a90e96) (w 0x1a8439d8bd91bb1 0xaf43a78dd5030a 0x64c20084a70b16 0xba417585990772))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c15e879c894f 0x172425384228b93 0x64c74f838d0802 0x5842cc84370772) (w 0x2fa45994423805e 0xaf455387e5087a 0xb9c0c2838d0e76 0x21c44238761005e)) (q (w 0x129c1b98900894f 0x211c43886e91152 0x166421b84230ec2 0x25a21b9c02f02c2) (w 0x197465f8beb00d6 0x1cec0cd86a90d2a 0x1e3c68d809d0802 0x123c1c687b1057a))) (q (q (w 0x58417382eb05d2 0x1ee43a687bd005e 0x1e3c71987b08847 0x240424b8205062a) (w 0x1d343dc87c70846 0xf9411e83730f7a 0x114017834d078e 0x25d45878370847b)) (q (w 0x39e41e086a10046 0xcf40d543718326 0xf04048835107f2 0x10dc5998e7906e2) (w 0x150c29341ab89ca 0x133c31b86d3071e 0x1c0c10d862f168e 0x37ec17582e90df2)))) (q (q (q (w 0xaf43d686bd1ce6 0x22cc27281ab0fd6 0x3a7c1c6891907fe 0x22dc0b0819309ea) (w 0x1d9c45288ad0f9a 0x10dc11e887d109a 0xd6c017834d078e 0x1360268045003a)) (q (w 0x6ae0228d23005d 0x1d7c422818505b1 0x1cec34a87c51126 0x166439789291716) (w 0x20ac0264185886e 0x16043e0404d803a 0x1bc2e28032847b 0xce2e283131a42))) (q (q (w 0x2282037c2170f95 0x17a404d864100da 0x2bd42b8838d09ea 0x11401782bb05a2) (w 0x26e00e81ab009a 0x37ec15588770719 0x228c70d88a11cc2 0x13400e802f09ea)) (q (w 0x6ae02287c50326 0x37ec1c682c10f49 0x17cc6b38e1b1cc2 0x1ffc0c981ab0b1a) (w 0x11401787c5113e 0xf6c0d5c04d0b52 0x220c3d542d98136 0xb0470c84030fd2))))) (q (q (q (q (w 0x1b439242e9857e 0xbc0b082e9071a 0xe3415f87b0869b 0x1f243e5806d0cbe) (w 0x1b61a687c30f8e 0x6ac026802f09ea 0xd3616c801d0136 0xd342c685f300d9)) (q (w 0xbc04d81ab05b2 0x1b600e882b009a 0x228204dc0fd0215 0x372a07ec4f51d16) (w 0x164c2dc825b07ee 0x16a43e280fd0b1a 0x60c15d838d003a 0xbc068804d05a6))) (q (q (w 0x1f2207ec313008a 0x1763d887cb00ba 0x22c449485830b9d 0x11b448088e90d3e) (w 0x101423e805d0e16 0xc941f9833d06ca 0x2bd44a784f50b72 0xb4400e806d0b52)) (q (w 0x3441698183165a 0xb9c1898045005e 0x13415d838d0b4a 0x17cc4e5405d81fa) (w 0x3f602e81aa80db 0x1364622853d1969 0x200436c8803100a 0x1f1c3d187ca8307)))) (q (q (q (w 0xba43d8878f0357 0xafc1608e030306 0x1f220c1c02f02c2 0x2df440188a9120e) (w 0x1a7c35089291182 0xe3417388e31202 0x1b407e802f0306 0x74026805d008a)) (q (w 0x2c64022c01d1056 0x17613d8a7a809b 0x34429a814106c5 0x574000802f003a) (w 0x17140268d2107f6 0x5066dc8e1281fb 0x146424481cb08b1 0x306c2e58caf154e))) (q (q (w 0x4ac29e873b0e8e 0xe2410e87611152 0x5762cc80731426 0x22ac55980431a01) (w 0x2c1c0a0815d0087 0x348400080471c06 0x14d425285c5009a 0x7401780d101fa)) (q (w 0x109c0158a8481fb 0x1f940e584590f4e 0x32bc5538d7f0a32 0x4ac39d874713fe) (w 0x1cc50983890ec2 0x22ca015c4a5005e 0x1eb41c287eb0cbe 0x64c7308dfb071a)))))) (q (q (q (q (q (w 0x201c456821d005e 0x34429a88b7009a 0x1ce3e6801d005e 0x105c3ff40fd81fa) (w 0x902095c02f0ffa 0x224c75f8dd5085e 0x166443488430eba 0x391c55341418326)) (q (w 0x576450818509ca 0xbc0a084170326 0x64c0ae802e8283 0x21a442189f882bb) (w 0x64c0a0815d0a4a 0x105c44a4141805e 0xbc0958141113e 0xce02680fd0066))) (q (q (w 0xbc01985790f89 0xebc680403381fa 0x3f401989268257 0x2f640ac83188067) (w 0x15cc35286910406 0xf3c27a85fb06ea 0x284c674888d0a0e 0x1d6c432801d005e)) (q (w 0x222421b80011082 0x1f0444584370002 0x1341fd84370002 0x10dc015804281fb) (w 0x1340238e03160e 0x34407e853507ca 0x172015c01d005e 0xac00e85c50626)))) (q (q (q (w 0x11e4a885b08087 0x50c202405d8626 0x64c272838081fb 0x21b43ff88a11ce6) (w 0x10320a0c75f108a 0x6a40d68273017a 0x3acc2c184e509b6 0x1cec46f86a917d6)) (q (w 0x50468d844f0e5e 0x227c37488008287 0x3f41a8814282b3 0x32ec17082e7071a) (w 0x11401785c50282 0x162c51440fd80ba 0x1e643ce874b0cc6 0x56407e87930f4a))) (q (q (w 0x10c019805d0b32 0xce017802b165a 0xa45f5806b0221 0x66c35086950cba) (w 0x2742008de90e76 0x1e3c24b8d1b089e 0x1ee43e287b30f8e 0x2cb401987bd0e9a)) (q (w 0xa601780430056 0xb8417388bf0719 0xce00e8dfd008a 0x64c2728a511a01) (w 0x3f63ff88a1113e 0x133c1c681950749 0x13942a283850cfa 0x200c3e886c306f6))))) (q (q (q (q (w 0x34545cf87510fe6 0x33542cc802f0772 0x5065538441089a 0x10dc63685430b99) (w 0x211c40088a900c2 0x24419e81410ec2 0x2a9c21e83f707e6 0x23044ba873119aa)) (q (w 0x1a7c35081fd1252 0xbc01980fd1202 0xce00e8dfd0b32 0xb9c1c68acf170d) (w 0x37843d840fd85c2 0x3f44808205062a 0x1ee43e287b30f8e 0x37f401987bd0e9a))) (q (q (w 0xac02e80450052 0xa60178043003a 0x189c327402b80e6 0x133c3178111071e) (w 0x86c175861b168e 0x1a4c37c843d0412 0x39cc6808dfb0d7a 0x2ccc2728193173e)) (q (w 0x21f43d688ad013a 0x5843e68767109a 0x223c01788b3114a 0x13440384370002) (w 0x4aa015c0290056 0x42445684e50326 0x223c45987cd0056 0x13440384370002)))) (q (q (q (w 0xd2c1c140298052 0x16fa019c3f30057 0x64c10e8dfb162e 0x25441fd888d1112) (w 0x17d462d823d129e 0xbc06884a50a6a 0x10e0148045003a 0x10c189804d008d)) (q (w 0x1e9423a87be808f 0x141c7308dfb071a 0x197c61b81930fc6 0x386c45087ff113e) (w 0x41202ec02f1146 0x14ca039c0b5190e 0x11d46fe85c3070a 0x241c454407380e6))) (q (q (w 0x24a44608b7d1c0e 0x87463a869f0d42 0x1cc1c685a511c6 0x3440f4804d00ba) (w 0xa40368047008a 0x1360178043003a 0x1cc1c68e831635 0x7401780d103d2)) (q (w 0x1f243e581611632 0x114017804d0f8a 0x74014806d0086 0x7600e882b008e) (w 0x288a014c0b5190d 0x29c12c404384f2 0x2a40cb8258808b 0x1361228ad8808f))))))) (q (q (q (q (q (q (w 0x379a02ec59d17b5 0x17b44ea407388a2 0x2c6207ec8430153 0x37d44ea412b8ca6) (w 0x213a0a0c7e30fc2 0x252a07ec84501fa 0x56615681438872 0x126463f415d8bba)) (q (w 0x60e2f885dd0bb6 0x2cea0c2c27b187d 0x65e18082e10152 0x176a0e5c4ef1001) (w 0x17c466441e98a96 0x34401e897a840b 0x275410dc35907ca 0x104c102823d8be2))) (q (q (w 0x13ec6c0420585c2 0xab620988988483 0x81617082050152 0x1a8215dc7351961) (w 0x2d7444a42d99bd2 0x65e434875d032e 0x904173c41f10ad 0x65c3e142e9850a)) (q (w 0x7407e80a905d2 0x104c10284a505c2 0x2a6425c84bc81fb 0x65e2f684950b1a) (w 0x275444c8cc90479 0x1362cf804c840b 0x8f618080fd0c21 0xba627a843110b1)))) (q (q (q (w 0xbae1e6823b0a59 0x1a444678ea7113d 0xbac0a0818b141e 0xe0c66487c505d2) (w 0x177465388a10936 0xf9406888f310e6 0x107444982e1003a 0x227a174c0fd047a)) (q (w 0xb8471487c516ba 0xba43af884510da 0x104c07e823d083a 0x1a441ba88b481fb) (w 0x261c5cf83cf09ea 0x17ec4578d050f9e 0x8f6051801d07ca 0x22e44d386cd0f9d))) (q (q (w 0x213c4408769047a 0xc04404841d114e 0x229207ec01d01fa 0x253a174c89b0152) (w 0x63c0d942eb8bc6 0x14a46d0431589de 0x179456d8383064b 0xd362f389c88697)) (q (w 0xd8e40381851149 0xbae4eb82eb0ffd 0xbac46b87190ff9 0xf94068841d06c6) (w 0x9ca175c0fd05c2 0x3a1c4e340cf819e 0x37dc1c1437185a6 0x315a1b9c5bf1586))))) (q (q (q (q (w 0x11dc2dd4375850a 0x104c17543818a52 0x107420982e885d7 0x2dea174c2e101fa) (w 0x225a1c4c2850482 0x388a1d2c8951b4e 0xf241cc818100fa 0x11ac4d285bb12f6)) (q (w 0x275c56d84990706 0xdcc16085dd01a2 0x1b4518407d8bc6 0x227c6d388a08733) (w 0x283c1d7c691119e 0x5041cc88a31512 0xbac03e8373057e 0xba42f1831307ca))) (q (q (w 0x1f620e801d05c2 0x228453b80270c6d 0x1f1470d889f1146 0x216414284df00da) (w 0x21b420f8c571362 0x14dc21b89d70ebe 0x186434588df18be 0x5061c68ae10d22)) (q (w 0x1f84235852f0b75 0x2b6c2f18383074a 0x178c0a08893040a 0xe345708691119e) (w 0xb9417082e9083a 0x1f6175807d071a 0x1f2091c13f0245 0x7dc619407d8826)))) (q (q (q (w 0x32dc6d388c900d2 0x233c0888a771786 0x1a4c348861b0c32 0x55445788b5173e) (w 0x22043b4843d15ce 0x8742c684df0146 0x22e42c882850f9e 0x253c40488a7047a)) (q (w 0x1f400e80fd1176 0x8160df88b48283 0x22ec15f8823115e 0x7403e87cf01fa) (w 0x369c45a42e98a0e 0x283c34888cf115e 0x16ec17487ed0316 0x22e43e781410b7e))) (q (q (w 0x229c2c8823d050a 0x3f445d894f1012 0x1f620e801d00fa 0x7403e80fd1269) (w 0x3f623b8bb480fb 0x176039805d1961 0x50618d831902a2 0x246a11ec8f90b59)) (q (w 0x35ca174c185083a 0x146c175c31911e2 0x1f1466888a3042e 0x167c47a818517aa) (w 0x1f417482b9071a 0x2a3c10b82ea85d3 0xa4420f8ce285d7 0x310a174c2e90f1e)))))) (q (q (q (q (q (w 0xe662cf8ae5151e 0x253a1d2c2b91561 0xe643f143c78bd6 0xe342cf8bff11ea) (w 0x6141e3807d074a 0xf2620e87a48733 0xba61748399030a 0xd8e12584a506c5)) (q (w 0x2dca1ccc4e90e55 0x2a5a174c2e906c6 0x2a6410d436382f2 0x104c2f68cc9187a) (w 0x1fd437a88148437 0x17441587351002 0xc6c18c81511c3e 0x1fcc3a887f700fa))) (q (q (w 0x20543fa405d900a 0x13220a8c82b1002 0x200428985b507d2 0x1cc40a887b30396) (w 0x201402e86a112ea 0x17b461c405d9006 0x22645d887c282a3 0x12542628a988397)) (q (w 0x72a1e6c5ed0b1a 0xc6c0a583cd0826 0x54610d815100fa 0xc2c054813f04e5) (w 0x1a844608ae1071a 0x86c02e80d102a2 0x2e7c44f413f85d2 0x107452d41519182)))) (q (q (q (w 0x54435041cb8bd6 0x86e4b68a0682a3 0x1f45d887c5050a 0x6443444273883a) (w 0x283c03988591c56 0x1a844608731083e 0x1d7c0e588f304e6 0x1074051884510da)) (q (w 0xf94068813f0c22 0x37245bd407385d2 0x6460c983ec827f 0xe243e6807d115a) (w 0x2dcc403813f116e 0x1c64039c2e900e6 0x1cc2f18370827f 0x130a09fc13f0792))) (q (q (w 0x61c2a4856502d6 0x16ec1c08b370926 0x38f4400416b88de 0x200a139c82b1006) (w 0x9cc3d988010732 0x16ec28386a112ea 0x2fc40b5880508de 0x85c03e8319069a)) (q (w 0xd345f8816b100a 0x184409f879300e6 0x4fe03985e3027e 0x23b20b5c1991455) (w 0xd2c54b849302f2 0x9ce23783810706 0x11bc4eb8363180d 0xba413982ac85d3))))) (q (q (q (q (w 0x38640dc427380e6 0x33b414284df0f86 0x357c18b80d518d6 0x1864039807d0626) (w 0x2b8430b86a30d22 0xe341748413027e 0xd341b682d504e6 0x107c3cd427380e6)) (q (w 0xab613987ab1b92 0x301c54b80830979 0x61a174c9d7092a 0x1e7c2498adb1b1e) (w 0xba409182d70a5e 0xc4c06885bf0b76 0xab42a686970496 0x48e09f807304e6))) (q (q (w 0x1074503806d1145 0x9ce1858372830f 0x48c0c342ad8582 0x6e43e2418780e6) (w 0x3542c6882b09be 0x2a2410b8317140e 0x1a8c48086910c32 0x35603e8ae10c2e)) (q (w 0x240406a84630fc5 0xe3457086170d46 0x1cc03e82ad030e 0x48c1e48123027e) (w 0x60a039c0730bc6 0x2a6417340d5952e 0x87455c412386ae 0x1f0c44c8895173e)))) (q (q (q (w 0x2a6442b413f8ffa 0xc6a0c1cc3d1b92 0x1f402e818785b2 0x253c039809f02aa) (w 0x2a641b384bd087a 0x104c20f81830246 0x1762f6849519da 0x12f402e864b0a9d)) (q (w 0x1cc54c849506ce 0x17b4209812319da 0x253c1428183027e 0x1cc04f815500fa) (w 0x17b42c88413083e 0x86a091c1cb00bb 0x60e02e813f84f6 0x11540e5c513183d))) (q (q (w 0x315c2c886430a9e 0x228c0c18e1b15ea 0x17400e807302aa 0x60e20e827b0246) (w 0x174142896d1461 0x386c0a883168437 0x1f43ff821b0f8a 0x174039809f02aa)) (q (w 0x17620e81830246 0x1bd435487350281 0x352039c07d0df2 0x37244c341238e3e) (w 0x2c8402e801d07ca 0x22d20a0c05d003a 0x296463088af14c2 0x4ac4114151834e)))))))) (q (q (q (q (q (w 0x19342da859f08aa 0x22bc45a85130732 0x1f3c5d886a10e62 0x2bd433a807302a2) (w 0x22043b4807d129e 0x12940a088b9109e 0x542095c05d003a 0x26742c8867500e6)) (q (w 0x213c4408769050a 0x7425281411172 0x644457407380ba 0x4ac40480730f9e) (w 0x740a088b900fa 0x7402e8b2100ba 0x1ce0cd860880bb 0x22dc4558a8f13e9))) (q (q (w 0x164203ec4df09ee 0x6646d7412b90e6 0x5462f58cc88283 0x1b0c12980950c11) (w 0x23042be89088307 0x136410b86a11422 0x11340c141918a3e 0x33cc2d685b50afa)) (q (w 0x11d453987c08307 0x2840c1421b938e 0x1674460873104a6 0x136450886a10afa) (w 0x31b20c1c51b042e 0x111216bc6c30b3a 0xc8418c81d503e6 0x330c39d86a90d0e)))) (q (q (q (w 0xb9e0cc851f1a1e 0xba61df84e70ac1 0x1fec58c892505d5 0x3052175c285111a) (w 0x13841758199060e 0x17444688891116 0xa1402e888f19ce 0x218417488b285d7)) (q (w 0x66446982e685d3 0x85c27689c30ffe 0x2114436875f10b2 0x25b4452889f0256) (w 0x4ae1758285187e 0xb9e14289c105d5 0x200426c8c450e51 0x29aa1a5c7f5100a))) (q (q (w 0x164c26f807d1c8e 0xa1445b88ab0332 0x6441df885a80fb 0x164c26f82e90ac2) (w 0x1a943638217050a 0xb9c1a5807d09b2 0xa14673896d0256 0x35b445b407d85d6)) (q (w 0xa1403e8ce7151e 0x1745b587c080fb 0x163426f839c8257 0x1f1c02e87c10bda) (w 0x28f20c8c12b0f66 0x60c3e585eb1396 0x1ecc70c81910f8a 0x1ef43dc874d0256))))) (q (q (q (q (w 0x1f8a03ec07d0f9a 0x25b43ec8c3f0842 0x1a82095c7b1050a 0xc2c18d838d17be) (w 0x1f4095419185c2 0x66408a8da680fb 0x4ae4e58e52822b 0x4ac3e58da70f91)) (q (w 0x38641288691119e 0x9142dd85070f8e 0x1f043d887b308ea 0xab410d838d06ea) (w 0x1f602e807d0bc6 0x146c26c88f10b69 0xb9e14885908437 0x130406680830301))) (q (q (w 0x33624a84bd0812 0x6064c788ff11f9 0x1552174c09d1a19 0x96434888cf1a7a) (w 0xb9c3fd809d0332 0x222c3d087df1112 0x174447807d0f82 0xd2e227821a85d7)) (q (w 0xbac2f58955111a 0x1e843ef85c5111e 0x1fea175c07d00ba 0xb9c2aa88890f46) (w 0x1f7c3e082eb0bc6 0xb9e03e805d0f42 0xbae142819104d5 0x386428f8e010255)))) (q (q (w 0x65a095c7b10f8e 0x60c60f87c5087a 0x4ac3e582170a36 0x1ec43a687b90f7a) (w 0x9ec3d9809d02aa 0x1f42c882850f1e 0x65e22f8b868257 0xa14036891d08e2)) (w 0x4ac3e681ab0b22 0x9ec3c787b10f66 0xb9c03e8591050a 0x9dc13b0257))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69826907906113),(2,1823994134176776196),(14,1040449),(20,9335038906725496488088),(21,119861063262405),(23,8523358232),(24,9740205143287027277828),(25,120960910532809),(28,42540184482971304000476861447663747224),(30,8892344063958369763480),(32,129662496644457852039274513),(33,118210252152985),(34,1387155418031357981),(35,1387155418031431685),(38,4612217488267354218516),(42,846773498580009104),(43,14942214005766452543494),(46,5704785945),(48,119997251088368065889640454),(49,106115020071065),(50,11678236816),(54,16980517065),(55,8855193795855399624744),(56,1080981569655406677),(57,119989614136321549866778630),(58,314473646385435442063948152894),(60,77380587498735047901970460),(62,9408614183043804233753),(63,127555698237585),(64,58035339130919086560116776),(67,9335119974268373672000),(71,124824616366432827151122451),(77,47193313712719480935624310020183834636),(84,140202833797310),(85,207993874909093293629307404292),(98,13134590746619500109892),(102,633902377437140876655945023640),(103,117660496150680),(105,139103053717532),(106,140203907621008),(109,6789194545579070529687),(111,9335065928322455339048),(113,1144037463540572278),(116,46850487745575044143079474),(117,945881095376780156388046528541),(126,1144053408405364862),(128,3984960646211776692265),(130,119859385426076),(131,56826376431345803499569292),(138,4169428086949274886189),(139,117110941851805),(143,108203214782563847118512175),(145,1148550411231920288),(147,96725650673923516201844767),(149,77380661263182341299568665),(155,126940679326662691903455254),(156,1148557006153941176),(157,77380661069525908055195673),(159,1008905833675399193),(160,107598382906348209667743789),(161,14966554779),(166,85837127659277656353087508),(168,17114734761),(172,122608298713244),(174,1153061705091604636),(178,1080956826818355225),(181,881447464110546499220133027885),(186,1441187617638162449),(192,563000534916046868),(193,20771479586608467262989130801130708998),(194,17114603701),(195,37782326356634788463640596),(196,1711437685778686053),(198,89464347790447414392070149),(200,9408699733847424114720),(203,9335047913926361940008),(206,163423802844818829279664062468),(207,1393944955634238029669111417719568725748793348),(209,161631296618535),(210,161635054764071),(218,13134568225872583958569),(219,13134644792563807723593),(223,3984960646212179370025),(224,1044945077062148248),(225,1085468676608737416),(229,37783101282031964330000416),(236,139104060186811),(238,1062955627482316973),(240,99517413531805),(241,864783491727269925),(243,963869281203159065),(244,1153061708447072430),(245,13208400238713585934383),(247,842256696155013144),(254,3383611),(255,9924726655810712150020),(258,76771438611479816453922857),(264,90673421170501635002310673),(266,14430044183),(269,37783101264017565820493849),(273,1582186420220897410657437207363590),(274,9371954912322101698613),(275,797232253143072912),(276,869297544299389085),(277,132503030833310),(279,1085478023464296606),(282,4237311749177297954312641969703057930632445958),(286,4612235516959917588512),(287,11363649259700249575429),(288,1148541613527990441),(289,58337681405925716353327257),(295,101716167393304),(302,117110606307481),(306,139100368904340),(312,104465953972377),(313,1153061709319471291),(314,99517413433497),(319,118210453528729),(341,38387564200851425169113133),(342,1153061709319463069),(349,571695147906745895925551273683994294861830),(363,980563363679048020811141709890),(364,1445724206037114900),(371,9408794335275236261913),(372,114859316620748507287101465),(373,9408600654655621963808),(376,34897455101275552323147618288940118525485949198342),(377,311984466277949301900057903110),(379,106115691405456),(380,118477608307068424572575750),(382,12953575568),(384,1482815),(387,4538385488073688784932),(388,864775247604916288),(394,89464680070533170950643750),(399,12148088980),(402,1153060609002840269),(413,32039744327098153717252100),(420,11953868503918762827780),(421,37783101264002721071210521),(423,109964384665773),(426,179226167279687),(427,1638599),(428,1753287),(431,794791661212995920788770365481),(436,15637995657),(444,1603340847951945795),(445,14942340130748496445506),(446,51177326554227825285614408649511403526),(449,1786060),(450,12550774941),(454,1523770),(457,4686036001857030496301),(460,13134590743870720811049),(463,13423386765),(465,1153027620231151792),(466,140200283381917),(471,11401096705997883744301),(472,1441214009675620369),(473,120956212002900),(474,120960574529689),(476,309521885785522502704942096409),(478,2292169807268880593187878209880089),(480,31435797845041965414219784),(482,12396644407632368042000),(483,17114734773),(488,14093884494345543311407),(489,139101979648157),(492,1139538264174436505),(497,14647120165776485146642),(501,16980385945),(503,118209849270335),(510,4612140924325849374761),(512,38388006895661207014055961),(530,990909028090740888),(536,1008922871206584345),(537,128150638308093626264731674),(539,974901),(541,1139532766214004890),(543,124826276785104381853261853),(553,118209647943743),(578,240189082819596848264240037894),(581,8032096675049588280127517135863814),(591,1144037465621479638),(592,1008928926708973726),(593,1144037465621479582),(597,943348697831747054072993980513),(598,1135008271435792470),(599,1441205211434917905),(600,1153054005959131160),(607,7121298999746992775321),(617,123159664205849),(622,1441253042338406429),(636,6973684503756694421532),(642,119989614136314952797011974),(647,13134563722822712401961),(666,1085491218744672408),(675,13503584177088541573166),(677,16108085422),(681,815246651652546713),(686,17181769881),(691,1391648022005620768),(692,633901772789236644766368022569),(693,1139540462392418461),(694,309521885859327508243240263716),(699,3991987215448883050388356253235813164773326852),(706,9371954912872394965017),(707,14362779800),(708,1157541660923494484),(711,140203907678392),(721,1080965075907248214),(729,37782658519623655907237908),(736,1441187618107924497),(739,1153060608666984621),(745,169882936098924),(751,15237839337042702377063),(769,1751936540138848260),(770,3300651862799550348130901652447504217611141126),(771,1769950938648330244),(772,1787965337157812228),(773,3166831054731380136533392319818619277612728324),(774,14794766178158820032578),(775,14610172612439680614406),(777,15089787958356128956422),(778,1878060425221546020),(779,3449141),(780,3481897),(781,3514653),(782,3547417),(783,1860053724232826930),(785,14362779673),(787,3219725),(789,3350797),(790,14351918195407746891782),(791,14462598659850004201478),(792,1711436586065731629),(794,129660319644891343849947155),(795,3991994022093162792972664185696610467493052422),(796,14757800630218742456338),(797,1441187618846269481),(799,1715938536156971058),(802,309521885896220996391800479789),(806,1711436586065731685),(811,3416349),(812,156683964022804),(813,1135017065582436377),(814,3547421),(816,169328347611155),(817,756690502862282780),(818,55615273738284695477387367),(819,141295700672576),(821,3252519),(823,549484238475796516),(825,3449129),(826,141295700901984),(827,3547433),(828,3186987),(829,3219755),(832,3416365),(833,309516445619203623138613297164),(834,3481901),(835,3547437),(838,141300197212256),(839,169330495365139),(842,3547445),(844,959369537316626589),(845,106115422945461),(846,121510733250747),(852,3547457),(853,3187015),(855,3219781),(856,3252549),(857,3318085),(858,3187055),(860,3252551),(863,2292174757820739162940198795452420),(864,14499618272979467206722),(865,14610298737421724516418),(866,64986884103286065670234272),(867,3481969),(868,15053020595190753755202),(869,1153060607123620028),(874,119697676230353639839383581),(875,89464237222583958203867144),(879,1080956277935153192),(880,14647012061241271173124),(881,118210252054681),(882,17114292378),(886,3514721),(887,3568225410830828503389053222119651370225238022),(889,38387564200851426981093421),(890,3449189),(891,3121509),(893,13171506753864769265734),(895,1391679362986172466),(896,869297544030847129),(898,102815948415129),(899,97318390276254),(902,140199075192976),(903,23576857594766550171230217),(910,4612235522459287830578),(912,50776581704429685593735172),(913,85838345315541998721253396),(915,1008923972261961824),(916,111225344823623436009480237),(918,1080965622911205428),(920,3416445),(921,10957874945921974403120),(927,111225344855152482161369129),(930,77380587467214247282081832),(937,1445724208050872421),(940,139100369035433),(958,4612222000113721409565),(991,1139540462862295213),(1006,12148088895),(1020,279807698323495990643430916169),(1030,38387564223370526038818852),(1031,309519165960714326864380141609),(1045,1646761),(1055,13134590746619499847716),(1077,9372085523309909418153),(1079,4685981958111746170921),(1081,141304357847136),(1083,1139514622123278364),(1085,1581114),(1087,554634921033227833839655993385),(1119,918838790206218397),(1120,3416373),(1121,208915598770235),(1122,1153060608667295957),(1123,262470492037476332790507159556),(1124,13134590744420476952653),(1125,69826572361793),(1126,169328750534692),(1127,3481957),(1128,2924853),(1129,1391671665465532452),(1130,3166903197251826208489209282301500629522104324),(1133,140753663099049),(1134,12147957908),(1135,3383655),(1136,2941285),(1139,828759099802067089),(1141,14295670937),(1143,2097305),(1149,15101305045),(1150,169328750534676),(1151,3121461),(1152,1441205211435089945),(1153,101167217746073),(1154,1387164214124494889),(1155,1387164214527172649),(1156,1387164214124494893),(1157,1387137825644060713),(1158,117110136479901),(1159,17180688408),(1160,140754468683973),(1162,3121467),(1163,16019595419596077100335112),(1166,1153060607593455816),(1167,11806425149668885504025),(1168,1157565306396672169),(1169,1134990677303369813),(1170,1507391),(1172,3383679),(1173,30528070435645666550423560),(1176,963880834330329169),(1177,1661896990164615260),(1179,95668317429913),(1180,77078356066362034874646680),(1181,1153060607123488925),(1182,123709353599124),(1183,14295400517),(1184,14362804376),(1185,1482900),(1186,2150158270771006118235229424582662),(1187,500914421643819640010762882085025894088710),(1188,292188005484524000307753648198),(1190,810740851927687220),(1191,2097333),(1193,2072769),(1194,1157541660923265108),(1195,1157524068602740788),(1198,139103791751321),(1202,106115221594285),(1203,2629941),(1204,85838345315523856779345932),(1205,1134990127547465752),(1206,13490389161),(1207,110513066680473),(1208,139101174431925),(1209,103366241099929),(1210,3416421),(1211,3023205),(1212,106114751733918),(1214,13134644787616005333060),(1215,106114617516182),(1216,1607853794636169308),(1217,1391669466240679972),(1218,1153060607123480733),(1220,16980123832),(1222,1715930838636208196),(1223,208915598639163),(1224,1711437685778587693),(1225,127554691473544),(1226,117110136447129),(1228,2398315446753187594260),(1230,1900713),(1231,13490364585),(1232,139100570427565),(1233,12953551029),(1234,140754468577477),(1238,1153060607593291949),(1239,140200283406486),(1240,17114833128),(1242,140200686117008),(1243,14056991003448674074683),(1244,1612353544764841991),(1245,139102516387988),(1246,13356171433),(1247,1441256888481480736),(1250,12617949353),(1251,1153060607593193629),(1253,17181843657),(1254,742854090684827965437199548428),(1255,1153060607593242781),(1256,13134568226422339772457),(1260,140204712886460),(1261,120409141239965),(1262,1144031961552789577),(1263,76473265913200372505485376),(1265,90673421260580225223573545),(1266,111225861386506744800010320),(1267,139101174407337),(1268,106115490029737),(1269,4612235514213554298921),(1270,623979814585402618441552625705),(1271,208915598639155),(1272,4686036006804832722980),(1273,725165861937872960),(1278,11585127269531094761514),(1279,208915733127276),(1280,111225344855152483302383633),(1281,881506403118082487465038725156),(1282,14352044320389790793794),(1284,123709756727494),(1285,1153060607593291957),(1286,132506252288184),(1289,4686036006804832821289),(1290,13208440776058035019846),(1291,14429913241),(1292,1387141124380270633),(1293,3514649),(1294,119859250946199),(1296,17181450393),(1298,1556633),(1302,7047028777),(1303,14430027929),(1304,1008916274136915993),(1305,1441187619047448601),(1308,139104395632809),(1309,31434469602905265302405128),(1311,11843318661459831234596),(1312,20771337609745775615846075549136060422),(1313,16980123829),(1314,959370087072440477),(1315,34155954888285161131450388),(1316,17181253785),(1317,108203214782563847118708809),(1318,6789163011031534575640),(1319,106114751766686),(1321,14020534371063455162464),(1322,37783101313563760603562032),(1323,37783433377477285340905520),(1324,9371995421074818834541),(1326,132504104665257),(1327,16174743721),(1328,13134568225872584286281),(1329,140203706269883),(1330,14832803997),(1331,905332389907341465),(1332,1715930838636208164),(1333,37782916828106975730884644),(1335,108203214796076295335501894),(1336,107598382910851808959569961),(1338,12752167062),(1339,89464680070535919931039752),(1342,16020111928430140967780360),(1344,1711436584387567645),(1345,1144015471764291696),(1347,1387141124380196884),(1348,1008859096646262821),(1349,17114341560),(1350,111225344855152483302449200),(1351,131949784834093),(1354,968375085693083784),(1355,17114325136),(1357,92362533871653),(1358,3984965149811404062756),(1360,121510733471942),(1361,141304223498304),(1362,94561557094437),(1363,208915733127260),(1364,106115221127270),(1365,13577880060690558484528),(1369,1080962877890625573),(1371,756688303839027224),(1373,103365905588333),(1374,12752068761),(1375,209460522156052),(1378,106115624018070),(1379,4686036006804967432240),(1380,34156213151735780800331821),(1381,124829523547186387865100389),(1382,11806425167262682259481),(1386,12550865071),(1390,77380587462712848020643924),(1391,7121289991998519247008),(1396,7010591496113241112604),(1397,1724948484660797541),(1398,16980353237),(1399,215425143324316050159313223684),(1400,262463237301822896465588043780),(1401,2292174757820739162940200003551238),(1402,1900725),(1405,1711436585461456925),(1406,141304223744064),(1407,89464679944432381115793433),(1408,12483289211),(1410,13134550210373489336356),(1412,14093884496544566927422),(1416,140747689328664),(1419,9335047913369357680668),(1420,1540277),(1421,14093884491596093177915),(1422,14647093138680357363716),(1428,102816485286045),(1430,1008892082800304153),(1433,2398315445104255696916),(1435,119860459110452),(1438,16175079608),(1439,2097345),(1440,140749568475188),(1441,1878058225996693540),(1443,13134568225872584024105),(1444,9445602263833815392413),(1445,1387176308752285716),(1447,119687825596956837415600194),(1448,2398342471100536193044),(1451,1153027620096811168),(1452,14093884494344469569567),(1453,119860459208768),(1456,27404360062709763976092039114932252269254893764612),(1457,14429790361),(1460,32644834507255022082097172),(1461,14295670941),(1462,13134590746069945851940),(1463,14093884496544566927454),(1466,279803767727964067984755073044),(1467,12953493677),(1468,16174883000),(1473,1724945735411712050),(1475,119860459012136),(1476,1860053724232704050),(1479,1441187618846138393),(1480,14094172729670101770343),(1481,1657386792259280944),(1482,106115490029716),(1484,1441205211435089949),(1487,1387164214124421140),(1489,107599010140683813456879657),(1490,864785694038827049),(1491,1139541012483776624),(1492,11363951037709325606936),(1493,7858875984734298349589),(1496,1441214007528112169),(1500,17114341557),(1501,4612235519711112437801),(1505,89464348029139843910148101),(1510,954831848063475796),(1511,1657386792527921231),(1513,869298644078395420),(1514,8264992624863697272860),(1516,1441187617638129681),(1520,13134550210373489074181),(1521,102816485187737),(1522,886463599936557923641493995592),(1524,14765694997),(1525,1441205211434975257),(1526,11806353092075116109849),(1528,1139514620110077996),(1529,1711436583582261277),(1531,309519165702428369790238531609),(1532,13208400242012188368963),(1533,309519165554831899202425266201),(1534,13134590746619499946025),(1535,12148121757),(1536,106115220947040),(1537,1843393),(1538,37783433377475084706750505),(1540,13134644787616005070889),(1541,169882935853115),(1542,4612235516959112183844),(1543,37783433377473433627410473),(1544,37783433377478385121165392),(1545,14093884496544365551703),(1546,4612235519711247114276),(1548,37783433377478385121165360),(1550,7121294495048188510236),(1551,4612172457769041264672),(1552,25390246441303524050518020),(1553,9445881507354026614944),(1555,120960574914760),(1558,1607831799772512281),(1559,102816686710957),(1560,106114550341785),(1561,25942680003083386629978382538154258800297690316804),(1564,2097321),(1567,17114603704),(1568,102816485318825),(1569,176480005865580),(1570,3023169),(1571,2292179711696774707174586888618009),(1572,96720854660121570302099465),(1573,1441205211435089951),(1574,9887797121270665052173),(1575,37783433377473435439538224),(1576,14295826580),(1577,202864257794080),(1578,89464679944441726964629529),(1579,17114833080),(1582,17181352089),(1583,140204713033918),(1584,1144042406913048616),(1585,117659892261016),(1588,1387137825308483604),(1589,16980385976),(1591,17181450409),(1593,111225861386506744732852297),(1595,238056615977008),(1598,111225344864159682825420845),(1600,111225344864155832655814697),(1601,17181515945),(1603,139102919499924),(1605,101166412267569),(1606,13208765037980454551655),(1608,4612235516962535153700),(1609,14093884494345342271579),(1610,1153027620096778397),(1611,14295793757),(1612,982954919263072627079889969158),(1616,1582216129874555527191914881269764),(1617,15570739353),(1619,1153061708514386064),(1622,171521090038356221333438534353362356461574),(1623,208915598811243),(1624,517249969199395741771411336494911381028870),(1626,111225344864159682825560109),(1627,89464680070535919931039782),(1628,208915598630941),(1630,208915598680155),(1631,51176860029092451087105306344711831556),(1632,119988322805688494725439494),(1633,119997251088368065554096134),(1636,17181843625),(1638,7859182271293958594710),(1639,140202833518745),(1640,140203907260585),(1641,9298028311789867204636),(1649,828755250638290972),(1651,140203907285161),(1655,15637995689),(1656,140202833797289),(1657,208915598762029),(1658,15385147564608570368041),(1659,19948973304261589440970756),(1660,119997251088368065889673222),(1661,139102919499976),(1662,10883930309550351187974),(1663,140202833797270),(1664,8117526716334215700516),(1673,13134590744420476690477),(1674,208915598762085),(1675,11363649242107258019859),(1676,15385147566806989709348),(1677,1711437685778554909),(1678,954846687443263509),(1679,1896074823731028004),(1682,8191309240709761646676),(1683,115154538258862062290378790),(1684,14056991003448674394150),(1685,3434468581164875986866982012495876718248116228),(1687,38388006967746293205270566),(1688,1157541659983642688),(1689,141294761148480),(1690,141300197212272),(1691,13208440776058035019814),(1693,13134590746619634556964),(1694,13134644792563942072356),(1695,1950091077801508884),(1696,1157548257858814016),(1698,1157541660788949056),(1699,1157542759495286848),(1700,141294761197632),(1701,141294761181248),(1702,141302344581184),(1703,141295700803648),(1704,141295566585920),(1705,4686036006804967432228),(1707,864785694039261233),(1708,7822284272946888998961),(1709,1157519670690938924),(1713,1157557054086283376),(1714,5756068766866727477272),(1716,17114292408),(1719,954862637341638700),(1720,38388006967750141697368112),(1721,14020376775865171681388),(1724,2576168112700828883344689084383282),(1726,1581243),(1729,963874786211225752),(1730,196271215050844),(1731,7858979576871845167205),(1733,37782916823603376439337033),(1736,140754603065531),(1737,14093884498194169970782),(1738,1507487),(1739,262473817026211141840734928902),(1740,980563363679120080605477978178),(1743,108203214751036998446268454),(1745,9371954913972779024582),(1746,1144037465084567752),(1747,13134590743870720876589),(1750,12953542825),(1751,13134568225872584187940),(1753,4686036000204541804589),(1754,963880283500453940),(1755,139652608131198),(1757,1139531664621289536),(1758,14294753301),(1760,89464680079549715785760804),(1761,8032626513990533241755717719015430),(1762,139650392899624),(1763,17114341529),(1766,17114341545),(1767,1153060608667246805),(1768,132506252026009),(1769,12550840493),(1770,567611759686263561220191520715571594469382),(1774,1711436585461620813),(1775,1711436584656314445),(1776,11611119674),(1777,21103786607843360405955800021114101766),(1780,1878069770264682516),(1781,905319193217540233),(1783,8264843975289668870229),(1784,4685765761137155350569),(1785,17114833049),(1787,140754468577468),(1788,140204712763580),(1789,2398315446753187569689),(1790,117111747322013),(1793,16107503721),(1794,954868680628895769),(1796,589382020818824303714407374620712511971334),(1797,1139531665762648237),(1798,12987503176741796053024),(1799,900825485100638272),(1803,1143997876692328521),(1804,94569274712101),(1805,8855446054062535483441),(1806,1153060607123366045),(1807,8855247895676850700337),(1809,963884682957062280),(1812,1556649),(1814,6247291675579370342920940937314324),(1818,107599010140682712871411717),(1821,98962891939877),(1824,68727060930662),(1826,16175136961),(1827,7858781405293094281252),(1834,117661166780441),(1836,117654455656473),(1838,17114734745),(1844,77076953992189395090079769),(1845,123157718237248),(1847,1139532216055365696),(1850,119686534126683053747314694),(1852,1441187617906696224),(1854,15237582626913455136821),(1858,9445877019145481199742),(1864,8264970106869386051668),(1865,9371774751291959394388),(1869,881490083615948128473408380981),(1870,828757450534666376),(1874,32946327961800135745257476),(1875,13134644787066249257001),(1876,15385147560757058314260),(1878,1008901434823671866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ae4e584190f75 0xd3609d812b0f86 0x1cc44a782e90f65 0x146c19086a11182) (w 0x5541a687cb042e 0x4ec3d8807d0f1e 0x1b420b874485d3 0x34ec3e4434d8f86)) (q (w 0x233c1a687cb0a2e 0x1f1c70c82590d22 0x1f3431187b3013a 0x4ec3c787b105d2) (w 0x4ae173807d0256 0x4ac4a082851241 0x1f2a09dc28501a2 0x1ec43e687c50696))) (q (q (w 0x17b42f5813b0f1e 0x1f603e812b0bc6 0x1fe03f82270379 0x67a01cc3590071) (w 0x1404042842b0142 0x23f4466898f0b5a 0x2304398829f0542 0xc6c34f86a103fa)) (q (w 0xaea095c2450b3e 0x2d4430b844d0882 0x26a09dc8fd0302 0x183446386510022) (w 0x42c22b804a8137 0x180c0968625021a 0x884123800b05e6 0x96412980d7041a)))) (q (q (q (w 0x1a5430e865d0642 0x12a0cfc09d0d52 0xbcc096810b000e 0xaea085c20d0442) (w 0x2d4430b8457088e 0x6f647e82e50302 0x89e106822105e5 0x1aa40cf8cad0641)) (q (w 0x26a0cfc09d037a 0x1a8432b8de908ae 0x30c11383211bf6 0x26e04e81bd0182) (w 0x44035812d197d 0x197412c89690e46 0x460f6809d0d2a 0x33444468bcd05d5))) (q (q (w 0x1fec5ff87a102aa 0x33240f4406b80ba 0x306142830b15aa 0xb94664813b1119) (w 0x744060838d0256 0x1ac420875b10ca 0x33c4443816100fa 0xe32060c05d0f82)) (q (w 0x4ea061c2851ad2 0x2234061812b05ca 0x221c0b080c10bd6 0x1d6c43281d119e2) (w 0x1743e0806b1082 0x106442a406b80fa 0x1f0414288870482 0x105c02e806b110a))))) (q (q (q (q (w 0x174447806b110a 0x584492812a80d7 0x1f40e88cf1110e 0xa14420875b10ca) (w 0xe344a0805d0f82 0x250c3fd87a1070a 0x1743e0828500fa 0x250c3fd8d1d01a2)) (q (w 0x344447806b0122 0x24842c8406b80ba 0x3441428941050a 0x30e0de812a8183) (w 0x158c5c3805103bd 0x17742ed823b0936 0xc2c2f58ca70b1a 0x307c008873a80a3))) (q (q (w 0x27422781870b6a 0x14436f83850f1e 0x1f140b08dd30f66 0x1ee43de807d0152) (w 0xc2c06087cd0e9a 0x1aa40cf831a8023 0x17ac0d5405182aa 0x26c08580d68257)) (q (w 0x186c351831b0642 0x1a4c30b862b1436 0x15f422b82530d92 0x193465785b51972) (w 0x55404e80510e76 0x1f2c36f83850f1e 0x1f1c6e987b30256 0x171414e80110f86)))) (q (q (q (w 0x1ee43de807d03a2 0x4606087cd0e9a 0x272c3dd83571cd1 0x2912028c0c10bd6) (w 0x26e084827b09f2 0x1f146e183b11a55 0x28404a893d0c12 0x26c3d988fd0122)) (q (w 0x1a543a687b90f7a 0x193439d86a9171e 0xe44025409b8b3e 0x44406b84c90016) (w 0x250c3e48091182a 0x1f1426f80bd089e 0x1ecc0c28af514ea 0x884317837d0c4e))) (q (q (w 0x28cc0c8832105c6 0x2e3c04d878f02aa 0x1a5430e865d0dea 0x193439d87350d52) (w 0x1f1c02887cb0dbe 0x1ef4035807d03a2 0xe342cf874d0f72 0x2e06087cd0022)) (q (w 0x30fc028c4170f89 0x30400587c304f6 0x1f0c0d587ca8217 0x26c2f680c10016) (w 0x1ac3e6807d03a2 0x441c680c10f8e 0x2c06087c300a2 0x1f0c09587ca80d7)))))) (q (q (q (q (q (w 0x27406180c10016 0x1ecc035878f02aa 0x1f34008838d0216 0x3043de87b90e9a) (w 0x2b72005c07d03a2 0x2e9a008c2d507a6 0xafc2e385bf08be 0x26e15f827280d7)) (q (w 0x16ec6e78471170d 0x16fa061c5e30a56 0x42e2f18df9032e 0x317c35c853717c9) (w 0x2e3c170860f0f92 0x237c35184211202 0x1a2c30b820d0442 0x1f1426f825316a2))) (q (q (w 0x1ef41ff89391362 0x34406187cb0e9a 0x1e3c0aa809d086e 0xe3412285e31c3a) (w 0x42c16887b3057e 0x1f4005805d0f82 0x2d406f40c38182 0x42c16885e31c3a)) (q (w 0x1f0406187c300a2 0x34403e800b0182 0x22430f400b80ba 0x2260c981b880a3) (w 0xbd445d801d1071 0x2cc1fb40c38616 0x1be107806e81bf 0x2fb4350897509a1)))) (q (q (q (w 0x1f52085c18f0a3e 0x2672095c01d0bee 0x13c4604413b89ee 0x38c21b87f0830b) (w 0x6461098314830f 0x20fa0cbc37f0a65 0x234c5a5419f8dea 0x7d42e641ab982a)) (q (w 0x29f20dec2ed053e 0x9c0af80fb0116 0x19f40e686130546 0x18341bd86c90ca2) (w 0x9140de8b590882 0x3082045c4370b32 0x11d43cb40fb81de 0x57e051809d105a))) (q (q (w 0x74448805d0f19 0x14602880aa83bf 0x2422055c15b0641 0x4bc2e741e9848a) (w 0x35a2097c2ef0542 0xa4c12f41f584f6 0x8ee35886ce844f 0x2632120c51b0b69)) (q (w 0x353426f8aa70a26 0x20e422a85910b26 0xa4c667883b18d6 0x2b43cb88330682) (w 0x9cc20d883084e7 0x38a139c8271286 0x315c41d858318d6 0x349a14fc8350526))))) (q (q (q (q (w 0x2b1c29e81890352 0x20ec41b85831aa6 0x20d41498ccf141a 0xaec18488308577) (w 0x25bc3db829f1072 0x2512139c83304e6 0x20b2105c21f0416 0x34ca139c27311d6)) (q (w 0x9cc0c3429f881e 0x1bd46d78834830f 0x147c4c881990e6a 0x1f546a888271066) (w 0x1bdc75342bb9a9e 0x20d4419899105cf 0x354415d882b0f6e 0xaee3f88d4f0faa))) (q (q (w 0x34ca15cc2b90f2d 0x17ac0c387751c0a 0x20ba174cd4d106e 0x61c3ba84171b4a) (w 0x34cc13d82e916f2 0xba66a688370bd6 0x11cc5ad42bb8576 0x1eda175c3f708c2)) (q (w 0x20cc68a808b0276 0x185c0fe89290e6a 0x604129844d0d16 0x20a441282eb0122) (w 0x91408481d10eaa 0x1dd45ff87f11016 0xe140c38d331aa2 0x35342f58d4f044a)))) (q (q (q (w 0xaec5ff87f1106e 0xaee21088268117 0x1fc409d81e30801 0x3544045879705d2) (w 0x61c3ba8d4f1a66 0x22e6a688370bd6 0x2d209dc2251075 0x1edc0c98d0108d2)) (q (w 0x138c13d8cc90fe2 0x22c41b8b3d106a 0x2c640c3c0b91066 0x78c12d859083c7) (w 0x23ba0c3c08b030e 0x1dd20c3c1870116 0x20c404588ef0842 0x272c4134187830e))) (q (q (w 0x61e0458837030e 0x2d1a0f1c08b0b19 0x89621b84e50df6 0x2740af80791015) (w 0x1e61288259048a 0x209c20f8c511059 0x61c41b81e309ea 0x57e2c882870eea)) (q (w 0x61e2fa85e30275 0x26ba045c08b02bd 0x32420afc2870196 0xb043cb41e3860e) (w 0x964122809d1016 0xb449542e984a2 0xb9407a813685d7 0x18b417c8aef0916))))))) (q (q (q (q (q (q (w 0x151c26a83a906aa 0x1abc35886ab0d6a 0x68461083490d5a 0x6cc1c78337004e) (w 0x26e4044850f1786 0x13940808da7099e 0x185c0cc8245086e 0x233c30c868b11be)) (q (w 0xbac02e81e90d22 0x1acc33640f5841e 0x133209bc1a50692 0xbae29081d70722) (w 0xe208cc1191279 0x4f4117827d0506 0x119c1e784c7097a 0x37429a40398bf2))) (q (q (w 0x131c08c8039141a 0xf3c25e84910b7e 0xe0c64384670bf2 0x318201cc5f9064a) (w 0x208c1ad858d040a 0x40a06ec8af1012 0x308c21d80b502de 0xafc70e80dd0926)) (q (w 0x16fc283853305a2 0x119c1bf8039118a 0xe623380330bea 0xfda06ec0870fa9) (w 0x170201cc4670072 0x32e457d89451962 0x2145784103995e 0x27f415085cd0a06)))) (q (q (q (w 0x2972042c1bd002a 0x365c4be41198532 0x4f61ef83dd0676 0x2602102cd5111dd) (w 0xbe60c2822f8a3e 0xbda184c2fd0665 0x5f619a832f02fa 0x902117c22f1d4d)) (q (w 0x10dc73e4241889e 0x282424d80e2862b 0x1982192c437080a 0x62c54e4333812a) (w 0x69219bc51709de 0x75457e81f10556 0x19a44f6851700f2 0x63419b857d0c0e))) (q (q (w 0x1a1c33b8d170322 0x20944e886f90d2a 0x1dd40c581d10eaa 0x1e628b84ef0426) (w 0x38c0d2c2871ad1 0x22c252843700f2 0x31628980c480f3 0x207219bc0731985)) (q (w 0x2c3c3434b870a 0xd8e119870c869b 0xd341b3c29b0b25 0xdb645a87c909f6) (w 0xdc627a85eb0b19 0xdce00e800b1169 0x17dc2fa89d901c5 0xe0638287c886eb))))) (q (q (q (q (w 0xe2615089150b59 0x2b4445805d0f0d 0x2d8c3e4439d8166 0x239c38643c9843a) (w 0x2a5c13543cd8506 0x56c7208c1e879f 0xfbc18e43db889e 0x103c354889707d3)) (q (w 0xfb60ad8a810e76 0x222c1f68d691039 0x98c1ce87a90162 0x22d42f188b304f6) (w 0xf6c45943ed803a 0x22d42f585e31162 0x98c1ce87a9003a 0x315c45a439d84f6))) (q (q (w 0x9ec1edc835003a 0x1cd437a80c487df 0xfee1a085130b6a 0x25bc673885d1162) (w 0x253a1ffc8a90892 0xffc3e4821d07da 0x7445a805d0f0e 0x397445843ed84f6)) (q (w 0x1e1c1f788b307da 0x20d400e88b500ba 0x8741ce894e87db 0xe741e388b0873b) (w 0xe763e4801d116a 0x2de442e82f91151 0xbe6227859f1162 0x164c26f8c091151)))) (q (q (q (w 0xbe412087350dea 0x20743d487e704f6 0x20d415782c50586 0xbe645987c9073a) (w 0xe7645a801d1069 0x26541f7c4210f0d 0x9ec17c896d10ba 0xbe416383da85f3)) (q (w 0x191442e42f984f6 0x2bcc17780ea87b7 0x14ec0fe8929087e 0x301460c85410e5e) (w 0x22d45f982130a36 0x2bd45dc8d4909be 0x21243b187c9129e 0xf6a075c59f0626))) (q (q (w 0x2bd441588a909be 0x1f9c2cf844b01d6 0xb0c40e87a91166 0xfb415782c5058e) (w 0xe72075c2f91116 0x3ac4508c03187e 0x3ae13d825f04f6 0x97a17cc0ad11b9)) (q (w 0xbfc4bc43db858a 0x1cfa17fc3350662 0x17942dd43ed8a36 0x100e0a186e487ff) (w 0x2172204c5e50559 0x397445a440d8836 0x272c42e83ef003a 0xfbe00e88b50bd6)))))) (q (q (q (q (q (w 0x1e1a211c4af0ddd 0xa8a213c42111de 0x330412c442b848a 0x29ac469890a885f) (w 0x10ee27a8e448873 0xfbc41a842710ba 0xfbe1f788350bfa 0xdcc6f486a1123d)) (q (w 0x109e0758803106a 0x10fe15f83750b7d 0x1a5412c8e3b0701 0x200c28985b50e76) (w 0xfbc45888a901d6 0x10fc459844f0122 0x3ac4018437016a 0x38a1c0c3850f52))) (q (q (w 0x111621b8d691afa 0x20d2223cd7d1069 0x22cc47785f70156 0x185c35187350482) (w 0x22c4109818b04b2 0x112e075880307de 0x112c3e482830889 0x24425280eb1006)) (q (w 0x16fa222c0af0f52 0x114615a844b8bee 0x11161c084450fcd 0x20d40b08b3306e5) (w 0x244075880308a2 0xe043f384450f0e 0x1d8c0c1844688b3 0x11143c388751092)))) (q (q (q (w 0x116445983ef1162 0x3ac40183810fce 0x111617e832c8703 0xfbc4588acd06e5) (w 0x11662fb8a20888f 0x200c3c38b750699 0xd361f788b101d6 0x2d42231c44f0301)) (q (w 0x22c407588030792 0x2bc3d4815b07de 0x24400e88b5069a 0x2cfc41a834d912e) (w 0xe0440e8787082e 0x178c07143c991de 0x118c459446d8bee 0x10dc05787a908da))) (q (q (w 0x24425280eb1006 0x118e1e48381103a 0x17dc459859f0c99 0xd3430b88350e6a) (w 0x1e1c20b88a904a6 0x207412283c908c6 0x22c407588030702 0x25b21a6c09107de)) (q (w 0x10743c34381852e 0x203a1e4c34d1116 0x38ec12b44638a36 0x2ea12bc0eb1006) (w 0x2afc2da40bb81d6 0xe143f3851b0316 0x2441f788b10176 0x11b4459888b0892))))) (q (q (q (q (w 0x3ac4018437094a 0x1a5412b40bb8f92 0x2074122898f0e76 0x112404887c90176) (w 0x10dc252846d1166 0x2ee44580eb1006 0x2ec12bc29b12d9 0xd3444583c9081a)) (q (w 0xa045a440bb91de 0xcc411b82f68793 0x3ac05c4237866a 0xf3a05cc34d0176) (w 0x2aa05dc283006a 0x29044c7434d843a 0xdb21e7c2e505c6 0x78a1b6c0eb1c76))) (q (q (w 0x200c3e48e031c76 0x106c1d9440d81d6 0x1034554446f8172 0x21741f782991056) (w 0x95c206447788de 0x11dc0718df31166 0x12940758803086e 0x11be237885d07de)) (q (w 0x10dc4d8895d01c5 0x11be23788a888ef 0x144c459846d0b75 0x10dc23785071152) (w 0x22c425280eb1006 0x10741d9446f87de 0x11bc3c340b98172 0x11244c740b98172)))) (q (q (q (w 0x11be0b588a88767 0x103645885130819 0xbdc15244899152 0xccc11a88cc8917) (w 0x8d62cf88c10e62 0x109a1e4c2c90791 0x22c40758803013a 0x109e05c843d07de)) (q (w 0x87442e836d1bf5 0x1ea400e83730842 0x20d402e888b08ea 0xfbc45880eb1006) (w 0xd2a247cb3f0172 0x111c3f386a1046a 0x1d8c41a818306e6 0x3ac40188751092))) (q (q (w 0x12220c1c3ef1162 0xfbc0c18235852e 0x60e2c8848f1166 0x60c3d48235084d) (w 0x16441f7848f1166 0x22a4415840c8307 0x1674361423587de 0x18428c850b0b5e)) (q (w 0x230439888b30b6a 0x111c45a86a10bc6 0x21243b1801d06e6 0x22c4075880310ea) (w 0x60c05c843d07de 0x8d4459434b906a 0xd2c210885d0bee 0xe8429841838306)))))))) (q (q (q (q (q (q (q (w 0x8d62d480b907de 0x77611a823103b9 0x78c26f83630389 0x22c428981830f0e) (w 0x716075880307de 0xefc2768c8b14a9 0x144c0e2836d10ba 0x22c405c843d1152)) (q (w 0x38c2e2883507de 0x10dc0c18787094a 0x7160ee80eb1006 0x12940ee80bb01c5) (w 0x200c21b81830f0e 0xa0c3c341dd81d6 0x7160ee81c50306 0x22c441a8d570155))) (q (q (w 0x105444b41dd87de 0x20ac1ab885d080a 0x51c205849e846b 0x8d41ab84350946) (w 0x1ea40ee8dc71056 0x1aa40c18787094a 0x1f9c28d85b50e76 0x2e421e83ef1162)) (q (w 0x33340a384a283bb 0xa6c2528dc7046a 0x22a211ac0b908c2 0x22c411a88350e52) (w 0x11bc445423587de 0x1e1c0758803046a 0x1b1c39a86f50306 0x1f9c28d85b50e6e)))) (q (q (q (w 0x7140ee80b9087a 0x8d642e83ef1162 0x24456a893701cd 0xa6c454819904b2) (w 0x1a540ee82350076 0x1f9c28d85b50e76 0x22c40758803038a 0x1e1c05c843d07de)) (q (w 0xfe444541c58306 0x1c7406283e7067a 0x200c05c843d086e 0x2441f788b101d6) (w 0x6042cf882b10ba 0x1cd445482450dea 0x10f40e2881d131e 0x2e607588030172))) (q (q (w 0x129421b846d1491 0x2e445981830f0e 0x23ba05cc0eb1006 0x12940c1878708da) (w 0x60e0758803086e 0x2e40c184891165 0x67c39a40b987de 0x2e414b8c008307)) (q (w 0x2e460188a0833f 0xe449c8e54838b 0x17400e888b116a 0x228407581c5106a) (w 0x48a01cc7870172 0x1ea20eec0d502f2 0x2e4450809d127a 0x200c051888b0122))))) (q (q (q (q (w 0xe7211ac78701d6 0x2e445085ff0bda 0x22cc0ee84888697 0x2e445081a70072) (w 0x77641a801d116a 0x20743638aab1b21 0x55448f8b510d4a 0x77445887a9043a)) (q (w 0x200c26383b70246 0x137c07588b5046a 0x2e4450801d0b1a 0x48e3c388350696) (w 0x200c10e8e3b1bf5 0x3952075c78701d6 0xd6407588b1007a 0xd2c0d387a9019a))) (q (q (w 0x1e1c41a801d116a 0x352066c0b91142 0x228409180cd02f2 0x20d400e88b50172) (w 0x69c01c88b30912 0x20d402e888b11f6 0x7143c380b91142 0xdcc0cf88348073)) (q (w 0xe601c87c90f0e 0x18c205cccf90d85 0x21446640cd8b3e 0xe41a588ee810b) (w 0x17740a182a88073 0x2bec46080b881ab 0x10e205cccb9195e 0x21447e40eb8a3e)))) (q (q (q (w 0x2160fe89290d2a 0x9c2091c6f70c99 0x22320bcc9790646 0xe14082419f979a) (w 0x71611881da820b 0x8dc0be816d149d 0x17420e8d3282db 0x164c677840a82fb)) (q (w 0x7400588b883bb 0xa5c14d88370f12 0x746a64235834e 0x33bc2c888b91b46) (w 0x1e2406082350b26 0x8d42c98cef145e 0x8de56580388183 0x1a547048cf91ce9))) (q (q (w 0x228c43989ca8647 0x1864044434b914e 0x31a401684f10d22 0x1f8c42c889f041e) (w 0x1e9404e806b0696 0x23bc3c1800b130a 0xebc634406b914e 0x2bb44ec4363813a)) (q (w 0x1f21b9c2bf06db 0x1e0c418806b06c6 0x1f8c4c287a511de 0x352035c8a706e6) (w 0x261403582fb056a 0x3d444f406b914e 0x2cfc418807d0072 0x1ac1c687830fc6)))))) (q (q (q (q (q (w 0x229c452867511de 0x6840348c3281ab 0x44418b81b91786 0x20c45968e1b1b82) (w 0x1864351843d0596 0x185c2dd85bd0c36 0x141c28a86930d22 0x1f14080819304a6)) (q (w 0x26c426f84fb113e 0x21b41a5806d0072 0x2740e882450ebe 0x38743d288ef0f06) (w 0xad6035838d114e 0x91453e821509a5 0x8565968859005a 0x2a17dc2cb06d9))) (q (q (w 0xad417d8831042a 0x35470e87a5013a 0x23bc3c1806b071a 0x1ae45288a70cea) (w 0x35612285690071 0x20c45768451071a 0x33244514215803a 0x7a434888cf1b4e)) (q (w 0x26b43f18451071a 0x8543e2803915da 0x350444f801d1062 0x1ae452806b003a) (w 0x229a10ace6b0b21 0x1e0c21b80011be6 0x221c10a88a500ba 0x433a421580d6)))) (q (q (q (w 0x1ac44382151546 0x192000c437114a 0x9c44bc406b818e 0x188210ac295064e) (w 0xc601880490c4e 0xa5461880db12fd 0x9c66b4881881b7 0x53e172814f0635)) (q (w 0x22940008a430ffd 0xad60d3800a852b 0x19d4000894f0ffd 0x614a8831003a) (w 0xa5600e82b5114d 0x2c7217dc01d114d 0x19cc26486d51786 0x1a8c22b89750e62))) (q (q (w 0x144c48f8c1f0d42 0x2cb41ad8327843a 0x2bd45b584fd0f4a 0x4422886d0a9a) (w 0xad43e284e507ca 0x227c01c8bb91062 0xd2c439894e8697 0x74699894e8697)) (q (w 0x33f21b1c34b114e 0x2c245b781a3026a 0x1cbc46f89291a6e 0x27fc3f18219040e) (w 0x1f144e282c3158e 0x20c42cc875f10da 0xdb60008513003a 0xdb443789650fc5))))) (q (q (q (q (w 0x74418828d06c6 0xe444f834b114e 0x221c09f87c48697 0xabc4d1413f8696) (w 0x8ba1b1c59f071a 0xb0c3d287e308aa 0xd8c58c836d858a 0x221c02e88310002)) (q (w 0x4fe01c813f0696 0x227a1a5c36d0001 0x21cc17d413f827e 0x35cc6f742fb9a66) (w 0x1e0c17d8c5c86c7 0xd8c2da436d827e 0x298437a873506c7 0x444f851310b2))) (q (q (w 0xd8c000437386da 0x39d4079810c86c7 0x1c9a1cec609118e 0x3bc30f838908a6) (w 0xe342cf839d0492 0x15dc15b84550122 0x2f5429c853f04c6 0x3a9c2ad83450fc6)) (q (w 0x1bd43638e350992 0x1cd439b88df0cba 0x386c1b1872f0e76 0x1d7c422886d1062) (w 0x69c09f87830526 0x428984e90a9a 0xdcc1ad889f06da 0xd2c2cc88a686c7)))) (q (q (q (w 0x444f83631772 0x4fc3c182931d22 0xd8e6c28a608697 0x227c4b7851310b2) (w 0x221c09f87830002 0x405687a508aa 0x1f1413180b1110e 0x4fc3c182930696)) (q (w 0x228c17d8cc886db 0xe41a587c506da 0x1e0c1a5c29304be 0xd8c01c413f827e) (w 0x3ac723843086c7 0x13dc27a87c510b2 0x444f858d09be 0xdb62a682fb1512))) (q (q (w 0xdce33889751d4d 0x20621b6c36d0f05 0x137c0f143899afa 0xe760cc80010a36) (w 0x35f46d982451031 0x1f1414a88310cce 0x428d81e309de 0x227c1ce858d0332)) (q (w 0xdb61b688a30f06 0x1f8a1cecd530071 0xe74000436d86da 0x9c21d7c7e30332) (w 0x401c8c150b3e 0x6641d788a7050e 0x9c644f87e306da 0x9c41d7c2fb11dd))))))) (q (q (q (q (q (q (w 0xe6c23d427186da 0xa2434d436d87f2 0xd2411d83c48737 0x4fc3ff423b870e) (w 0xe14138c271078b 0x432688a287df 0x339a213c89f081b 0x29bc09e44318536)) (q (w 0xd4c46f861f0dea 0x224c3978735002a 0x227c517840d182a 0x137c27d8cef10b2) (w 0x167c436875f0b26 0x91400084370536 0x228c40c813f0ffe 0xe401788a70862))) (q (q (w 0x109a00ac2950f06 0x167c47e86170e6a 0x409f87ff1032 0x1e0c01788a70862) (w 0x38c6b48015052a 0x10dc18982950f06 0xf1414a87830506 0x46c21e80e8802b)) (q (w 0xbe122859f024a 0xb24017804f05f9 0xbe00082e104e2 0x185c39a8abb1185) (w 0x2064017809111fa 0x154c12187ff05ea 0xb24118800113e6 0xbe13880151062)))) (q (q (q (w 0x2aea074c27d0659 0x5441882c90462 0x34dc01c411b84e2 0x199c1e881a30487) (w 0x10dc00a81a705f6 0x28444f80050cda 0x24a434a833311fa 0x230c397873b11be)) (q (w 0x1e0c422875f0236 0x1ffa002c001005e 0x20c4164800513d2 0xb2464a8271002a) (w 0x3ab413880151062 0xa5c56f400584e2 0x20c413882b10462 0x8c402a807b002a))) (q (q (w 0x20c415881c5000a 0x2592017c271002a 0x9c400a88310512 0x1cbc042873a80ab) (w 0x21612284370b3e 0x46e0008189113d 0x25c44f8cf70485 0x1a5417688fd014a)) (q (w 0x1cbc39d808511be 0x228c02a87ff0236 0x69c0e888450ebe 0x4017881904e2) (w 0x1645380050f4a 0x142a682fb11b5 0x1600a883104fa 0xa5c017c6670b21))))) (q (q (q (q (w 0x5441880050b8a 0x565358b68800b 0x163202ac54d075d 0x1543c1854d02fa) (w 0x13d45184085910e 0x221c02a8783010a 0x50c2ea82a680ab 0x1443f87c4810b)) (q (w 0x9142cf80551146 0x46e000813f0ffe 0x50e3ff824510fd 0x20c40bec11b0711) (w 0x221c02a88a31196 0x174512878280ab 0xc2c443817d1062 0x154453811b1032))) (q (q (w 0x2e639880b880ab 0xbcc0fb8cb7113d 0x2ec419081750252 0x1e9405c86a10ce2) (w 0x4fc00e87ff07de 0x21b4422875f053a 0x153470d87c50002 0x1cec081411b800a)) (q (w 0x1a8431d814f0646 0x1cc452940b98172 0xd2c3c1891f0d42 0x1d7c3d280b90ffe) (w 0x143e2886d108a 0x408d88190b3e 0x50c5b580548173 0x46c40c859f0172)))) (q (q (q (w 0x2e600287c50002 0x78a081c2990b25 0x46e28984ef0326 0x143e28001113e) (w 0x1ffc5bb82708253 0x2e605c88310252 0x4a605c89cb1145 0x2cb20a1c1090169)) (q (w 0x102c05e80d714ca 0x1064418889307e6 0x23bc3c18b3f005a 0x286c46784cf067a) (w 0x64c12c86930d22 0x143e284e500aa 0x4a41ab8859113e 0x1520bec3c50122))) (q (q (w 0x133a0e2c3570b0a 0x233434888cf127e 0x1ffc0c9805509ca 0x1600287c5027e) (w 0x224c1fb849b06d9 0xfbc18585dd0832 0x1e0c0e280051032 0x227c00085a911de)) (q (w 0x1540be812910b2 0x601c80b905f6 0x4ea002c2b102d9 0x276c043405593be) (w 0x202043c4750b86 0x383a040c83300f2 0x21ac41740b99056 0x20cc03c87b70172)))))) (q (q (q (q (q (w 0x1f5403cc0010276 0xa406e405580aa 0x10dc071824b00f2 0x1f5202ac0550276) (w 0x15416080870102 0x16a404580010276 0x169411b808a80ab 0x1a2c20b882f1076)) (q (w 0x274122883304a6 0xe203cc7970eea 0x94c345892916de 0x120c04585a5048a) (w 0x20623a8be9105e 0x20cc12982370d15 0x1e404089bb0122 0x1541c682450b4a))) (q (q (w 0x22c21b80e30276 0xe7202ac0011076 0x30e43db40798332 0x154045854d0c02) (w 0x15441c808b0236 0x46c45d40559066 0x1fb407a838c8103 0x1ebc0408e1d130a)) (q (w 0x22bc0c9821d1bf6 0x272c45c858d18c2 0x218a043c01d06b6 0x1e3404380b98842) (w 0x421b80e303be 0x385a043c055003a 0x15421b80e3003a 0x6461041298002)))) (q (q (q (w 0x15842648d3b0776 0x20ac3e7413b89c2 0x1ebc04e8b9f027f 0x356c09d85070ad6) (w 0x25d43638da70666 0xc8435086a51182 0x16a40b083e50ed2 0x87409f413b90c6)) (q (w 0x153430088af0276 0x218c04380010f1a 0x10dc07181df0252 0x78a043c055003a) (w 0x22ec09f819309ca 0x218c04388b900da 0x4ee02a801d0252 0x4c4050802501ad))) (q (q (w 0x82435882f30692 0x2fac48082d7079e 0x1a8c39a84cf095e 0x1a4430b8a1b119e) (w 0x4fe0c981610d26 0x28461084410ad9 0x1845cf857d0d86 0x139409f833304a2)) (q (w 0x143414287cf0326 0x2204000813b0a3a 0xf9442787690f1a 0x22e403688bb16f2) (w 0x10dc07181df010e 0x15400e812910c6 0x15602a801d115e 0xe2043c3d31b6d))))) (q (q (q (q (w 0x46c457405580aa 0x4ee6ac888c8253 0x22b441089070f99 0xea41d684d4827f) (w 0x1fa41b887d882db 0x17dc2f1805482fb 0x8de271816c838b 0x90e27d83d908ed)) (q (w 0x1a542e388cd1021 0x141c28b87030fb6 0x21e4112819302da 0x1ef426f827190e2) (w 0x714641858d00da 0x21f41d683a9086e 0x95405188648513 0x171c4088245118a))) (q (q (w 0x145c38187db0d2a 0x8940c9816d0a0e 0x13d43de887910e2 0xea421b84df09f6) (w 0x17d42c685f5075a 0x5b643e877b0512 0x5b2144c01d1051 0x9c214ac87d07d6)) (q (w 0x71423b84df09ea 0x5b412187bd052a 0x21f41d683a9086e 0x21f40e288ee82db) (w 0x7141f5887c838b 0x741408828838b 0x17d42c889391102 0x1064000886510d2)))) (q (q (q (w 0x7143bd8421083e 0x92c43e816d10a2 0x33fc13380a882db 0x46c43840a9987e) (w 0xf601e81c590f2 0xd6401e841910a1 0x2c15a80a910d2 0x5b4414801d1102)) (q (w 0x220201ecb3f0ef6 0x17b42ff80a98512 0x164a01ec03d04e3 0x144c4a44289852e) (w 0x13dc43c8871052b 0xeb41d483a709be 0x164a144c4370512 0x144c11242a78502))) (q (q (w 0xea427a887910e2 0x1ef415382b1875a 0x2142144c16d0512 0x43bd82890842) (w 0x31145c94289807a 0x21e4274821d159a 0x2144158858d0bd6 0x20a402a800b0842)) (q (w 0x1dec01e80010512 0x17ac2ae403d82da 0x7140b6803d0562 0x2e8c43841c582da) (w 0x165c4ba85fd10f2 0x38c6c982990e82 0x10dc25281c51102 0xac401e83ab075a))))))))) (q (q (q (q (q (q (q (q (w 0x9c42ae40e382da 0x5b415880e30002 0x6941c640e3807a 0x8dc3818695120e) (w 0x38c428803d086e 0x141c641c590e2 0x21e43ed88cd0bfa 0x1c0c289851f0d2a)) (q (w 0x21c411b82250326 0x220400e88290532 0x10dc0718851038a 0xf40b683ad0752) (w 0x4642c7805481c7 0x1ef414d8dd109ee 0x252201ec03d01c6 0xf443c851309c2))) (q (q (w 0xeb41d483a7086e 0xe401ec87102da 0x38e4c2838c80ab 0x208cc5ed0001) (w 0x5ec000416d8bea 0x7162ff800082f7 0x211bc5e70001 0x119c00042718bf2)) (q (w 0xac62fd80008513 0x2176c4690001 0x119400042fb88d6 0xcce1e580008647) (w 0x21a5c4bb0001 0x124c000436d892a 0xe7624c80008713 0x21d5c3d50001)))) (q (q (q (w 0x117400043af88b6 0x5be0b78000878b 0x20bfc17f0001 0x130400043cb897a) (w 0xf4e25284a08003 0x11e21eac4a50945 0x129423d43d9894a 0xfbe252860087d7)) (q (w 0xbfa206c289162d 0x145c0b542ff84fa 0x13621b804c82d7 0x303a1afc4ed06bd) (w 0x169409744278b3e 0x6f62d281bc825f 0xe0a075c18b01d5 0x16fa17dc2fb078a))) (q (q (w 0x5b44a744318512 0x111e13d87f68873 0x315c440403d807a 0x114e01c803d003a) (w 0xf422989891051 0xa342c8403d8072 0x154223859088a7 0x404183ca88af)) (q (w 0xc8c1d783828107 0xea41d3829488b7 0xa5601e887d075a 0xf2a1d3c4e10071) (w 0xfca191c3330646 0x4640544333886a 0xea622b80a9838a 0x2ee444085830071))))) (q (q (q (q (w 0x1e721d6c0550fee 0x21e410e877d16d6 0x20a400e888106e2 0x21f44cf87bd075a) (w 0x1543fb83a9007a 0x9ec5bc8878875b 0xe443884e5052a 0x1543fb899f0f7a)) (q (w 0x15422343ad875a 0x1dec0588c50888f 0x1543fb83a90842 0x2f3a02ac3ad10a2) (w 0xa5428985751266 0x13d401c887910e2 0x115c054844909be 0x154432803d10fa))) (q (q (w 0xf42238592807b 0x15420d8864807b 0x164201ec03d10a2 0xf6223803d0152) (w 0x1563b7805d0fa9 0x152054c49b0f01 0x20ba14ac0ad17fe 0x120c5b743a98826)) (q (w 0x61e2fb8186875b 0xbca223c2fd1589 0xf430742f3807a 0x117601e86c288af) (w 0x15a232c03d0c59 0xf43174057807a 0x11a601e861288cf 0x1b02235c03d0d91)))) (q (q (q (w 0xf4306446d807a 0x11de01e8a0488df 0x2d821bdc03d06f5 0xf44a24479807a) (w 0x122601e863688f7 0xcea247c03d15dd 0xf4650433b807a 0x124e01e8d988923)) (q (w 0x370a24ac03d1ba9 0xf41114497807a 0x126601e85768447 0xdf224fc03d0e1d) (w 0xf4463437d807a 0x82e01e820a8943 0x4f2251c03d169d 0xf4211413d807a))) (q (q (w 0xf3e01e83ce8847 0xb5a193c03d064d 0x1ac422e403d807a 0x362c01c42d78692) (w 0xac42f988bb0a3e 0x19d422a8362894b 0x129445c85170836 0xd8c48187ae86c7)) (q (w 0xd8e43188af1d26 0x129607780930219 0xa2e058828b04c5 0xf52253c22f0071) (w 0x443d044b98192 0x3e415044bb8fbe 0x127c03482e508f2 0x29c4175800d038e)))))) (q (q (q (q (q (w 0x233c04481d503ae 0x1a440fe86190d0a 0xc1c48382450d16 0xdb42ee400d8326) (w 0x226210877e80d3 0x15ba07cc5fd167d 0x177c01c422b8456 0x12f6255803888f3)) (q (w 0x312a260c36d0809 0x7ec17942e585ca 0x131643780388987 0xa82263ccf50d41) (w 0x119417085a701ee 0x9243568c5f08ee 0x71c61083490a6e 0xbac2668cb50392))) (q (q (w 0x1a044ba86c703aa 0xd7c013802503fa 0xf0434f86a10d4a 0x85c28b816117d6) (w 0x2eea0e3c4ef031e 0x80c1e641c98b32 0xa8614485ba8493 0x9621afc2891239)) (q (w 0x317200bc019002e 0xf064b7828f06c6 0x22ec22a83fb1505 0x1fb42a982d10f5e) (w 0x25bc43189730782 0x265444888af051e 0xf0613885ba851f 0x218a1fdc51f0b69)))) (q (q (q (w 0xa3c3c68421133e 0x11dc3338b3e88ef 0x310441144779076 0x193410b859f0fda) (w 0x1bd43548735063a 0xfcc19e80c50df2 0x13dc45c83ef0696 0x7042c882e1080a)) (q (w 0x318c135835710c6 0x16a413b831312da 0xc7c05987af02aa 0xa3c3c6805d1122) (w 0x19d2062c8af08ee 0x13b410b8517188e 0x22e4431859105c2 0x11dc51c896d04d6))) (q (q (w 0x1fb413b828f0f1a 0x22bc06288bb0eb2 0x9de07e89ce8383 0x271c40480d5115d) (w 0x35607e82771046 0x17cc06a8cc90f9d 0x9de0cc81e281ab 0x28ec35083611685)) (q (w 0x11d43d7815b069a 0x13b4210878d06ea 0x10dc2f988b9043a 0x2242147cafd0326) (w 0x208a147c28f0836 0xd344668d1310ee 0x1c4c354869512ea 0xd3223bc1930e36))))) (q (q (q (q (w 0x208c3d7890712ce 0x1ca43f682bf05aa 0x13b457e828f08ee 0xd8a147c5f31172) (w 0x1fb4210878d0526 0xa3c404835b05a2 0x134610e8c5288ef 0x134e404825d1c2d)) (q (w 0x2024269822703bd 0x89e57e828f08ee 0x385a147c3250971 0x1f3c20a889d16c6) (w 0x9da113c227064b 0x326401e42778a3e 0x25d43988251099e 0x11de0f1850d1182))) (q (q (w 0xd6c1afc16d06bd 0x89c33a44b99176 0x8b461842279176 0x134e60e880a845b) (w 0xae626982af0571 0x1dfc3b986990ed5 0x1fa4114881e89a7 0x2a5c2ee42298f56)) (q (w 0x5fc0b7806489b3 0x5fe14485c282df 0xc220cbc1d1032d 0xa0c0dd80db006a) (w 0x136e22785b48613 0x22243d0888f0a26 0xbf455e44e7911a 0xa0c10a81bb006a)))) (q (q (q (w 0x36e11680da8377 0xbfc14181790611 0x2c1206dc1bb01b6 0x914523417989c6) (w 0x85674d88088377 0x36c417801d1139 0x1c3401a8992845b 0x46447742ff845a)) (q (w 0x1641418e9c8613 0x265444244e3806a 0x5060a08a610ffa 0x1bd438a87290611) (w 0x138c3f085170282 0x225411680db105e 0xd6453388570072 0x50617f84f71132))) (q (q (w 0xbfe39489771b4d 0x50611681410e19 0x144c2cf81230991 0x315c44d412389c2) (w 0x22540e188990246 0x36546b48817067a 0xa0c11681410176 0x5065b180bb8072)) (q (w 0x50205dc6e30175 0x7440441c3881e 0x34ec4bb8cb4845b 0xc2440442838a2e) (w 0x1eba1acc94d003a 0x16d41c6845517c6 0x103c33a44e39186 0x145c37a873509c6))))))) (q (q (q (q (q (q (w 0x24c452b44e38732 0x48c289859f067a 0x268415b88bb071a 0x98c06c84e30fda) (w 0xe427282791632 0x22e410e8c5d115e 0x9bc44e8ca309ea 0x1f3c475889104f2)) (q (w 0x22e2271c279142e 0x106c37a82b1036e 0xadc1c68bf30e6a 0x1fb413a825f0f5e) (w 0x218c13c8363044e 0x22442718c5d115e 0x167c60c41b791d6 0xd8e4db80cc84eb))) (q (q (w 0xe32271cd290311 0x743ea44f9950e 0x17ac2fe850b8fda 0x1466477876e8a1f) (w 0x14865528259013a 0x148443b81bf0fa5 0x141c5a386f90d2a 0x148601c87e50b6e)) (q (w 0x149600e82b50fd9 0x1dbc2928c6f0fa9 0x149e2db85210f62 0x142e08c81c50a15) (w 0x1f52296c5ef1491 0x313a298c01d01b6 0x1012124c3bf0492 0xb7c20a87e1010a)))) (q (q (q (w 0x144c6c34085815e 0x14d620d87df05bf 0xe3429a80b10109 0x106c3ef82490b3e) (w 0x14b408c8d5b0bc6 0x1f9429887ed1492 0x13dc27d87e90fb2 0x2161b384df19de)) (q (w 0x46422782d90699 0x38b2124c01d0fda 0x137c3f28e190a26 0x346c39d86950206) (w 0x17bc0e287ed089e 0x2143d882490faa 0x1e4405887d10122 0x4ac6ad4103815e))) (q (q (w 0x40c16f412b8fd6 0x137c095850f0fd2 0x164a081c76f0fca 0x40e3b78103050e) (w 0x23ba124c45f07e5 0x1f42081c76f0206 0xe8429942d98236 0x10a0ecc45103b2)) (q (w 0x1cec3e886a9137e 0x2a541d981bf0296 0x28bc0af83690fa6 0xa1c2c980390fca) (w 0x10c20787e08087 0x1dbc10e87e50a26 0x2143d881030fbe 0x143c18983ef0fd2))))) (q (q (q (q (w 0x1dbc28c812b0b52 0x34f40d4855a8087 0x1b1c01c853d1a6e 0x1cd439b88df0dea) (w 0x144c27785ab0e5e 0x143c3f480850f62 0x1dbc08187df0892 0x1f542f787ed0b32)) (q (w 0x1f9428c812b0086 0x1f42021c5190a16 0x10c4150852104f6 0x4642c885250f62) (w 0x34402a87df0fda 0x2163ea801d0086 0x9ec081c2d90fd5 0x164429287b105b3))) (q (q (w 0x743f681190086 0x2163f280850faa 0x1f8216fc2ed07e5 0x13d41ab84c10832) (w 0x163404287e902fa 0x1f5400e87ed0232 0xd9e14080858086 0x2141b4c1c50b21)) (q (w 0x71459f408586ce 0x16a40958b3e86cf 0x16a4095894e8863 0x11d429385ba88a3) (w 0x21227ac7911276 0x13d227bc0430842 0x5f45d28e191bf6 0x1ec422887d109ee)))) (q (q (q (w 0x7429287df0fda 0x4ac21887d500aa 0x4ae02180d10b52 0x4ac3f282d90b21) (w 0x5f602185250f62 0x1f9216cc4d11519 0x2cfc3ea44318236 0x10843ec417d82fa)) (q (w 0x21402189cb08a3 0x1cba0bec17d0fd2 0x21422485af08f2 0x1664140850f0fd2) (w 0x1fac0be85ef0fda 0x6a469744d18256 0x14f43f28d711aa6 0x25b401c84df0f62))) (q (q (w 0x1fa409587eb0b26 0x113c228817d0a1e 0x1fac04280430f22 0x17bc3f682810256) (w 0x14f401c41a982fa 0x144c2768c1108a3 0x16643ec83bf0fca 0x143c3f485ef0fda)) (q (w 0x4ac3f5808502fa 0x25b421887b089eb 0x6a408b87d109ea 0x1fac14084d10fbe) (w 0x5f428787e90256 0x2dac2278790822f 0x1fac2898103183e 0x1f7c04281610256)))))) (q (q (q (q (q (w 0x1fa45d280d100aa 0x14943d8817d0a1e 0x1f9408b87d50086 0x156171837c8087) (w 0x132c12380171d49 0x117200bc251099e 0x2bec65c8cf9195e 0x40e46182f0810b)) (q (w 0x7b408bc0770445 0x4ae178855b0ab2 0x1cba0bec975002d 0x2a520d4c64d1596) (w 0x45c2ac44319bd6 0x167422e41178ab6 0x19ac22b44d18b36 0x13de254855889eb))) (q (q (w 0x142e1df86f30071 0x2bfa287cc730071 0x40442d45198e66 0x7dc0d145218f76) (w 0x47e0fd811e8a4b 0x119a0fdc4d30ee1 0x324a0b1c15302c6 0x854457447f88fe)) (q (w 0x134e06985be842b 0xcc419a830512f1 0x26d403d81da866b 0xa5c2f78335065e) (w 0x114408b407b8462 0x1ebc09783d1066b 0x69c13b804300f6 0x91421b874b0626)))) (q (q (q (w 0x1b1c397892903fa 0xe9c28988c30e6e 0x4bc1d3833480f7 0x7f449486c7037a) (w 0x69c0c4872f0e6e 0x91421b874b0626 0x1eba19ac1d10a26 0xd1424c44519b9a)) (q (w 0xcd422843458682 0xa742d4807b05ba 0x17dc637407b8f26 0x10a03dc07b0f5a) (w 0x1ec3d3429d8596 0x1e8420d8ce280f7 0x24941b180388597 0xb745dc87ae85bb))) (q (q (w 0x1eb414b825f17a6 0x45a03dc07b13ce 0x66460a42dd8a7a 0x68a19ac59f1012) (w 0xbbc03b81a389ea 0x138c608875103ee 0x14f41c98363158e 0x1384289859f066a)) (q (w 0x51c19983d480ef 0x4f444e81dd080a 0xcf41df8c110a72 0x22444b6886306ae) (w 0x237c60a8019068a 0x1bd41bc84c90e5e 0x144c270864d0e6a 0x91430f83690ed2))))) (q (q (q (q (w 0x1cbc14b8809086e 0x45a09ec59f0c9a 0x17341e889b905de 0x1b1c09e853d0b06) (w 0x1cbc39b88df1252 0x69c27080770c9a 0x1de289859f0626 0x10f422483f30ff5)) (q (w 0x1cbc26485ab067a 0x166428985df0de2 0x137c2f781c51012 0x2cfc1408989100e) (w 0x201415388031002 0x307a09ec7f50876 0x93c2c942a782b6 0xa9a127c4fb056a))) (q (q (w 0x171c02142a7889e 0xcd628385170667 0x26941a2c47107e5 0x27645f880b48727) (w 0xe2421a8c87038e 0x17643f78393166e 0x1ecc3f987511b22 0x20241b88805049e)) (q (w 0x1743fd87f51002 0x1fc400e88ef0ee2 0x126c06740b5827a 0xac1a28b36838f) (w 0x17c10085dd038e 0x20241b880b50a96 0x1dc402e87fb0fea 0x4f43f8801d11de)))) (q (q (q (w 0x167c3a98318816b 0x2024170830b0fde 0x1fba0e3c7f1003a 0x1e4c021838504ea) (w 0x1aa44ba891f1d4e 0x14dc2ad871b0e26 0x1dc43d984e90bb6 0x201c0e3851311de)) (q (w 0x93c70f8801016a 0x744048371100a 0x2d609e87f50fe2 0x37ac0a58a951c45) (w 0xb84186830f063a 0xedc14386a9144a 0x295c3b8833d0e76 0x167c5fb81230c9a))) (q (q (w 0x1ecc2748e1f0fde 0x20142898119049e 0x178c40387f506e2 0x1fc400e8809016a) (w 0x20240d281c7827a 0x69609e87f1003a 0xe1402184c717d9 0x1740b083270f26)) (q (w 0x1fcc0e381a50ee2 0x1ecc1b8880509d2 0x201c08c87f5049e 0x7440480b50bc6) (w 0xe4400813d0fe2 0x36d45658710816b 0x201405a835b18e6 0x255c00e8226827b)))))))) (q (q (q (q (q (q (w 0xf8a0d2c8070bc6 0x8b43f841c7811a 0x8b62fe85eb0403 0x9d60e281190401) (w 0x8060e283090401 0x4f62cc813d0071 0x201410085131012 0x2d447781a5045a)) (q (w 0x1fc41ac84fc8403 0x164c11682010bde 0x2d41ad828711de 0x387c16c42019002) (w 0x5841f782b50f66 0x144c27685a90626 0xb660d2822d100a 0x8b440285130279))) (q (q (w 0xb643f885ef1012 0x20040d282010ee2 0x2d0209ec275016a 0xdcc36b41a5803a) (w 0x20e04184d8845b 0x79a13ac389075e 0x2d41ad83570982 0x8e611c804283cf)) (q (w 0x11ea0f3c1e70ee1 0x10840f342d99a2a 0x2d605a82010ee2 0x20220f3c4490b55) (w 0x4f609e80b5034a 0x5e20d2c3c90085 0x9cc3ba4201919e 0x6541c888d4864f)))) (q (q (q (w 0x305408884c9152e 0x250c01c809104d6 0x1bd439d865d04f6 0x13bc2cf85ab0e6a) (w 0x24343cb81570a26 0x1dd4412875503a2 0x10f42a683ef04e6 0x20cc5bb88390116)) (q (w 0x1a74082434596ee 0x25b415d4105856e 0xe341a287b70522 0x2ddc1398775020a) (w 0x144c3ee823c8577 0x56c3c5859f0f0a 0x7844ca87890ed6 0x4141c685eb056a))) (q (q (w 0x3bc08641e18576 0x305432e8019033a 0x193401c873b0246 0x2443e3815b0b3e) (w 0x92c0e8843d1286 0x1d343dc8105071a 0x17ac3e5878f0f9a 0x1db200cc2bb03c2)) (q (w 0xb3c12e819d8016 0x660f082bb0032 0x144c15388eb0ed5 0x23ac3c241e1843a) (w 0x23ac3c541e183c2 0x23ac3c441e183c2 0x6415d85eb03c2 0x10f45fd41e196d6))))) (q (q (q (q (w 0x251c30484a2847b 0x53408680f301de 0x2f0c4a180390122 0x1d9c10e88ad09de) (w 0x19cc3508657109a 0x247c35286c70d46 0x8f40b0843d0f5a 0x9ec492890081df)) (q (w 0x167c2d7873b0d52 0x2dac0f080ef1ac6 0x17ac082838d0032 0x6615d801d087a) (w 0x7413d8b790171 0x1de03b803881df 0x2502082c2971499 0x2e0c5b741e181b6))) (q (q (w 0x167c5c483ce847b 0xe5401842bb886e 0xc60e981d5000e 0x1cd44e68cf3079d) (w 0x96434886170d0a 0x6c0018009000e 0x91437f83ce8007 0x1e21b88cd0b3e)) (q (w 0x19ec1bb84911399 0x1c179400988ce 0xc840a9801b19e6 0x7417940078632) (w 0x62c18c8691119a 0x83c19081530036 0x7400341d3895e 0x1b8412886170e6a)))) (q (q (q (w 0x1a1433d80030012 0x62c0e9846708ae 0x54c25783190156 0xe00d820f0642) (w 0x1a140d98a2d0061 0x27ba004c18b0c32 0x1cdc34882510966 0x62c0fb81f30012)) (q (w 0x2fac25783190156 0x1a004c20f0642 0xc4668df111fe 0x12bc0c5820f0012) (w 0x6c400f82f28007 0x1a5450c818b0006 0x54c25783190cee 0x1e10786a90642))) (q (q (w 0x10a004c05d0f09 0x302c46640198032 0xc628d8c0c8037 0x22bc0d8c01d1065) (w 0x22e400e808a83a7 0xd6607c888c868b 0x1222130c2b904c1 0xefc1e18483090e)) (q (w 0xffa15cc4e90a7a 0x734215437388e2 0x43432a81fd039b 0x19f422180f30b4e) (w 0x135202bc05708f6 0x8ac25b853706ba 0x11dc02186fd0dd6 0xff407583a1072e)))))) (q (q (q (q (w 0x4f41f584370326 0x126c4a7847d084a 0xd5c3c08405093a 0x1e143b6841509be) (w 0x5443bc858d0072 0x1d243bb83710bd6 0x3ae00e878d0b52 0x307c10e82850ed9)) (q (w 0x144c52a41518a26 0xd76278821d077e 0x1db41ae80eb0f11 0x3ae227815b0212) (w 0x10a0b1c60702c5 0x15942ec435d870a 0x14a41c1838904e2 0x14a41c183890796))) (q (q (w 0xdde17d82710782 0x1e3400e8b3f0ee9 0x2cfa138c27106ee 0x23440f4437782da) (w 0xc2c1c6416b82d6 0x1e04034878502d6 0x1e3413887890822 0xddc3ba801d02da)) (q (w 0x5ac21c877082d7 0xe34156876a82d7 0x1a543b88907008a 0x6d40c786f904f6) (w 0x1e1427d85170eda 0x1de401c858d18ae 0x1e34138878902d6 0xddc3ba801d02da)))) (q (q (w 0x63c680877082d7 0x137c144894f0eda 0x5b40b5877f0b1a 0x1e140b68591050a) (w 0xe0c1c4808282d7 0x10c17d85bb0a5e 0x1dd400e878d02d6 0x152041c16d06ee)) (w 0x743ba4055829e 0xdcc1c1416b8f1a 0x2719b9e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1153043565162791008),(1,792319407653467446512659537929),(2,9445602263284059578521),(3,8782595357053584033469011673325609),(4,83569595293761),(5,140192094945305),(6,147019264522477417823751486172859942117404),(8,9445872493004858826836),(10,309517654655852345187541221396),(11,7221300421399992395799761864916998),(12,636378258511840319685436121132),(13,563000534916046884),(14,1040449),(20,9335038906725496488088),(21,119861063262405),(23,101163526258752),(24,37783433377447045146976292),(25,120960910532809),(28,102),(30,119697676230352541602906178),(32,129662496644457852039274513),(33,1409068),(34,1387155418031357981),(35,1387155418031431685),(38,562995037357907988),(40,562166743273858388715174512609646518255620),(42,435612606985325750195599801331971679977478),(43,79327478062417243668854350739719159961110295118741510),(46,5704785945),(48,119997251088368065889640454),(49,106115020071065),(50,11678236816),(52,1153061706769350752),(53,95667780509840),(54,16980517065),(55,1080956273908129837),(56,1080981569655406677),(57,119989614136321549866778630),(58,314473646385435442063948152894),(59,628931877269358629105959739451),(60,4686036006804832821293),(61,7121204406558403289116),(62,1148512467341869081),(63,1044936280230928542),(64,76776087272057784441937961),(65,139098422247448),(66,7708078258234935679733828633731078),(67,9372085520008555503742),(68,954846690396504137),(69,12885819456),(71,124824616366432827151122451),(77,1153061709319463085),(84,9408843900715499438104),(85,1441205211434975261),(90,17114234932),(92,1144024264971395097),(93,104464947290198),(96,8855405546411880947824),(97,138551284424828),(98,1144013822496850045),(102,1711436585461309485),(103,117660496150680),(105,139103053717532),(106,1144053409747542142),(109,12953395353),(110,9335119974268372779052),(111,120960574726301),(113,1153060607123234874),(116,7121298999746992873632),(117,35394103208958353197992839038944649240),(119,9372031456466960916505),(122,2555838656235978549494469877899289),(124,1974465),(125,1703910595355922362887173583192068),(126,1144053408405364862),(128,3984960646211776692265),(129,285881051003123926041949506917731568743683780908490758),(130,7121204404358306504728),(131,56826376431345803499569292),(133,309515538777264968922904731673),(138,4169428086949274886189),(139,500914421684394363039394277599433283846150),(140,17249067104),(141,563012082606710825),(143,13208400238713586049071),(145,4612194981816908152891),(147,96725650673923516201844767),(148,9371513511724561375273),(149,2341928568337607267378997567676395118270739626008978374662),(151,115464000900497403604779039),(155,252565158260658879605351178244),(156,1148557006153941176),(157,8855392024066247000113),(158,1474612),(159,11364329358777037848629),(160,11342651478),(161,98966248267805),(166,85837127659277656353087508),(167,1441187618846138397),(168,3752622148230603066065775151546392),(172,122608298713244),(174,1153061705091604636),(175,140202162479257),(177,240180317295671328020063371268),(178,1080956826818355225),(181,139650862874648),(182,17249050720),(183,95668317397088),(186,1441187617638162449),(188,13134545706773861965860),(189,106113677893728),(190,8458527407222744291660544193363974),(191,1139540462392541280),(192,563000534916046868),(193,14056927950304977428516),(194,13134644785964858581033),(195,1157564206682734645),(196,1711437685778686053),(198,89464347790447414392070149),(200,10920981453922304860198),(203,131957301927981),(206,1148510274157289512),(207,1080980467190964308),(209,1697280620208863707142),(210,140750441652268),(212,64984448840298071581319269),(213,2535581007550171815224143430058004),(216,12885942372),(218,13134568225872583958569),(219,9371761233346251702337),(221,34155954888288459867660308),(222,115464000900497403604779055),(223,3984960646212179370025),(224,139650124816510),(225,92919000997973),(226,17248559200),(227,14647120165776485146651),(228,4686036006804832755753),(229,37783101282031964330000416),(230,6369414464686187073494611195691034),(233,17047224420),(236,1139542660073611436),(238,118209849401494),(239,139652205051969),(240,117660697690281),(241,4612172464368526991396),(243,14020088513050138386517),(244,1387164214527172653),(245,13208400238713585934383),(247,842256696155013144),(250,17114292405),(253,55616195890805607766392856),(254,3383611),(255,9924726655810712150020),(256,15680196388945780088868),(258,84120961941568),(261,2292174755704602402217194485432326),(264,90673421170501635002310673),(266,107603769972654319160246375),(269,37783101264017565820493849),(273,158471136067117589551607054342),(274,33249445000048515221987369),(275,9482770437469616513097),(276,72542670417288912957702172),(277,77380144857966262831390878),(278,309516143387771246825305350152),(279,37783433332437439970910249),(282,131953811857520),(283,141304359002208),(284,132504104607788),(285,29017319088586640263872516),(286,314473646569925400798710874162),(287,11363649259700249575429),(288,14020088508101597437981),(289,1139521217985978421),(292,139102919499972),(295,1148528417239998516),(299,13490266265),(302,117110606307481),(304,6789217052025824952348),(306,139100368904340),(312,9445881522748665987285),(313,105565264224320),(314,1153061707037974624),(315,563007134804385837),(319,118210453528729),(321,279807698175922038052412039204),(324,139103053717600),(325,117110941851801),(327,5152284225572114146999965187842101),(330,7084364962158684577836),(334,139101174472748),(335,1157486682724540480),(336,1153060608667197536),(339,4612172460517820334109),(341,38387564200851425169113133),(342,1153061709319463069),(344,17248952416),(346,140199074471961),(348,59485528969582654300809245979098554374),(349,4605621133465631114928902734380112524534218758),(357,7822248242503488380956),(363,262470492258837264976979705860),(364,63140865351075051992524335525820235782),(366,4103509998749566693003803014244539974839156742),(367,117111142981728),(370,1441205211435065375),(371,14056981990751726837801),(372,762647535842285814455130685465),(373,881503981245039526144649830436),(374,121510330343520),(376,34897455101275552323147618288940118525485949198342),(377,38083487868848175575072774),(379,106115691405456),(380,12147990681),(382,12953575568),(383,279805582445030211018172047405),(384,1482815),(387,4538385488073688784932),(388,17114013792),(394,1860056470595788853),(399,12148088980),(401,9445818455309573267552),(402,1143983581094813736),(403,105565263495192),(409,1153060608666984492),(410,9445872479256936554597),(411,983017482207241834319828893702),(413,3911101602428839051268),(418,139654084427888),(420,11953868503918762827780),(421,141302211256416),(422,11806425167262682259485),(423,109964384665773),(426,179226167279687),(427,1638599),(428,116561185472596),(430,12550643756),(431,139102516740192),(433,38388006967746290587754541),(435,1581152),(436,12953518176),(438,140202699579488),(440,17114734793),(442,9482765985551331041398),(444,1603340847951945795),(445,1824016129241743426),(446,6247232241761881723086555094056966),(448,13490462889),(449,1786060),(454,1523770),(460,13134590743870720811049),(461,106115422920873),(462,140202699120736),(463,13423386765),(465,1153027620231151792),(466,140200283381917),(467,7584161893),(468,963875879078330393),(469,132505178087520),(470,115457101795693092269727831),(471,121510733455456),(472,1441214009675620369),(473,1711436584387780667),(474,120960574529689),(476,309521885785522502704942096409),(478,2292169807268880593187878209880089),(482,139103053766752),(483,17114734773),(486,140199545086105),(487,63140865363456567636623088149843804166),(488,14093884494345543311407),(489,1004422578033639521),(490,1144036915529629793),(492,8154442781860312612961),(493,106115221594269),(500,96721998497868477521854496),(502,111225787599528249327460393),(503,9482770506746634436705),(509,1711436584656273453),(512,38388006895661207014055961),(513,140202699350172),(516,1148557009375158429),(518,1139532208202743836),(529,435577547887050109217807182445045920972806),(530,990909028090740888),(531,37783101282013821582852137),(535,983017480915911201266231091206),(536,64987179224161949066707097),(537,128150638308093626264731674),(539,974901),(540,16980025440),(543,9335043396031002910838),(546,7121289990348714803344),(547,106113140965520),(549,139102986444988),(553,17181450421),(555,1783450743219552262),(556,16980123801),(557,14832803936),(558,1783483732595408962),(561,37783101295542764218720297),(562,1751925545827958790),(563,1765436344710070278),(564,1841997538375368710),(565,1837526928123854914),(566,1769972933713297474),(567,1806001730732261442),(572,1860087809697595505),(573,262470491963644309505084358662),(575,14093884494345342296155),(578,240189082819596848264240037894),(581,106115490078864),(583,26296571754015242508697604),(585,119697676230361337964535874),(586,69288544883577094875457609900105080838),(587,980545228758551464768329465862),(588,487303126885849981736859885184426168074244),(591,2804112281281264459785),(592,32039854976030797620887556),(594,85837127659278206108901395),(595,4612235513113438691369),(597,943348697831747054072993980513),(598,1135008271435792470),(599,1441205211434917905),(600,1153054005959131160),(604,9371905325442636972105),(605,9445872492998885212188),(606,115154870340789435311628385),(607,7121298999746992775321),(608,140202162569312),(609,38085258778803846898647046),(610,572019281861386281),(616,1783494180170465346),(617,1153060607123488796),(621,1711436585126076445),(622,1441253042338406429),(625,4686036006804967432230),(627,114857251103383390482341972),(634,1328587180855132166),(635,911158025127214137756913229917),(636,1387210943368560660),(642,119989614136314952797011974),(645,38387564191842028233334829),(647,13577375657532561563721),(652,2292179711696147517866733505642521),(656,60452489573185614581768242),(658,161632437469223),(691,1391648022005620768),(694,309521885859327508243240263716),(707,14362779800),(708,1157541660923494484),(721,1080965075907248214),(729,37782658519623655907237908),(745,169882936098924),(751,15237839337042702377063),(770,3300651862799550348130901652447504217611141126),(772,1787965337157812228),(773,3166831054731380136533392319818619277612728324),(778,1878060425221546020),(779,3449141),(780,3481897),(781,3514653),(783,1860053724232826930),(787,3219725),(794,129660319644891343849947155),(796,14757800630218742456338),(797,1441187618846269481),(799,1715938536156971058),(806,1711436586065731685),(811,3416349),(812,156683964022804),(813,1135017065582436377),(814,3547421),(817,756690502862282780),(818,55615273738284695477387367),(819,141295700672576),(823,549484238475796516),(825,3449129),(826,141295700901984),(827,3547433),(828,3186987),(832,3416365),(833,309516445619203623138613297164),(834,3481901),(835,3547437),(838,141300197212256),(839,169330495365139),(842,3547445),(852,3547457),(856,3252549),(863,2292174757820739162940198795452420),(866,64986884103286065670234272),(867,3481969),(869,1153060607123620028),(879,1080956277935153192),(886,3514721),(889,38387564200851426981093421),(890,3449189),(896,869297544030847129),(898,102815948415129),(899,97318390276254),(902,140199075192976),(912,50776581704429685593735172),(913,85838345315541998721253396),(916,111225344823623436009480237),(918,1080965622911205428),(920,3416445),(991,1139540462862295213),(1020,279807698323495990643430916169),(1030,38387564223370526038818852),(1045,1646761),(1055,13134590746619499847716),(1079,4685981958111746170921),(1085,1581114),(1119,918838790206218397),(1120,3416373),(1121,208915598770235),(1124,13134590744420476952653),(1126,169328750534692),(1127,3481957),(1129,1391671665465532452),(1134,12147957908),(1135,3383655),(1136,2941285),(1139,828759099802067089),(1141,14295670937),(1143,2097305),(1150,169328750534676),(1152,1441205211435089945),(1154,1387164214124494889),(1155,1387164214527172649),(1157,1387137825644060713),(1158,117110136479901),(1159,17180688408),(1160,140754468683973),(1163,16019595419596077100335112),(1167,11806425149668885504025),(1169,1134990677303369813),(1172,3383679),(1183,14295400517),(1184,14362804376),(1185,1482900),(1191,2097333),(1193,2072769),(1194,1157541660923265108),(1202,106115221594285),(1204,85838345315523856779345932),(1205,1134990127547465752),(1206,13490389161),(1207,110513066680473),(1208,139101174431925),(1210,3416421),(1217,1391669466240679972),(1220,16980123832),(1223,208915598639163),(1226,117110136447129),(1228,2398315446753187594260),(1231,13490364585),(1240,17114833128),(1244,1612353544764841991),(1246,13356171433),(1250,12617949353),(1253,17181843657),(1255,1153060607593242781),(1260,140204712886460),(1261,120409141239965),(1262,1144031961552789577),(1265,90673421260580225223573545),(1266,111225861386506744800010320),(1267,139101174407337),(1269,4612235514213554298921),(1271,208915598639155),(1272,4686036006804832722980),(1279,208915733127276),(1280,111225344855152483302383633),(1281,881506403118082487465038725156),(1285,1153060607593291957),(1289,4686036006804832821289),(1290,13208440776058035019846),(1291,14429913241),(1292,1387141124380270633),(1294,119859250946199),(1296,17181450393),(1298,1556633),(1303,14430027929),(1305,1441187619047448601),(1309,31434469602905265302405128),(1311,11843318661459831234596),(1313,16980123829),(1316,17181253785),(1317,108203214782563847118708809),(1319,106114751766686),(1322,37783101313563760603562032),(1324,9371995421074818834541),(1327,16174743721),(1329,140203706269883),(1332,1715930838636208164),(1335,108203214796076295335501894),(1336,107598382910851808959569961),(1339,89464680070535919931039752),(1344,1711436584387567645),(1347,1387141124380196884),(1349,17114341560),(1350,111225344855152483302449200),(1351,131949784834093),(1355,17114325136),(1357,92362533871653),(1360,121510733471942),(1363,208915733127260),(1369,1080962877890625573),(1371,756688303839027224),(1374,12752068761),(1379,4686036006804967432240),(1380,34156213151735780800331821),(1381,124829523547186387865100389),(1382,11806425167262682259481),(1386,12550865071),(1396,7010591496113241112604),(1397,1724948484660797541),(1398,16980353237),(1401,2292174757820739162940200003551238),(1402,1900725),(1406,141304223744064),(1407,89464679944432381115793433),(1408,12483289211),(1412,14093884496544566927422),(1416,140747689328664),(1420,1540277),(1421,14093884491596093177915),(1428,102816485286045),(1433,2398315445104255696916),(1439,2097345),(1443,13134568225872584024105),(1448,2398342471100536193044),(1451,1153027620096811168),(1453,119860459208768),(1461,14295670941),(1462,13134590746069945851940),(1463,14093884496544566927454),(1467,12953493677),(1468,16174883000),(1476,1860053724232704050),(1480,14094172729670101770343),(1482,106115490029716),(1484,1441205211435089949),(1489,107599010140683813456879657),(1492,11363951037709325606936),(1493,7858875984734298349589),(1496,1441214007528112169),(1500,17114341557),(1505,89464348029139843910148101),(1516,1441187617638129681),(1520,13134550210373489074181),(1525,1441205211434975257),(1526,11806353092075116109849),(1531,309519165702428369790238531609),(1532,13208400242012188368963),(1534,13134590746619499946025),(1544,37783433377478385121165392),(1545,14093884496544365551703),(1546,4612235519711247114276),(1548,37783433377478385121165360),(1551,4612172457769041264672),(1552,25390246441303524050518020),(1555,120960574914760),(1558,1607831799772512281),(1559,102816686710957),(1564,2097321),(1569,176480005865580),(1572,96720854660121570302099465),(1574,9887797121270665052173),(1575,37783433377473435439538224),(1576,14295826580),(1578,89464679944441726964629529),(1579,17114833080),(1582,17181352089),(1584,1144042406913048616),(1588,1387137825308483604),(1593,111225861386506744732852297),(1595,238056615977008),(1598,111225344864159682825420845),(1600,111225344864155832655814697),(1603,139102919499924),(1606,13208765037980454551655),(1611,14295793757),(1617,15570739353),(1623,208915598811243),(1627,89464680070535919931039782),(1630,208915598680155),(1636,17181843625),(1641,9298028311789867204636),(1657,208915598762029),(1658,15385147564608570368041),(1661,139102919499976),(1664,8117526716334215700516),(1674,208915598762085),(1675,11363649242107258019859),(1676,15385147566806989709348),(1677,1711437685778554909),(1679,1896074823731028004),(1682,8191309240709761646676),(1688,1157541659983642688),(1689,141294761148480),(1690,141300197212272),(1691,13208440776058035019814),(1693,13134590746619634556964),(1694,13134644792563942072356),(1695,1950091077801508884),(1698,1157541660788949056),(1699,1157542759495286848),(1701,141294761181248),(1704,141295566585920),(1705,4686036006804967432228),(1713,1157557054086283376),(1714,5756068766866727477272),(1716,17114292408),(1719,954862637341638700),(1724,2576168112700828883344689084383282),(1726,1581243),(1729,963874786211225752),(1730,196271215050844),(1731,7858979576871845167205),(1736,140754603065531),(1738,1507487),(1743,108203214751036998446268454),(1747,13134590743870720876589),(1750,12953542825),(1757,1139531664621289536),(1758,14294753301),(1762,139650392899624),(1763,17114341529),(1767,1153060608667246805),(1774,1711436585461620813),(1775,1711436584656314445),(1776,11611119674),(1777,21103786607843360405955800021114101766),(1780,1878069770264682516),(1787,140754468577468),(1789,2398315446753187569689),(1790,117111747322013),(1793,16107503721),(1794,954868680628895769),(1797,1139531665762648237),(1798,12987503176741796053024),(1806,1153060607123366045),(1812,1556649),(1836,117654455656473),(1838,17114734745),(1847,1139532216055365696),(1852,1441187617906696224),(1858,9445877019145481199742),(1870,828757450534666376),(1875,13134644787066249257001),(1876,15385147560757058314260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe217dce9d0085 0x84c63e43738202 0x744c4877486ef 0x315c3c64385850a) (w 0x10a1c2c385050a 0x2ac3b542d185a2 0x185c2de86a305aa 0x1dcc0df89070a0e)) (q (w 0x20c13d87710136 0x1e241c2876d043a 0xa043ba801d0f1a 0x36441c6409b8b22) (w 0x145c14181bf0a6e 0x1e1455b809b0086 0x1dc41c2876d09d2 0x743c6878904f6))) (q (q (w 0x26e2c882810eea 0x2bb43bf83410961 0x1a442dd88cf099e 0x1dcc0df89070a0e) (w 0x2adc3b684e50136 0x1de21c4c785070a 0x1144e586910402 0x1e34156876b0efe)) (q (w 0xd4c0544045803a 0x141c29482250706 0xdc457687790b76 0x36442ee8537008a) (w 0x1db455b83890616 0x743c6809b070a 0x1dd2022cb110f0a 0x5aa022c04512a6)))) (q (q (q (w 0x3204dc5e30bee 0x11401c40a98a2e 0x11f470640458136 0x14dc28385d90b76) (w 0x1b1c3768c81151a 0x56c1a686a50d4e 0x26e1df84f3043a 0x5ae5058df707b1)) (q (w 0x1fea042c7310109 0x14e45794201929e 0x76e0ed8042855b 0x13e21c2c40f1131) (w 0x1cec44c869504fe 0x354469a8d1b081e 0xd9c0538193167e 0x22ac41b80db0f96))) (q (q (w 0xe2606d878884ff 0x30611a896d0181 0xd64060823503c1 0x22da060c38902ca) (w 0x3041a2823518ae 0xd5c517807082cb 0x20dc15a878912da 0x1c60608345046a)) (q (w 0x25b40388c511119 0x16cc02141e1846a 0x35a406c838d1d3a 0x113c048826f1b2a) (w 0x20140f080af0f56 0x292408c88ab11d6 0x1e2411a8071111a 0x30441b8345056a))))) (q (q (q (q (w 0x3784021407182ca 0x5961b680008183 0x10a0f0ca8f13fd 0x2ddc0214235985e) (w 0xe4e5dc88368713 0xe4a1cac3670689 0x2234184878900ba 0x285c1c24393872a)) (q (w 0x20dc02e87890526 0xe565dc888d0726 0x16ac173c2e70071 0x112403887cb151e) (w 0x10a1cbc8ab0b32 0xa341cb83a192ca 0xe4c1ca88b9068a 0x10a1c9c88d116e))) (q (q (w 0xb3c02142c38586 0xaf615e8042859f 0x10a164c2c90085 0xadc02142338466) (w 0xafe15f8042856f 0xb6a1cac52b0085 0x79402142db83a2 0xe5e297804283cb)) (q (w 0x10a029c0530085 0xb5402142318462 0x13e027804285ab 0x10a1e0c7010085) (w 0x293c02143c98e0a 0xf6636280428797 0x10a1f1cb570085 0x387402143eb921a)))) (q (q (q (w 0xffe3df804287fb 0x1f21a7c34f0085 0x44021407d83a2 0x1fe03f80428023) (w 0x10a208c43f0085 0x74409d442b8e0e 0x21e04380428277 0x10a002c0050085)) (q (w 0x8ac02144359c16 0x8560e882148087 0xd120e8c1d103b1 0x76645b85c51486) (w 0x8ae0ec8d6318b9 0x20dc39682c70271 0x22e4115878900ba 0x4e645b824b03b2))) (q (q (w 0x20b206fc2ed01bd 0x6a44a041d983be 0x7141a2803903a6 0x20e413d85990562) (w 0x7140b6883b04e6 0xf940db81de8353 0x5b400e88bb018a 0x19340e9422b8352)) (q (w 0x1ebc48f86a10e62 0x224405880df0f1a 0x3143e7859f0456 0x250c0d4801d1176) (w 0xac40e2834502da 0x31411a838c818b 0x20ca062c94f04f6 0x4644a740098012)))))) (q (q (q (q (q (w 0x72a062c0c501bf 0x2c42c341a9843a 0x3142f1801907ee 0x10141b283568163) (w 0x9ec1358af50baa 0x178c00c80b107e6 0x1e2a00cc94f018a 0xb4458c40b19aca)) (q (w 0x2fdc07783448397 0x740e087cf0626 0xe340db878d115e 0x72c45d8b19056e) (w 0x31400e80190382 0x13241c880fa8033 0x197437a8111021a 0x305439d8735032a))) (q (q (w 0xe441985130c9a 0x1d5404583e506b6 0x312077c0910b3e 0x2c6416183270842) (w 0x3bc3db40fb8032 0xe342c984df09f6 0x113c1938157056e 0x20e406282cf0f2e)) (q (w 0x3ec413825b05a2 0x250c00c8b190586 0x3be0ad81508033 0x222207dca3f1599) (w 0x17dc43040098012 0x740db410d904e 0x5460ad860a8223 0xc7430582e115d1)))) (q (q (q (w 0x197435480ad096a 0x137c50084490e76 0x250c048840f0b26 0x193439b86c70a26) (w 0x48c1a380c50b3e 0xfa20cac235071a 0x6543a5875d02b6 0x1cec35480ad14aa)) (q (w 0x137c464851306f2 0x314224840f0b26 0x193439a89430dea 0x65611a838d0b3e) (w 0x8743a681510f1d 0xe40918347032a 0x137c1bc88c91402 0x24406284490b26))) (q (q (w 0x19742898943015a 0x1b1c39a86f50e76 0xe342cf864d0e6e 0xab401c4151846a) (w 0x3cc52a855b05c6 0x874277831d025a 0x1f040ad844f0e46 0x5443ad88410f42)) (q (w 0x1cdc354865d0d8e 0x314289864d0e76 0x250c05680910032 0x54611a838d0b3e) (w 0x1cec44a86a907d1 0xecc207821d02b6 0x54444487c70f4e 0x2b40628235071a))))) (q (q (q (q (w 0x17ac1c980191286 0x641c483270222 0x103c256415181a2 0x640628151111e) (w 0x178c088832682a3 0x54606881510bee 0x70438682330799 0x5441c48327003a)) (q (w 0x3814193415181a2 0x2da0cac019018a 0x250c00c805d1ade 0x1dfc14a80b6836f) (w 0x642f78195036e 0xc9a05bc1511286 0x6405b81df0712 0x10740ec419582a2))) (q (q (w 0x54405b81950742 0x253c13d8019018a 0x24a45c8832e8033 0x34ec40686f10406) (w 0x31603887ca816f 0x2ee3a480bb0e99 0x16420a8c5eb167d 0x33243b641958bd6)) (q (w 0x22c00582870bd6 0x6de0ca854d02a2 0x17741ce8069019d 0x21520e5ce5d0bd6) (w 0x292a0ecc77900ba 0x175c692822b89d6 0x1dfc07a80430a6e 0x10dc2e281d902f2)))) (q (q (q (w 0x6fc283819306ae 0x1a44467868b11be 0xc8c1c14233920e 0x141c02185d704ea) (w 0x2a5c1d58233037e 0x99c187830b071a 0x397401c81cb032a 0x22c1e380b5036e)) (q (w 0x10e2f5854d02a2 0x3d4041851f0f15 0x22c2e281bf0086 0xc2c1c680b50a9a) (w 0x6dc72e80390396 0x2862021c3c702a2 0x83c0dc86711182 0x130472c40f58316))) (q (q (w 0xd5c021878510b6 0x223a021c3711cba 0x3aa20cac78b00ba 0x108c46641b7813a) (w 0x1cec04c86a90d2a 0x26622483b30302 0x1484275802d01e9 0xdc41228507072a)) (q (w 0x15340a8808b0072 0x1140ce80b504e2 0x33242a681510116 0x3d62f5894f0bd6) (w 0x11407a842103b1 0x10c2a681510116 0xc2c0ae40f586e2 0x3d41c684090bd6))))))) (q (q (q (q (q (q (w 0x1e1407581ee81eb 0x2d41d280b081d7 0x234c39a890b0b6a 0x27ac28f86f50afa) (w 0x1e140758ea7031e 0x1de43b684eb0f16 0x10c2a681510116 0xe466480f506e2)) (q (w 0x182401e40b18bd6 0x1d84423844d01d7 0x242c7538cf313de 0x25446089750e62) (w 0x2fb459986a10142 0x2d432d81610016 0x5741ae815882bb 0xe42ee80b103ea))) (q (q (w 0x54404585eb0616 0x3d41b880430a9a 0x2f641e7831a8163 0x125430b86a10e6a) (w 0x14840c989070a1a 0x9143ab883d10b6 0x241a0aec59f02c2 0x5720e5c1931306)) (q (w 0x332401c819d0842 0x22c1b880b1071a 0x17ac021854d02a2 0x2d402183710cb6) (w 0xc0dc415d81ea 0x1a4430b86190d46 0xe0c5820f04a2 0x8ac30f81c70545)))) (q (q (q (w 0x110423584ff0a02 0x230c22b8469089a 0xb9431d84af131e 0x7f446f86a30e6a) (w 0x91421b868b0c2e 0x1ddc3c58ba90b3e 0x6740ae87490ef2 0xf941b88043016a)) (q (w 0x15340a8808b01ea 0x332401c80b1071a 0xb6c12f415d8bd6 0x57400c827b16d6) (w 0x2c605880f502a2 0xdc40ec841b0085 0x15340a8808b0162 0x22c05881d90112))) (q (q (w 0xdc4021854d02a2 0x11ea021c5eb11de 0x12bc31d85af0852 0x7f43518735024e) (w 0x19bc34586170a1a 0x64c48381bf071e 0x4f42cf81cb048a 0x13943b4884f1176)) (q (w 0x22c0e9801d0222 0x153447785fd0be6 0x218a044c1a70086 0x10c5bc8a1713ba) (w 0x22443d40b1850e 0x1534058801d0116 0x1f3c1438a5e8113 0x10c2a6808b003a))))) (q (q (q (q (w 0x22601c80f90112 0x23ba058c1f313c5 0x1642044c0890562 0x377c26840f58562) (w 0x108407a41518926 0x743c68b7910c6 0x22a07ac0890086 0x3d62a680f501f2)) (q (w 0x5760cc89710279 0x1e3400e82810115 0x3d404480430a9a 0x218c016822c837f) (w 0x74c00e87cf1396 0x10c2a682810116 0x71e0df82b101ea 0x71c0e5c2b11991))) (q (q (w 0x272c43141c78072 0x22c00e81df0972 0x10c2a681c701f2 0x245a0e3c2b10112) (w 0xbb43d78155013a 0x2f62058d01017a 0xb405e84191139 0x13940c9835710c6)) (q (w 0x1f3c45780391396 0x1534045801d03be 0x6fc15880890086 0x71c00c813d0396) (w 0xcdc0a840bd81f2 0x230468b88c10e62 0x1cd468a83ce82a3 0x71e15e88be837f)))) (q (q (q (w 0xe344838617037d 0x10844318dfd038e 0x4f44808bd905c2 0x1da43508bed0032) (w 0x7445d878d109e 0x1da40a841bf83be 0x42a0a8c8bb109e 0x4f400c80b3127e)) (q (w 0x22ec3c681bf02a2 0x3d46e281df003a 0x10c00e80d50112 0x2f42a680f90116) (w 0x54607c804303a6 0x19620dfc27b01e9 0x4b406b8723035e 0x7b417981318262))) (q (q (w 0x6040ba8a330642 0x6dc22786a10c8e 0x5843b4806d1176 0x1e3409e809d017a) (w 0x22c00e81510f5e 0x3e40df80430a9a 0x2243c680b90112 0x3e4045801d017a)) (q (w 0x746e280430a9a 0x10c07a80f90116 0x230c43d40438a9a 0x144c0c1864c80db) (w 0x1ec6d687948113 0x164203dc0430f56 0x743d780b98232 0xb2c05ec07b0f2e)))))) (q (q (q (q (q (w 0x80c64b8a5481eb 0x1eb428984e1079a 0x3e63cd833d077e 0x2a34101834f192d) (w 0x1bd439a87150b6a 0x138417f80f90992 0x1dac62b87ad0a26 0x1e6c3d387af056a)) (q (w 0x1e5c00e80f512da 0x2f402187ab00f6 0x2f44ca80b4817b 0x1ebc15a876b01ea) (w 0xe403d8797003a 0xad400e87ae80f7 0xa6c14b876b0f2e 0xa043cb407b80f6))) (q (q (w 0x3ea05ac7af003a 0x1eb205ec513031e 0x1e3c02187ab0236 0x23040be40f580f6) (w 0x2b3451d86a1005a 0x13bc0b0805d043a 0x1eac3a5802d8326 0x4f403d878f0086)) (q (w 0x3e63b587a70f2e 0x198c07a840d1a01 0x137c09e807b0f4e 0x9ec07c81190b1a) (w 0x1e5c02e87a1016a 0x2d6143876b0502 0x3e65d184491b09 0x3d63d385a901e9)))) (q (q (q (w 0x298a07dc0b50b21 0x230c29b87950806 0x3ec2f787970506 0x1bd439a886f0f5e) (w 0x13bc0c780391a7a 0x6428d807b0f1e 0x10c3d580f5027a 0x1ebc00e879680f7)) (q (w 0x1ee03d87a681eb 0x1eb42fb85e301e9 0x1ee05a859100f6 0xa8205ac42b11cd) (w 0x16641d640f5846e 0x546483838c81f7 0x22ba0bac1c508a5 0x7043e780391d4e))) (q (q (w 0x90439a86f50032 0x5f600c80431172 0x9742de819702d5 0x5f445d82c715fa) (w 0x42400c80430626 0x5ac031807a82d7 0xf6c03d406382ea 0xb9c120416b851a)) (q (w 0x22e42fb88bb02fb 0x7043e780190086 0x10c0be88b8835f 0x5f452188ba82fb) (w 0x7043e7816b115e 0x5340e7417d8032 0x19e423280930886 0x140c3568c2105ae))))) (q (q (q (q (w 0x754108834903f2 0xbac266819106ee 0x13bc28b87291786 0x1a0432b805d031e) (w 0x1a8c33986a112ea 0x84c05586a50d8e 0x213c3b481d30127 0x1f3c02188b90032)) (q (w 0x5360be883b0382 0x22bc05e82651175 0x77c0a6807b0166 0x7043e7817d1076) (w 0x34402188b90032 0x8ec1c58682829b 0x31540c683ed0c0a 0x2f645d88321123e))) (q (q (w 0x33d435086710e26 0x1da402e84391176 0x640c7814d0426 0x22e40e087cf09de) (w 0x199c229417d8086 0x22bc0a6817d1076 0x18c0888272829b 0x18e0e0814d0f1a)) (q (w 0x1ea088c3eb00f5 0x56c599414d82f6 0x216460808482f7 0x5622a80a70029) (w 0x22e2094c1291175 0x18c40480430236 0x29c00b417d915e 0x1a844cc88c112ea)))) (q (q (q (w 0x89c33a834d02b6 0x64c6fd878d11de 0x18c404876909de 0x22bc02188b9043a) (w 0x6344a9883a831b 0x3a120bec17d1176 0x63641d82cd15fa 0x1cd437a82150071)) (q (w 0x20ec036804300c6 0x22ec02188b90a36 0x64c044406d831a 0x202402188b90113) (w 0x6fe457859f00c6 0x41c25f804f05f9 0x2bc07080c70796 0x41e16481730502))) (q (q (w 0x1b41ae81bf0719 0x5f403d818d1176 0x6361ec8d8280db 0x6fe195832904d5) (w 0x11c0d981f702c5 0x19dc5d883210d1e 0x83c0c586a90d2a 0x11c37c8214808f)) (q (w 0xa1c2c886750072 0x213c3b488af09de 0x16a4031880900da 0x5f403d80d51172) (w 0x208c1608374808f 0x145c00682870b22 0x18c4048437109e 0x35445c806d041e)))))))) (q (q (q (q (q (q (q (w 0x1ec023889108ea 0x22ba023c8af02fa 0x35445c804709de 0x2022023c17d00f6) (w 0x22e206ac0630252 0x11c06a81298086 0x164407e8374808f 0x20416a8437050e)) (q (w 0x1ec03188090252 0x11e457804702fa 0x1846578ddd0079 0x2fac35088c10e62) (w 0x276c043403d843a 0x18c40489071046 0x2b340b6406185aa 0xff403086170d46))) (q (q (w 0x202403d88af0102 0x22e402e889100c6 0x273c41140618086 0xb423a800d02da) (w 0x1da427780810a2e 0x174448807b109e 0x18402188b9043a 0x1b40be80470f1a)) (q (w 0xc2023c0631012 0x22ba018c2450b3e 0xa141b44047808e 0x94a030c0470f9e) (w 0x1b62bf857b0ba6 0x137c4578a591755 0x11c3e782850b26 0x22ec030883b03be)))) (q (q (q (w 0xd74212408181a2 0x208c44e84050696 0x204036804d0832 0x137c52c88af04ee) (w 0x25b42c9886306ae 0x18441d81df0b22 0x18c40488bb01a2 0x18602387cf050a)) (q (w 0x9dc02683c91045 0x22bc289806d09be 0x11c02180c50f9e 0xa142c980631012) (w 0x6aa026c0470f9e 0xcea040c4e10a26 0xcfc46f861f14de 0x230c2cf81230e5e))) (q (q (w 0x21e1a984e10a26 0x39c070803500d5 0x21c630403582de 0x1da40cd824d00fe) (w 0x18c40487cf086e 0x30540cc8043018a 0x17c56a88230b3e 0xe40268091006a)) (q (w 0x1843c68141115e 0x1f3c0218285018a 0x18c40488bb008e 0x1361ae807a806b) (w 0x17e142816d0b21 0xd601a80470f9e 0x502030c16d11dd 0x11c1924063882a))))) (q (q (q (q (w 0x20ac4314035806a 0xd602387cf006a 0x1ea023c2c900f5 0x113c1fa806b815e) (w 0x12ac2d5407f887a 0x144c2cc833d00fe 0x172c27b85aa80ff 0x1bd449487350e2a)) (q (w 0x138403f84c90de2 0x14f42c185990a26 0x2be4de840480ff 0x113c06ac3b500f5) (w 0x3ec01c40fd887a 0x263c07dc72f1252 0x146c07e835d071a 0x3ee07d80348253))) (q (q (w 0x3ec68d812900f5 0x3ec2d54129806a 0x3f409480350b32 0x285c02188951156) (w 0x16a402183ef0532 0xd403f803881f7 0x36f42b6407f81f6 0x4f45598695150e)) (q (w 0x8bc55380190e76 0x31401c8d7d071a 0x36c07e80fb00fe 0x10c1f780350b32) (w 0x284c698407f8b52 0x222401a801d00fe 0xfbc06d807f0f82 0x222207dc5a90086)))) (q (q (q (w 0x6406d87c10392 0x10c1f780fb027a 0x7403f8d310b52 0x2884416407f806a) (w 0x1fe03f88ee81f7 0x3f600e8d3311dd 0x1fc094c1c51441 0x47c09a811682c7)) (q (w 0x13845b78b091b4e 0x10dc3aa80390a7a 0x2ff400e82730fe2 0x237c49486f50d8e) (w 0x62439787350e6e 0x1fc42cc88330a26 0x58c01a801d04e6 0x1fe01a807f01fa))) (q (q (w 0xb1c07ec0db0f99 0x34409e832704ba 0x1fc07e4117803a 0x2ba07ec2991312) (w 0x105441781dd051e 0x90c4de882706be 0x3f441c87b70536 0x1fc01a801d022e)) (q (w 0x3ee6a280fa81fb 0x1fc01a801d01fa 0xd400e80fa81fb 0x254c3aa40fb80fe) (w 0x145425041178ece 0x2a1c5a38b6d014a 0xf741ef869512ea 0x304c11e87470e82)))))) (q (q (q (q (q (w 0x41c2d2824500f6 0x21bc2418d7d071a 0x2cfc50b81c51136 0xd414c8459109a) (w 0x64c21b80fb00fe 0x10c07e81a71c06 0x2a1c04883f8814b 0x1a544ba84cf067a)) (q (w 0x169460987470e82 0x202c7378410820f 0x20bc0b6886f020e 0x20e41438a1711de) (w 0x380c0c98437014a 0x3ec08b8043034e 0xd400e807f01fa 0xd400e82050a7a))) (q (q (w 0x22b2052c03900fe 0x1fc05281d308b2 0x74145832680ff 0x105444d40a581a2) (w 0x29409e40fd90c2 0x1fe01a80fb00fe 0x285a052c41b10b5 0x1fc20788950532)) (q (w 0x1f3207dc1d306ce 0x644b7803910de 0xe429e87f8820f 0x145c0838861077e) (w 0xa4c23c41078032 0x41c2cc81e70e5e 0xc9c0ba80190a2e 0x20e2083c01d01a2)))) (q (q (q (w 0x45e01a801d06ce 0x4f2094c1291071 0x45c03f810700f2 0x4aa03cc0fb006a) (w 0x2c241eb8315091a 0x504270853d16de 0x10dc03f801d0072 0x3ec28980350b32)) (q (w 0x2243db41179252 0x1cbc39b86c7022e 0x4f400e87550312 0x3ec03c8599020e) (w 0xb72044c03500fe 0x540c980390e9a 0x45e26f8513003a 0x45c095c1a500f5))) (q (q (w 0x1cdc363859500fe 0x10dc494812f07a2 0x144c461872f03fa 0xe34122803501f6) (w 0xe3403b81c5000a 0xa1c04481c5000a 0x1fc07d8107027a 0x740948079006a)) (q (w 0xf5c6bc4077806a 0x16941228039095a 0xa64083813d086e 0x3ec03b801d1072) (w 0x20e443d803500fe 0x88a03cc035003a 0x156c243811f0786 0x26e45b78b0913ca))))) (q (q (q (q (w 0x138429e8da71746 0x24a437a86c70072 0x1cbc39a873711be 0x1e42cc851303ce) (w 0x41c09e843700ee 0x3ec03f8035003a 0x1e60c388ee80ef 0x41e00e808987ca)) (q (w 0x145c2fb815d016d 0xa4c00c8327058e 0x740688107027a 0x640e88326816f) (w 0x4f2083c04301a2 0x16941c6810700f2 0x1fc1f28077016e 0x1de07d8035003a))) (q (q (w 0x16f2002c2990009 0x1e62df83c501ba 0x317203bc0770071 0x1fc1f283930bee) (w 0x740218077106e 0x288441b4107806a 0x10c03b8035003a 0x351c218885e822f)) (q (w 0x5cc14c829f0836 0x10c41b827f00f6 0x16402d801d1a66 0x1dc083813d022e) (w 0xe3202cc03500fe 0x2a9c1ae873b1a7e 0x5cc14c80e10122 0x4a600e8043106e)))) (q (q (q (w 0x112409480c90709 0x1ec22c88b71a66 0x10c00e883704fe 0x3241e584448193) (w 0x1ec0b982990592 0x74021883704fe 0x34cc2248059094e 0x116445b8599022e)) (q (w 0x20dc083813d1566 0x3ec03b80c500e2 0xd4021801d00fe 0x1db42f18c5c80b3) (w 0x1edc00e805d006a 0x11242da4077858e 0x3265dc810680ff 0x2ee43e38acb035d))) (q (q (w 0x104c3e185910072 0xe342cf80c90eda 0xa3416282af00f6 0x146c22485b50e5e) (w 0x1dc3e68019018a 0x5642f040c98086 0x56c16d831d05c2 0x16d439d86a90212)) (q (w 0x1bc3e680c50a36 0x7401a80430032 0xbe403d40fb8f6e 0x156c29b80fb020f) (w 0x1bc3b68ca309be 0x1b1c06487b700ba 0x146c22485b50e6e 0x10c06280770f9a))))))) (q (q (q (q (q (q (w 0x37c01a406f8032 0x1eda064c01d00ef 0x1be03780c902ea 0x13d2064ca8b0069) (w 0x14940fb821905de 0x1f1c2718ac706c6 0x10c06280390e9a 0x1f341c68bb9006a)) (q (w 0x37e00c82c7055e 0x7401a82930339 0xb6a07dc0df0f6e 0x1bc3e08b6b1ad2) (w 0x1edc00e80350032 0x1be07d85a901be 0x3ec0378c570f99 0x37c3db801d006a))) (q (q (w 0x2cc03d406f9632 0x37e02180c48167 0xc6207dc5671215 0x1a8434380070162) (w 0x11242da8d190e76 0x1e0c5851b042e 0x3ec190857d1885 0x3ee02187888163)) (q (w 0x27e04f809d0ff5 0x20e208bc3af07ed 0x118403d4129832a 0x576272803882b3) (w 0xc62092c12500f5 0x58e1078cf50d42 0x345425782bb0635 0x1cd4351868b048a)))) (q (q (q (w 0x2a20b7c9070c2e 0x74a054c21d09de 0x274634417d93b2 0x6561b680348313) (w 0x2e220d2c63f0b59 0x6ae21b859f048a 0x6be125809f04b1 0x23a0e0c30b0069)) (q (w 0x308416b824701e2 0x133c28a848f0676 0xe40348b47110a 0xc5c01381f705c2) (w 0x29dc65b8c5516da 0x186446786a31786 0x6bc34586910c2e 0x4403d8155013e))) (q (q (w 0x46c016888f0cea 0x67410e84ef0326 0xad400c813d111a 0x21043ad80d10086) (w 0x1a6444801d006a 0x1cc41c6835d09cd 0x156460887130b3e 0x13b4447819f077e)) (q (w 0x23e4448043111a 0x162408d8abd0f81 0x4f400e8043111a 0x2d204fc77f0032) (w 0xa6c04f870d061e 0x22242c4811b0f82 0x7401a80690efe 0x6409e8043111a))))) (q (q (q (q (w 0x9141a18086813f 0xe40a0838d0246 0x1d6c08d87c11b22 0xd4034877f1112) (w 0x6409e8437003a 0x21e021888d013e 0x26c3e0829b18ad 0x223c008807b0137)) (q (w 0xd4034877f010e 0x27c021888d003a 0x46c52487c0810f 0x27c0438061111e) (w 0x4f4034877f1112 0x21e021888d0032 0x1f0414d808f0171 0x1dfc44485a90236))) (q (q (w 0x223400e803500d2 0x14dc00c813d0086 0x26c0304087810e 0x7401a8043111a) (w 0x223c2c4801100f6 0x1a43bf801d010e 0x742c488ee8023 0x46c12b87c0810f)) (q (w 0x22240088855010e 0x10c44680690efe 0x1c4a008c019027a 0x145c39484ed0c2a) (w 0x1dfc016807c80d3 0x222400e80350eb6 0x1f6021888d0022 0x3420689cf0719)))) (q (q (q (w 0x3154005400d80f6 0x223400e80350efe 0x66401a83090086 0x22246d386f90cee) (w 0x44021888d0072 0x9dc447408f803a 0x223401c84e10022 0x3204dc8890086)) (q (w 0x20ac3bf87c1035e 0x23c42a809b00c2 0x4ec00e884112aa 0x66418984e10a2e) (w 0x22246d386f90d2a 0x44021888d0072 0x3e00786be80c3 0x21c0408cbd0482))) (q (q (w 0x1f456485610a72 0x1cd438a81d700c2 0x369c37c86f50d0e 0xc4c09d88410332) (w 0xe427080110a2e 0x1864448043111a 0x1cd41c683a509cd 0x6d44f586f50b3e)) (q (w 0x2224021888d0a2e 0x4642f187fb0072 0x1841008589006a 0x1f0203ec011003a) (w 0x18401a807d049e 0x2ca41c6407d803a 0x1cc42cf87c109ce 0x1a43898c4f031e)))))) (q (q (q (q (q (w 0x1f442a8729077e 0x8042c485e30232 0x223409d80610ff6 0xc4c44480110086) (w 0x1a82008c01d006a 0x1ea030c34d010a 0x11c421a407d857a 0x21e021884a810b)) (q (w 0x74047c5e30069 0xe0c1cb84710b76 0xd41b9800a8137 0x27e1228507003a) (w 0x27c0be82d50051 0x26c22f824b0626 0xafc4ec4029808a 0x26c22f8029071a))) (q (q (w 0x373a014c01d006a 0x7401a80290bc6 0x17400880d10136 0x64c1f88d008053) (w 0x22b402e801109de 0x10c45b80350016 0xac008409b803a 0xef4430409f80ba)) (q (w 0xcf404d8117013e 0x17400884ef0326 0xd400588ad005a 0x7402188b70ece) (w 0x1741fc8010805b 0x2fc07b86348137 0x1ab412383e108ca 0x14541a48c2105ae)))) (q (q (q (w 0xe469d81a1099e 0x6e45e18b6d004e 0x18644678cb718aa 0x24412c86930d22) (w 0x64c277802d0136 0x10c45b821d115a 0x2c02e8767109a 0x33a016c01d006a)) (q (w 0x45d8839d05c2 0x58435182ed02ca 0x266430b807b0296 0x87404882591bf6) (w 0xd4005805d0022 0x1ea000c0d1003a 0x1a8c566891f05be 0x27e02e80110c2e))) (q (q (w 0x247c3508c971bd1 0x23f41c6835d00f6 0x2c000818b013e 0x1740088091006a) (w 0x6dc0264001803a 0x2ccc5a886a1071a 0x408c816117d6 0xd4005821d0122)) (q (w 0x116c1f94001803a 0x2a04fc05d0022 0x58400e80350262 0x1a844808beb0c8e) (w 0x2f6410482f3036e 0x6dc3508beb1202 0x2d600e80350016 0x2c599838d009a))))) (q (q (q (q (w 0x2440b0801d006a 0x2fc0b788aa817f 0x1d9400e80350016 0x404f81610086) (w 0x10c3b240018136 0x9d401584fc8137 0x2c0d380430002 0xd401681190b1a)) (q (w 0x602e8011003a 0xae08d809b02dd 0x211c021803d1155 0x7401a800b0ec2) (w 0x2a01ec02d0002 0xb400e80350056 0x30401e800102c2 0x21c04d80ea8057))) (q (q (w 0x148c288851b0e62 0x2c435080a1012a 0x2c1078bed1666 0x584016801d006a) (w 0x26c05a403d8002 0x113c3508181159a 0xac03d809d036e 0x2c0168001007a)) (q (w 0x5ea000c01d006a 0x4014807b013a 0xae00e80350016 0x178c4e788cd0719) (w 0x174008802b08ea 0x39e435088c10316 0xd400080290016 0x32015c161003a)))) (q (q (q (w 0x22ac4d884df1bf6 0xa4107818b010e 0x141c11b80430016 0x174008802b01ea) (w 0x3600e80350002 0x6d453881f1026d 0x6cc62a89e305d6 0x186434288cf1786)) (q (w 0x141c014820f0316 0x444d884df01ea 0x2c015800100ba 0x1ea016c01d006a) (w 0x1a440c4890701c6 0x2c02e8011005a 0xd401582370052 0xfd2016c001003a))) (q (q (w 0xa2463480911222 0x10c07a8029032e 0x411b805d0022 0x7401a800b0056) (w 0x3154019885a807b 0xb401e86910c32 0x65c00582890316 0x17400880f50052)) (q (w 0xac021801d006a 0x20b2000c00d0002 0x10c038400b8022 0xa66e38058801b) (w 0x3512015c3590015 0xa74669402d8022 0xf60af80588067 0x162038cc5700b1))))))))) (q (q (q (q (q (q (q (q (w 0x2e402c40958612 0x27e11c822880b3 0x109a050c4ef06ed 0x417440b1848a) (w 0x2e62708282816b 0xae205fc2e5092d 0x17bc01a40c18b06 0x38e2ea8034819f)) (q (w 0xd2075c30d0069 0xc1401a40f18606 0x3de08c803481eb 0xd208bc5db0069) (w 0x176401a41198bba 0xd62f080348263 0xc4209bc5c507a9 0x44c03d413b8b8a))) (q (q (w 0x3fe07f807a8227 0x1ea0a5c47300f5 0x2b403d405380a6 0x556162807a815b) (w 0x1ea0afc2d300f5 0xb0403d41658566 0x5ce0b9807a82df 0x1ea0b8c17100f5)) (q (w 0x13c03d417782ee 0x5a60b4807a809f 0x1ea0b3c16700f5 0x47403d417b85aa) (w 0x1ee090807a823b 0x2bd2084c10905b5 0x107c413412189fa 0x199c4a7417d864e)))) (q (q (q (w 0x22c43788328313 0x1eda0c4c1890032 0x10740be8189133e 0xa920bec039064e) (w 0xa1401741898382 0x62e0c38590805f 0x20ac413841b005d 0x166403a8038832f)) (q (w 0x62c1a088390a26 0x22c0cb8e2905c2 0x20ac413883307ca 0x1d60be87f1050a) (w 0x1edc3f881931859 0x64c41f817d00ea 0x1d43f887b70116 0x31a403c418b82fa))) (q (q (w 0x1be434a80b5083a 0x323420340798146 0x46409882670a6e 0x126418a4119832a) (w 0x4641d4419591be 0xe42c88be1032a 0x95434588df083a 0xcd403c880b048a)) (q (w 0x144c28a8839030e 0x1d54051841f0316 0x13bc21b83e5104a 0x5f43f881930116) (w 0x1dd203cc0750f6e 0x9aa051c079012a 0x2243f8411981d6 0x1e603c877502fa))))) (q (q (q (q (w 0x1e441c851301f1 0x1edc0be87f10116 0x1d601c80a300ea 0x20ca03cc07d0311) (w 0x51c09b407580ea 0x46c3db40898816 0x9ec41587f10147 0x1c207cc8390116)) (q (w 0x39bc2df417d850e 0x9542be82f115fa 0x1a540a888cd057e 0x13843aa8b470df2) (w 0x2843a08193086e 0x1dd404e808b0e26 0x61e03a800b02fa 0x35c25b813300ad))) (q (q (w 0xccc0ab843d1016 0x1d5457e82a10b76 0x191c03a800b104a 0x82a02bc09d0dd6) (w 0x187c5b782ef085a 0x9142d28b1b0d16 0x20943aa880b02a2 0x378c25b40d7886e)) (q (w 0xffc0b6843d02ae 0x6b402b80d7066a 0x20943aa8557043e 0x1c4c05087410dd6) (w 0x145428485070342 0x10dc27084d7030e 0x1bf40be87750116 0x1204221843280af)))) (q (q (q (w 0x15f42bf845701da 0x95430484a102fe 0x233c34a8d17016a 0xdbc19e84cf0df2) (w 0xedc0118027104e 0x157c53b8bc315fe 0x14543ba809d00ae 0x61c0be85070a12)) (q (w 0x135426b83510342 0x1d400588250eaa 0x64c21b808b09c2 0x8e38986710dfa) (w 0x2f0c0ab843d0c15 0x14542a882a10b76 0x19c080861b0a0e 0x27412281bb0d26))) (q (q (w 0x1dd4405815100ca 0x5240be81c101d6 0x14f457e8131022e 0x20943aa80230a6e) (w 0x22c27080750016 0x5ec2e140238ce2 0x34c04585070a2e 0x202a02bc0750016)) (q (w 0x2d60bd816f03d2 0x2c069886f1b75 0x1be434a80b500ea 0x35e0458057168e) (w 0x30412a857d0b95 0x321c29e89e50122 0x16fc06e816d15fa 0x1d5405a85c301ae)))))) (q (q (q (q (q (w 0x2c0698193086e 0x1bc449488df00ea 0x1bd438a86f90d2a 0x22c2708057168e) (w 0x2141248b5a80af 0x369c26782bf067a 0x8c460897502a2 0x64c04584e100ae)) (q (w 0x4da011c0750016 0x2bc0ee814719f6 0x20ac4138415105e 0x15e03a800b050a) (w 0x30e401187b715fa 0x30e2057c0230f6e 0x8c3f840b595fa 0x2bf401c894f1066))) (q (q (w 0x1eda05ac0b50f6e 0x22c00c899f10de 0x209c01c8833016a 0xd6c02b81208183) (w 0x10c4a7816d0182 0x17c3db4057816a 0x1fc401c88330046 0x2bc419402380ae)) (q (w 0x8c01c80570fe2 0xd60e080348047 0x33412080b304c1 0x1cd413d894f0cce) (w 0x20cc753886f0dea 0x1d4005808b0072 0x15e00c80231072 0x108401785990cc9)))) (q (q (q (w 0x9ec01c882b104e 0xc9c28d80570f6e 0x8c41c808b0032 0x4ec03e81da805f) (w 0x101402d804f01c6 0x3640a18941007e 0x9ac0a2842b05f6 0x1644017828504de)) (q (w 0x2440408199050a 0x1fc401188390116 0x13846c38357005e 0x22c01188390a26) (w 0x9aa01fc0750016 0x3fc15440578382 0x1fc401f80a280b7 0x22c0118839005e))) (q (q (w 0x9ac01180f9007f 0x1cd4461880b0382 0x1fc43db8b470dea 0x8c41c8513005e) (w 0x14f4081405f8116 0x1cd438a805f0b32 0x2d1c37886f51252 0x1fc421b87550f6e)) (q (w 0x20e428984e1005e 0xfc415808b0046 0xbe0ac83f68047 0x8e01c80231065) (w 0x19201fc37f184d 0x1b2a02fc0f501e2 0x34c06a4075810a 0xcc027848a810b))))) (q (q (q (q (w 0x10c10d88aa8067 0x1f402d404f915a 0x2b4059800880b7 0x28e15b818880fb) (w 0x2be189807d11b9 0x2bc004807d07ed 0x52c1c1407d8626 0x2403e8159016b)) (q (w 0x9b2004c313015e 0xc0418e407d8382 0x85c004805902b6 0x9ec00c80431156) (w 0x22b40478c5c815f 0x2bc35087310482 0x74004801900b2 0x16613d80431156))) (q (q (w 0x105c057c0f70b21 0x9ec00e80590f0a 0x22b4227804e80b3 0x1e142c8808f01ee) (w 0x16444a8a17003a 0x26004801904f6 0x13e0048a431065 0x216a02cc3bf0a31)) (q (w 0xda4060c42112da 0x20cc14680290f0a 0x14f406440cd8012 0x1b1c01c84e90ab6) (w 0x20cc14682410e6e 0x1f1c1098a8f0012 0x10c4558019019a 0x20cc0b5804f115a)))) (q (q (q (w 0x2cc5ca404f8012 0x20cc0278174819b 0x14c09240098012 0x4487404f8296) (w 0x23ba029c0091002 0x43c280d5811e 0x20cc00e80091002 0x5341f140d792a6)) (q (w 0x14c41940d9808e 0x7140d8405381b2 0xf2a029c05301ee 0x8c4074405b80b6) (w 0x20cc02383e281b3 0xbf401b80a481bb 0x2254065826d01ca 0x22240b98299081e))) (q (q (w 0x107402940a580a6 0x20cc05287851112 0x17c1e583a2814b 0x3740bb8169008e) (w 0x17e41980cf1066 0xe0a065c12b1065 0x13c1fb80a502b2 0x13e0528833008e)) (q (w 0x6343e3804100f5 0xa0403382fd01b2 0x4bc1e88caf08f6 0x11040fe89290e6a) (w 0x1a4c30b843d089a 0x24447e81810d16 0xa46a58785009e 0x14c21b88470ec2))))))) (q (q (q (q (q (q (w 0x32c02f8833008e 0x2004026881b048a 0x10606b88ad0012 0x32c02081bf1065) (w 0x414387848083 0x17e0048801009f 0x49c01d80990f8d 0x2440fe86a901ce)) (q (w 0x60442d872f0e76 0x9142cf841b0766 0x112402f804d1036 0x22b442387610022) (w 0x43c2805301ae 0x4600488010082 0x24400804f0081 0x4741b5839e8077))) (q (q (w 0x39c50e80b507ea 0x13401d859301c2 0x1e14008806b005e 0x2440080410002) (w 0x19401d81188023 0x1e14008817102ce 0x2440080410002 0x3142008c041003a)) (q (w 0xd9c419403b9056 0x35c0f088ac8083 0x1e1407b88ee809f 0x2440088330002) (w 0x17e3468b3e80a7 0x33c198405380a6 0x1c011817302ca 0x70402182871156)))) (q (q (q (w 0x107400d87851036 0x14c06b88ad0892 0x244008a9b0f8e 0xf4c01a40078022) (w 0x1f460c80c70a6e 0xc40d857d007a 0x2a3c01784df0062 0x10c14385931156)) (q (w 0x2a6c02980d7115a 0x1ac3e38011041e 0x2440080010f0a 0x2cfa001c0071112) (w 0xc4198007819e 0x10740e187848007 0xa017c00300a6 0x43c2806b0076))) (q (q (w 0x222400488011066 0x9f4064402f805e 0x6c4001c003005e 0x206a01ac367005f) (w 0x22ac018803b9afa 0x2a6c06b88ad0086 0xbc00880091002 0xc600e8040805f)) (q (w 0x1b1c4b6850f10b5 0xa14547804f0e6e 0x22b40088043001a 0xd4017800301ae) (w 0x4614280ae8007 0x22aa017c03100a5 0x20cc3b080610086 0x22b4001802f0f8e))))) (q (q (q (q (w 0x211c004880101ae 0xea01ac0290063 0xd43c2809d0302 0x20040178031089e) (w 0xc06b88ad0012 0xbc031885a8007 0x20cc00087850006 0xa6c4b680091002)) (q (w 0x20cc00087850006 0x1e12004c0091002 0xbc14b80db0182 0x1b2001c0090006) (w 0x144c09181a507ce 0x262cf8245086e 0xbe00c811b0279 0xc6000811b01f5))) (q (q (w 0x1e2a01ac1110279 0x1dc09e403b8106 0xc04a80230062 0x413d813c8083) (w 0x10401d80f70b22 0x4f201dc0950046 0x2543b640418062 0x1edc037813d0002)) (q (w 0x15c084403b8076 0x46008803a809f 0x4201dc04f1389 0x380c265401180be) (w 0x127c0eb404f8006 0x6440dc868703ee 0x19c439d81530776 0xfec0d482a708c6)))) (q (q (q (w 0x13bc2248cf502c6 0x87400c818f0a2e 0x10c01e838480a7 0x112400d838d0062) (w 0x9aa018c11b0326 0x25aa01ec2870186 0xb84134805f881e 0x4fc30b86a31762)) (q (w 0x10c14388b7007a 0x4400180310252 0x31da018c0230016 0xfec07d873b04f2) (w 0x64107844900a6 0x1aa40558106807b 0xe4c01c83990df2 0x83c01e81290086))) (q (q (w 0xc018813d0032 0xc6011800b0022 0x1cc390820d017d 0x91446682e5047e) (w 0x1a3c1d8874d0f72 0xf402b87b4807b 0x16d439d86a90d2a 0x4f414380df0dbe)) (q (w 0x1124001804300de 0xc43b680110f9a 0x2892018c0230016 0x57413b403d8382) (w 0x18ec16c40538006 0x1a8c39a8127095e 0x185c226844103fa 0x167c483801b0d16)))))) (q (q (q (q (q (w 0x26c01e838d048a 0x4f40c9811b010e 0xc02080110006 0x1cd4120403d8046) (w 0xf447580308083 0x1bd402081fa80af 0xe44f581b50b3e 0x6407d851f04f6)) (q (w 0xf402b824b07ca 0xf601880110006 0x18643518c490371 0x13409f86910c2e) (w 0x13bc143819300d6 0x10c45b821d0006 0x133c1b080168083 0x28ec35088c112ea))) (q (q (w 0x64c3b3815b0156 0x130a00bc21d09de 0x2ec419080a102a6 0x347c3518715095e) (w 0x5c02085170152 0x10c45b84ef043a 0x1e2c426876707ca 0xc00888070326)) (q (w 0x1e2c018802311d6 0x1441294017807a 0x230c397873b0d2a 0xf621b82450b3e) (w 0xa1c2c984df1b0d 0x1f3402186df0006 0xc400b876d00d6 0x1cec35484dc8063)))) (q (q (q (w 0xc4143844f0b6a 0x1f343b680430dbe 0x5e00b80230022 0x17400580010069) (w 0x1ac400983488063 0x25d426881d7030a 0x21c350844d0d02 0x2f45f6810b183e)) (q (w 0xee4107818f0a3e 0x58402e80030062 0x4e00b80230022 0x21c2828a691501) (w 0x26c5ec814f08ae 0x1294354863b0352 0x113c540873b0cba 0x3134391403182c2))) (q (q (w 0x147423d80f3021e 0x1cec32e844f0a1a 0xd623386271502 0x18ec01a815d0061) (w 0x1cec3548bd9029e 0x21c051838d1502 0x58400181a90136 0x4008813d089e)) (q (w 0x83c28f82a68063 0xc01180130062 0x4a2009c0170022 0x440380d10222) (w 0x7fc02440319072 0x25d40eb84cd05d6 0x1a8401380250d02 0x145c02c8acd1476))))) (q (q (q (q (w 0x17402188b709de 0xc40c7820f02c2 0x5c41c80110006 0x6440340258026) (w 0x4c00b88390002 0xc602188b6804f 0x213401280270126 0xc00988390ece)) (q (w 0x1eca009c0170022 0x4c3db800100de 0x3540224013802e 0x6409e40178026) (w 0x23c4a740258002 0x4c0118001027a 0x2401c4013802e 0x6409e804d071a))) (q (q (w 0x2ec03940098016 0x18a45cc868f05c2 0x23244b4819b0096 0x56c0538015081e) (w 0x1b1c1bc8a010012 0x1aa434a865d0dea 0x1fc39d87350e6e 0x4f428981a70016)) (q (w 0x367c01c40098032 0x6ac01e8021003e 0xe34461872f11be 0x66c1f28437009a) (w 0x6409e851303c6 0xf41c640158006 0x20ac03c883d0eae 0x4c00483e5002a)))) (q (q (q (w 0x4428981e30336 0xc00c813d0046 0x1c8c04b8c20802b 0x132409684b7070e) (w 0x1d5c02a837d090a 0xf9403181411056 0x8340ad81e30336 0x197434a82a70442)) (q (w 0x1aa45cc87390dda 0x1cd437a83790e76 0x5e289844f0b6a 0x4d43bc83bf096d) (w 0x1d24077837d12da 0x1bb45cc8379002e 0x1ce435486950dea 0x834110873b0e6a))) (q (q (w 0x113c0ad82a70b6a 0x6409e8513002a 0x4400980230012 0x3400183a70006) (w 0x105443040098026 0x4414d814112da 0x94004878b0026 0xa6c03840098046)) (q (w 0x5e0478a48802b 0x6409e8001008a 0x2601180090026 0x16740eb800f0ac1) (w 0x305404086870e2a 0x20f437c86f50a72 0x13846d380b910c2 0x145c01c825705fe)))))))) (q (q (q (q (q (w 0x1de2007c199042e 0x3c00fc0691056 0xc09e80010332 0x8c00480130022) (w 0x4c056831e801f 0x25b40ec4025801e 0x2e148800b0836 0x9400580b304c5)) (q (w 0x4c008800f0522 0x2e009800d0046 0x40228013002e 0x3e011800b027a) (w 0x4c007815f1389 0x1cd426d400b8016 0x369c17f88610dea 0x145c14d803912da))) (q (q (w 0x440018015001a 0x4f400580090026 0x3400f80fa801b 0xc09e80010332) (w 0x600480130022 0x36009808f1871 0x4c00682910075 0x8c000800b0012)) (q (w 0x4541c64001800e 0x2614e8074800f 0x2cfa005c1130551 0x74045800d9aa2) (w 0x14c06f400f8002 0xc2007c13d001e 0x74045800f1486 0x134c10040118002)))) (q (q (q (w 0x92c01881391aa2 0xe4a009c08b02aa 0x55400985a9019a 0x10c000801d0116) (w 0x113c2534013801e 0x31400980110b32 0x4600080030086 0x400e81750045)) (q (w 0x8a007c00f0022 0x121c5b7401181b6 0x1aec23684690b42 0x1cbc4ff40138d6e) (w 0xc00780010a2e 0xd541838c12802b 0x28545fc847f0026 0x81c46f89291372))) (q (q (w 0xaac37883c30776 0x145c0cc8da70de6 0x3c270853d06b6 0x5e00085830006) (w 0x5c09e896d00dd 0x400e80230502 0x7401183670072 0x131400140178002)) (q (w 0x40078017003f 0xe46d68006802f 0x5c00780030f76 0x400e8023027a) (w 0x3c09e80030a16 0x7401183670002 0x279c43040078002 0x9e4f380fc804b))))) (q (q (q (w 0x1c44565839b1601 0xc28b8c73004e 0x1c0378025001e 0x400e8023002e) (w 0x8c14683690072 0x1e0038001003a 0x68a00bc53d1821 0x47c09a8ac70432)) (q (w 0x26e469b8b0916de 0x160c00a88df1252 0x1c2cc803909c2 0x1e000800f0006) (w 0x4003801f001d 0xeec1e18012800f 0x7ac23f89e506aa 0x1c5450a8bf91372))) (w 0x1bc437a88df1252 0x429e8d3b101a 0xf8006 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,126),(1,100),(2,1153027620029538348),(3,45),(4,1153060607123529772),(5,7010609527554718146588),(6,106111194497088),(7,2393604140324610122254315862687780),(8,11342651456),(11,314474553411864067109718646864),(12,1482796),(13,563000534916046884),(14,1040449),(17,1572928),(20,1581209),(21,14227996756),(22,141301472264276),(23,563012082606637097),(24,16912449648),(25,7121285463106096824348),(28,102),(31,120960977641672),(33,241),(34,16979787800),(35,106115556016156),(39,1603413420014403620),(45,7121298999197303144476),(47,9297839124869578137624),(66,139102516355100),(67,917571),(68,8228229759804015370337),(77,917511),(79,7121240411162475331612),(88,4612194980714577829929),(91,626443905977025174670974689365),(97,138551284424828),(105,139103053717532),(111,917544),(125,10201464856),(126,1135024767264325729),(130,7121204404358306504728),(134,1157535063719084096),(149,140750440726556),(158,1474612),(168,1387210946589925417),(180,106113677910044),(185,106113677860892),(187,106113677795356),(188,13134545706773861965860),(193,14056927950304977428516),(222,115464000900497403604779055),(230,6369414464686187073494611195691034),(241,4612172464368526991396),(242,1062952877964754988),(243,14020088513050138386517),(254,3383611),(274,33249445000048515221987369),(376,34897455101275552323147618288940118525485949198342),(379,106115691405456),(394,1860056470595788853),(427,1638599),(435,1581152),(444,1603340847951945795),(445,1824016129241743426),(448,13490462889),(452,12953493548),(454,1523770),(480,869297543158374444),(485,106114751643692),(512,38388006895661207014055961),(535,983017480915911201266231091206),(539,974901),(547,106113140965520),(549,139102986444988),(558,1783483732595408962),(567,1806001730732261442),(572,1860087809697595505),(597,943348697831747054072993980513),(605,9445872492998885212188),(606,115154870340789435311628385),(721,1080965075907248214),(751,15237839337042702377063),(796,14757800630218742456338),(813,1135017065582436377),(890,3449189),(1085,1581114),(1136,2941285),(1154,1387164214124494889),(1169,1134990677303369813),(1172,3383679),(1193,2072769),(1206,13490389161),(1220,16980123832),(1272,4686036006804832722980),(1281,881506403118082487465038725156),(1290,13208440776058035019846),(1347,1387141124380196884),(1360,121510733471942),(1397,1724948484660797541),(1408,12483289211),(1463,14093884496544566927454),(1489,107599010140683813456879657),(1544,37783433377478385121165392),(1546,4612235519711247114276),(1593,111225861386506744732852297),(1677,1711437685778554909),(1705,4686036006804967432228),(1726,1581243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2296182 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x46000801d0021 0xe405b80051601 0x443e687c10bee 0x8c003800301be) (w 0x79a002c001003a 0x37c3e08513097a 0xc00285990022 0x17dc09540058002)) (q (w 0x744a980228023 0x248c44740138002 0x412009c0050026 0xe0442a4015883a) (w 0x166400b4015802a 0xc27685130002 0x37c00a8039077e 0x14000801d0046))) (q (q (w 0x10743b640158026 0x1600280150f82 0x2a8400ac0890809 0x741b38022802f) (w 0x74011401f8002 0x1c5401082f0804b 0x1bc437a82251252 0x1400f40218a7a)) (q (w 0x1c017402787ca 0x103c2d18003004e 0x8c14c8043003e 0x79a017c001003a) (w 0xbc07d85130306 0x64c00f80010b32 0x9c0038019027a 0x9e00f841d0006)))) (q (q (q (w 0xbe013805f003d 0xbc0728037088d 0x9c3c581730502 0x8c003812b0bee) (w 0x1bc2017c001003a 0xbc08681790bbe 0x4c00c813d0326 0x1694140801f0006)) (q (w 0x1e2c0b983c1071a 0x8c09585f7004e 0x400383e5003a 0xbe00f841d0072) (w 0xe342d2828108f1 0x2a1c34580011afa 0x740118d7d071a 0x9c00981930002))) (q (q (w 0x29c001801f07ca 0x1c00c813d005e 0x400e8023001a 0xa43c5400d804e) (w 0x1c01684ba8027 0x305200ec5a9001a 0x4f42cc80030326 0x407d80070032)) (q (w 0x31cc2ef87108047 0x8c3b6896d0ef2 0xc07d82810a26 0x8e00f80010b32) (w 0x1e2a013c08d0399 0x8e01c80290046 0x8c02280850039 0xbdc00581e4803b))))) (q (q (q (q (w 0x11c0b481770796 0xcc02d81e48017 0x12a46084023808e 0x37c00185130b32) (w 0x2dba016c001003e 0x13842cc802d15d6 0x406f853d0006 0x12f42d5402d8072)) (q (w 0xc06f8513005a 0xb600f80010b32 0xbe0c9842f1209 0xc5401384170c71) (w 0x1c0008245037a 0x19f4237800d003e 0x1a2c49481fd06f6 0x9e001845d005e))) (q (q (w 0xbd400582810659 0x1434013838d013e 0x166400e80470a0e 0xb401c80010b06) (w 0x7c22684410006 0x26c0038389027a 0x64c01c84e503c6 0xb40038389027a)) (q (w 0x2c4010400b8006 0x4f400585131746 0x166418980070712 0xe427280010b06) (w 0x21ea005c003005a 0x2c09e81930036 0x1c001802d0712 0x6e06180228017)))) (q (q (q (w 0x7c140896d0cb5 0x1a2c3788a028043 0xe342d282450bbe 0x414085070036) (w 0x843e6819309de 0xe2409e801d0062 0x1c006800b111e 0x3a00dc0030072)) (q (w 0x1bd438a8c73082e 0x64c01c801b009e 0x10dc01087cd09de 0xc41c48043027a) (w 0x1c00080030016 0x1c008801d003e 0x11c069844a8017 0x28544708378801f))) (q (q (w 0x2134289803909c2 0xce44208087001e 0x1c00080030016 0x2e0008025001a) (w 0x3f400b803f0029 0x43e6896d06ae 0x17dc004400f803e 0x260008025000e)) (q (w 0x166468d85130955 0x37c01c8009001e 0x2c00f80030502 0x2007c001004a) (w 0x64c005801f0802 0x35f4012400b8006 0x177c34540118002 0x441c681510b4a)))))) (q (q (w 0x401282810006 0xe2409e800b0062 0x9401c800f000e 0x354c009400b8002) (w 0x4012800301f6 0x4f400781930016 0xe400180070712 0x2400080250052)) (q (w 0xac4f880008013 0xc00f80050326 0x340048019027a 0x26244474003800e) (w 0x3400482810006 0x1004a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4028 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1175 71),(R u44 Z2175 44),Z3314⟩,⟨⟨(R u71 Z368 71),Z4130,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u124 (R u91 Z1427 91) 124),Z2386,Z3528⟩,⟨Z635,(R u91 Z1586 91),(R u37 Z2710 37),Z3789⟩,⟨Z805,(R u101 Z1895 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4063,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,(R u44 Z2241 44),Z3352⟩,⟨⟨Z454,(R Z4148 u115 115),Z454,Z454⟩,(R Z1470 u30 30),Z2430,Z3615⟩,⟨Z702,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2772,Z3837⟩,⟨Z924,(R u101 Z1939 101),(R u57 Z3116 57),Z3971⟩⟩,⟨⟨⟨Z247,Z4085,Z247,Z247⟩,Z1229,Z2332,Z3412⟩,⟨Z497,Z1536,(R Z2484 u108 108),Z3663⟩,⟨(R u71 Z745 71),Z1726,Z2815,Z3882⟩,⟨(R (R Z1020 u82 82) u83 83),Z2030,(R Z3208 u125 125),Z3990⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4112,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1337 u89 89) u122 122),Z2362,Z3469⟩,⟨(R Z595 u108 108),Z1553,Z2648,Z3738⟩,⟨Z777,(R u44 Z1833 44),(R Z2885 u64 64),(R Z3927 u114 114)⟩,⟨(R Z1126 u85 85),(R u57 Z2083 57),(R (R Z3263 u123 123) u125 125),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4033,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1187,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3321⟩,⟨⟨(R u1 Z396 1),(R Z4134 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1431,Z2394,Z3545⟩,⟨Z652,(R u91 Z1591 91),Z2754,Z3816⟩,⟨Z810,(R u37 Z1908 37),(R (R Z3024 u27 27) u60 60),Z3956⟩⟩,⟨⟨⟨Z159,Z4068,Z159,Z159⟩,Z1210,(R u37 Z2281 37),Z3375⟩,⟨⟨Z460,(R (R Z4153 u114 114) u115 115),Z460,Z460⟩,(R (R Z1497 u85 85) u125 125),Z2437,Z3619⟩,⟨(R u7 Z713 7),Z1642,Z2793,Z3861⟩,⟨Z971,(R u37 (R u7 Z1971 7) 37),Z3158,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4093 u115 115),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1254 57),Z2341,Z3434⟩,⟨Z526,Z1540,(R (R Z2562 u49 49) u58 58),Z3670⟩,⟨(R u71 Z751 71),Z1734,Z2841,Z3895⟩,⟨Z1032,Z2048,Z3231,(R Z3994 u115 115)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4116,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2368,Z3500⟩,⟨Z599,Z1562,Z2654,Z3758⟩,⟨Z787,Z1854,Z2897,Z3937⟩,⟨(R u7 Z1132 7),(R u44 Z2128 44),Z3294,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4054,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1194,(R u44 Z2225 44),Z3327⟩,⟨⟨Z440,Z4139,Z440,Z440⟩,(R u124 Z1435 124),Z2409,Z3568⟩,⟨(R Z678 u30 30),Z1603,Z2762,Z3826⟩,⟨Z878,(R u37 Z1912 37),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z3961⟩⟩,⟨⟨⟨Z163,Z4072,Z163,Z163⟩,Z1219,(R u37 Z2294 37),Z3385⟩,⟨⟨Z482,(R Z4158 u115 115),Z482,Z482⟩,Z1528,(R u44 Z2446 44),Z3635⟩,⟨(R u7 Z722 7),Z1655,(R (R Z2800 u114 114) u117 117),Z3874⟩,⟨(R Z991 u28 28),(R u101 (R u71 Z1997 71) 101),(R (R Z3182 u30 30) u64 64),Z3980⟩⟩,⟨⟨⟨Z289,Z4103,Z289,Z289⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2346,Z3446⟩,⟨Z546,Z1544,(R (R Z2566 u49 49) u58 58),Z3696⟩,⟨Z764,Z1765,Z2863,Z3903⟩,⟨Z1076,Z2055,(R Z3235 u64 64),Z3999⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4120 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2372,Z3509⟩,⟨Z606,(R Z1574 u27 27),Z2663,Z3775⟩,⟨Z795,(R Z1868 u108 108),Z2910,Z3942⟩,⟨(R u7 Z1141 7),Z2161,Z3298,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1198,(R u44 Z2232 44),Z3335⟩,⟨⟨Z450,Z4143,Z450,Z450⟩,(R u124 Z1439 124),Z2418,Z3596⟩,⟨Z690,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2767,Z3830⟩,⟨Z882,(R u101 Z1934 101),(R u57 Z3106 57),Z3966⟩⟩,⟨⟨⟨Z186,Z4077,Z186,Z186⟩,Z1223,(R u101 Z2317 101),Z3395⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4164,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1532,Z2463,Z3645⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),Z2807,Z3878⟩,⟨(R Z996 u28 28),Z2023,Z3200,Z3985⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2351,Z3454⟩,⟨Z574,Z1548,(R Z2617 u49 49),Z3710⟩,⟨Z772,(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z2880 u64 64),Z3918⟩,⟨Z1117,(R u57 Z2070 57),(R (R Z3258 u123 123) u125 125),Z4005⟩⟩,⟨⟨⟨Z360,Z4124,Z360,Z360⟩,(R u91 Z1423 91),Z2377,Z3517⟩,⟨Z615,Z1582,Z2692,Z3783⟩,⟨Z799,(R u37 Z1875 37),(R u57 Z2922 57),Z3948⟩,⟨(R u7 Z1148 7),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3304,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4029 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1182,(R u44 Z2177 44),Z3317⟩,⟨⟨(R u71 Z369 71),Z4131,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u91 Z1428 91),Z2388,Z3530⟩,⟨(R (R Z646 u69 69) u73 73),Z1588,(R u37 Z2716 37),Z3792⟩,⟨Z807,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3010 57),Z3953⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,Z1203,(R (R u44 Z2244 44) u60 60),Z3353⟩,⟨⟨Z456,Z4149,Z456,Z456⟩,(R Z1472 u30 30),Z2432,Z3616⟩,⟨Z703,Z1634,Z2773,Z3841⟩,⟨(R (R Z938 u17 17) u27 27),(R u101 Z1941 101),(R u57 Z3117 57),Z3972⟩⟩,⟨⟨⟨Z261,Z4087,Z261,Z261⟩,Z1232,Z2333,Z3425⟩,⟨Z500,Z1537,Z2485,Z3665⟩,⟨(R u71 Z746 71),Z1728,Z2817,Z3883⟩,⟨(R Z1021 u83 83),Z2031,(R (R Z3209 u122 122) u125 125),Z3991⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4113,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1338 u82 82) u89 89) u122 122),Z2365,Z3488⟩,⟨(R Z596 u108 108),Z1555,Z2650,Z3746⟩,⟨Z778,Z1841,Z2886,(R Z3929 u115 115)⟩,⟨(R (R Z1127 u82 82) u85 85),Z2086,(R u124 Z3291 124),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4050,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1189,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3322⟩,⟨⟨(R u1 Z398 1),(R Z4135 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1432,Z2395,Z3563⟩,⟨(R Z673 u30 30),(R u91 Z1592 91),Z2755,Z3817⟩,⟨Z875,(R u37 Z1909 37),(R u124 Z3096 124),Z3958⟩⟩,⟨⟨⟨Z160,Z4069,Z160,Z160⟩,Z1212,(R u37 Z2285 37),Z3380⟩,⟨⟨Z462,(R Z4154 u114 114),Z462,Z462⟩,(R (R (R Z1498 u85 85) u89 89) u125 125),(R u44 Z2440 44),Z3620⟩,⟨(R u7 Z714 7),Z1651,Z2794,Z3866⟩,⟨Z973,(R u37 (R u7 Z1973 7) 37),(R (R Z3179 u58 58) u64 64),Z3976⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4095,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,Z2342,Z3437⟩,⟨(R u91 Z529 91),Z1541,(R (R Z2563 u49 49) u58 58),Z3689⟩,⟨Z758,Z1749,(R (R Z2855 u115 115) u117 117),Z3897⟩,⟨(R (R Z1044 u5 5) u17 17),Z2051,(R Z3232 u64 64),Z3995⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4117,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2369,Z3501⟩,⟨Z602,Z1563,Z2657,Z3759⟩,⟨Z788,Z1860,Z2906,Z3939⟩,⟨(R u7 Z1135 7),(R u44 Z2130 44),(R u124 Z3295 124),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4055,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1195,(R u44 Z2227 44),Z3328⟩,⟨⟨Z441,Z4140,Z441,Z441⟩,(R u124 Z1436 124),Z2411,Z3569⟩,⟨Z680,Z1606,Z2764,Z3827⟩,⟨Z879,(R u37 Z1913 37),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z3962⟩⟩,⟨⟨⟨Z164,(R Z4073 u114 114),Z164,Z164⟩,Z1220,Z2299,Z3386⟩,⟨⟨Z485,(R Z4160 u115 115),Z485,Z485⟩,Z1529,(R u44 Z2448 44),Z3639⟩,⟨(R u7 Z723 7),Z1657,(R (R Z2802 u114 114) u117 117),Z3875⟩,⟨(R Z992 u28 28),(R u101 (R u71 Z1999 71) 101),(R (R Z3183 u30 30) u58 58),Z3981⟩⟩,⟨⟨⟨Z293,Z4104,Z293,Z293⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2347,Z3449⟩,⟨(R u44 Z559 44),Z1545,(R Z2567 u58 58),Z3701⟩,⟨Z768,Z1773,Z2866,Z3907⟩,⟨(R Z1097 u30 30),Z2056,(R Z3236 u64 64),Z4001⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4121 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2373,Z3510⟩,⟨Z609,(R Z1579 u27 27),Z2666,Z3776⟩,⟨Z796,(R Z1869 u108 108),Z2911,Z3944⟩,⟨(R u7 Z1143 7),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u124 Z3301 124),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,(R u44 Z2234 44),Z3337⟩,⟨⟨Z451,Z4145,Z451,Z451⟩,(R u124 Z1440 124),Z2420,Z3610⟩,⟨Z699,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2768,Z3832⟩,⟨Z884,(R u101 Z1936 101),(R u57 Z3110 57),Z3968⟩⟩,⟨⟨⟨Z187,Z4078,Z187,Z187⟩,Z1224,(R (R Z2325 u105 105) u125 125),Z3397⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4167,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1533,Z2464,Z3651⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),Z2808,Z3879⟩,⟨(R (R Z1017 u82 82) u83 83),Z2025,(R (R Z3205 u122 122) u125 125),Z3987⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4108 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1326,Z2356,Z3456⟩,⟨Z577,Z1550,(R Z2618 u49 49),Z3715⟩,⟨Z774,Z1818,(R Z2881 u64 64),Z3921⟩,⟨(R (R Z1123 u82 82) u85 85),(R u57 Z2074 57),(R (R Z3259 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4125,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u124 (R u91 Z1424 91) 124),Z2379,Z3519⟩,⟨(R Z621 u5 5),Z1583,(R u124 Z2693 124),Z3784⟩,⟨Z800,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z3949⟩,⟨(R u7 Z1149 7),(R (R Z2168 u105 105) u122 122),(R u124 Z3307 124),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4030,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1184,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3318⟩,⟨⟨(R u1 Z392 1),Z4132,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u124 (R u91 Z1429 91) 124),Z2389,Z3531⟩,⟨(R (R Z647 u69 69) u73 73),Z1589,(R Z2722 u49 49),Z3801⟩,⟨Z808,Z1905,(R u57 Z3011 57),(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z155,Z4065,Z155,Z155⟩,Z1205,Z2276,Z3372⟩,⟨⟨Z457,Z4151,Z457,Z457⟩,(R (R (R Z1495 u85 85) u89 89) u125 125),Z2435,Z3617⟩,⟨Z704,Z1636,Z2776,Z3854⟩,⟨(R (R Z943 u17 17) u27 27),Z1958,(R u57 Z3118 57),Z3973⟩⟩,⟨⟨⟨Z264,Z4089,Z264,Z264⟩,(R u57 Z1242 57),Z2335,Z3427⟩,⟨(R Z519 u27 27),Z1538,(R Z2486 u108 108),Z3666⟩,⟨(R u71 Z748 71),Z1729,Z2824,Z3884⟩,⟨(R Z1022 u82 82),Z2033,Z3211,Z3992⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4114,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R (R Z1339 u82 82) u89 89) u122 122),Z2366,Z3495⟩,⟨(R Z597 u108 108),Z1556,Z2651,Z3756⟩,⟨Z780,Z1847,Z2888,Z3931⟩,⟨(R Z1128 u82 82),Z2117,Z3292,(R Z4011 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1191,(R (R Z2222 u105 105) u123 123),Z3324⟩,⟨⟨(R u1 Z405 1),Z4136,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u124 Z1433 124),Z2401,Z3564⟩,⟨(R Z675 u30 30),(R u91 Z1597 91),Z2758,Z3818⟩,⟨Z876,(R u37 Z1910 37),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z3959⟩⟩,⟨⟨⟨Z161,Z4070,Z161,Z161⟩,Z1213,(R u37 Z2287 37),Z3382⟩,⟨⟨Z478,(R Z4156 u114 114),Z478,Z478⟩,(R (R (R Z1499 u85 85) u89 89) u125 125),(R u44 Z2442 44),Z3632⟩,⟨(R u7 Z719 7),Z1653,Z2795,Z3868⟩,⟨Z976,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3978⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4099,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1296,Z2343,Z3439⟩,⟨(R u91 Z538 91),Z1542,(R Z2564 u49 49),Z3690⟩,⟨Z759,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2859,Z3899⟩,⟨(R (R Z1046 u5 5) u17 17),Z2053,(R Z3233 u64 64),Z3997⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4118,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2370,Z3505⟩,⟨Z603,Z1568,Z2659,Z3762⟩,⟨Z790,(R Z1865 u108 108),Z2908,Z3940⟩,⟨(R u7 Z1137 7),Z2135,(R u124 Z3296 124),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1196,(R u44 Z2228 44),Z3331⟩,⟨⟨Z443,(R Z4141 u114 114),Z443,Z443⟩,Z1437,Z2414,Z3570⟩,⟨Z682,Z1614,Z2765,Z3828⟩,⟨Z880,(R u37 Z1915 37),(R u124 (R (R Z3103 u108 108) u123 123) 124),Z3964⟩⟩,⟨⟨⟨Z184,(R Z4074 u115 115),Z184,Z184⟩,Z1221,(R u101 Z2304 101),Z3388⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4161 u115 115),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1530,(R u44 Z2453 44),Z3642⟩,⟨(R u7 Z725 7),Z1658,(R (R Z2804 u114 114) u117 117),Z3876⟩,⟨Z993,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3983⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4105,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2348,Z3451⟩,⟨(R u44 Z564 44),Z1546,(R Z2615 u49 49),Z3703⟩,⟨Z770,Z1787,Z2869,Z3909⟩,⟨(R Z1098 u30 30),Z2057,Z3247,Z4002⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4122 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1421 91),Z2374,Z3512⟩,⟨Z611,(R u91 Z1580 91),(R u124 Z2690 124),Z3778⟩,⟨Z797,(R Z1870 u108 108),(R u57 Z2919 57),Z3945⟩,⟨(R u7 Z1145 7),(R (R Z2165 u105 105) u108 108),(R u124 Z3302 124),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1200,(R u44 Z2236 44),Z3339⟩,⟨⟨Z452,Z4146,Z452,Z452⟩,Z1447,Z2427,Z3613⟩,⟨Z700,(R (R Z1630 u30 30) u64 64),Z2770,Z3833⟩,⟨(R Z885 u17 17),(R u101 Z1937 101),(R u57 Z3111 57),Z3969⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4079,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1225,Z2329,Z3401⟩,⟨Z493,Z1534,(R Z2482 u108 108),Z3654⟩,⟨(R u71 Z740 71),Z1712,Z2811,Z3880⟩,⟨(R (R Z1018 u82 82) u83 83),Z2027,(R (R Z3206 u122 122) u125 125),Z3988⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4109 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1335 u82 82) u89 89),Z2358,Z3458⟩,⟨Z584,Z1551,Z2619,Z3726⟩,⟨Z775,(R u44 Z1823 44),(R Z2883 u64 64),Z3923⟩,⟨(R (R Z1124 u82 82) u85 85),(R u57 Z2076 57),(R (R Z3260 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4128,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 Z1425 91),Z2382,Z3524⟩,⟨(R Z625 u5 5),(R u91 Z1584 91),(R (R Z2696 u114 114) u115 115),Z3786⟩,⟨Z801,(R u101 Z1889 101),(R u57 Z2925 57),Z3950⟩,⟨(R u71 Z1163 71),(R (R Z2169 u108 108) u122 122),(R u124 Z3308 124),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4032,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1186,(R (R Z2218 u105 105) u108 108),Z3319⟩,⟨⟨(R u1 Z395 1),Z4133,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u124 (R u91 Z1430 91) 124),Z2392,Z3534⟩,⟨(R (R Z651 u69 69) u73 73),(R u91 Z1590 91),Z2753,Z3811⟩,⟨Z809,(R u37 Z1906 37),(R u57 Z3013 57),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z158,Z4067,Z158,Z158⟩,Z1209,(R u37 Z2278 37),Z3373⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,(R (R Z1496 u89 89) u125 125),(R u44 Z2436 44),Z3618⟩,⟨(R u7 Z707 7),Z1641,Z2777,Z3855⟩,⟨Z970,(R u37 (R u7 Z1962 7) 37),(R u57 Z3124 57),(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z267,(R Z4091 u114 114),Z267,Z267⟩,(R u57 Z1245 57),Z2339,Z3433⟩,⟨(R u91 Z525 91),Z1539,(R Z2487 u108 108),Z3668⟩,⟨(R u71 Z749 71),Z1732,Z2830,Z3886⟩,⟨Z1025,Z2034,Z3230,(R Z3993 u114 114)⟩⟩,⟨⟨⟨Z334,Z4115,Z334,Z334⟩,(R u91 Z1373 91),Z2367,Z3498⟩,⟨(R Z598 u108 108),Z1557,Z2653,Z3757⟩,⟨Z785,Z1850,Z2896,Z3935⟩,⟨Z1129,Z2126,Z3293,(R Z4012 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4053,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1193,(R u44 Z2224 44),Z3325⟩,⟨⟨Z410,Z4138,Z410,Z410⟩,Z1434,Z2404,Z3566⟩,⟨(R Z676 u30 30),(R u91 Z1598 91),Z2760,Z3823⟩,⟨Z877,(R u37 Z1911 37),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z3960⟩⟩,⟨⟨⟨Z162,Z4071,Z162,Z162⟩,Z1215,(R u37 Z2291 37),Z3384⟩,⟨⟨Z479,(R Z4157 u114 114),Z479,Z479⟩,Z1527,Z2444,Z3633⟩,⟨(R u7 Z720 7),Z1654,Z2799,Z3873⟩,⟨Z982,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3979⟩⟩,⟨⟨⟨Z287,Z4101,Z287,Z287⟩,(R (R Z1309 u28 28) u30 30),Z2345,Z3441⟩,⟨(R (R Z541 u67 67) u73 73),Z1543,(R (R Z2565 u49 49) u58 58),Z3691⟩,⟨Z761,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2862,Z3901⟩,⟨(R (R Z1049 u5 5) u17 17),Z2054,(R Z3234 u64 64),Z3998⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4119,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2371,Z3508⟩,⟨Z605,Z1569,Z2660,Z3763⟩,⟨Z791,(R Z1866 u108 108),Z2909,Z3941⟩,⟨(R u7 Z1139 7),(R Z2142 u58 58),(R u124 Z3297 124),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1197,(R u44 Z2230 44),Z3333⟩,⟨⟨Z446,(R Z4142 u115 115),Z446,Z446⟩,(R u124 Z1438 124),Z2415,Z3589⟩,⟨Z685,(R (R Z1627 u28 28) u30 30),Z2766,Z3829⟩,⟨Z881,(R u101 Z1933 101),(R u124 (R (R Z3104 u108 108) u122 122) 124),Z3965⟩⟩,⟨⟨⟨Z185,Z4075,Z185,Z185⟩,Z1222,(R u101 Z2311 101),Z3390⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4163,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1531,(R Z2459 u64 64),Z3644⟩,⟨Z728,(R u37 (R u1 Z1666 1) 37),Z2806,Z3877⟩,⟨(R Z995 u28 28),Z2011,Z3199,Z3984⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4106,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1313 u30 30) u58 58),Z2349,Z3452⟩,⟨(R Z567 u28 28),Z1547,(R Z2616 u49 49),Z3708⟩,⟨Z771,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2875,Z3915⟩,⟨(R Z1102 u30 30),(R u57 Z2067 57),Z3257,Z4003⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4123 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1422 91),Z2375,Z3515⟩,⟨Z612,Z1581,(R u124 Z2691 124),Z3780⟩,⟨Z798,(R u37 Z1874 37),(R u57 Z2921 57),Z3946⟩,⟨(R u7 Z1146 7),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u124 Z3303 124),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4061,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1201,(R u44 Z2238 44),Z3351⟩,⟨⟨Z453,(R Z4147 u114 114),Z453,Z453⟩,(R Z1469 u30 30),Z2429,Z3614⟩,⟨Z701,(R (R Z1631 u28 28) u64 64),Z2771,Z3835⟩,⟨(R Z887 u17 17),(R u101 Z1938 101),(R u57 Z3112 57),Z3970⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4082,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1227,Z2330,Z3408⟩,⟨Z494,Z1535,(R Z2483 u108 108),Z3661⟩,⟨(R u71 Z742 71),Z1724,Z2813,Z3881⟩,⟨(R (R Z1019 u82 82) u83 83),Z2028,(R (R Z3207 u122 122) u125 125),Z3989⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4110,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1336 u82 82) u89 89) u122 122),Z2361,Z3463⟩,⟨Z589,Z1552,Z2647,Z3733⟩,⟨Z776,Z1831,(R Z2884 u64 64),Z3925⟩,⟨(R (R Z1125 u82 82) u85 85),(R u57 Z2080 57),(R Z3262 u123 123),Z4008⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4129,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u91 Z1426 91),Z2385,Z3525⟩,⟨Z628,(R u91 Z1585 91),(R u37 Z2703 37),Z3787⟩,⟨Z802,(R u101 Z1891 101),(R u57 Z2928 57),Z3951⟩,⟨(R u71 Z1165 71),Z2170,(R u124 Z3309 124),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
