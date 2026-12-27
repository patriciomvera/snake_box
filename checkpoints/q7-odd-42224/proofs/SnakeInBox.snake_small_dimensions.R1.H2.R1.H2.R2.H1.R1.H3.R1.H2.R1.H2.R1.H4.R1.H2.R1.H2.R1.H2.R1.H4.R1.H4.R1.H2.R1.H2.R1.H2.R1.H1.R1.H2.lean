import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2446945 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (lf 130304812884109) (lf 123709085524113) (lf 132507192107217)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 6936804533563976614036) (lf 5973385289) (lf 1144050110474928310)) (node (lf 837756402579759250) (lf 35738222026797) (lf 123710025179345) (lf 3391797)) (node (lf 8412526037914533249156) (lf 1581121) (lf 128108608659625) (lf 3416479))) (node (node (node (lf 1188972293469110281) (lf 1490998) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 1958063) (lf 1531274456747122708) (lf 1007667)) (node (node (lf 99516339626117) (lf 138553498501216) (lf 99516339626117) (lf 99516339626117)) (lf 12282388631) (lf 1008925627905638600) (lf 139104664395965)) (node (lf 990895282651873428) (lf 68723570810925) (lf 1603340847951945764) (lf 3547567)) (node (lf 819750800968704162) (lf 1026932878649892996) (lf 16040943787) (lf 123155503644696))) (node (node (node (lf 95117487743109) (lf 125356808634426) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833297) (lf 9003002018649834291348) (lf 958549)) (node (lf 118208171548823) (lf 3825655833) (lf 123709890977949) (lf 1040449)) (node (lf 11476967587) (lf 106115557073053) (lf 13208400242012188368934) (lf 3490135)) (node (lf 97318121808009) (lf 128107668906183) (lf 132507057823917) (lf 123155772080156))) (node (node (node (lf 11879456909) (lf 1736788) (lf 11879456909) (lf 11879456909)) (lf 12282388627) (lf 9076798002144061472918) (lf 1040503)) (node (lf 119307280490633) (lf 106115288703145) (lf 9298154428528259072156) (lf 3162383)) (node (lf 99517413499043) (lf 17114341559) (lf 7584161895) (lf 3342703)) (node (lf 129204361715875) (lf 14832771277) (lf 140203907735787) (lf 125355600674856)))) (node (node (node (node (lf 9463472261) (lf 1474612) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488486540) (lf 1008921229187940496) (lf 132507057856689)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 9002857884217955877012) (lf 6510288921) (lf 958553)) (node (lf 1286173) (lf 33539064504349) (lf 123709958095056) (lf 3522869)) (node (lf 30239724216359) (lf 12953526449) (lf 132506789388489) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 123157516910646) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446953) (lf 121510599237843) (lf 2007251)) (node (node (lf 6641530511650192507012) (lf 138553766936676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16577388695) (lf 14832853203) (lf 139104597278908)) (node (lf 2214846487) (lf 106115557187757) (lf 130307497681061) (lf 3490121)) (node (lf 1384489) (lf 15436677319) (lf 68727060930661) (lf 138548666662936))) (node (node (node (lf 95118293049477) (lf 139650460008506) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607889) (lf 1540295949653041174) (lf 8389566517)) (node (lf 819742003801809042) (lf 31339638497305) (lf 139103322218709) (lf 8389533761)) (node (lf 12013854883) (lf 139100905971885) (lf 135805189808295) (lf 3375461)) (node (lf 128104447385737) (lf 128107668971721) (lf 139104127590605) (lf 138548935098396))) (node (node (node (lf 14027202705) (lf 1884262) (lf 14027202705) (lf 14027202705)) (lf 1482805) (lf 48934106603593) (lf 8523800679)) (node (lf 972878684850667668) (lf 864792845495992488) (lf 140202833862875) (lf 3408153)) (node (lf 95119098552453) (lf 12550856863) (lf 7584161893) (lf 3391859)) (node (lf 1053944579064422562) (lf 13758931085) (lf 140203907735727) (lf 139649252048936)))) (node (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 14698586323) (lf 1085498367919587504)) (node (node (lf 99516339626131) (lf 125358687682646) (lf 99516339626131) (lf 99516339626131)) (lf 11437233557518980268054) (lf 119311441764505) (lf 8523833403)) (node (lf 121506572230805) (lf 68723570860061) (lf 15772459235) (lf 3473719)) (node (lf 100616656707747) (lf 125907840344261) (lf 1080992019110461640) (lf 98966247473176))) (node (node (node (lf 110511187435657) (lf 138550679928886) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783081) (lf 121510599237781) (lf 2023603)) (node (node (lf 7822230220957683957892) (lf 139653412798566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339772813353) (lf 14698569883) (lf 14093884496544902529118)) (node (lf 14966579355) (lf 103916399665309) (lf 9003074085041039229124) (lf 3391829)) (node (lf 89464347826477860678582280) (lf 1477237858288345096) (lf 132507057873125) (lf 98966515908636))) (node (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 122609976631495) (lf 16980549861)) (node (lf 1253401) (lf 4362543129) (lf 139103322218653) (lf 3416479)) (node (lf 1351717) (lf 9298023808194401632412) (lf 9076843046387410583718) (lf 3539301)) (node (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 8855504637150434525356) (lf 100066832859176))) (node (node (node (lf 12013707411) (lf 116561655005256) (lf 12013707411) (lf 12013707411)) (lf 93091568007182266614972436) (lf 6510288983) (lf 7986798647)) (node (lf 1269787) (lf 11585104750433446281258) (lf 140202833862815) (lf 3277089)) (node (lf 125905424130181) (lf 17114259631) (lf 7047258153) (lf 3424633)) (node (lf 59927477755949) (lf 1712209) (lf 1080995317913796782) (lf 105564659515436)))) (node (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 1433771) (lf 14698569875) (lf 974965)) (node (node (lf 117108525703317) (lf 139652339056726) (lf 117108525703317) (lf 117108525703317)) (lf 11437512781245968597014) (lf 123709622493385) (lf 8389500989)) (node (lf 121508719730837) (lf 35738221912093) (lf 15772442787) (lf 3391803)) (node (lf 127005875314855) (lf 125907571875973) (lf 16040960235) (lf 1245208))) (node (node (node (lf 900803498022609028) (lf 109963645616186) (lf 900803498022609028) (lf 900803498022609028)) (lf 97318390276241) (lf 8117540287063797563540) (lf 1108019663920054450)) (node (lf 87421443301523) (lf 35737953558553) (lf 68725987057693) (lf 140204243271902)) (node (lf 35736342732825) (lf 139100906021021) (lf 1892455) (lf 3539285)) (node (lf 101716705222823) (lf 119310502125765) (lf 130307900350637) (lf 1277980))) (node (node (node (lf 1433759) (lf 131954281152576) (lf 1433759) (lf 1433759)) (lf 12148170915) (lf 9076798002144061571270) (lf 16443547829)) (node (lf 84628054252200188107194376) (lf 101717107974297) (lf 9298167940976811344076) (lf 3547567)) (node (lf 55528894341157) (lf 12953542815) (lf 62129454243941) (lf 3506535)) (node (lf 129204361732267) (lf 1794253) (lf 1957999) (lf 109962437656616))) (node (node (node (lf 14161207443) (lf 126457259802696) (lf 14161207443) (lf 14161207443)) (lf 99517816152213) (lf 5973401625) (lf 17114783927)) (node (lf 120407060603027) (lf 12685107355) (lf 1144036915530088606) (lf 3408169)) (node (lf 125906229436549) (lf 1144019870952112286) (lf 62129453998121) (lf 3539321)) (node (lf 103915728511141) (lf 132506252353741) (lf 1974385) (lf 123156845821996))))) (node (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 6936768500368374268044) (lf 132505178546321) (lf 132507192107185)) (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 9002857885867424759972) (lf 48933972287513) (lf 974953)) (node (lf 981871590655615122) (lf 35738222026781) (lf 123709890961617) (lf 3424565)) (node (lf 8412526040113556504708) (lf 11806208974138999439392) (lf 132506789404873) (lf 3441021))) (node (node (node (lf 84122371432581) (lf 109963377180726) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 12544308438262711230484) (lf 1666398940256174130)) (node (node (lf 117108525670533) (lf 139653010145376) (lf 117108525670533) (lf 117108525670533)) (lf 100617327796375) (lf 977398781112287384) (lf 139104127525053)) (node (lf 990895282651873420) (lf 68723570810909) (lf 1603345245998456868) (lf 3375433)) (node (lf 1035923583082487970) (lf 1026937276964839556) (lf 15772442795) (lf 125354526933016))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 1761367) (lf 958517)) (node (lf 118209782161559) (lf 35737953542185) (lf 139103053766869) (lf 1024113)) (node (lf 12013838499) (lf 139101174472877) (lf 131407277777063) (lf 3539287)) (node (lf 128104984289445) (lf 128107132035269) (lf 139104396091597) (lf 125354795368476))) (node (node (node (lf 14026940557) (lf 1753174) (lf 14026940557) (lf 14026940557)) (lf 12550824099) (lf 9076798001593970114710) (lf 974951)) (node (lf 119309428007061) (lf 106115288703129) (lf 9298167940976408625308) (lf 3260687)) (node (lf 125905692565667) (lf 17114341551) (lf 7047274569) (lf 3457393)) (node (lf 129205167022243) (lf 15906513101) (lf 132507192090799) (lf 126455112319016)))) (node (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (lf 8707709974640019669132) (lf 1080978823225868432) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 138552693194836) (lf 86321931657363) (lf 86321931657363)) (lf 9002857885867424645268) (lf 5973286937) (lf 860249)) (node (lf 85837127663781805736230924) (lf 68723570860085) (lf 123709958062288) (lf 3359031)) (node (lf 56628540153895) (lf 106115557171377) (lf 132506789388457) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 125356540198966) (lf 110511187370117) (lf 110511187370117)) (lf 97318524526761) (lf 121510330785989) (lf 2007219)) (node (node (lf 7822122132367603810436) (lf 139653278580836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9076626847213796245654) (lf 14832853147) (lf 139104060407996)) (node (lf 6375596055) (lf 106115557187741) (lf 130307766132901) (lf 3178833)) (node (lf 22542605918217) (lf 15436792007) (lf 62129722662957) (lf 139648178307096))) (node (node (node (lf 112711552966797) (lf 1572928) (lf 112711552966797) (lf 112711552966797)) (lf 7084346957107568115856) (lf 12618104422856315822102) (lf 7852564565)) (node (lf 963857191877664914) (lf 3825639465) (lf 123709890928797) (lf 925793)) (node (lf 15235080355) (lf 139100905971869) (lf 9076870068535266394310) (lf 3391845)) (node (lf 6789194545579406164104) (lf 128107668906121) (lf 139104127590573) (lf 139648446742556))) (node (node (node (lf 936845489248239752) (lf 1966192) (lf 936845489248239752) (lf 936845489248239752)) (lf 93089501971846011145191444) (lf 5973401685) (lf 8523800663)) (node (lf 7969822186296669536392) (lf 864792845495992472) (lf 123710025195679) (lf 3490073)) (node (lf 125905692598437) (lf 17114292407) (lf 62129454227529) (lf 3506547)) (node (lf 1417261) (lf 15906611405) (lf 140203773485287) (lf 98967589650476)))) (node (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 1450159) (lf 14295916691) (lf 1085498367919390896)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 11437512781245968695334) (lf 123709622509769) (lf 2072701)) (node (lf 121506572230797) (lf 35738221977645) (lf 15369789603) (lf 3506487)) (node (lf 127004935774371) (lf 112713432342661) (lf 1049465172316979368) (lf 100065759117336))) (node (node (node (lf 110512261177481) (lf 139650191573046) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849705) (lf 119311307415701) (lf 1859795)) (node (node (lf 7822230220957885309060) (lf 138554572243056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339772813337) (lf 999920078253867162) (lf 17114783983)) (node (lf 1302679) (lf 139100906021045) (lf 9003074085041039229092) (lf 3424597)) (node (lf 89464347826477860678565896) (lf 12101532535098593320968) (lf 139104396091627) (lf 100066027552796))) (node (node (node (lf 148437157003280) (lf 123158187999296) (lf 148437157003280) (lf 148437157003280)) (lf 3959873587) (lf 118211661586583) (lf 16980549845)) (node (lf 48929945346057) (lf 3825541145) (lf 139103053717709) (lf 3449251)) (node (lf 29140078370853) (lf 9298010295745849426076) (lf 9076870068535266164902) (lf 3359079)) (node (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 9298240007368015970476) (lf 102265856147496))) (node (node (node (lf 14161191059) (lf 117661166649416) (lf 14161191059) (lf 14161191059)) (lf 93091568025196665124454420) (lf 53332287348761) (lf 7986667575)) (node (lf 102815008792731) (lf 11585104750433446281242) (lf 140202699612375) (lf 3309863)) (node (lf 99517413499013) (lf 17114259615) (lf 57731139051561) (lf 3449251)) (node (lf 103915728511147) (lf 1513271053890756624) (lf 1144046262788374702) (lf 1409068)))) (node (node (node (node (lf 13221798021) (lf 139650057355316) (lf 13221798021) (lf 13221798021)) (lf 16040452267) (lf 981902380739747986) (lf 1007733)) (node (node (lf 99516071190661) (lf 125359358771296) (lf 99516071190661) (lf 99516071190661)) (lf 12416639143) (lf 123709622493337) (lf 114852565098911132447113276)) (node (lf 121508719730829) (lf 68723839311917) (lf 1876069) (lf 3522875)) (node (lf 127005338427555) (lf 125908377247941) (lf 15906726115) (lf 109961363914776))) (node (node (node (lf 900812294115631236) (lf 116560715481146) (lf 900812294115631236) (lf 900812294115631236)) (lf 132503030833321) (lf 9003002018649834406036) (lf 2007157)) (node (lf 100615582834835) (lf 4362543159) (lf 68725718556701) (lf 1040509)) (node (lf 53328528777241) (lf 106115557138605) (lf 1612353545167503463) (lf 3359063)) (node (lf 97318121824393) (lf 110514274869385) (lf 139104127639725) (lf 109961632350236))) (node (node (node (lf 11678236816) (lf 138551351017536) (lf 11678236816) (lf 11678236816)) (lf 12148170899) (lf 8191327264458147414166) (lf 16443416757)) (node (lf 119307280507029) (lf 106115288719529) (lf 8265136760400524181660) (lf 3383707)) (node (lf 95119098552483) (lf 17114341563) (lf 7047274597) (lf 3539303)) (node (lf 102815948431523) (lf 1925325) (lf 69826572574823) (lf 116559507521576))) (node (node (node (lf 12013756563) (lf 131954818023496) (lf 12013756563) (lf 12013756563)) (lf 103916265447589) (lf 53332287332425) (lf 16577781975)) (node (lf 120409073885339) (lf 846779546229620890) (lf 1843297) (lf 3457321)) (node (lf 6641602578041397330052) (lf 1144019870952046750) (lf 7047028777) (lf 3187075)) (node (lf 103915460010125) (lf 123709085556881) (lf 62129856946257) (lf 125355869110316))))) (node (node (node (node (node (lf 1335443) (lf 102266661453876) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 132506252353681) (lf 132507192074417)) (node (node (lf 46731190542357) (lf 125358553464916) (lf 46731190542357) (lf 46731190542357)) (lf 9002857885867424759956) (lf 5973385241) (lf 974937)) (node (lf 981886983952629915) (lf 68723839311931) (lf 1013431976714764496) (lf 3473717)) (node (lf 8412526040113757855876) (lf 12953559225) (lf 132506789404841) (lf 3473789))) (node (node (node (lf 92918464454789) (lf 116560447045686) (lf 92918464454789) (lf 92918464454789)) (lf 35737416605737) (lf 1531287650886656020) (lf 2023669)) (node (node (lf 117110136348821) (lf 126459138850916) (lf 117110136348821) (lf 117110136348821)) (lf 12282290327) (lf 1008925627905540248) (lf 139104597410012)) (node (lf 8117414155484147122316) (lf 68723570745373) (lf 1603345246266892324) (lf 3408201)) (node (lf 1035927981531660455) (lf 127008023060679) (lf 1071986469458690218) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 131953878499386) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607913) (lf 1540295950055702615) (lf 8389566565)) (node (lf 118209782145171) (lf 35737953542169) (lf 139103053766813) (lf 1024097)) (node (lf 15235063971) (lf 139101174472861) (lf 128108608413863) (lf 3318163)) (node (lf 101716168319113) (lf 114912455598217) (lf 139104396091565) (lf 126454307012636))) (node (node (node (lf 11879456905) (lf 1835104) (lf 11879456905) (lf 11879456905)) (lf 12550824083) (lf 1777753) (lf 974935)) (node (lf 828746454143238280) (lf 101716973658265) (lf 1826911) (lf 3293455)) (node (lf 125906229436579) (lf 17114341535) (lf 7047274537) (lf 3482023)) (node (lf 837765199746654370) (lf 14832738501) (lf 140203907735783) (lf 131952670539816)))) (node (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 1080987069898653840) (lf 132506789224625)) (node (node (lf 99516071190675) (lf 139652204838996) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 123709622509781) (lf 13872483031964266987576)) (node (lf 86322065875085) (lf 33539064438813) (lf 123709823844560) (lf 3408183)) (node (lf 1324087980348211239) (lf 106115490054320) (lf 128108474212521) (lf 85772107743256))) (node (node (node (lf 110512261111941) (lf 126456051843126) (lf 110512261111941) (lf 110512261111941)) (lf 106114751783085) (lf 121510330785941) (lf 2023651)) (node (node (lf 7822230220957885309074) (lf 131956831289446) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1515577) (lf 14967070931) (lf 1139544861982818492)) (node (lf 10671579287) (lf 139101174472891) (lf 128108474179749) (lf 3342673)) (node (lf 89464347826477860678582308) (lf 1646665) (lf 68727060930605) (lf 92369446043676))) (node (node (node (lf 918820095555379332) (lf 109964048269376) (lf 918820095555379332) (lf 918820095555379332)) (lf 1466419) (lf 122610110881991) (lf 7852564533)) (node (lf 963870386419859607) (lf 3825639449) (lf 139103322218701) (lf 925761)) (node (lf 12013887651) (lf 139100905906333) (lf 9076870068535266394278) (lf 3457381)) (node (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 139104127393965) (lf 94569274638376))) (node (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593337380) (lf 48934106603545) (lf 8523800631)) (node (lf 972878684850667656) (lf 833265998702641304) (lf 140202833862871) (lf 3522841)) (node (lf 99517145063557) (lf 17114292399) (lf 62129454227497) (lf 3375481)) (node (lf 59926672416811) (lf 14832738445) (lf 131407411994799) (lf 100067101294636)))) (node (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 14698602707) (lf 1085498367650955440)) (node (node (lf 86321931657349) (lf 131955757547606) (lf 86321931657349) (lf 86321931657349)) (lf 11437512781245968695318) (lf 123709622509721) (lf 8389615677)) (node (lf 103914386137229) (lf 35738221977629) (lf 15772475619) (lf 3522871)) (node (lf 100617059377319) (lf 125908377215173) (lf 1080992019110232232) (lf 102264782405656))) (node (node (node (lf 110512261243017) (lf 105565599039546) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607919) (lf 121510330671253) (lf 1859763)) (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 3825655861) (lf 1810525) (lf 17114783967)) (node (lf 14966579351) (lf 103916399599773) (lf 9003056068993060733092) (lf 3473749)) (node (lf 97318121824421) (lf 12101532535098593320968) (lf 132507057873069) (lf 102265050841116))) (node (node (node (lf 1302673) (lf 125357211287616) (lf 1302673) (lf 1302673)) (lf 12282405043) (lf 135804653068487) (lf 16980549813)) (node (lf 84628054252200188107210772) (lf 106115288719541) (lf 139103053717661) (lf 3482023)) (node (lf 55528357437477) (lf 12953542839) (lf 9076870067985174806694) (lf 3408231)) (node (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 9298226494919463764140) (lf 105564391079976))) (node (node (node (lf 10403111059) (lf 123158724870216) (lf 10403111059) (lf 10403111059)) (lf 93091568025198314593222676) (lf 5973401673) (lf 17114783975)) (node (lf 120407194837147) (lf 12685107379) (lf 140202699579551) (lf 3326247)) (node (lf 125906229502117) (lf 864793395251757214) (lf 7584161865) (lf 3473785)) (node (lf 103915460059301) (lf 123709085556937) (lf 1144046262788341934) (lf 116559775957036)))) (node (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 1433767) (lf 1744981) (lf 958515)) (node (node (lf 117108257235077) (lf 126458870415456) (lf 117108257235077) (lf 117108257235077)) (lf 12416639127) (lf 119311307448473) (lf 139104664527069)) (node (lf 846763051944411276) (lf 68723839311901) (lf 1603345246266916965) (lf 3350935)) (node (lf 127005875298467) (lf 125908377182341) (lf 15906726059) (lf 116558433779736))) (node (node (node (lf 900812294652502148) (lf 117660227125306) (lf 900812294652502148) (lf 900812294652502148)) (lf 106114751766673) (lf 9002984002601856041108) (lf 1024117)) (node (lf 118207768879251) (lf 31339772715033) (lf 123709890978005) (lf 1040497)) (node (lf 87046201075363972919787536) (lf 106115557138589) (lf 13208400242012188368934) (lf 3408215)) (node (lf 101716168335497) (lf 119311039013063) (lf 139104396091621) (lf 116558702215196))) (node (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 9076798002144061571222) (lf 1135041811574325428)) (node (lf 101715094462601) (lf 106115288719513) (lf 9298167940976811344028) (lf 3293449)) (node (lf 99517145063587) (lf 12953510063) (lf 57731273498697) (lf 3285391)) (node (lf 129204227498147) (lf 1925339) (lf 1648386740367253550) (lf 117659019165736))) (node (node (node (lf 14161240211) (lf 138551887888456) (lf 14161240211) (lf 14161240211)) (lf 101716973625493) (lf 6510288981) (lf 16577781943)) (node (lf 120407194820755) (lf 1548349) (lf 123710025212121) (lf 3522857)) (node (lf 8412526040113757855906) (lf 1144019870683611294) (lf 132506789404901) (lf 3375485)) (node (lf 130304812884133) (lf 132505178579089) (lf 111225344864161882050265136) (lf 131952938975276))))) (node (node (node (node (node (lf 10872832132) (lf 105565196386356) (lf 10872832132) (lf 10872832132)) (lf 8707655931444491223180) (lf 1080987069898653896) (lf 132507057856721)) (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (lf 9002839869819446395028) (lf 6510288969) (lf 974905)) (node (lf 981886983952621714) (lf 33539064504365) (lf 123709958095064) (lf 3506485)) (node (lf 1368103) (lf 12953559217) (lf 128108608430249) (lf 3539325))) (node (node (node (lf 110510650499205) (lf 117659958689846) (lf 110510650499205) (lf 110510650499205)) (lf 62125695672361) (lf 12544308438262711230484) (lf 2007267)) (node (node (lf 117110136283269) (lf 131956697071716) (lf 117110136283269) (lf 117110136283269)) (lf 16577388711) (lf 14967087323) (lf 139104597409980)) (node (lf 990895282651824268) (lf 106115557187765) (lf 13134604257418583777316) (lf 3457353)) (node (lf 1035927981531652258) (lf 14362935495) (lf 1941613) (lf 131951596797976))) (node (node (node (lf 112711552868493) (lf 138550948364346) (lf 112711552868493) (lf 112711552868493)) (lf 132503030800529) (lf 12618104422856315822102) (lf 8389566549)) (node (lf 118209782210711) (lf 4362543157) (lf 123709890928845) (lf 1024065)) (node (lf 11476983971) (lf 103915996946589) (lf 131407143297191) (lf 3514795)) (node (lf 128105521160357) (lf 119310502109321) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 14026940553) (lf 1867876) (lf 14026940553) (lf 14026940553)) (lf 6863008549520194945170) (lf 53332287348821) (lf 974903)) (node (lf 972861642219094152) (lf 106115288604825) (lf 123710025195735) (lf 3375385)) (node (lf 99517413531813) (lf 12550856879) (lf 57731273269289) (lf 3359091)) (node (lf 1053937981860438178) (lf 15906480325) (lf 132507192058031) (lf 138549740404776)))) (node (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 14430150867) (lf 1085498367919587536)) (node (node (lf 117108257235091) (lf 123159664394326) (lf 117108257235091) (lf 117108257235091)) (lf 31339772698647) (lf 119311441764553) (lf 8389615675)) (node (lf 103914386186389) (lf 68723570860077) (lf 15504023779) (lf 3424567)) (node (lf 96218610196643) (lf 117111747322053) (lf 132506789159081) (lf 92369177608216))) (node (node (node (lf 92919001391241) (lf 131953610063926) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849709) (lf 121510599237829) (lf 2023635)) (node (node (lf 7822230218758660702340) (lf 138553901154406) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737953558581) (lf 14967070875) (lf 2089087)) (node (lf 1302683) (lf 103916399665325) (lf 130307497435301) (lf 3375445)) (node (lf 89464347826474012186542088) (lf 1477237858288402505) (lf 68726792429613) (lf 94568469331996))) (node (node (node (lf 918828891648401540) (lf 116561118134336) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691421747) (lf 122610110881943) (lf 7852433461)) (node (lf 963870386419851410) (lf 4362543145) (lf 123709890863261) (lf 794689)) (node (lf 8338730055520019054755) (lf 7084401006900703232156) (lf 8781695141208057757862) (lf 3506533)) (node (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 9298240007368016167084) (lf 98967321215016))) (node (node (node (lf 10403094675) (lf 2080894) (lf 10403094675) (lf 10403094675)) (lf 93091568025198314593337364) (lf 53332287348809) (lf 7986798679)) (node (lf 972878684850651272) (lf 864792845495894168) (lf 123710025162911) (lf 3490077)) (node (lf 125906229469349) (lf 17114292383) (lf 7047258185) (lf 3408249)) (node (lf 59926403964965) (lf 15906480269) (lf 140203773452463) (lf 102266124582956)))) (node (node (node (node (lf 11074183301) (lf 131953475846196) (lf 11074183301) (lf 11074183301)) (lf 11745452199) (lf 14430134419) (lf 1085497268139327664)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 93696104703966975552176150) (lf 119311441666201) (lf 8389501021)) (node (lf 121506572181645) (lf 68723839311925) (lf 15504007331) (lf 3359035)) (node (lf 127005338443943) (lf 117111478853765) (lf 1080992018976014504) (lf 105563317338136))) (node (node (node (lf 756688309946753156) (lf 1523770) (lf 756688309946753156) (lf 756688309946753156)) (lf 106114751766697) (lf 9003002018649834406084) (lf 1728691)) (node (node (lf 47832447000599) (lf 139654889193596) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558569) (lf 53332555767837) (lf 17114718431)) (node (lf 1826975) (lf 139100906021037) (lf 9003074083391570215076) (lf 3490133)) (node (lf 128104447402149) (lf 114912455614661) (lf 139104127639781) (lf 105563585773596))) (node (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (lf 12550840499) (lf 122609976533143) (lf 16443547861)) (node (lf 84628054252196339615170568) (lf 101717107974313) (lf 139103053652125) (lf 3514795)) (node (lf 55528894308389) (lf 12953542831) (lf 1908841) (lf 3457383)) (node (lf 1400875) (lf 8560262142083443753096) (lf 9298240007367613317292) (lf 1376296))) (node (node (node (lf 12013723795) (lf 125357748158536) (lf 12013723795) (lf 12013723795)) (lf 103915996995749) (lf 48934106505241) (lf 17114783959)) (node (lf 102814874558611) (lf 12685107371) (lf 1008928926708973726) (lf 3375401)) (node (lf 125905692565637) (lf 1144019870952112302) (lf 7584161833) (lf 3506553)) (node (lf 130303739125901) (lf 132505178579145) (lf 1144045712696983726) (lf 117659287601196)))) (node (node (node (node (lf 40134926082057) (lf 105565330604086) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 1531287651155116117) (lf 974899)) (node (node (lf 117110136316053) (lf 131956428636256) (lf 117110136316053) (lf 117110136316053)) (lf 12282388647) (lf 123709622395033) (lf 139104664527037)) (node (lf 990878240020267148) (lf 33538661785629) (lf 13134604257418583777316) (lf 3440961)) (node (lf 127005875364007) (lf 954875284611965060) (lf 16040943843) (lf 117657945423896))) (node (node (node (lf 1155085) (lf 123157785346106) (lf 1155085) (lf 1155085)) (lf 132504104607917) (lf 9003002017000365523092) (lf 958565)) (node (lf 100615985504407) (lf 3825655849) (lf 139103322218715) (lf 1040481)) (node (lf 11208532131) (lf 139101174472885) (lf 1612353544764842022) (lf 3473751)) (node (lf 128104447402121) (lf 128107132035271) (lf 132507057823949) (lf 117658213859356))) (node (node (node (lf 5435957257) (lf 1638472) (lf 5435957257) (lf 5435957257)) (lf 12282388643) (lf 9076770979996205891734) (lf 2023543)) (node (lf 119307280507017) (lf 101717107875993) (lf 9298167940976811278492) (lf 3326217)) (node (lf 125905424130211) (lf 12953510047) (lf 57731273498665) (lf 3309935)) (node (lf 129205167038635) (lf 15705260236) (lf 132507192090855) (lf 123156577386536))) (node (node (node (lf 7748434236364146507923) (lf 139651399532616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 53332287332377) (lf 16577650871)) (node (lf 120409073868947) (lf 35738222026805) (lf 123710025212113) (lf 3375413)) (node (lf 8412490009117514285188) (lf 1144016572148727966) (lf 128108608659657) (lf 3391869)) (node (lf 130303739076749) (lf 132506252353737) (lf 132507192107241) (lf 138550008840236))))))
set_option maxRecDepth 524288 in
private def p2446945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c3d988db0f821b3c50c48db830219943df86630f8a19843e5865f143613b43e385e50d71060634688db0f961b0435f86bd0d761edc3e087c70f9225b40c0878d090a11e450e418194421eec1ff896d08ca143426488e7099a1ef42d9846b0f7e13bc51186130c2e16842f185890b1e016c018806b144a01441d18343079e1a9c10284570caa0604073800501612896008801501ce115c1e74a2192da120423a8a1d8f7a1efc2738a1c92db11944b687bd142b1324283496d88ca120450a87ba91b71a3423288db0f7e11c423a846b0f821eec3de896d0a0e13243e486c30f8e28561ff850a92db1a3446d87bf08e21f0423587bd08ea1eec23c878d08ca28843e386cd0d8628543db87c912da13243d786a50d5225f42d382fd065a0cfc3e187b50f6209440ac88f8944313c427483ff143a1f2436387b70a1a131c4878a230bc228843094a23849208d402d4a218b6a28841b1805a94430924018861500d6160c02883ab002a0f3a50ec65309921a94507c5b3142d236e23288db0f8211f436586cf0d8a121c24487bd0f8e1edc3e487bb0f1a194c2078a0f09ea13cc50e85b30bc21a9c1c383630c26287e201805a943b194c47783df139e10da507c40f0ca619dc22e86b9017a17841ad8a0f11de12cc3528a178b860f7a46dc67708ca13b446d87c70d9a1b0c3db87c90d7208841b2805b0a16141c20084c9142d236e23288db0f6e1b1c3e486b90bc2239c28348db88ca1ae42f4836511b6016a50dc6bd0f96199c3d986cd14330d843db4a178f7a12043dd4a158cca1a34361846b0f92194c3de4a138c7e147a508c3ab0b0e0e9a507c12f0201017e1d8805f075d283604384830849282e2918a0991ea09b2503c5e904661852399c7830ee61cca4b6c34312d9281633682949407093c3e8436989de016a1b3c36706d2016a500c24503a927fe10e81d28ddf0e5429846d78dae1bba4fec16f050d27ee3688731084927e640e83070fd90db61b6836f00b527de42a85bd10b1253e12f894e93eb076c17d49f381321354329840f087526de1ab89b693e31b043e5422b8456016a4f7c3390d5127b632989eb89aa0d1435449e98d9e1b3444f49e786260bfc3f749e586c6278e1b2805a93c3074c09f81d493bf24dc21249dd8c9e192444549db847605ac0ea49d984ca098c00349cb93962034325881293af13b423049d582c20a224e9c23b0b8a185a4e8c167047607524e7c3e707ca1a924e6c19903a1272e326864f1109272636a8774938f0e9433d845e938b06440034905920a14fa3c2c7650f09270e32b83950a6927060c8825f055526f632189bc937f24fc13849bd849e0ad413849bb8ab6148a4dcc27111ea148a4dbc35900b526d63a687650e6926ce36a870491a7234c3a542318462016a4d8c7810e9526be0af8006935b07540e9813f030526ae0ae828293530c941868846934f096414149a58b8a1a9a4b6c65312d9268e32b86330a26262c21e49a188d610924cfc5c1047e0ffc30b499d8cee1172213c4b708fa109a4cdc25b133302341424997932e08dc11d8858932f1fc412287fc932b19442e586a6932710944c8c8e90edd263e17282e7100d26361ff850c9317023c0034989882601fa4c3c8130b12205a4c2c09f093a03aa4c1c2e305ca1f524c0c6550cb6222a4bfc2450c2925f627486a512f716dc4a6497992021bda4bbc09f0c620a124bac0d512e71c2c3c586e692e30aac09980ca92df132c21d496d8d4e1aa42dd88ee92d713543544969881e117a4b3c25b01260a124b2c093000d1c5636c87148f131e2c3c449638ea614f24b0c413000d257e47785110a6e0e7421589590c71257629e89030ed9256e1ce895984b609640034957825a01d4064495588ba116c33d83a892a705940bc800692a3024c0538006929f0984003494d8b920f7a4a5c12f0965252630c88c6928f133c4a2c4c107bd250e23c8872928309bc49fc6d90e1124f6207845892771c0449cc7810dd11b4e3c186d30e66107a49bc9150e0d24d60478413087524ce2358872926314d429983e7073d24be2b288788c0b088c3028603035a0544299492d814a0a22495c6710a7924a60a9826c924f010c03549258642248e0ac826c9243051c0d3491f8d1a1db436dc6db123b1d9c311491b8b4e1a6a48cc7090d1a1b643bc48d985ce0d94122805b005e236248bc15704d9245636b8736922709441374911841a08240a081e8921f12f4486c4c707bd1dfe3c0877e92171014284490992021db2483c67102aa062c28f853d120b1d24481c78b0ea524063c5870a91ff162c12381d500ce185a0bfc001000a05fa47ec76f0ee31b4439884228e3f1dc43b9871e91f70944127883906d6208a47cc26d11ef147c47ac70511e71d943a648f1849e09ba477c4c309a60f7a476c7070dae1cdc21148eb86c20dac1a748e98f021cc2473c4bf099a0f7a472c05500ae0dd2471c6d10e961472470c4c90d49237e19f86a691bb0f7427048db880a142a46cc1d303aa04fc0d348d7880a091c30a48d58efe234e3c0876e91a312fc1ef48cf8ede23363c0870082eb059c0ba8592919705740b68006919316140cc81d2918f062c29e48c5811a001a461c4c509ae0f7a460c395086d22fe45f88a50ac2229a45fc5690ab622b245ec82b0ad220ba45dc15d000d22e615782b90f21) (ReplayFast.packedGroup 6 0x2b6e05a844895b3264420f4ad78cea17942a54ad58cea145c31c4ad38b861a92564c6430d1e1a6c36185a715912b46476826e959f194c26a843f0872103c2524acd85c20a02565c31710b9036604180d89593185c45a4ac784ae0cbc14445278abe149c52440d981b224ec1374ac584a20bfc1374a6f8c9e29ba561c24f052d2b0626184b2957f18941434abd86be016a55dc5b904192ae62c588aa8883196c1438637087910e621c862908812ade04a8ab58116001a559c6450c421a6c376851e95630e94516854b0a2a0f7a542c659150928ee1278a3a955f055c556c24f04e12aae185891293670b1413a46fb93661bea399c6470d361ccc2114aa982ae22aa4b8c19112e12a9e05b867305292a9611e822d00b51e1628e86ed8f0a1d3236cc6d90dd92a8e1288157059209ac550c93b01b11b5636a874d0a452a7e19f8a9d813e0a1254dca97153323d41394a978c86148a54ac2cb0d19290e3218a430d192a4e09b84f8820f04c408349c993921bea548c6d50df52a3e05e807e951b242434646d18da21d2c5094a8b91a6284a544c665150f23f43464a8582de0b841414a838afa14ca539c08514e525e64bc81b09503192c2918a7f936a109253ec0c5055529ee3338832927324e439845278a4e29e64d886f894ef030c22f456b8ad6149a530c07514c129d623d842094e704ec00f80d894e3198c4584a6f810e1092536c663090229ae2b1868c94d305644554a678b1e185a532c0bb000d06260c4829294c712dc2114a61825a041a52fc7770dd71d1c3754a5d873214d252dc49514b31b144514a57860e295a105c33703be082a52bc25112510f9e1dc817103a214cc29a83e7001e0e7a4d7c171135d295606182ab14a703a4076800b129d294606182aa949f143c33d83a50afe1542526c67103160a4a145c58103990a06140862b0515292e3a5851e9493157c523c18b035929162788a229487233c1364a418986290251ec64f010e09d20c2c78b0e7505f60be8003030928ee324832104d9286603784ab0205257e0b881d08303060431d86430c7a18fc32087b10f921f0c3de895f099223bc3e085b70d9e290c353495f830219043de86430f6218fc3e1895f12a6024c209863b087e14bc51e495f830218fc3e1863d0f92190c3d8863b12be28f42de8a3b0f8d257e0c0863f0f8619043de895f0c861ec41ce89590c7a1f2431d84c9086a1f04144833f143128f60c0863d0f9218ec352495f830219043de863f0f8618f43e486430f6218ec51e85370c5a18cc289895f12a210fa51ec1810c821ef431f87c30c7a1f2432187b10c7616f451e4a43867e1eda520c411087d28f62db87c711de28ee36687b714730cfc35448db8a1e0e542bf85348f770e6c1ef43b98cae05c41ce8534830306042ab88db0f820ee43dd85750f8e158c3e2856f0f86143c51987cb0af61eb436087b70d7609143e486510b7a18442ef88e70d4928ce2f286750a960e9c514c4ed0d7127c6060845c8773236c3e081810aae28a424983b90f921b0c35d86c70f8e1f2c3db83ff13a61f141d585650ab61eb43e18245140e267c30b85bf06ca016c019806b07a20e6402849d38bca25f630a83bd86ca288a1dcc18111b61f0451484930aae25f44f883bd07720eac28a8a33146a1f1c2b487c30ca216dc298497d8302236c3e088e712fa1f2c35e86c10f8e1edc4e987c3146f19442de86a493a70ffc47385570ae2156c3d687c513a6091430a86170bce170c1ef850909d6016c019806b00a2005400983d10a8e073a4bec18111b61f042ab897d0f8615a42b8855b0f8e1eb43e283ff140e179433a88d70d7228c609b805a92fb060446d87c10ca21a944be85bd0f8e158436687c50f6e28c435c85ef06ca016c20085089453060446d87c10aae28a43e385690aee15843e187ad0f8a28c436686c30d7a1edc3e487cb0ca228dc328850f0bd616dc2a685a50a66064c0cb835b02d60792514ca290302236c3e0855707fe28e451e87b70d8e1b043e487cb147628fe2f08a34947b155c1228a230f5a1594285850d0f8a13c43e586bb0f92239c2d985df0c1d28e62ab86150c2e166451f87c50756156c3e185bf07be139c2854a298302236c3e0855713e228a43e285610aca156c3e387ad0f860ffc1e6839107be28e412286170b7a1f2435d87cb09d2142a51cc7b70a1a1b1c47387c8945327c40c088db0f82155c51c83ff079a28fc30783e707be28f43e58675145128fe2f287cb147b1aec3e48a3b91ce143251cc8db0f8206042ab87c70ad21f0c2878a310a96154410f85f30d861f243288a3791ce25f428349f18302236c3e0855713e20ffc3e385690ac21f0c3e2850f1466152c518c675146127c60c08557146e1f142b085650ab61f1c3d687c30b62185c30782450bc227c43db4a378302155c28a8a330a9619d43e586bd0d761f1c3e48a358b66183a519c5df0bd61f1c518c6bd0f9528be2ef85150a9528b6273841508b128ae05f805a945313a435c4a2782a209b2510c411086d2876119805a943716c4288853091b71b2c3e388db14331b3c3db496d813a10f246dc8db0d8a1f2246dc18111b61afc3e548db8aae236c2f285e90f8a15942ad85630f5a1f0c3dd82450b7a185c20189e291b7155c1b1836500b6288c30886150b7a100c3e1856f0f7506060c086610cce)) (q (ReplayFast.packedGroup 6 0x1e2c39d844491db0c8432485570b1e16243f488ab14660b2c59745ed848a288c3f484ef026a054c165889901d211ac04088ed04e90da632f86610cca199c53887ab113220cc2c18497160e0e9406185ed05ba29542308031033e0da259cc2cb12512cde30a8617166b0fac2cc83de9667005c0584b318f161cec2244b2d8b5a2c863618b178d7622d258ac94f05552c4e099805a960f125c33d83a515fa1364558c4a9094e1162538c66114e117b624f867b074a28b457e83d515620f7c27f84010bda2c542304afd87ca0f841e6492586be0d7402d474d86aa1f4a2d6caf315fa1d345898b070f4a16b458889250d861f92492c24f0cce0c84324815312521bfc3c5873b0d861e9c522887b093e2c044924b0989da142c580c40113c929162bd8481148525f62b28a46924b142c27284ed112a11ac22247a5856a0b2c3e845ad95fa2c1c589874d15e616b44928b2d0f4924961ff815314661e3c2c4849f148a142c30a8617094e2c223d2cafd160e2bcc3a68b130b5a24941ff8649064225f413686ff0e021e2c3c0870b0df21dbc3d2858916021e8c452849f0a16198c276868d08d62242523c667118d1e961ff8a470c2a2c843c78793149a1e92523c3ff044629143c78793148e1e92492c58313ad16b6324832112fa12d42d6892514662c5c4158b2f8b5e2cae55988f8962f0c843248667049e28ec521848110ee2c062d788f6946705640a987e093af2c044e949258afa143c51945ad8c920c844be89d7162e1db43bc878b0e421c5c3848b2b090216b404489250b262cc41278b2e96630c843248929164616c428885a503ae0d6c3e9868f05e12cbe32487d114ae2c92492c925165b093c1288b24924b0c843248929124a2c8c3f085b11602183a595c7d910462ca61278928962f2ca441186670d1a11ac4398a038cee28a24ebc6490bc2280c37f87010f161e04385876f162e2ca441188790cce093c0c583a90d1a0a5c232846b016a21cc33b89d696531204536868d164f199c4164b17962e1f62501c3210c922c9c044827504de054c5014b278c922c8c0a98a5714762c961ad881c9647251c3d6497d8aae2c8c4be85e5164224be497857b0ac61f8a590c5e116412c8e2ab878f0af615943cd87a507fe274a590c3ff093e29142858617163f129c58ec3eb07bd2c5e53687e2925f24bc3ec497d9602155c4be4a45893e29142854b0796261d3457e83210faa207c0a982cb0cce093c3618859160e290c2b8857b0aca2154426885707fe19d42f28b170d720fac2d88b1b894e0f7a589c74d15fa0d843ea82cb02a60c8425a864906d62c6441a82510d1e295c38087030f021dcc3b787830d361b0c2d385af10b221542028b1716362c4c3074b1b8d6e1794285885708ca198c5214b178aae159430785e510ad2c4e2be858910ae29b4426474d95fa2bcc324874d16260d843cb4231848608c2589c36105be19e458986650cc6214442b849509da030c0cc845d0c6e0aaa589cb1303d62c3458d82df0cf212d458b850309fa2c641238b0b07da1ae42f083df09820144008801301ca0a940e54b1b805e2c661b8837300b52c5e07780ed010202d406180bf10a2108c397878b0e76111c272850b080a0dc402d4b1385be1194240846b109a214401a8b03818603b23a6c74d15fa2bcc5818b13161a07ac3498269162d2b8602a802f15c12c5e28182e713ca090c017838d01de0d6c08c8352962b030402d4b038e9a2bcc5818b138d861e9a581c74d03d62c34581824313c92c46361882e961f06143b64b0d8d862162581c69304d22c323a6cafd15e607ac34982690e9a09145808b03161b0b9c1c6835b06a6046c4f28b0b805e01aa581cb01048a0c8425a86490f26199c15a824f16160d6c3ca868f0a16119458186170c2a169c1f585e10d360f7c3c384c10e421e3438480890b592c2e27684a70f3e11ac58186170c2a2c261f58b058bc20f7a581c5570b16290c0ac87a2960310144f2474d95fa0c8425a8649103e0ad4127874d0f6e022413787070e8e1cdc58083ff109a12042114b01884611942358b0510a123761ed88dc8e9b0ad43338afd0c92133c26083df16021c0438287810eca1dbc3a68b030d1a2c1e232848108d6213442883ff160b13b42854b038c922c0c42a81590b5e1492581c5570bc216c4288860f07fe2134519856310ad2c0626784c107be17841278649147624940a888550b1616c4288860f0a6613fc57fc6250d712bf6362886495f71e04398841e95eb00bc02d44e38b1214c226ec4e307b213724afc02d12bd2bce2428087059a2bcc57a864906421b1457c826f1556093c41f835510512be625a88ec95ef187c5684af5859a021c24284b50c9223b42d649e3890a12d404388ec8e67143c56b45ad864212d4324826f04ea2aac30f8621049e05440ac81530e66108c2d385ad0e621e043b7868d0d76155c4f1884506aa20ba4f1caf5080a13fc4f189b71091278e57b86b90bd2278a57bc62d0c4a19e4299882a95eb185c1228249136e1f4a579c321010e0b343248af304de2aac1278835103e1aec1b5885c95e7121425a80870c9223b2578c5c104192bbe28785110bed2bb60ed814e95d7189431381970bce1532574c24715cf00cc0e94ae58c4a189c2f285830a992b8e15a881e95c303b456fc0ef00da033a56ec03503a5) (ReplayFast.packedGroup 6 0x1acc522c14b13af052431c478d890212d457b826f0e021e043b78a6d0d1a20b42ab89d68ecf1e3442f89e30902093c15a84b50c9229143b38180948b093c15a86490ef21c84384826f01121ee24f1c32306161ed23c6c78d06b621fa3c6c4b506b6120412782b50c921e343e549978d1a235646a869a8e17278c385887b132e21fa4f1c82f1066265e4a3823f14891c2e385823f047a279445a470b86820e34240870b096a265c17389e3108a1e9c1858087167d278e4a389e3148b279451dc4051685278e12782b50c921eac42480870616278c1374997849e0ad433384810e160d044cb8845116a1f94185894713ca2914596804302a22aec453499786822be44cb89e506c610140218b431221265e12782b50cce120432488490fd21a3c185857b148a1a340a8876d16820812385c70b047e0d6c45a470b86820d6c45a89470b6a28ea079c6bb0d862bc406e8369096a192440f884d10ba0ad4127848101e61e343db40f3849e0ad433388590c92251c2f080f3106a1a3c1858b45132e090411787d500b615ec278868d0d721db433a878b10ae1c2c5264b458bc216d45a1861109fe155c35c868d0c5a1db42d28b418f16075c38b82f081e7251c2da833503be28ec2d28241045e18d402d80f305f52c26176838c96031dbc525c781149528ee4a381df1476082257cc5b5128d28ee19a8a3a95e32bc41b487f295e30374580841d0c92212c36286c30d7621d4414889f11460ad457887a1010e0d6c41f8af915552bc611f824f056a199c34984dd06820e34173835b13ca1f7c41f80430af60c2c5218b2d02a22bc444d4b078bca1842580c48108fa21d253dc5d90c21118602b805506fd116e22d862f08c1281e0c38292916319ec1d284608ebb127c200803111621d2a371c75d0dc5274e3308a7a933f11f424287a092c7055c3fd4927849e293246cc6650cce209a3e6c5c70c251d2e03583ed00861382398c70904dd1b4615a82cd0f251a564a387b48d17160c2f2861481bb212c1b484b50c921b1436186bb01ba1fb44178833105208fc4cf83ff168620ac5848947104e1ecc332846b0112108c39887810ede1a2c2c189d28d1720b42ad868d059a1e943c9858f140e236206ec6bb0d861b144258369096a192433382b5049e037440087f90ffa2c243fb846b0d161e343d7468b87fe13044a385e1077a2cdc30985570b1e16242d3868d0f9a1fec3b781570da1037635d86c510962c1c34588a301ba100c4f240dd8d26107426e83410d8a1aec4518b01113608fc5a1869508ca11ac242888f0f42037426c835b06c6171c1f6891081bb0d041c686770952129c22e89e501ba249a34ac6c5047e1aec4518695056a199c324868d0eda1dbc3c587810ea61d2c4b1858f0fbe055c59686991425258e11f86950c2a17642f2853b11391a562ab855b0c2a179444e468b96020ad433386bb096a10741ff868b11561a5426088b10f9611945a0469587fe08fc59b85570d2922c6253850a8d2b0ffc11f824f0c921a4c59b858f0b061fa4458815703161a543e584e10646171c13686130dfe176448ec78b12c51a560c5823f128e16d452686130e2217643b287570a791a2e15a86670d2a1194235868b12392c8e08484e0923b08fc1ff8b43128e093c3248b090a161efc253832301122cdc1ef826f0b1e160c2e386ff0fba224c309878b031617644b14695847e0ffc5a18b01049e0ad425a86490d2a251c3e1878d86461d9e0448ad08d2b08fc1ff8b43096a2d041ff8767010e1a5425384c10a16127c3c6469587fe093c15a86670c922cdc2ab858f0d1a2c8c3b68b2d0f161a5448e4b438bc216d43094b418646022459fc24f056a19245684b0796021aec36186c5096a22d444f88a7160e1d9c36186bb116a0da404480870f8e1e9c1a0835b108a0c2c59687e5132e2cee173838c965b093c15a86670ae2055c5214767849e0ad4333864908461cbc39b878b0e8e1d9c383826f0d2a188a580c6bb0d861b144cf88b5113e2c0436186c50d76267c45a889f160e093c15a84b50c922cb444a8b3b093e1e9c04384230e5e1e2c3858aa696771b1435d899f0d862cb444a88b5113e2c1c25a864916761e9c28584e5167e02243e389e50062010c11e806a967f19243338b3d88461cec3974b3b8cce021c05b8423165f2cc43974b2d8d861b1444f86bb116a2c262498b08960f11942358b091129267e11f85c10b12185c4cf840313ca228a579c3a508b129a605c80e894b704cc03f4a3b8092044c4ec82fa923702f422e48ed810e108a2d6c7810e6212d420f436995e616b4596836910951c3e007853486d30da419081eb096a192434982690d8a1aec45187ab10fe120447687e905ce09141c68a3b1066199c15a824f0e1e155c2c58a6914851c3e34982e7048a0e3451d870f06a626dc0178405161607541f6801300a11c3e419838d096a13041958119166e2124281868f01d202d4099829506fe1c3c11087730c221e0c48d4a3b848a0d541ae835f06a6016c08d8405161523b624086bb0642054c16588ed148a093c128883306aa2122476c6bb0c9219943338af7113220cc0408a5b05ba17b606180e886d30c8425a841d0c921a4c1b486c50d76228c3d5849f07fe142c27284a711da2cdc1228a230bda1fa427782ad05ba054c44c883308d628ec52ac6ff0e77))) (q (q (ReplayFast.packedGroup 6 0x641d04c07898e0fe42864c0580ee033a0a4c1490341300e25e84e90a0d300604183090c8609ba5ffc25505b20aaa5fec155044e16ac2934b5782aa292429386f70c3a2d5a3e6c0b708f20a643898741088d090612083fd0f992fee32b839517ee14d25fcc4ed12792fde313863308792fd62ec853a97e708fc19d838c97e316bc5aa4bef86762f725f6c7410e252e6e5cd87b297d7031420b89c697d311b42124be7868e02441444be588da108a5f1c5bf17c316c41ef4bdf8832096c31c4bdd871a08f44f24bdb90f6225452788ac8313094c0c44bd98cce20825ebc5e10d712f1e2768bc697ab160c5e9c67d0a2e06742a64bd1818e016a5e7c3050616201a5e6c25314992f2e24588709793143c2bf8532978f124c2834bc5882a18e25e1c65514712f0616a8b8997120e325dfc4e907bd2ef62428a80977716241cf4bb989da242c58c4bb38cb222a24a6c94d17652ede1ef85c310b12ed61fc85089767285c4534bb1902e16f44094b938b8a2e4a5d7c665088d2eb61ff85088ff71ff42de87fa97571f1c2de87c2975319543548ba786961ee25d2c25116c52e8e33388029743089c11487f0973f095416a8282973b02445cdc0a1000d2e6636d825310412e5e2e287f2972b095416a82849727172c4534b918b9619443564b8f810e2b125c6c5cb0fe52e2e0b98280845b0d0c1164b8986be288a5c3c513000d138e03780ae87230e442714b85872215fc2984b8386961aa239bc5230e6e1d3a116c22d0719258e0a98962970324dc23f4b7f8eae1c125bec55f0a3d2dee4d887248dab1b5439a4b798b6e0f7a06bc0b501ad2dde2cc85f081970aac099806d01952dd6474842096e701b4003447f88fe0214531407980f218e20d1c21d03452dc644881550fed2dbe2a58551043e17ca5b6c6710316157c29f4b6b86862da62e286aa8af3007c2bc81b296cf285c3fe4b658b9a16ec1ef4b638c9e021c137456b8b5615aa0b0c25902c20a0a5b0c00716bf096c048828496bb11745adc41507bd2d66319845896af24045264b5582aa147a5a9c0d712e628125a8c7130e8211223f7c7ef0f5e0c043da47ef86060c643f74b4f8cda0a4a5a6c6750bd6152a5a5c89b0ae21f7a096c12d00ea033a5a4c4050a1906f607381bd01d12d1e2f585150b4908ae11c822a968b093c3a3826f1683233438647ab8f56122c43f49439682250c3cd4b4188ea122c3cf4b3f962e1e842458874962f1224243879a951f195c544c5110c712896018840300d5230632b88c0928f023c547478d8f1a29c23c0c02500d51dee11e89b68ed7195c29b476984c60bea3b2c62b0c6e10fa3a3c24f0529154e12782928a9f153c31685528e8b16d41ef4009892e0022390c64115111c7633989468deb1c7437a46df8e3a1b7a029c74500a51b763a286dc8dc31dec37046fd8e421bf2372c7810dc91c663c087188e831d1c3a047298e8e1ca23b1c7650ec51d5e3b287568e4f1d9439346238ed6188a372c7690c45014e37280528dc31b8402940098012289257cc64b0a4528363278a0c95ef191c56c48fd8c9e23f2578c61915ed29ce23d8a72951311ac5444aeb8c8a23da483c55f120d251e23689468ad7192c2b544278c82109a574c58f15d12b062088ac0841716ec1054a138ab6284a536c64114d9268632089a0940b094c50249db8b16276a4ddc63f13752b262c28aea91b7195c46d4a418ca629024b3c65b12cd248610b89209433044450c4abd805e2492555c4ed0a0d278e33d83a50a95251e05b84468dc71b8c02947318ef21c84044873091ff00940e548dd831606ba419c5710aee229a3c5c1dd04091c6e390871a8f071b6c37f47178f161c5a3b9c513029d1d9e38387378e8e1cdc537475d8af61a32384c4ed07fe124c282422f848208bc02d43798172106403f437783ba053a1b4c37900b20dda06ec36901ba1fca26ec02f161603bc1f6801100a1037606e870909ba212a381c46b090a1e7a26ec22d0eba1372380c3eb07da082226ec693083a137425a835513c60d541b086490d762c843d58849124a121404382cd080a2bdc55587010e061e043b9876f0f061a342ab8ac88ebb107434984dd096a0d841aa89250eba1d9c35d89e30c921fa442487cb10fe0b2c04484810af62aac57b89188ecf0d84349841d11ba1374590802f06ba0d8416e840511920e3458585f70402184a3a9c78b0ea614ea384c0dd0ece23fc384822d845a08f455e4787859a0b2c3c7477d8186116a384c3410e120ab41c647098d860d8458b8b3f06161a3c1a08af1096a19241c682dd0e121a6c2d38341128e2be4492470986161a3c12886490efa1e1c3c587210e2e1c241788aab04da075c0438151106617041024b3f86aa0d0408488450d2a24942da8af98086101430985a104112bc616d838c9477120443d48ff91fe28ec1208b0c9477037458c8a3a957700d40774a119422153247fc76701ba2c344a388ff14771aec42e48ff94762c62419c78f02ae1e8a3c6c19d000d1d9e06e884b0d8a1aec1b088a28e970f841f586128e17055c45340dd86d203743f940f38ade1a3206ecaf101ba1074324869304d21b0c35d80f30e161d9c411882f10661ecc11f832301120d6c40e82510f1a0ab43d286d1071a27941b18405161600bc3a581fb0402072c25481d511fe184c2a181a70cba) (ReplayFast.packedGroup 6 0x33f64748cfc977714dc29983e5177534362d885329a17071c30846ad8d4e1ab4684c4c51851341e2d986a696270e3410980651625246e20b891a9a0b19d42a7854b0a2e0d841b181a09a0718fc469c8d316a92bb627684950a0d25ce4b982948e8b098c28b815b15d9171e2e38744826304c408e4d0181f612ca5fbc65717ee14c267fc65309861a92613c5a70b8a147c0ac880098030b9c01780e48f9b0b043e64b8f8566309a5b9c62716e525d6328897496fb19345be49178562245a557c64d155d175e1668c00858b0b145c745cf8b9e0f6c2eb47858c8e1e12679c66f19e533f6327842299f7192c212474785661d1a671c673088d11ce33984728f9b19cc3e64c278c9e309a607c671181d2b3e16d8ace991718746454b738c662dca4b2c65b12c9312616d8ce292eb000c4ba4c1d800631224d9c3151365257e0028c1c92b7195c4ad43e792be0f9a648c2b51921338632886a898a711a462949178c9a245a5f8c64517e12abe1588aae980309446004b8f8c9e2e3a660c239198133262ae8cc887a316341e84a778cfe29da541c50f15052f9e12d8be6970b143c5c243918b7e0e425d7c46b175d251e20b894696cf2d945b3478d8f1a274a53ec67f14f9334633f8cd098eb0b4c6704c6f8b0631ba5c9c5bd18e91fee5c987fa969b14545a64cf98c5a086411085a499ef129c27c4cf58df609b2513c8cd144d1cd632584690a7e1cd42124cf388d2192c2ae85230e921d3c0c28729122a11241d88425016a007404080ea99e3026c677c16d050d33b60ef82fa99d704cc0664ce9872a10f265bc5bb0d4d1bb6376869a84eb062c13a4c59819e03b213ac56718b109ae135861d04e903fe07f8265000a0f7465b82fa99cf18b4312853299cb0b344044c19833219f460c48ff848623fa660c16911fd2b3e6448ace8783118c1e0845c92bf16344af4acf8332161c66040a381462b3a671cc2d124930662c08c1899c30b343e74cdf8b6e1a9a650cca1007207425b9c437087600645b94cdd868a135c35545598c9a05642d58558804b090c01281d499b70b34160880299b3000c0058c4b0032075429a82110a1e069a66bc517032615324b8c00512e133561d0843e99a71dfc34d4cd1882e03142314125866a03dc0924ccf8aba14fa147c28f0a7d32d609982aa917332d445c8796999b00641cf47418c2e32e430a462388921d043114ccb883618e254cc5ab02b22a642ac47858f0a1a6a664c64b0a39331e20988cb0c6e0a1a662c43d08760f941d04cc3839a00340e9497184be25c21e8c02d07320f42660c1d30066249265fc17103a926ae12c89aa997b12d43544cbb874a0f4a4b2c965087532de10c81e68ab3156428f48b991721e4a65accb5196e207a65ac2c5196932e62cc85f6996f201c1598796996b22e44014cb3806a0752658c03303a932be28a85df0aa932b612f819d055532ae01d80ec995303a400580ec994f0b0c3ea82af0fa10b0e16182b1103d329600783a2994712ec5f24737890615cc39b4ca1839a01940e8407587ba168417d80750205327e04480830f3929f61308a7c993b020c1374c9b983628dc17e84b515a1326636586bd11452e0e32a8b82992f086410e814e992b19dc5e249a78cb205944d3499984b60b8c4cc4c9382a61f42648c24f0cce290a568c64f15a1323e0448720931b12644c6478b8b6a1e2a646c289050e0cec1774c8b8c3e2c06580868c98ef199c15a824f063e31da644c2431249321e25a86aa939306b44e4868c990b12045404c838d1a32063b789b11375273616f89cc97f30e945fc4c7f8ede31f64d8852291c3194c4704c7b855618dc4ce4c7989d2285a63bc159148531d62be8c738a1e31c632885308d5b135c2e186ac98df177c28a89e298db091417081cc98d7177c28a854c8357194c0d54c698ca2306a50fc68b18ce287a399c57d0e651bbe32b86ee98cf179433a81370d711cee346873b0ed93196346818b12b9318e50988d391a61a32630c7530ed9316e62d868c98bf1db45364c5d92ba29b262dc76f13622fc262cc671016e11dc22486710e7e315e3ab853e98ab13b422c845b082e04cc0644c538ce202dc2244b7b8a3a2dec1d74c51830e05440e64c4f8a1e144c0d34bf5826a033a39ac7570e692a862728bf493670b140418139154226ca626c56d02ae06b2625c00b002e0742624c16900920834101859d03d119a620788c08bb7156433485db0a75311e319862d14ed311604f844092eb144c29a85330b920e7a3a3c9750e8d310e22f8459026a01b40644c4187ca0e8a61fc09b000d30c66188530987b103c21b4c3b803a0eca61cc5150c7130de261843a986b0e5c4b64473816e11cc2234c338c2e183c10a85f696fb055c5be4c3180360e7a059c55d0165245e1278916985f130c35441ab8d4e16cc47786a881671cf439f89b10e4e1d5c29183b1035614fa056c0ad000202ca616c243071930ae3a087068e2724543894c298b660f7a613c087168930961128b5698471474610c9b5083d15e637d8578983f005c29a498b813a262a60ec25905ae25c260dc5bd0d4d2fd65fa86b892b70a1c4ad84409833143c2a84c178c6e10ea60ac16f1599304e481853e98232074347883097db2a9c5f6871c943b091c50e47378c96055c39b4c0f83162934606c5410eae1c42605c43b1813)) (q (ReplayFast.packedGroup 6 0x35ba458cd93014602a436680870cce199433188e109da124c4c68a81106222bc4598583074a366c4584a818146124c6c984ed0152021c331861f0cbe1ae454083ff0bca141425a84d115a20c543e24a8184d202a436680871066229c3858a80931b26344578b4b1165263624984ed0c3e194464d83ad115a20bc5ed82a51161238633286630cbe225c44988950b0617941ff8a350d7231e444140a98d8e1b3433386650cc6028c6c980d104d2197c054898d11c222bc44b88b3142b179450148e18cc6197c50a866510e635bc44a857b003e132432988e10d52171417e8d890fed263633286630cbe263444588af112e12645fc498d8cc6197c50a866511022254264898c815302a433484ed142a222c41888af1166103c246850f0afa17944ce82a50a99285627686b90d16221c2f288888d1713b42468a148cd30e9c4498733112902a634584931a6a02a433488b29a6b357c443466989261324334468b9102225424c80a98cae0e541ff858907ae0f3434583ab081e13b46c0843d133a002c03680a88d17236c345800d1a69220e2f285830c1d028e6c980a31b06214c44184850cce20a430f87671b470bfc6d0c36b107d360e0518d930d9e213c3ea8d831b3f1b1442d4d83810e1994428866310ae122430f86191b0621540ab85710e6e09c442686cb0e0e1c1442c891511e617942c188ed0a3e278c25a85a70c4e1a926c1c4890c3e360c17e87669b07194428d86cb13ee1a9a6afc88111122d2e1d287328147028c5a5885b0d8a214a5a5c0a3167f1b3c36388a095af160c56b49b3872e10e24b5c7770e520ec2051c0a30fad0a8e68083de8147028c3318d5e81470a8c32980d10c322cfc0518bb71136214c43a8b4b02ae007c4d987c112d6360c17e8d890ff12ede367884a81b321642d98bb68147034459f86670cca194c32f850f1b3e214c43a8829111e007c207863904ba097c130883f000e0bfc1ce80d901461f026cfc50f0cce1994329865f0d9e214440f840f0c72097c1308007073a2e4c6cec6cb10b1365e2bd857710f50a8e15187df8faa1b3c3ef42a38cc60a8c6afc85709ab1b3c44e42a38cce364c6cb848f081e194c30f865f0c320e944e3893d09e636646ce82a30d9e226c0ab89b909aa1f0404182710e0a23cc6af42a38ca6197c42a881f02ae26e426983df0bd614542aa82a30c7136762ab8571106620ac6cdc5e5054a153a6ccc3a5081e23dc2bf84d3169a0f7a6cbc6651b2b2144367888e871f0e3c1ef4d938cc221ba5e2cc6f0ca22e4c287839107320f7c4a78bc49adb187c445848310f9353e30f86191a9d1fa633087e9111a20040a98d6c9b2318640ab861f1415363e45184d10f95363603d84b29b1704fc0d04d8982a6089467a4d878bca153206cc61f0c3203626c2c3430d4d25a605a89689b070d344b5439386860e4a6c0c4cb1977103c47b43938c3e186435389950b4e171445588b502ae15b447c402d805a0e4c65d4d2d9a5a20c26bfc81f0ce2215a6bec137026611722d4c7d1105e20ac41280870b512b2e56588b68907120c3b3c76716c50a2e4d7828a9af7003c1d04ca18b0232826bcc437003210ea604c4370876273c6044d7791e61472650c50f135e0f9c6504d6d8c3e18640438d6d0c32120c4764d7580ce01a40e94d73872e0f324dcc61f0c3210ec04089b891ef123c46045a98c3e18640ab856d0b5223dc1384d71898210546804d6f90e6220439b88909adb24dc13848a5914a1cdc43c4d69914e35a443d4d6b873231ca06cc13901b135a639b888899eb187c30c8cf50365359e21d8019129d35963fd87ff0b8222ca6b1c3950871358644885cb0fed357e30c85229abb1dbc4748a6e958b02245624d5b85822a9a6acc31f11e12e3e05b8b8e925b196c4964d2182ae34826abc253052535560b2817912c1354e04d82809aa3051c0d04d4f827603626a6c25505b20a1a6a5c0bb055535260a9826a9a8f134419c86aa9a8b062c1484b4f84a62d3a6a1c26b096a0bf43554b0189022c0262ac67718a935064d88cc89a7f241466449278562249a69ec09f12b5346e2c5816f18d9346668c870496530ac45944a09896a14124fac15714122df23bdc2e10caa26aa19ac8130ae21f3a14cc8a502ae2052148c2990c3e0a42131c2630d8e0cd4425437d81ba213a19ac1db06fa0cd400189f504c61dec68d835b164134ee3ed80dd0f9d34e63ed8571110934de49d80d48cd719ac40742c38586201c15b88029a6b019401b45db9206176a131c37d03b6000c4fa833504c634dc69a86cb0d9a2d94355820909a21dec4294d37866a22cc5b286ab041213443bd89e910b134d636686bd10b60d6c45b4d33859e0b2c4034d318d8e2152697c50910c934b618b881e8e8b064c3a24d2b8d8e1f52385c7e50e16205a694c6cb1165349e329896a9a4b1b34459426384c6076c19a82fb025e0df400189f5045e346a3b4c24f154d0df60ed800313ea0cd4131804b00860f7c4db836d0a321da4097836706fa325c11081ff0b4931f663e86f89a471a9c1f586a893eb0cd407d89d913e934863218c8b04e1347e26886a89a3b18541f186109a37171c1044d1991e6284a0f1c1e30ed1345e2d885e10c2534562408cfa937f26fc3bc4d1382ca0a22688c5b30d551d7e029875e9a1f0b4c3e843bd877a0e323c2c5af0f09) (ReplayFast.packedGroup 6 0x18c2e8812702463074271420b85fa13ec42e831506260bfc3e58d8f100221243a283670472010c09180fb01ee001c0b4878104160fec1ef49b991160c2c41d49919052368c429498d85fe211a49cc83506121eda3f1c6650fc62142486c3451891097612e88a38cc621a2334c5b70a6d135633186651125097626a8d930cce19a43628667114613546c980a30cbe243441886cb105e09142c285e5160e34742d9825d0d7124366c9836109a923de0cc8cc3129d228e26a87631b2500b60cc840f091e2fac1d2858708b215445a684f30a2e001c01683de89ab135442548798b02143c1dc887889ab198c4f488a309a9149647a85249147199c45186cf1051228e0518d93111e16142f2865f033231ac58c86b9048e13cc68e83de911f16142f288d90332153c6338371074e287450f47e38cca1f8c46c4879929e18e23fdc7fb114e15bc43d47fb8aea15a443b47e9871e0f323f1c2ff0b530dac41e42998f7614d20a4c9911419028e05187d68277175c41b40a381460e0432f813b0292364c14c86630cce03741b088d9105a209427684bd121a17ac35c4299814604ec6c9829902920d8433388d909da2794283890b091a16a23c6c66510c51cde36188888533199c051813b053205241c080d10cbe1e3406e876306c21cda3c6c667014604ec14c814906c20d941b188d909da016c4858b108e6f2094207870b891a13b44ce836106ca032403b8aab18062a3c48642998cc2199444c8a7113a6052409d80a307020a6444680dd124a2c842be8249080a242c30a861709ce177c47b42998cc2199444c8a710a1e274c32f8657081e123431c8b2104c2097c2be8007073a307c21e41498276028c0a482990cce21e4333876309da1a2c1b0836506c620ac412873700b6208c20085fd8926142a1c9c3a518a90a66051813b0292198445b88ab0cca055c2b88899053222340438bbc85331324329840f091a26e20a4c2990cce21e433386630cbe19440a483930ec613b435c836106ca0d6c416850f0bd60f7c25f8415192a12cc03d810087271944266888e85331994330865f13a629c444c88b70a1e1944138888d010e12140a487cb053221fc2bd801f0bfa0e4c5788801096a054c67a8a37044e22d22fec2fd063e2654400429994e2143c332889913a6197c2498bc50afe293c1d28beb16de1e342db8d6a84e31324207848d0c72359c61e4149868a347a09dc61f0292021c24287e302761b143e084bb06462b4209dc66701461fa4334866302921f8c45182710fd2121433385fd027509c604382690c3e186414c82710f8917f645187e90fc605240438667014609a430f86190ec617f4365870b0ff609c65c0827091471fa433380a30cd21fa43f181490146228c24286670d9621e40438619131a1fec43d847f127229ca451c149145a146c3f487e30292121404380a30c3e18646ae8181096e11fc5688739063e24fc13881510d961d8c6b285fd1792194445947e98fc6052424280870cc2187c30c88a3116e1f2c25b847f15a21ce417e893f0fd22aa413847e3814627ac52c86670fc529663308a5893d7028c4f58a818cce0d844104a2d890a021c33188af131a1b2c45649eb8292121404380a30cc2187c30c88b7068a1fa445581570ae209c464c87070e0a22d448a88f3184e321c47647e98292198420e865113d621fc3548995096a1fa24f5ca710cc2199444c89d30cbe2f1464c88b4938f15ec2b8887691ef16fc1ef41499b26199c051814906c220923f1c6c50cd105266c98667014619a43628d930cce028c0a487e310f30d8441847e38cce028c33480a30ca627ac33384890fc604ee05187fb010604ec1b0835b1056208c40e801f06122a8a3fdc3610f651f8e05186670cc6227424480a30ca627ac134861f0c321d8c207848f0bfa271c05a86cb0e161f1c041813b1a6e09c23b1c36111b105266c986650cc6028c32f86570fc61d8c33380a30cd212243fd81488cd30d84414425d89e60f7a0a4c6570cce199433186cb0cd2103c0a48879115a1f1400f85bd1a9e0bf435341498146197c28781490c7221ec41787c704ba007c42283091a9d238632b84d3111f172435247fb8cce199433187fb0d96223c44ec3611059223e1ca850f0afe2e4c377889512f6103c26188f68ff72274447840f11ee130c6cc47e38cae1994331865f13d61d8e45088af112e103c0a48d288d0b144c31c414986c6143c2f2857d0c7215341b081488bfb0e942f285831a0902a61248403166d028e05480a31b2619943ee84ed0cc61f8c3ea865f0d72179436687e487eb1b1c3f340a98d0a199c33280a31b2602a4428881f0ff6213c1fa885b01ba1b0c5dc885887eb1fec42780870cca21442768667103e198c42b861f0cbe1ae42ec85e50bd60dac42c88350aee0fd4426873710aa19444708b6315e21c1425a87630d4a14242d385cb07e22e842fe48e185fa0c2468f87b687eb0e942498a2d07be13341fa85048ff71994428866310ae1a2c42d86c3142a2162054c61f01521fec18b876691630ffc44148a589262bca3fdc0a301521b3420e86650cc6364c32f88b111c213b43fd8d690d72179445247fb8cc6199420e88e1010e1fec4c68a15115d263630f865119351fee28d80870cce20bc6cb88b310f6194400f836b108a0bfc5788d89096a1fec35248e18cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x120e02a80e50763003401d40df85be066433e85850aa218d41558cb501be120a185c93704d508e618a826a8417196c143816d1989028e016866b103500b64518bd9005a364c32f887503321e3427689eb01860b7c24a8c7a805b199c016882080430ec402f8020805b364c333802d0d160d8434186870146199432f8d9501861f7c16f8199055629f412f820b06161b3c365800710b2161411c468b8f421a2c3678796861706646c986671322001c44d8b19061633040ac87f8841718ac31a81990416253a43ac0a30fad214e36288308fff1ffc1a087c88e8b030c2488a528147028c5408d928d2b006429a468b86c21e4a12ec3431329036617e8651132a1a9c35485b70fda230c18f87b2814700b4051878d01b212543cc40d990962cfc12e878d01461a2c367802d0f42226c24b80d910e91a2e3c68d930ca2282c4f4425d85fe364c33386cf1b4220a206cc57b05963642051cd930cce199432f89eb01460364428881f0186285442c825d0d86216a12ec4ed0d7217ac12e40d981b2028c6c9878d142a263206cc0a313d6364c32f80d909da1ae42f588e715d909762768aed099a2d7206cc9eb01460364165866504ba25b444845a982ae23e212ecd930cca0f9c49c40d99b26199c32f831505fe036427686b90bd609743d988c30a0d097627682ff062a0bf4061836b133a1a5431486a881b319942d488d881470b2c6c986670d16284442a857102ae028c1858745103d028e3458a1110aa055c2b882cb06161a2c508885502ae214c332885113d6364c32f82fd13e6213c50f884d01461d3c48a825d0d9612d442c86ab0bca1b2406c4a1f9422214c4f5866510a2199c40f8d93074a311c56b8d9c93e719944288667103e27cc1b583668d1728444298d9f0f1a28444298d930a361944365885913ee17943454a118d9e2192505c5e50b7a1a2a44ec657113927ae016879892db15c46c848ad85be066411c8b14913b0e744b648878eee02043948c3b01cd1f8e12486168ec7066464481d28e6710f4385c00f19891b2627986b88d17143c2be8b9313c6183c30889cf00d2102230fc49113e5186607480ef01822bd22b9c3370d4d120e50e88c888df183c233c0690c210f9e39985bd17260e9c1db888287272a3c3dd430b8c3e186450542a38546119c23d88728547220423788708047008c07742718062016a12ec61908f6107a11cc02905be066462580e4841716041f340a38c3215cc291402d859a00b4331866704e22274016825d04e2199c05180d10c3e197c3b183610726208c11c830b0cce197c051802d04e20974068876306c2120c41882390726208c30f8619081e0a8c38587b31056020c2b786c304de20bc10582450b0a169c58344838cbe0344051825d005a199c138876304720d841c988230c3e1a2c185c483104908e61b0823910620c2c592423989da0d8436482fd04d21ae41b185eb0bca0d6c4f2881d04720c243d946c98d160a8c41883230f6509c6332802d04ba028c33080d10cbe274c538889903321b24446848d081e09c445b86c3116a161463587e3180e139c1ef47e3959e161416d819912aa031c11888c9198600e4033850a84e31984364888d13a609c453846c98cc2028c01689d314e22b3c364887f0c3e120a364c2fd18910e4e2498392854712342658aaa841718646bb8704805b187c105802d0cc60a8c01686630cce20b412e8a7109aa13b4051865f091a103c49e845d0752031c364858f07fe287428284bd166d1b26016825d14e21354331868b115e215c36488ac85470a8c443402d8416187c01687e30cce0a8c41247e3805a274c12e866711b2207c34587678d8e20c2016c20b04ba028c30f865f03321f8c6c98665005a1d9c427885116c613b438389eb122a28344264767814606643b3498d8d8e34923b3c65f014609743b384ed13d61b1c6b6490f890a2f2a3b3c66501a2187c44087030ecd00b63328d930fc60974051802d0c522634428885b09da1234487498d9b261f8c4c686c70bca34924c6c65f0146364c0cc87e3005a189c4c68a2904b9263633280a30cbe225c4b785e50d9222524b7ca110aa900b63328d930fc6082c12e80a3005a214442d84ed091a103c487c99d121e1794586490f8cca21440cc865f121e1614586402d8146197c4c6802d0d8e0974276848d081e267405a861f0c3221f4245896f04de1c1c37580d502721f24265850692df103c2468081010625bc3e4490f891a15345e98515121e2dca4c6c665111f1b1c44b47e38416097430f865f0fc6263444784ed0d721794151884f0d9a22224f5c4930b0e0e945ac8550911f199444780a2931b199412e80a30d16223e428888f12731b3444a48498bd614542aa47e38cc2082c30f87e304e31984332889904ba028c32f84c90ca6123420782711af221e428b800717d630223f1c88d054712143b3420b84160a8c3318b268547082c538866310ae0bfc1b588428417082c15186671a590a8e10589d305fa097432f86670fc6207c276831506260bfc35c87b30fda20742f584d11a3e351c31485cd0545082e330820b15961d161b582690e8a2f3c18b88348e8b263442d420b85fa0974051866101a209a432f820b0fc613b434586b906d617ac2f2836706e20dac11c8b1886cf24e418a82ff0f6908e62688d1f0d56194428483fb00d2) (ReplayFast.packedGroup 6 0x353c69f834b170613143668d779a461a9c3678b3187be16cc44f494d92f625342d988a68ce719cc5984d4f9a7e353c3dc45fd87fe13b42fe4d7189da35c45828a0296c32d841b64c5798ae22425d6c5bf0b12183a5b0cd770982242a5a1cb4307bd2c362c788d684c72eb4251850680971fb43d982570096098c5868b609aef1ae42f083df176b133c5da4d6f921613046968b0497d3156c3468be90edd31ce2f08d6507bd273e4e785c918e535b612788209ad705646b4cc8b148529be383891514dd359e25b872086070c0c3dc4d658b86135c3524d5f88da04943d8808501aa1ba437588e90eee2f3c34686cd096a156c5d886a49abb1b3c41f4d538e42155c51f4d51869226526a7c6550696347a665c14b000a332a5f4c8e917d130de2e18c368adb15b4450c15503591f263e484cf114134fe363886c9a6f1b3c4084b7596ea1dba468c8d10d4d34d637f81850e3908be11786129a5b133c4854b998d1e2e62692ca1d1a492c360508b0c86630cc43dc4d298cb224c23e2c7cb0f821f1c3e28a150f7d3496019806a860b0c1441b4d039a06205a618cc310a65343611787f2949f293c4344d0988d612044394d05897e28da67ac2e50b1e33d2681c7b104ca1faa11cc0890471234646886a89a0330a43534cfb8b1e18525b4cd11142d2aa63f58aa916d133d601a89d0871f0e3c21b4bfb872a0f4c1e68067006e00340058bfa99e3167417d472b88c6255c25946e18dc21cac1f94ced8b7e14c2598c0b7166133a60418b4492cb35e44b24cd98a2234324d9c09d136509962e28264999f245c663cb41124d008e04e802292e7026c0bc82868ec3158c2ad88768deb1bd43b042b9857225cc06a4cc189260ea2547c1390f7101f603e8a8e8d2b1a544984cb184e20f3a656c6510caa204a1b3c3670f61329e044831511e11ebe19c83370f5d012e02587b2932315744c84b018ade2c022afc6630abd22ee32d88ba90f3195c43c48ad8cfa22b264cc66f1931231e33888c691cf0e044734c9b87c20f8c355428f8cde0a3a451c1331145082e32d820a9717196c5c549918c9626423b1c2db0ec52c0631f8b009813194c604455f8abe340a539c65714e522ee17288ba889719bc22544838266120a43cc67d10f122b62c088ac93eb19344fa4c998aba34fa64ac17119b11d1e0168746968b00b45a24a43805a290a463c55f118d19ae328866a971f19cc5c747358cde1cd2476c64f11d92f3e3208bce97d719bc5f54c35893a30d2640c66f199d239e08488e68aa700b42a945738ca215ca4cfc4fb133d19a632886688d9319dc36448498cea212263ec51b1ac91dee19f877a95eb0fa457a4217842e3542554c3331551035609c808501a9059e0b387f298f711ac44a4a518cfe294263cc4c11a01315e2d38cc898ab093c5b14be788d233ea2e6c4cd0b9a1aaa5cdc6a70d52348c468c5b311a109f6112815518fa2922132c4d1069a1aaa092c4d113dd012e3f6834704c62e6c025827d01f61304090404b8f660cc43f68263173605cc13e800717ce04940258264973b098c5ce4c47803e06c25cecb9d158e05cc00380f702422f9e26084cf04c92e6e3d98be717362b1a61dc58f143a32c402d4c37899a1a92613c3a3079d308615d8820983f0aec4114c1d857620c2605c2bb0f250b0e65382c30f9d301e01780ee98070b1c4044bf9859e1f5a5f5c46908892f6e3ab853a97b3005c00347358aba1cd25e9c55f16a92f3e235842297970b3c3c74bc585a21ea2529c25714a52ef63258afa91f305dc47c4bb98b82185a0d9c01f0af606ca380c70107da1d2c10dc21b12212e865ce87b88c37186c211472d8d82212a36fc6df0e591f7e51b87df172529be4308a6f0f31267e244899f0f392e2e04f899b05020a1431b825915da30d40034b81800e026c0bc828094e70e5453988da8c470544563428f8aba1b943118755051d2dce12d808d050d19a6288866896df194c2088c3696bb196c66348bb813e22ec209820b850e05bc10549ab981630f24acc55b0a75231617289ab16ba05b44ac88c496bb2d7414148c5918a0a12075c2e5011a105c05e80eb006a25525aecd5312b12d6600d8006969b130c3dd4b4b869a2da2593c09b17152c96060845a8d5b1ab4354426584ca03dc67683de962b062c5a74b1198ae1c42586c17305112c1e04488f095eb00541d045738b9615ca579c9bb10a92bc66408a6c95db331400d843c95af05641354aab84aa0b7c56b8aab11752b5e01a8029013e196c143815d02de25846624acf8e4e1dd2565c6410c7e221245dc09f0cb60a1c67888ba9557023405d80ea939b16044d789cc95530cdc3f54aa388060f5254ec1d7029d2a3e258841a95031904321880c94e705e40b289610879239e18188e694e3157c5f84a59872a16241e64a538caa0ccc1414913906a0d9c4894a2d8cae33a2514c6510a69287e31e863f1151282e04d828693e700a404a80e493d718f4321881893cf23a44d040b38c9602ca0d1c1a317fd2646610852292db196c54e49398d4e1aa46918d09113d23e62e0822f0419239e1b3880491870c543d748a389060a1a44dc08d187d0c5e18b886c90eb1aec40c47df87ca19aa3d0c6c510311e3616382cf0f9d1a2e33e8cac8d0f061c4e4430193ce201418087ea8d071b14436466b972616f41cf801b1505)) (q (ReplayFast.packedGroup 6 0x98e17e84d11a8e02845b441e3902e0c4c3fe418185fa1ab207bc04b01aa0bf432a8d1f0d9e1b3449c404b809621b406a831d0f7101f605a80b70f7e285403e404b809603dc43641118d1a24246ad40f7860a0352025c0d5062e012a050c4e918f1012e0258b3e80fb13b40c0404b86d6012c363898d0e12111a025c809167e035417e80f7173a095c08480d505fa10741c080d100fa197c33b86790fda0bbc0258b5f050a0a0c04080a10706001c272814105f60444131407d81aa034403e825705fa0e04142836b05dd01f606a825705fa10741c080d10142024400381e306d60bbc1418141028a01f417d41e38e12263207bc25701aa0bf4068831b0c5e19dc33c87c501ee133c26081e305121ba446541e385fa02840488111000e078c1ef47c581aa0bf45ce40f781aa042433c804b04ae0bf43e28289119603dc09047c581aa19dc3f6865f083a0344040838309ca098e33b826306d9012e17e804a86371f144c6404b80960c6c41847ed912e0c6c3fb47c584ae035420e80d10f8a20543f684a306da2d8435b8b0c902b0bf426784c107be2f5c2f084f109fe205450e8612902b166c678807d80fa18e23f6cb4906d91f162768b608f5f2d945b385b30ff91c261b684ed1a5a35c2374c0f700fe0dbc06646d9882a13cc22e4149805a1904242856f02921a32364c6410ade1a34284c76f11d2345206ac6c110de0b4436480d5090a1074068836b0f5e20da131c5090a0e1004251412593261a3206ac6c901aa2e3c41040d5824a035436486c711b2121431d8827112e315432886ff119a098c480876f0d9a154c3468895030e156c2b7889315ca21ca364c1250d8e17f643686551011111e1e0851b058a236424286250c760e04068886d0caa0bac40180b70bfa20542f286b909ca111c5f6818504a61db4402868d06da155c46b83348bfb02dc242855b0d1a1db44808185154e0a446a28c5304a6061c3e7880b100a2ba41b643c1995a2ecc40c4383816e121422389e70e790b164078655112d098e4488b8f10550356367886501aa04941c186c7090a098c436865110ce021c01686290c4a18ec27686b90bb208842fe84930782267445f82c517a21a342008a0911f917f601684850ff61a343bc876f127e23a45b18a0d11f50b16043863b030202d45a286c91059098e366881681ab1b3c43284850bf21b1c1c18443024a18ec360841d09f613b450a8a03030217642f48133016a016c36c8087168a17f428d865d04c60dac3648843058a1c1c37580d50dd21f12364c02d090a1b22131c1250c76021c5a2802d0bd2016c242882d1ade156c131868d14be03522fec4ed142a060405a862517ae1214384836b0fda19442fe884101aa24ec16247ed915e211c16288cd0ede29b441447099062194441546d9890a18ec40c88150ca2198c409855b0d1a1de436c80d50f621ba6268890a8dcf2d042a941818c5218940c046c98ab6318434645fd89da1f0c58c8bb5128a242a1e0c6290c4a22921c1c1250caa34fa15cc0850c8e328a092c2d1024904e62018a66824b2844366886b1a7e0ae433c81250212107461b83c1027217941b8836b0d7213a41ef85b30a2a1c7c35386a5116213fc1d386130aaa07cc14f8ccb03c904e60928109057234fc1e08c370c82121409c84d5163210141c183df097e1b221e0cc370cf213b45eb83df06d60dcc25f83c08303060423143c1882a2854276870909660ea4668810085f3118c1e083a885731b340928085090a0be446c86e70bfa20bc6bc8895102e02dc15c80d504a61ba442288e9066632f45e745fd824a23643738381186e1fb42fe882713be234441649df986e19042428125010a04e44ef83df1a0a2fa441549df8c8216cc1c186a507fe12d441185630e4117f646c85fc91a319d42f28c670d720dd410c8bbf0e3f16cc5a345fd890a04944f782530bfa20f21c1c5e10b6628fc309855704461a3438f83828fdb049446c86e70c82121404288d1104e291c25f8d050d5220ac19b83330fda200c0ac89df1479291e61b83df0b660db43528405096a354a468cc3711a219d42f286b9177e16cc35382f7168d234661b89ef049e291c19988d0948f19044078815016e357a4f7c485024a0ae405b88628dcf1b1c2428897106217f605b80d50ce61b9a17ccd3f070221ac27686770d7208845eb8a15186e0be41ba85fd02660ea45ad846285f330dc33b84ed17ae0f7c25f841509660be435448298bfa21f21a5c903148d0606660845c824b0b443dc86cd030204941a5864f010e00b469f8485105212d447e84c509ae1b3c346889f07be2cc42ab8b1918e6119c51f4829830212141a58d3f083a03444f78d5d0f5f29bc16241818d9a20a41a580871a7e12140c0877911fa24fc25a8a3d058a1aa435287b50f5e05645d548298d9a34fc092886b09a21a942d98d6507be2c64364c4e912150496366834b010e34fc1c08263024a12144f486c9096a13146bb83391a9e2b42364c3810d921b3c6ca8b8f10511b264f786a51aca16cc1ef86c9082a13cc25985e901ea0dd2131c7b318aa233c0c04125883a034426881250d4a2f1c6bc8d650b660f7c27482629af320bc5c788949a9f093c128881c978f19dc2768bc711ca1ae428486011a9d0d2e1a588088e571054279872a9a9f0f8c205434b9a9e0d2c36787c08697) (ReplayFast.packedGroup 6 0x9b25dac67517552ece2b78d68975717942c28b9a973b155c2ad867517371ae4308846f026e0db41098b1906e923de3bc893f0ede350c67e40d7833219f447b88c90556007406b4b93961e2d6a56bc31f15ad2e2616e8b88972319442db86a4971f194466f4815844e20525c2c30904e52de605b8a0496ef026c4cc800696d3090c58545cf83d6173a54fc65305c62a7a5b3c40f0cf618e25b1c21103412d8623a8a6a96030afc0aa8b0096bf0ac44784b5b8c8212143464b4b863e35225a4c1930a9d0c76183825102a615ec18e448f891e11625a3c3330d5127a619f82e1071924ee30d869a8a7314e44f441398a7204e2434c5391275068e29c81a28e8314e43a0485790ae21a2416c53910590c16182886885ff0bfc434483f8a7220fa384c70910d12cfe29c8b7685f314e417c471f8e3e21a24e7c9cf10d128be51788689663335c4344b0d983221a2539ca7310d11f7e3ef886881bf037c43449cd939a21a2335c66b10d11a2e3458868960b30e443444d58a72135247bc8f710d1220e441886890932124434487990f221a21f3c3e710d12c0e29c8d7e8ec71d8c43448ad915a21a24b7c96f10d10a2e145886895df32844344aeb995e21a2572c5391865278e4f1886895ab31bc4344ad198d621a2541ca8310d12b265c98868958f319c4344aa9970a21a2551cbc910d12a765ea886895372d1c4344a8f959221a2497c539125d29e656a886891b7236c434419b833621a20cfc19f10d1065e0cb88688a8f151c43445458a8a21a20c9c19310d106760ce8868874b0e9443445e78bce21a22a1c54310d117be2f788688bd717ac43445df8bbe21a228bc51710d106660cc88688a93152443446758cea21a233dc67b10d116162c288688b03160443445878b0e21a22c9c5390b2519f633e88688aff15fc43445838b0621a2490c5391241069629c81a48be314e42f841a78a72069a2aac55510d1153e2a788688a9b153443445518aa221a22a5c54b10d117962f288688beb14e42fa45158a2a21a2287c50f10d10eae29c83aa8bef14e42fb45918a7216421d4c5390751232646488688afb15f443445958a7216520bac53902e91a0629c86808ffb093c15a87fd02b23462537c2b5191d237e32a88de94bf16c43074a47890a0b043398c5e942b054c5214a11848a162c30b4a0d82a615946484a0986122c1a46ec01f11b91cae33b872a80df01bc0834a0783161f32501c4810eb927f6173832d071a090c4db49ef8b5e19245758ab3125127a611085f6936b00d44da442f885e10d4077417782ee14da4f3c343196d277e1a18b9093ab0cb467049b5892e2c0a4d2c38d049226da4c9c4c30f5d26361a28b3a8273100c02b858f0c2a32e409c4977802e03924a2c029197d24ee12285bd0b16184432880bb06ba0d842fb8aef124a0f6c6008139011e30c249cc5890ddd248e31f857109111a564ab845a8ad70a0414186350d29111e223856a921701540328c5881e718fc07948fb89762f3a47ac97112a1068e00280bb0345041e257810687d300541f483a291cf02dc0168b2e91af05c401248d1882e02f422f46ed8c8a1bb453848c38c4a25da45fcca919551bb62d786ec9163000c0b28bba915f096c049820a914b336c05b8ce8913f190c31f8812912700b4332880e90af05f409f896e8ab3156432188f50f61210e2b48d6a907f22443ee8893104e18fc13e482d90a21f543cb885710aa11e4169855e905314642ce814e902b054c0d648118432169236dc68f0db51ff632689228ff315c434647f78ace311a3f8c68f0f091d06032805708061d0236ac6d517cd1fbe3268a9a8fdb09644ea47eb82a22b1c18a47c58806185238dc2530e361c5414982f1030e2a723e0c32d0d4d1ec61288159060e09b23afc25505ae27f23a3c2f7043207922edc5590bb61d22244c4890d1903ce24580f28e1319d46c346e98d76216a356c6a90d4e348c2618b788b9b0f641ee85d08adb0f641ee85d488f711d43464447936a2f9a1c1c2270ad90d9e2b7831d859a122c521431b8b162ee218bc0010022033c6004265805a11ec325856f04c90c1633a8304862b21543f881550fa90c162a885550bca165a181ca790a410c064d88bf085ff254c46d42ef85de1f54169879685df0b445e5426598fe1a32131c5891545078e33285630a7d077e3af85dc8303012c43040d58b7e185a050c7bb19d901f64808a0680971b0443782d101aa0e0403e80a10096239c1b3404b81aa01f405087ef00960bf432a89a501aa0c0c366884481431b3405040f784a6356a050c0f700fa012c06a80a10d9e20fc17f881081430c040f581091a06099417f884480fb0dac0508a8f00fa035405081810f720c5469b407d8d9a012c06a80a10302078c0ef848505fa098c177831500fa1eca177c0d505fa012c05081e304c617340ef8693102e111c5548a03097e2c12131c6a90d4e12fc5b2407d8f8e340c03e80870e8d078e0ef88c30fd5077e18c83130f6106060c0804b0caa028406a82fd03be26944f441df81aa1b3c3e083190ff1060602586550142035417e86a90d4e12fc36682fd0f5e0c645cd87c68143012c06a80f70d9e1b340f181810c4e18a4050889f0b8a2d2c26b84c507be077c2f085a48143351c0508b6483030bf468f8181113d078e0f181810c52098c3fc83131021))) (q (q (ReplayFast.packedGroup 6 0x127c55d4dd387fe183a6e8c23505ce16140cb81cc9b9f048400881229b9b260c3cb82e10f1d30de0b88c369b97095c54f4b278f221f3c59388068fcb1f543f28c1b0fc13726199833f10692c9e63c881682c3266c5938161000d2b0e0168ac29b8f0ffc4f74dc591fa2d6a4e1c58d1385259632d8001000a024c4b2843f09320e822fdc33f0d4e2f0c69185b71b05084610881a683bf1db43b78777030a240c4d8872917d61124640853b1992017c1d7812b041e17ec0ef4dc38b1e0ffc1eb4d2d8caa34b26e0c58503322b42119c259050d07460b7865905ca000c014894512e6074411981a697db023405d8bec95ab19641728ad4952f26c454b49cd8ca6132435248ad915a02ec4e64dbf82b23242630c56318c22d826decd910f392e0617189a70cb2266c5c04db3892636ca6ddc327178136e61ff8db5110136de2748bd49b6b13bc2854db387fe13b42854247848e04e26d8c58f048a2cda6d7ccaf07bd36b628383e10a1536ae26686a49b530e9c2a544e187ca1382533c23b14cd369e276845884370d243534209843608226d2c4930a09368e27385049b43222435386a91a4616cc6c14d9f8d52348c6c14bff8cfa2ffa6cec3ff07a9306e32c8c1a9b3710142854c1b867e306a6ccc405124936562608d2e994f163c6534d93943a18526c8c4791101363e25f84cd07bd362632887de9b0f28d46c1c4bf07bd2c6e58d850a892f127c0618a4f074a116c0cf849694e701545394d8181860b740768031124935fe04f82e301d11c2e34786ec8883027c32d82e315da03bc3858440994b0ffc2c18493074a337c28683d515fa32926bcc6bb10dd0a6632b8cd90531230620884bd118135de2c487e9872a32ec50d8d64891f103c33d83a5091e160c3f44d7191ee1a322bcc0830af135be25484ab0cb214d40b2800704b601fa6b5c2550cfa18e252fc5df14bd2f8625e8be097ab19d45ea4a898cee2a225ebc6a913ce23ba57fc1dd0b7608124e9caff0d4d197e32f89d317ae23626b2c4c71abf12f41ef48e38ede169c4714d5d89d20f7a6adc8e109922e465c883de884711a4211430b8ca214cc0a8830b08412ffe05d8bfe937f021c4df8b5a9aa711ac4074d4b89021a323dac3f90a1909ae136826b04a21ed20bdc001000a05ea6a4cb0d033229f41d34d478aea1f626a1c2c10e4134de35e88889a5b0cfc5cf4d25810a0492546c661057e2a3458ac2bf16291ece3d980891049347e0a7807f000d1ed641d80890f6915e6164822702a615e45a54d199a9e34163d28a42821b043400883ef015e01c407f8cf107bd340e2568638896312c431c4cfd80961e6238dc68d0e361de2676c4010a1533a6481876d16b5337e1d284930799335e28584f114452b560b78b72892f125c277805b04e210041ea47e987fe126427383a515aa1fa2665c03113c933061ff809f05c603a42868135097a32fe5118b36886f129c256843687670b4c1d949ab881e26aa65ec3f9098e141265cc40513c90bfe24c82fe996f15fc28786ee996719dc5ebc4ed17ad0e3e1c785b30d4932be26686aa959b05b404d8acc995b132428283ff0b7a1804604862f0d7132ae25f8a92994f0ffc30b4c5589da1ae2587c4c90d5127be24f850c81af161406b48a584d2229223bc15313dd0ade23b867284fb0adc13e48dd8cde2c3a2b3c56711b9292e3228a4a908716ac42140a187b20282612c2b71849232617388c8871f12641c742af855e329a603c66f08892d863378b60975b01546924add8b1e2b724dac2e7180d1ec616e89b48ed319343d842b385661da21fbc3f7175926ce1598c5490cb12744d944fb8d2627aa250c4fb0941137e27d84de89b713ec26d44d989f61362252c4fb0949102627d8408881b13ec206440789f6101a27bc4fb09ed142e28588648a0f141c43245058a0a2192286c50d10c9139e27388648983130443244bf897e219225ec4bd10c912362468864892b125443244938926219224fc49f10c9140628088648a07140c43243fb87f62192202c40510c91006200886487ff0ffc43244ff89fe2192277c4ef10c913c6278886489d713ac43244e989d22192276c4ed10c90fe61fc8864898f131c43244cf899e2192266c4cd10c9132e265886489a3134443244fd89fa219224dc49b10c913262648864893312644324a358bbe28d2651c5b70ddd328632885c9155131e61968c73848a2cea59ec08116790ece2bd848b003e0ecc567cacf0d192fde48b8b7f118d2c3e5fb8b0f16c131be37d881495bb091456e4a6b891629aa636c58913461bba5fbc47508890f4e16682c70f2d002e2c4839512720f4c5fd8bf70016268e1ca849d1345232655e88c898d7163c6594c6784c2352a62fc25505ae0a1a49dc77f11d20c9425d893a98b3095416a828698a705740c9858518d9311e12c815d05c20a1a61cc287070a0a2261bc58d14b930ce12986da98330c9c1c64bf18b060e9a5f6cc0112491d8e2c380350ec52ba60cc82db15d224925f4c3210b5e1ff256ec2e715b92f9e287863894e702fc45f478589761e12219c433050d0bfe17f809314e52a0e2de8a8292e70b6412a8972824b19040924bd58bca1ae25e8c5850a9d0e3e32988ef071d2f2e28a85df0b492f262c282450b66177c3084bc785ce10a42168abd01dd2efe28b867d04be18e25dcc2510612) (ReplayFast.packedGroup 6 0x2fc4254191811e26220b8c65b18bd05164e685c30b66357465641398b56147205fcabd02720b7c0c880bf018619fc53e87c713822f6205fc139028a0f9405d80bf17b2051416f80ee817f064416f835f0462074c05f858f081a05c205fc2df06be08c409c83fb017e05c40a283e5017603bc0ae815f083a054459986c5131a22a443e8cf3112d05c60a2819105be0d7c11881d302720fec0b8815f03c616441b0829f957213e42538925080a14320f1c2df0272051407783e5017602fc20e817102ba2ccc16f80ef1892249408c8dde82e304e40a282df01de005c53283e4828b064416f835f0462074c1fd8139028a05c45f680bb18ce0d743e383610c5a1894045835503c617d414f849f0b2205ac29581e50b4a0e8c400429f881a078e0a2817101760d840c880bf083a2b7425081e2828b06441af8231017e107409c80030286056c0af815d028a0a7c56e8361094236640f18c49124a0aa4585842300a2263408d865d1a5e340c27c429f8272057c0c882df06be08c40e983fb0b22103424f417183220b7c1af823103a602fc20e83fb0272001c492817103860f2425084050b21064615281908387004c3c04191989204e43e3827f054e0a7c1aa8361124a005c16f81b5036e064405f841d038626b455b813904fe0fec599807306a6194443486391bda14a428883a39b1e1a920e1c139036a0b7c11681fb1616070c3628d991641070e45b86bf0d7a366445940bf83860f0c1d180bf000e2fb405d8a81101a1f1c1b0808101161ef444683fb0cc604e40a88355107609443e186910f0502fe0e1813905be02fa1d1c3c302720b7c1d180bf802e1f1c05f8231054a074a1e1c2df191227821d1c7cb000d070e0e1858f07460f0c20683fb0f620eac24e83cf080224921f2c2df01d90f0e24e858f07860f94206c3611bd9101e128840687cb0b7c217850c87470b7c1fd813903861ec42c7858d081a22243658857093e176c05f83c307d20e8c5b483d907ca2c6427c85048bb70b7c1fd813903861ec42c7858d081a0eac42b849f01760f3c46580070802056c58c85db111910361d5801b002e103444486cb1575103624e8865116a26d41e783e10819176e4448885101a176c3fa41c3827206dc0e183fb15322ad447d8171002616441b0888d0d7e24946cc8b0a91f704e40db83fb05be001c0a1815b02be29442c88361111a1afc35d888b124a243420288fb16d12ad616f80bb14fa0d8444686bf03c634da54cc76315321f2c16f86bf093622d404c8ab5000d2ae66cd8924956b04e40e183fb05be056c0af8591124a101426ec4dd0a192a6609c82df002e22d4464c6bf0ec522d624d80ee8f9702ec04787c785be03923e1c2511709078e492824302720b7c55e80e5002e31246cc8b0b03f6045447d41398ec6078c09c87c30d7a22523e1c76311920b7c55e80ed0d7e12523b1c36110dd078e1b0886f0d7e0b7c1b08c490f9606444648abd01da039409c8245124a12546cc8ab71616004421186bb00a20d0c44b413991920b7c55e80e501021f2c0c38c4906c20fec09c8857070e07545308a9903c621fc45a87351571078e3b18a6105be1f2c4648abd01ca04e442b835503221f0c422887b03c62fb461f47c38ec62a6455e82df18920fec1b087cb1192039409c8857070e24942218081030e366458580110f86108c39a805106861aec43e47c3956a1d8e16f87cb11922af407281910ec5078e3e5818715320fec46482df157a0394040873514c231241c381d503c61f1c3e141e38d220fec3e5818705be232455e80e51532020453081e2956b2af416f8c4906c223240728139070e075449284431b32162c35d8b0b1152004411688fb80a2108e1f68dd483c71cd4320866f03c61d5447486e5084623ec12884b51032205c51b881295332af416f88c901da04e424d886094c30d844f9c6bd10dd262e48181e292df1af443f4857806a127c076413987f631241b08857124a0e1c09c8dec90af110c46482df10ae249401784a101d9215e42b88c9854a1f2a42bc7cb032224944c58c008f9731241c38dea8ec727cc55a45f3894e13da203c30715310fee16f8199191237a455e83fb17da232a1fdc92500ae22b40a88c891192066433e82df1bde2944155836101760fec0ad851710ae17cc1ee8599080e1d8c3e5480186a631223e5cc8911920d5416f8c4906a602640778ded09351d8e33e8653160a2f1c3524407991223243b1841b177e1974435898d0f950fee0cc82df1bde29441b0867d055602ec4928057115a054464488c906aa1d8c5ac8007002e004c0b4878101de0fec2f983db07ba101c530849b0a06047c43587cb9be21af43e5881b10fe22644468801088f022422343fb85be03bc4568c891192066433e876312de189c28a83fb0ba2101c28186a51be637d645a86bb116537ce35e8b21116d37c635e88aa87f718cc31383e107f610fc2504def84be098416f82a117b203926f6c6cb0d7e22d26f5c2df1bd32af40e54de78c860ad45a24da7891a103c33b8da69bcb1254283434f83d60d3a587c653161d378e200805a9bc313b46768b189bbf10042864ddd9202249a185c643005a0c2c2ab8a869bb7054c2bd8a429bb334bc28383ff0945375e24c83ff0a1937561ec83f9152634ba5b7c49b16dd24d624d84c912691f1e2c587c69577)) (q (ReplayFast.packedGroup 6 0x21b431f85650992194c4da80811376147455781550b4e20243f983490d552d9e45388a9110a21dc448838f8992194c207838e96bf159415f8667152e1a32261ca390aca0afc3338b2709122d6c4918a1f113e221436788551786237c261894c94731b2c366818b0aca0afc51c863f118e2ff4432861d0fe61af443686df890a122c2328b5f10a2217442686df109d2d7e2428343161e22044468a7d121d28e60c58565057e199c454885512fa1d6c481893f0eda2d6c44284c90ca6187444889b5010228e4409889f16be0bf43544a398ca628e230ec9030eda1d6c38a8667016e11e414b861d0d192d663cc863d0d861b14432848b08f235e4435885f1b66218a5a8c85110b221342768cb30a0a32f46af4b4d81a606ba599c58917f52cb612c8d12964f1db4577c90312f9219615f886495cf0d243f94ad9896a1c8210dc65504360d242dd8d9e95a710042514ac789ce141a2bac5751a952b0e5c78d8e8d47194c3514247848e161a20fcb7f083d2af62c58c309573195410d424184821fca52ec58313c526be32d8b6692b305e42bf8a5c8a27103c2098961074e26bc28948a18c2e17062e087f28f6f22444078827165a1f72378c6530932132466a46e3893e33b220fc66312b10f9e1c0867517aa2b1c2f284ed09d2203c44983e7141e204c44f89cd0f6e2e7440687cf0f1a11ac34687790ede1bf4474841f096a1a9431384dd030e087402d84050c2608bc11188a10fe5134e32984d30d4904f637186f102792a9e24a840f08812a862668d86953b1afc4374a8d8ca20cfc1718999134e254c5bb828080e301c4133472789821c9a501c3ff093e371c4f0c4a70a151f7e5648651146e2d343ef493d8ae2219a3e4c0b7154e11b45a847a38c2e34bc2758a2282c7058c3f94759945a358c2088b1c8db7012c3d146498c9200b436d474f8f3e012c44046718ce2304a3a0c93f169505ae0b587f2881310246ba805700ce1cfe4f081a68e4f0f7c26687c88deb0ffc66b46f395b21a32282c3ff0a091b86409856f10150e3e1ff8da3071d1b7e32984c9187a19dc276893d076e141236ec32d161d05de0bb87f2845b08b43f945dd9a920664577453b8992356c27485068a4719bc0c2890315422faa22acd571009114611f87f28793134c569427b80aa04d445f426394e21fca10ac9070fe507e62c48651093e31a41ff89cd0d4a185c30784d1097e133410a83df19b2178451a85110a1607e4131824b00b60f2427783aa84c7162402a874109f2098c22a845708a203b4073863904f601c459943f387fe160c66f4329871a1184099821300b5083e1a187f2831b194c5eb413986520d0c423412b90322c9c402405388ea198c31f856f00a6148c4c487490e9e0aec16782d112061ca436e405388ea198c31f856f02aa04ac029873f030a1c9c3b68b6105760b4436e412b88ea1b3c31f856f0eb2240c394876d075e017c5b086cd05a200861f986df0041014e0aa84750cc618fc2b78c810a76083c029805f0e521ddc5b086cd0d820aec2ee86f50319014e640856f0cc614ec107815508ea1b3c31f805305761a343b786e1136204e2029c6630a76083c23a818d0de61124029812b180d1b8623a86630ade1db43bb81850e520ebc3708c0702561122489c48d12791eb63f387dd0f1e1eb430f87da8dbb063401086dd0de5243633c8677104d1eee56386750bca18445118b9a8f6f2b1c33a85e50b0a2eac11886108ee7159454645738c9e172c328853f0f6e1a9c352857301120bf425a84bf099a244c1ef86ff0e0e23342888901122a1dbc1858bcf0a661194428884d0cee13b46f086b9103e154c0c585ea8a670b2c01686411405119e2338408873b0954319862f081e104c20889530a6614dc3dd8395073a001c1d38595033a24343b9442f8a2e067433e8a9d085d1b463688808956b2ad44304ab784a2376a55acd27068a212a4b5c01f12d52a6e365886a953314543538d230ba12a5e30e8c0e94fb124c2768ced13c929e624f80ee92cf259c0034a6585c6027c510c03101dd0e5e32d8397014e10f24e1c5070a1a13c46f149c18992375a4dac40f091a10ea4c9c40106d9230624c88c0931b178417b85a493170ffc28549898ab6320a486c5a10aa923ee54b876e856f0adc3b645d38a1e14d429b857d0ba523d63158c1690d30924035456b8cb215aa432c6670aca31922f6c6250509161e0cc85870bd921262cb8da88a7f194426886a4831b14ec29f820f031920ce20784130c5e196c12a82d711960a1c04f88f490031aa44c986a68a27144c4e142ff87fe126417f83ab14b11fd63288be68f97062c56147c7826e17ca3dec4c308223022351c4c31441051e35183dd0cea17ac54d86b9026e1d1c0a6800514f2051c42484510be6132420d47b193ca1adc6cd4247848e24923c1c40317591df628c86388e1334bc28584c9094517d62758d2e8bdb0b6c1af892504622b9a258c4b10965176e2c783c8880f19342034591897e34ba26ec7090bca160c217c3a70aa9108e2ab85650e1220ca206c2d9092a17b21fdc2d901d10f96017806b01de137408b850c879300d424f8d9c8787262c3b642a789660f7a0f1c6c110dd06560f1886301860b7c24a82a7129e29440ca81990746016c42b813707521df21d1c02f01d90a9e431849501860b7c65441e38d9e) (q (ReplayFast.packedGroup 6 0x6bc4358667057e15940c5863d0c0a08fc42f45418cce0afc2b2818b0c7a181442f423f8016034c2b28667093e0ffc52c87530016034c3a486c70d7621bc11f8bf70d322df211fc3ff10aa371c11f84bd098e2d0a0d7c86b0cce15940c58229035e14fe48e86f68a0b24a413ec91d0dfd085632b8633186a268a0d7c1af110a07e623581f8835f199c15f8565031618f4302800b03f21194235887107fe16241ea801d035e06c40a98223114107e631e8864828b0eac00580d30316159415f8667028a225c45981f913d62064302887d093e0ffc11488a914b208544454229918e1d6c38a892683f3225c00580d30316159415f81f910b60b8c5f987f30452287c45488c702aa21943ad846b0dfa21840d7809f003a22d2114c00b03f2216c06982e3112e062c2b282bf0cce0854430849b013e0bfc4ad88b510fa054400e84750eea06ba10ac64108d61814346887d0ede16b46e341f9912e07e429f888a83f3225c005818b0aca0afc33381f911520bfc43e8a970c0907e6069809f0cb60afc463875b0eaa1c544d88bcd108e18fc2b2827d1376188c3f9414590d605140fc86c1042a08a449344f595e22202114c643049e002c0c58565057e199c3868711120223343ab876d118e1a34114860508d621dc42684f510e108a6321885110e6224429b84810ca213d46d0421580160ffc069849f0d5e14146e341f9828a002c0c582bf042a07e446388650eb61c545a786c10452203c403880508d61b7443042298a82002c32a89c110c211ac114454181a6062c2b282bf0cce130c32a8541045308a442887c110791506302846b109a20e46e5886083f3002c069818b0aca0afc33383c10a8216f435386c103f2130c60d88510c0a2132261c80f0c0a202a0fcc00b0b7a273443080d30316159415f84c303f21dd419f8d528a831abc448860510ee127c1ff850d0a0b32ac28542158aca0afc54b41458016051444c85050016062c2b282bf0cce181443f8215139a2234269846b11561dd426142158b4e16f42e2821511551416320863f10c222ac2de89cc828b002c06981450a8216f428286410c7e227c430894d013e2dba282c5c50fe616f42d3800b01a6062c2b282bf0cce18144838877129a127c25f84e90a0918164ae8b608acf2574346454180162734430853f8c821476235886489a718fc1ddc86508d621820a2c00b01a60514440864104520eec35386ab0ca20b1426888910f7e231c044875b127e2aba1ddc0d30016051444086410452062c2b282bf05fa0eec4488a370a7e12d426684bf0f7e0f7c2888437101e2c1c044870506162a4424084c310e510de28885e10b4a19446a888b10e8d0eee17e88c717ee1d6c407871506662f3441e42298b4e16f42e282151121051624d81448017034c0d4856708ca11f424384710d9e1b1434486cb0d7e08a41d58851110221cc44b889511320eec407843705fa2fdc44885bd001510de32988950d4e31a440085a7120e22421ddc2e3067e0ef2114c6cb0d8a1b3c2b3848708fa119406983bb0a3608a4430840f113a10dc40c880b102e2ec46364437813e10dc516887c84530eec35f86cb0ace1a2436286cf090e11f423280d303160afc33382290eb625f2114c24f0a3624fc38a8297016a134c207889d045213d4426885913ee31b2114c40f113a195c43e88b711660e544d1899d045224e227ac6570a6e1ab2269c84f1116222429b8c688777159c23e88610aca0afc33383bb016a062c2a0875b0e2a0a421ddc40f0d7e1b2c2b386890d8a1b3c23280d30316159433385410eb61d5438a89b10c0a19dc4ce84f509e6117c1d483bb10aa22a4453894d0ca6187c4f28a2309a61a9c61a8a25068601421ddc3bb124e20221ddc3a90aca196c04f843d077626ec28e898502aa169c17187f31572216a302c85d116e249c40d82e3067e2e2a2b3cb2716bd14de17e834312521fca21bc537151a2162114c43717c5034e2b282bf0cce1e6411480d3164e2a5c24445379836212a126c84b101221ac60d886c8453062c2b282bf0c3a24aa069c3490f32159415f81a90cce034c31e86c3164e35e45ad86c70d1a29ac114890f111236cc440422988ca2d4411483a914fa0eaa114c4651b4e250c599889481a71e6411484850ace0d240698861099209344a188c111c22e42126c4c919760ea46d386bd0f55034e3cc8229090a122c2b383490316159415f8667112e21f44458395118232ec32b840f098e0f7c12680d30eb61502069c5110e2a1bf414b80d3036206bc11381510fe616e429b424d849a2a244f942298ace21b415f85650f321dd41a4866704522c9c2cfcb5b10c108a626482290b3e23046ad459f875221cc6d3896e8453062c15f87f7044e08a43f989df1095159e1a4851b0f320afc0d4828d0c0a1dd44a486570b3e0eb42b383a902a221b42648a37112a1654207848d136a310c673894d09ce1a5456049498f320d2430288650c8221823bac565057e199c37b8a9112061dd44a4868c8c0b122c24288610b3f18142648a370b3d181632b887d112e35dc459459f912a32ec43d44c38b7a16241ff8651146e185c3078d8f0b3e18121a4c7990aca0afc3338aef0eda2d6c43082bf0aca199c577876d16b21e6451c84c316b62d7c232848b08f22d9c31f87490dfe0d2444a8897139a169c2e282148693) (ReplayFast.packedGroup 6 0x116c1ef83a91966264c42241618aca0afc0d886c702c106c61298c0e835f0c3c34782530316293438687110e321dfc54882f10d3607bc0f681ac82c3002c01580c109da034c24a81610a1627941ad84050d8621120b0c00b0056030427680d3092a20d41b686c30a16101442c40c1828a002c060816110de1af436086bb10b220d442d86551b922d1c6838d8e82c30afc1298a4d02631c443ab897c818315943338131028a0854015800b01a60afc0b080c1164206bc1e08df30bf637c20d7c8a7151a37d2060c2e3092a06a40d781b10492288c06088be83630b8c0d4828d183211846a280b5117d06be171849507fe371c2858db509ce288c59b8c190b122f34420416181a60514005802b0a3605840d78aa682c30afc0c580d3028a231c3ad86fd02c218fc43282e30702218424081af10f621fc35d8b1510fa37244d28838835f0afc0c580d3028a231c3ad86fd02c2002c01584950362141c28583ff1bea12fc0d7416185c617e41c18df30fe6195419f81608363002c01584e709de231c3aa89b101a6051417182bf035e37d45f98a230fe630645388bcd108d06be1718655067e1a9c1c685a70f5e088c5ab4145842a2022098cbdb0e2100ae00580d30316159415f802b02621b3410d81af036207e442882e3101e093c3218229028a1bdc48188c71122194413e4145902a31340a24229868614dc63787f283f306c401586bd035e002c069826d05c608a417f8b0f06861fcc0fc82630a76206a17fc0d3036209b41718a810775098e131818b057e07e41c1881284fb33846918b8f1b0509b601582278d9a212a0d8c2270056086c366800b01a6062c2b282bf0cce0a3413181b1003a09b414b80ed0936127c4278c5d109909b610d856503160afc13181b1003a089c069828d04da09f407682978266033a13ec02b0d7a002c069818b0aca0afc333849b093e218462e887e84db086c2b2818b057e09b413181b1003a089c0d7800b01a60a341b280cf01da039424d82290102218456c8bc284db089c10d802b0d7a1b3400580d30316159415f828d10a2226413181b1003a0d9406780ed08ca126c43286411101089e4318565057e086c069818b044e098c0d8801d00da08a613181af0aca0afc333802b0d9a002c069818b0936127c54084c30c0a2054114884d0fe6097443b406d81da01b4077426383161594333853e844f06bc10d802b0d9a002c069818b0aca0afc32a899b16e624d419f8151109e098c0d641af843600ac35e86cd0262002c069818b0aca0afc333828d10b622dc0d787f303f220641718365044e09b405a80cf06b6023442380ef04a600744bc829684db199c15f85650316034c0058131112e089c01586cd10b606bc3f981f910320b8c10d80e901da027c00e888b0362098e2358774844f126c24f888b18ba21f20fcc18b0aca0afc333853f102906be069800b00561b34098885b0d7a22dc44b8565057e199c1d5818b03d609b44f58605035e07e41c48bdc843700ac35e86cd0262002c069818b0aca0afc3338223044e1fcc131821b112e216c45b860513d609b61718bee84370eb43f9856504da09f410d880684fb0d0c587838d10c20b8c32084c284db1fcc2b286430c0a21440a28343161e055c27a42638056089c3f986bd0d9a04c400582bf04c6216c42e821b100e08a442a85cb0ae6273442742638056089c3f982230d7a04c41d5800b01a606bc1c682e303f22654587889f042a203c28e880c842b159415f824f181d07e643e88b71032127c4f2836304521004371803100d6270c45484e9079e010c1ca84e0835f1fcc098800b01a60afc17e8343067604e443e87ff13d62064129849f045222a40fc8b07111608540d741f983161594333827c835f0e5413688f102a202043b585b90eb105163f98897112221446b086511b0904c6361802b828a06bc1a5802b0262199c31e80d303521b1c42a880709a6231c32d809f0eaa26c40fc88350fd62bca0fcc2530d1e1b92098c86b069605142a081310696051400582ff03f22182098c1af101100ae1a581af028a18f400580d30316159415f866704c6146c263802b0986261c24f83ff1b8e142c2538b370d761bd440d402b828a18f4015846510c900ae131865901a60b8c0058145035e0d2c263863d0d260eac0d4802b10ca11ac430809f12b622d40b2817912c200ec21e8249080a14b4297861680570b8c5f983ff0b12371c17f850b07aa0f342538b3715fa00ac01884e11446013c19e80970261131e069800b0cce0afc2b2818b0c7a181443d8817093e0b8c263851d1111131e04f895b1aaa28b2131c0d3035e05142638817114e0b8c4638755164226c45f78262898f034c005834b035e051431e818b0aca0afc33385ad0986204c24f83ff1b8e231c28584a70eaa1aec4d8881b09a629c437a84c716861fca2d6c145069625f400580d305c62fcc3f98667057e15940c5863d0c0a1d5448189b10eda29c434686bb10de21dc2358861013e332c45a434b835e05140698895101e0d2c44888c70eaa1b1c4d8885114e2141617183bd97e61fca1a5c56501a6002c1a5863d057e199c3b6868d0d8e1aec437846510a20b8c1de83870f622794202850b0a1a184c68b8b1e835f05141d581af10c508fe1ff85890c2d06be127863d0316159415f8667035e1fcc1908504835f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2e11489d3070e0c2c285430587fe363c1828d2e8617214424f874e860b0ffc11484f109d20f7c2e187850c26127c51182c58e9e21420a3c4e909e208a43208693075a12041d381471b1e0f7c51b85c307f22244352860f0c2608bc2b786270caa0b141118a1d1446056444987dd0b26214416786870609051e1148481075a13c42d98147146e1a9468886270caa0bf42d2898d0432016c202846f0c2608bc50e81e50b2610bc3db41478b6608a424084f10d2612d427f84d10c1e184c11787b9143a288c3ee8851059e0c640a382c5011223f4299414789a21ee425a85b309020eb420e86a7028e164c2888437101e022418542af845219045ea86b90c4a243415d8a6d0ef21dbc49f89b10eea13446c787b90e6a0abc4074775946e315c35247358d721894114841d0b66274c3528437096a2ef444842398d8221bc114804b0f320b1c232848108d621cc39a87b904721bfc382890111e61df435c87750aa624323bec22909d21e143be83de8f0b13343da477d87fe16cc51f88830b1226ec448477597aa1ae40c5890c8e4f0424393476b8d76222a3b2c3a908c5113e07780e5089e2fd2387c62b0c6a0034387437d900e0df442d475b845605a40604759805a2e8a189c7d10fb21f843ea87cf06261b6a052c0a50f711d5e49687b88eab067444d4753833a001a3a3cdb710dd1886128824f106e1f441968b88884f0c7c0ac864d04e618843838915084e298c05f849f1b8e360425a8bcf0fb9109e32682730e0e245420e851b04d21d1c2ad84271b8e0ffc6528a03096a36c45e787b68e8f1934139870511e62be2310c159063e19341398707122a00ac3f7856f0d7e12544d088728b8b02fc5c487d905fa15bc3f7402b82b20c7c31087d90ade1b6c3f787d104a217140154621863e056420e80bf0e8e208c2b787ef0c42353c3c28c7910611d1e12282e7063e04240ac851b04d20ad463b89bd0aae1bfc48085531bce061c05a8cc3039a03a4058800503051cfe240885f08fa11946e383ff0a16129c6d887d68e6b13446e347238c9a00b416587f88e331cb4437471581122b5a388c06d12151c0658980e88deb22fc0768065071a0cb423046e5846e083c1c646df8a1a33dc285409981321ee213ec27d0f711b7625f8ac68db30c4c36c46db8ade36fa36cc31f0a272ad43dc43b9961a160428788790772144a265c4cb0f711b5607780e9005e28aa356c06f1a5d1a6604187b88d2b19645964689906e055c5dc468587020b9c4c187ce8c47190c52b454184b21a120dcc33f161d06c62a081b90361187e04d802901dd01ce2878d2d172a35ac0398952845b0b74116461d972e2b9c32a86a68c1b34d44d940d7848a0b6c06b46058a1a34bc27384a28bf701ac49240d587f203522f8c3a9151d175624c83ff0cae16241ca8a591182175450d83df075616fc55445d58cae1fa2219c4330a69174e2ae873518a217122e8c32713491736000803b00d909ee511860d04f6142a14fca73053d148e0ca88268a331ea4025888a80bf2e5c4e640218aba11a4291872300be00841d741d38e7e074a0eec51903ba16922e5c43500323102088c667058204422e3c81f104a012c3c9452d8b8e221221fc765087e05ce296828902e625822e3c6db10a90af615e80b716a5171632586d48b7705fc5b9425d84ba1fca2dcc6df0fe507ae0f585cc8b6b07ac54c43e583d60f9209cc1390fe516b60f585d2828f07ac0a3418d831a1fca2b9c7010fe508be11787f28adb299c3f9420984121fca2a0caff0fe514fe64687f2845708ac3f9410d83d604320bdc1eb02f514ee4f387f28a6f07ac3a3453183d615b20bfc1eb02fd06c60d887f286370c6c3f9452d8fda1fca18ac1eb0629147667a87f289eb23e43f944d38b8e1fca263cb650fe503fe0f580fe89871e2c3f943cd83d62dc21dfc1eb12c50eee55287f2876f2dac3f9438393b61fca1bbc1eb13f10d4e4e887f286a307ac4d6404380861fca020c0410fe507660ec87f283ef07dc3f941f383e61fca028c1eb00a107760ee87f2840308043f941ff83fe1fca1a6c5bb0fe50d2e0f585d4868f07ac2e8404980921fca0edc1db0fe50d0e1a687f2846f08dc3f9404f83d6013a125c1eb0495079e0f581e683cb07ac0f2434192221fca103c2070fe5011e02387f282fb07ac0be418383d6060a102c2050fe5083610687f2867707ac475433783d60d42197c1eb06a50c3e2da87f283fb07f43f942ff866e1fca15bc32f0fe505d60ba87f282d305a43f9415b82b61fca0b9c1730fe507ee0fd87f283eb07d43f9423b84761fca11ec23d0fe509f61a087f284db0d1c3f9426386761fca114c67718a9086e5ae8440842b05bc4ad42038cce0b043e441f9844217c20f7c0851a8507b601682cd0bae233c5ad41e188361df20d8c51906ed063e15b8b6082c326543f941318a32063c0f0814e81a737743b640c184061fca015c1950e99002e069800b0056125415f80c109da04c4463875b0e2a29341298d45016a142c22d83a903de29f44c988348263159415f81b1042a05841e0800b00560304276867701a6125415f86b90442142c28381ef026235140f680b50bf2117422d8b3f0c660ea41df83b714fa14c442a41ef8016034c0158495018213b4283850b0316159415f86670d9a30340f6c3e109da19dc6a280b50db2) (ReplayFast.packedGroup 6 0x341452187871b8e126c3ed80890b8902be01082450c2e184c29c858480a70bf41a2869911e1007e00f82bc8043014c05785c31aba008208fc1590cca11e41668d69191626fc36c4021823e008465c8d2e828f02141668dc4815f02bc0298d8f004234bc2788a230d6e184a0a0c1ed0fa5047e0298d8e815f32e4010c0210f0a02ba059c7d500961f6a057c02100a60f7c27484bf0a0d017e2ad86630c7e318a010c05300be13a450b805f09fa28dc28084ed08ca2734352865500421e64251852d110613540c08807109e156c04383d30b3e23dc0ab81590ada1f52010c05f09fa1a9432a86250c4e18ec51b850109e213b42328021176a1eec26e85e50aae061c309822f044602bc3ea8315112634cc4e440af8d26119402f84ed09fa28dc352865500422ed43dd85570c4a189c26e818709e214042f2822f0c26088c057849f0d560bf431d83e70f1a05640168a4313920944189836b0fa502be31d885507821f8444982c714662722010c49f00be13f435286550c761aac4e68a3709da139434980af05fe050408f805f09da13f451b89cd0d4a195424f86ab015e0bfc0a0863b09ca0084427880d016621c2010c05f09da13f451b89cd0d4a195424f86ab015e0bfc0a083390f721354068863b09ca11942fc8021109a202c2ad82c702b202246b8414190a22244439880f11020b1c0ac8af0815f127c02f84fd0d560bf43528655139a28dc28084e909e213b4232805310c202bc428889110e60f7c0a3883d101e158c16385e904a2290c02d815702b2011c3ee8d0d161502be24f805f09fa1a9431d8a3709ca1a4c057811f90aa21dc1e080b3858e2372057c9cd10c2017c27684d5093e034427e86ab05fa1a9432a863b09ca11942fc802110722134405855b058e0944521868d02b21de41a1893f158a1ee2010c62517d602cc010405f88ca014c05783f107f210141ff85031632017c24d885f10c2047c35c86010bd21a9402d8629025e0a9a08fca3717aa189435285a710ce043e2ae864b16f5017e3cc80af0a0628dc1ff840507f22f54029818f0bb208a435c8dd90c5e0db44e6805f0b4e182c30382a7161e0bf420e8465025e016c08f821d069e22e4175810f156a1bc466187b70626050413a8c2510ed063e3cc80af0a0628dc5ea83ff07520fe4029818f10aa207c1ef884d160618fc1608c610e5621420c7cbd5015e0ffc1d4850307f2014c1ef872b0f320b4405783f900a60f7c2818a3707fe10145ea84651bb22c3c4e6805f158210442d3860b0c0e0db4097805b043a047c1a782eb021e1bc46618313069205062af882a823f2c3c5c1833312ca0402057c0531b1e34ba029c5e10b66273405786b913a618b4312867919f2169435282f700a6140c51f8613070e07cc4728861049608e42c7885e80a702bc0298d9b13c9014e2d985e1015e1ae431286a509a21ee425a867917aa273428583ff10c2051c42f811f103e158c0298803058e323a029c5e1015e1ae433c81470b66189435289d317aa273430e843700a620aa08fc0af17aa17842d989cd13a61ae431685a505ee21840a38cf90cf2142c1ff811f10be11a41f883750266189435284b519661354320856310960aec34688870e41047e2f085b3139a02bc35c8861028e19e45ea87990b8e012c523884c815f16cc4e685e1196613c41578a3f0c2608bc2ab8213143a016c03280af09fa13443dc811f0e3e169426a83ab0c4e18d428886a70b260f3c2e58c410036050419d8861050e35340a382ad0f3211b46924141815e16cc2f0811f0b4a14444e68cb30e3e0eac157861309e2084c02d806509fa28fc50e8593079e310400085cb09a21ee425a8a230aae033c07382ce823f02bc27e85e10b660abc30984f10426016c0328a1d144608bc51f89cd19660f6c2d181e10c4a19e433a86a7075605040f2833305d21c4418281e10cf213c42f085b3055e184c5118a1d0c4a1a9c109822f07b6273451f805b00ca02bc27e85a30cea32cc1d5814103ca0ccc1618a8109a21ee425a85570f32171c08f8881031e21c2182c1e10cf213c42f085b3055e184c5118a1d0c4a1a9c109822f07b6273451f805b00ca02bc27e85a30cea32cc1d5814103ca0ccc17484d10f7212d42ab8589079e172c1824141800605045dd8c270b2507862d184f10bc216cc1578613143a288c109822f139a32cc1ee831906161a9c4c6853706ea001412f81e08633137410b819d06d60792185c6510caa02bc26887b909fa12d42f085b3055e184c278821300b6019450e8a23147e155c11789cd19660eac2c983cf0b96310400181e506d60ba4182c0ef059f1e642e38861023f07bc0a340af8bc216cc157861309e2084c02d8061143a288c1178a3f139a32cc51b8d110d4a189c32a85a5131a14dc1ba834f000a000c21781070b26047c6e380ae855f13c42d984ff080a1a9402d8627102108e62d98613042628fc2ab8147075a08a435c89d30c5a18c43128679070e1694352870905ee07cc0f284b509a223940a0834f04960b941438081109630843904147845208e44398481028e0abc42889e5080a092469786130b66363a11cc2290c8210741ff83050b6628fc44186130aae16242c786630756084c44887dd061613c41178a2300b60f3442880650e9e0b3c24f850d079e31fc2e5868d107e03bc11c82d9101d)) (q (ReplayFast.packedGroup 6 0x8a46528dd507bd05f62648a37138205064e387d90ade1f82057c55b0aca1f8203ac0090bf201d42648a37015e158c2ad894d042621da057c2450012155c5e48a17015d01d65078075179209140048557015f185c1fc83de80eb091400485570bf2158c2ad894d0426185c43b83f904960f7a004c02110de02bc2d989cd11be2a0413a87b90cc201d419680090f320504109890f02fa0b3448c813a82fb237c40441418f3201d4107832d04ea1ee42d989cd11be31d4404802110de1e64330814102a60784430414182821f6a0a2c15515e100260578075065a00842d988df00122f2c5e48229036610140a284950cf6249410b817d046a1a94161821900b508d624a89250cf61a845828453070a1bd20c0c803104a208c3e88d4f0902376a0bec495029a060413384ff123505160d9840504522f2401083a7046a140c0a282dd053d05160d9840504520e9c11a850307b616cc4e6866b179614545e48075041e0cb417e827511be2a04010886f0256085c318853702fa001400180b10076039c07780b5055a08e4430880b0902051211cca3304d61bfc4808a05106d08d65e485b30d4a2494312821683672f2403a820f0b66237c1ed89cd045219ac0be85150bbe2f2c19682fd150200844378a350c260e2c11a827b03ca119424a814d085e04ac0a28d4f146634120a2c6610f9e201415f86910e3504ae0a287d0801302bc13a8075041e0cb417e85b3139a0f6c010886f025612540d983ff1b6a142c51186130bc6016c512800900a106ce3dc85b311be0ea411c8861053a200c41187b31a9e12040d982a78596376a0d9c823090216cc46f880303661f4214ec6610b66237c540829d1016022415a88f10dfe2334480876f124e1cfc346429d95022024137c089056a23c44678a6c847319fc16e80c311a203a465480b0825702bc03a820f065a0bf42d988df139a008409580bf05ba08e4137829f053a21c4232880d10760b2c55b429d815e16cc4e688df150209d43dc8075041e04ac19680bf05ba08e414e880884df00841ff849f04dd0a7616e80bf004221bc330808905962d2c466876f0d1a119414f83ff04df0d7c36f4239804221bc33082750f7216cc4e688df15021f3c3ed87d30fba0224128846b084e1f8451b85110ca212d45e7872f0e72061449f87c302a219a45dd800f00322b6c072412b81a201d4107832d05fa09d43dc85b3139a237c540802110de051c09588030fa2209441380891a9e084c23581b38496109c415412b804221bc2d989cd11be2a0413a87b900ea0bf4196820f028e19841c086930bf206cc11c87cf0256203c109869104a611ac125880b10260a3c48f42398112353c15a826f119a1dbc3468a6d08d61f741098872836716cc46f89cd101a1f6c4408213049621c444284750db5051e0a28147101a20ec5948b411629051e0a38805101e11ac3b94147857e02246638b4a828b06a44018825104e0b2c6a78c9308d6290a03ac2750f7216cc46f89cd00422e3c35586a7096a189c3158625054e0af40a3838d055e0ab40d982390f322e2414e807506fe04dc4c583a7042e05141638824842f16cc5e5821715d505160a2859314f50b1e4018c8f104d0a76281849f0c26185c2c985de84730ab4010886f0cc22a0406882ed124a0d7c1aa84050dbe119434687790ede24fc474813b10c2203c0428be48367051c2d986ab071a0ab415386a70c52189425a8b8f04ea1ee446f89cd004221bc0d9879905da249414e8355080a184c30b85d90bbe0be42728239101a221420f813a84731984042848516b61db43b7878911d2186c35841b38b661a9c31386ab055e18ac5c7827500422e2424a807505860dfa0a3c2bd054e16cc35386250d5612d45c7802110de198413a87b9139a237c5408223144611440a38799171206cc11c881310060554163849505850b1e15f880f08d627240c3818b15d62fc456842398f320084437866101120b2c6478b4b0dfe2334480876f0d1a14cc23282c310e608e441342c38c52189427789f0836716cc4e68860828f288c228822301a231d40a3880d110a327c1df8b4b0e0a2334548876f03661c8c438846508f236e20a3c485028e202215ec2a7171e0084437866104ea1ee42d988df139a1f843e787db057a114451982c317121e643c381e08587008443786610fa21e9463b81e10e7e1e6215ec5b3139a0a9c3ed88df0f9e1a9c31486250c56189c35584b5171e09d43dc8021071a0abc1568c8f0fba0af43cc8b89092a01d46be837e80eb26dc1ac84050c26185c2ef85a100ea164c17d80311432039a15ec7cf01a207b43a682ec854f16cc4e68861048a16cc35588df189200844378b3b0f32336c5e4821307521a9c3148625096a198413a87b9139a2a041538085150d0abe2f18810854f31240108465090211ac24288730f32117c63c82e7065109d626883451a21092e2d983db0a22194455e4239924e08a61ff85831469084e1228ca683c312145ad808711ed02be0578a0f004221bc33083df099a32bc66e8a37065a0cfc3dc889f03c21e6416981f3027623343b7868d08ca1ed20f9c33f1011078626680210f6a12546ea418f83520efc68c40af941e02bc19f8dae815f02bc40441818c561a92057c3df099a28dc5078cdd0f7232bc19682fd076e0fe405787e10fa628cc128878508ca) (ReplayFast.packedGroup 6 0x862738de48013078401089b70012008606b80f50056031c251802100aa101436f4009818e03d41d380d7004221bc015879901461ee43308009097e07845e18a37124a376466d84eb1012016c09d8221043a23343b7859f0aae1d842a740c781ea028c3dc802110de19840158799001212fc0f08bc301ae28dc2738415096603c40a083f1080a031c30386010496336c4ab89b704ce0bf411c42678d52189c312812f06fe08743b2854c84970504202892503c1031e0a0840507e2002425f80f501461ee4010886f0cc200ac3cc80d703c22f0c1db8a370d560bf419680c7124a051e63a8147066a271c5198d4f0fc20d9c3ec40c781ea00ac051800909ce105425f84b30d4a18940f086ab065a031c1d48141080a2a3c139805a8473051c370813b1a9e1bfc38b88370d220bca0a3c90f0b3e1de43bb893f0e5204ec1d7880a818f118c0638956828303d400484bf01ae00ac30240fb821a167c3bc876f127e23a407d880d16961f6a07dc0f9063e28cc51e40f99026345440540f5801212fc1ff80f509ce369207ac009097e07845e180d7004221bc015879901461ee43308a3701f203d410986ab065a03ec057859f0ef224fc09d880881f70ffc0f08009097e160c3d140f980561e6400484bf03c22f0c63a823919b503d62d380d700561e6411480f50472050207ac5a701f60ffc010886f0cc200ac3cc8009097e07845e180d715020edc51b80f5028e34bc27280f884730784010824681f7035c01587990452002425f81e117862a041db8a37101a221444080fb023e156c5748140845312146c8417d901a209436c88f08283002425f81e11786035c015879901461ee454083b70282203444088250db222920a0c1e107fe002425f8bc301ae0084437802b0f32028c3dc810d0cc22a041db8a3702fa08a4401882b0e2a1bfc0c28d2f09ca05045d742299a5e139438e89fb0e7905f60f08009097e2f0c06b80a30f722a041db8a37101e209c448831f160e05642924141816e200c11c882a821b0214041880c81eb00ac06b8009097e37640158799001212fc51b81e1076e2f0c06b85a701ea03ee540880d110a08a444040f5801212fc2d38a3710ce0084437802b0f32002425f81e117860bb41aa84e5055a035c3308a81076e28dc07a40a3804221bc330802b0f32002425f81e11786035c54083b7070228dc1ec8345156a1aac13385a7055a028c1ff850d1a5e124c27284af02fa0484091810d08c2312407cc86701eb121407a880f066a2e4c22240f5890a056407a8571191626fa07ac7d30fba0c1c52a8ba48147002425f81e1068a1aa4314862504ce00ac06b8bc3076e0f640108605080a05f425780fb01ea03e44928dd906fe032417685f108c500ae00484bf03c22f0c06b8a81076e0e0451b80210bf2371c0158465092a028c1d38141068a2ad435586a91712208413385a70c4e189415682e701c604842578d950c0e18042a587610d1a1db43b789011362092c5d889270fc1092e2af8cc90fb105063dc802b08ca035c00484bf03c20edc51b802110de0504156814704d60ad41658275017e353c415824b104909d63dc87e10fb61884125427389d6252a135c009097e07845e1880884cf078400484bf0d560e34511860b0be9051e0f0832d1349050600484bf03c22f0c404802b08ca002425f81e11b8e035c1db8a37004221bc18f814702b2050441b82511486271c2b7887104970224213414182b20c7c19689fd0d56169c0a08d68828f002425f8a3710cd00ae00484bf03c2371c5e180d715020edc51b83d9004221bc36e850d0a0e028c1d3840509d612bc511805b02fa1ee412586ab0d522cec5c4838d0c0e189c31289b7043a0ab42a888090ec20c7c01581470fc1092e00484bf146e07841db8bc301ae371c36e850709d60f642868405095e05f402d84e5074e00840518a8105fa0cb412588090056221443b8841112212041288ddb11ba1f842f3819717a100ae3dc815904d623343b7802b10e222042b7847a8057342404487230055092e00484bf146e07841db8bc301ae371c36e850709d60f642868405095e05f402d83a715020084437835d04420874125881310c22014407880b10061a442358253057e0a3c5e887ce84971ee415a82cb104a20ac3d9873f005505f61a281231b9e013a06bc009097e28dc06b8dc709361ef206bc0d70ca6002425f8a3707b212341c789aa81af002425f81e117861e646728009097e07845e187990496119424c8809001212fc51b81e11786227c010886f0cc22c3c19689ed0f7204ec04186ff0e0e233448086eb0ede1a343b0817d01ae099c2b78823056621ca133c84111222de4415424b801212fc51b8dd70f7908e652a8714818f19fc2318cd1018e040211ac3ff0c2908a669c811e84332cc45a4867b074d002600481e180421c620d9c4950c3101d63608854801300242ab8381004217e403a817d0366156c2b2892f015e25343f287db0f9e0ffc634823f146e19445408ae505fa0cb41a28a23096a33643e987b902a2094404482730e0e24544d084210fba11946da41b3801201d40be8557036619444e78d8904520f7a0d9c075001206cc26681e10ae215bc1ef82290fb107862ab8aa10fc20ffc4e341b380ea00240be802103c21f840d989c683c301d4004817d004215c42b787d90367))) (q (q (ReplayFast.packedGroup 6 0xd94511836300b60efc3b1835b09e2002417e820f068a0cfc1c2801b0aae16141bc84f7028e194c20783df066a05345824147877e17742ef800907be16cc10b8613089a115c1f8806701da2a043ac85e9133e1a340a38779127e0d421dfc5c307fa184a1bcc01b0b0a155c2f0848b098a0e1419f8345041e0bf41b28a2306c6016c2ee85df09e213943b1835b00120f6425384af095a13a41d383790002001402883a10342155431386350d4a181c035803d077e2a0415187b7112617a4095868d0eda1de40c2893f19c602d403f80811ace05f21dfc08f14810de61ec85570012033c1bc8c0919fe129430383bf148235ec07243bf813a0384028886886f32a0425082a30f6e224c2f4812b0d1a1db43bc8185127e11cc1a880e9195202c21a8c78f0f220efc3ca401b8bc2122c2628385067e0d1410782fd06ca288c1b1805b0bba177c3b184f10c22347430a85b30d3e019c1ef84ad09d20e9c2a781870bca06841a881d50002006c00b844f14822a040a48809056a327c37388f08293208c4018825105605243c940fd87be03f41bc446d88da1dba2f4c7a51011179628b89d68bc7194c61745df80121f7c2de857d0792177c15045e18d7e00220f2c3450d5505360a681e48bbb160c3e245c5996a325c1bd45bb8086048a2dcc5831ba516d625d8c8e8873026426584388b47167410644d789ae15b22d0c51509da13c42aa82e9074d15ce200806a83f307e4278456d84720f7a2aec4ef00b5150626783de8a731304697420386e60dbc40f88350a16094c249820310a114de50e8cfa8a4b0c3c11745138b5e119a19bc30f07bd0426084833689b7042426d44df8212137a197c109065d02ae08480aa81630424058405182120142026c1090099040e0848102820b0424082410182120402056c1090159047608e87b88247048c3dc412182421ee2136c26d0f710d0e1a187b889a313443dc44cf899e1ee2260c4c10f71010e02187b88237046c3dc4117822e1ee2024c0490f71025604a87b8822b04543dc411982321ee2195c32b0f710d161a287b8867b0cf43dc408b81161ee2048c0910f71025e04b87b8808b01143dc44d789ae1ee2089c1130f710dee357837a86ff1abc1bf45118d5e1a0227cc6af0bed0da6357836889e71abc27c44f18d7221ba277c4f110dd13b62f5886e86df0dbc437436586ca21ba1b1c36310dd0dc61b8886e86e70dcc43744e989e621ba273c5ef10dd0d6e1ad886e89c31ad443744dd8bd221ba26ac5e110dd13162f2886e892f1acc437448f8d6e21ba1b5c36b10dd122e33a886e88f719dc43744778cf221ba237c4810d9111b6325877083bf19bc0ef4469893a330208fc63f023d119e3258c2288671964219446388f216e21cec62907390f6e1ed857283630b2c69040c78596031a088c4790221056e0ad81b088c30bfc2ee44538c4e16d2222c63f131110fe323893a88770c8423b44378cce2c02213c46d11cd0c5e05f831684172d741054423891e3292210c64f14110b7e16f86d480e70cfc039441f8cb610fa1fcc64d0d110d8624f898a831b083c0c6424786c2091a0e8c58b03a10fce2bf849687cf198c53543d38c862ce21e7c2d312450f2632889ce8783104c4574149859a0522164c64f160d0ace16482b2877f0b2c31143af8cb215021d6c65307910ac615887ca87370b9430f43918a1e2562015c42300550e3e24f8d8086eb15f452f436d8a22328a18dc23b06350d9e25f8bc284cf146c133434f8ca624d21a4c67d1b810cee32c89728673194454143358b662f2a194c6590ebd0c4e168831286330c1442d43138582207a185caab05ae20cc4af89510415043e42d885110aa21343b0846b021e0ebc392869715f501e60678c0500f10c16004886a86071aa4353834d1b1d0bfe0ca8b0d08860e9a17cc4e910dd07861c086cd0d9e21ac0f08d3e85ef194c353422b99fa21820b4c3030359028632b83db0141010602a822b008205a410642f3816a02045a242eb84a21922174c4ed10dd0b3e24382a685870cfc14042bd8106021c28942b381062d2a157c94d0d4d0a86233860e82e7196c21d88f502e50a7e208849b097a10ea14ec49f1441049e09387b8851f0b8c2e8427b8bce08742a742758926139c285427388061f8a135c65b05c616ea015c5570af615942b88577127a00ac6bc826b1b2e21f40bb8ac90b7a1f7c1cd85df08ce297a135c50f0dde099c54e88c084cf25345f188b283c7027c24d82e312b500ae0f1884b04ce20242bb802b10d508fe1968ac313a900ae2ab886f0af615dc49e8a9d04d6078c11f885f00120b2c437866103520ffc6e3850d1a5e119424984e515261e8c2e086bb112e00ac1aa884714aa188a11fc009059615dc2b28557096a03740bb83ff14be1c9c3dc808904e6129c2858493112e2f3c39c893f1696114463e823e84e70ffc52f87270f72022425a800905962f8c270861707e6114444b8b4b126e2f3a135c88900121daa133c57710d624f460d8d7910d9092e1ff8a5f0a1e19641c88a0307bd08e626287b883db196c2088d6a82ef15ec6cb8141801221f209dc321165103d60cf854c8193122c42f407782660a8403b80c881e30e640bb40d78a32216a063c5771429028e32a86530ca2200c41288bd03d900ae4ee888b0fce225c3d48831010e054c38e8c2b1559) (ReplayFast.packedGroup 6 0x20c415a881881f303e443041099abe0d6201cc0c30b0a0ab41f580090b8216c401c816f032a09141c68615080a26dc19780df89820f7a01cc3eb018616c42e08039055a16140e68193032e075428780090c2a13fc202850307fe016c099812f01be152c31886250b5a003c01289310322001a06fc3df074e12a44aa40758e8e0f7a01cc5b10b82030c00883eb048a287401c84ef091613c201cc31307be0ab400484a7097a13041ac86c10cb21e5c46285ad06c204241cf82571415009630a81d5080a00e2008c00900ea004401280c58d8e212a012cbc510b5004606f807501860ab41f58009048a31243b1892506be0d541238405002206d41d48171094e13f4279867f004a031420b845e836b16140cc81cc82e3030c62482ad00ea037c49284050a1600241aa8011048e1d8c1f583a9004a334425184bd099610c41ef8171065e0c3a012c9c50369004612283eb004a1e042c5811b04020044197853102e22c8a0dac245055a23fc0e6858b0d761ea400382cd04be20641de88290695037e06f87630186037c62481fd048a0ab41f58009036a0d2c0db85870332352414541b78b160cd462441b58186037c624807507d600241ee81b5059a06dc591833d10e906de0048075036a0b342cd83dd0d76107406180df18920ab400488191302174412a883304fe232c31c84cb06be0414154807e836b1aec3d440df80ea0fac00480df097a0f7c0da86e905a21e620dac47700ea030c15685b10b320c3c278837106e613fc27e82e900b6287429b89710386060c12a830a81bf054403a80c3055a0fac2d3800910c20d6412a816702de0d2c29683490b32284c3a4818505f611dc27884e509fe0ba406f8703055602d422582c481bf06dc0da861480eb030c1568009017e01d416f835901be05740b68007011a02ec07442df80ea030c05f8aab032b300c42540df80ea030c25a8861032a11ac3208665017e0ab400482fb06e20de416f84e5167901d60618195088602fc15683eb096a002423284fd0936127c1ac83a701be217c03a82fb06f311dc1b8837300b6287401781d50bfe13c203ac86102a2059c0b78991069601d42cc837788ee13c21accc0306f90d466cd805a85f71b0437440c38fae0ab417d8351057e0b2c410802387d6002401184a90ec624941af84050d7620640ed8b230936103c279850a8047030c25e84cb09361d8c492835f06aa101401181050a1613cc1c7874514ee29444a383a90ea5030e5c483eb00120d6425384fd164604640748135018613cc3b1435980120d6440c835d8d761d8a1acc3eb001214140ed8b2307ba14c40d1833b00a20d5c32c8b89124a0e1c19a840500d614ac28580e118b10d5e32c850f1ad50d465fc884a834711dc00484a90a621d1c19d83af0346001a0edc33d071a076c51142fb85f61e6219ac92506ba0e1c20284f90c290c9e1ff858307ad0bee16987d685470fac25a8009083a2c8c25382a314460e32151cbc10ba22184004838d077a182429880f703ef269c32c838d048a0d844cc856b000e005c24141e783ce343c3c9419b81fe2f042e8886110420e341228a2303b6066c0f3c2bf05821e3a0edc13706c2025c241828081ff21840ed802707ba26dc1ac840509e603fc28541db85c60b8416a82ad096a00240cd80f78d761ea44188847112e021407b8713179d066e1f58009098220841ef85b10cda1aec43387a90fce211c44b857101ee24245ad40ff85c6128c28183eb00120c9c12b802707ba16644db8cf116460e240898615079601aa013c3eb096a0c9c4d282e1055a0a3c12b8dbb00120f7c25384ab095212f426082fb136e21841ab838906b2101428580cd094603fc0cd8003004e079c0fb806a81ff03fc03f85c101021aec3f388a9112e15c4390419b800e02ac0ed86950695040e19383eb136e0bec02a8405095613cc50c850b0512128c265810307be16c40bf830e823b1aec418401f92861aec3d4887d108e007c44b404f8c2a053402784a7095204741ff84050a0626dc10e837f034204cc28b845d1b51047635f814c809f013c10e81a0809f1854308814d0036000c28b819b04b204fc1ef854b0b620c3c15183ff080a0e9c02d804f135e2184591833d10420e3409782ad023a0204336886708de217a151c4df09b20cf43ab414d8036122c262814d042e1d2c30a84f106c6129c27f8d8b0342051c26c414d898a05343a5821786ca288a0d6c6f9035905362be8557098a122c0c3801b09e20d6c1b28363094e288c6c581a107be051c56588611646136419e82e9071a208415682e30cbe1c0c346876d12020a4c1298836828f096432d85e5085a30e200dc5e109161314278836506c6288c02d83bf00362f0c46f84a71851006e00d85e1098a122c1b28a2306c6016c1df85dd0bbe1d8c1ad84f10012051c540814d094e13a41db86ab0d520e9c15185a70c4e152c2aa85570b0a061c10b87590bd204ac346876d1202154c22a42178eb217a4346876d1202085c430880b10261f3c21b8802842f154c1bb414d8bc213141b28a2306c6016c1df83df0012178424584c506ca13c427b876314460d8c02d83bf0036051c2ee8bc90b66344410b82a10c2612d422684570aae019c1c682ad05da039c0408a810eb2218423e868d0ede23f44748a751015051e32985e31a01006e2f084c50916)) (q (ReplayFast.packedGroup 6 0x3532084c84b0b82023c0708009143e18042cc800107d6169c43086c1098a198c07586c71152134c2ad84a70d1a0d843b78d4110f903ae2328b1a81c3002450f859900020fac2d384b507be12f426088610a5a33f43cb885b0d761314331855b06d62d6c41a876f06221a3c669408f8b82180c2cc85ff00020fac004808f01d603840c383bd07be12f443085c70a5a199c67e85d90f2e216c35d84c50ab633a429e40eb811e16642ec83eb00120ef41ef84bd0b8e030c3ea885b001603a635d84c481871b1c28c408f8c0616642ff85d907d60024047821f0bce137407086bb0179023e30185990bfe0fac004808f0186038608d81cc818714142e086010b3200041f585a71636002450f85d908ca126c24a849f10c2236417d84c5125e1a343b789b10186002c4118cc91055030e3f087dd03be1f6205ec7e7001620c2047c5050012023c0d282fb0989023e0c385050b8218042cc85ff07d6002408d83530a3a00bc02d808f050206cc15b88d9017a13f409a81bc817b002450f86010bb20004285846506d213143b08566811f027c04b80e100232784591400180020ab42ff8603018600241f58599011e046c0e6821f0022180405e834b077a031407540bd855a07540e680090cb200a405e8d65013a2c8c253850b189e14d400786590a6a0f1c69440298cb207546358b730052043c074408f8002180c2cc85ff0022030c15683eb00121b44084808f03221312047c22109f2074c01cc02f0231000600880390da2030c00483eb000204240b883df09821aec02ccc7300120d6c08c832f080a08045b4403980120fac061800102360164156803918d6023c282834b0b16078c4a28ad501d100e600483eb0186000408d805900720ab411d8609069619640e88ad5170e14d4087839f07be129c1b0410f893634f2047c00907d6030c000811b00b200e4047823b0c122874305834b026e074456a83610a16126c074cb871a51023e00483eb0186000408d80590072004415685a718d603a42c5808f030e03ac6b283df05f6218425384f108f61b1c42a884d19322142074c03900b2030c00483eb0002046c1568c6b0752004430a81cd03aa0fc427f84050a060874014805b034e04cc0a583df01d2116c25e808110c234a4565810f0576307c41385d31055046e0b7834b02cd023e02c80010072030c15683eb0012181c2c7858b069605d40e582fb07be129c28584f101c218c455f4059800200e400880c3055a0fac05e8095048a00241de834b0b1605bc68d8025043a000c0d340018072004406182ad07d600241ee830f0b36000404786d1017a091404e80511646196c02c8503091a10c42148615188e001c12d82870c720724288806b0231027619e838c80b3030c008808f017a091436885b100b200042ce859b061e0ab41f584cb07820144003825902ba00940a781310c0e06fc0358a310a15023e1f582ad01860f742d8801100b20c3c04786090c0e027405c80010742002408d816d09fa126c17d8b2309e2025c31885ec82db064c591809701de0724140411b87d60ab406183dd0b62004402c830f011e155c3048607013a02e400083a1001205b408d8193813e196c5ae8aed1889046e17e83eb096a046a0b6c2fd0aae0fac25a849b02372184591833101d61b1c41b87f110a903ae60e885a81730024639833d0172126c591409d8022030c1f58009013a31cc075849b1646046c585819102330d941b1805a81d70ab428583e5026e03aa047c0c3002216c402c830f07ba0ab41f58009011e09146398615080a140c4db80b9065e0464074813301d7016c0c8836281730cf4591809f0435023e00885b1013a0fac00080c300b20f7401c82ad0012023c1f884ff0a0602e400383c101d62b2c430810f05761d9a05cc25902ba02e414386250e5a13c205cc8bb1646025a047c0c3000216742cd83dd00220ab41f580090c2a287404784fd09360bec59184f1026604bc318862f0172039404b81b4817306ec0e080e11a3d023e156850b026a03a4076808f03760704003814f04b202766018ae310110166156809500b202f204ac58f07fe25fa02cc49f006a2aec2e58dc2800300041ee801101860ab41f5800900b202f4014809d093612545918095052e039204ec09d0179016601c80b90c12000c00880c3055a01640d3816d0052064c0e5813312ed05b60018011034e030c15680090da205b447f805b032e0d9202cc01101860ab4004805906c608740c981978d761ea416088308327000401481cb002e060e07780e5092a033a05cc0030072004406182ad01720914661821d034d02e61ee801101860ab41f58009017a00a405c8503093618545918a1d012a04cc07240bd8626302c3cb40b9862600243cc809d80520ab41cd80ef013a0d6201cc193061e0f7401c80c30b0a004415683eb001206540db860b080a140c1ff821901720e344db80bd000e065c3688183065e37440458a6900b5065e19e83c1164502f61568cc3032e016c0998ca90da20cf40b68b2303aa196c0538b5d0e6502e610c82ad06261e6405c8007005203bc00b81d481730ab404780e9017202f402d83a7032e153a047c08d011e0d620dbc5850012185412282fa836b1b4424d8358832b161424584f109fe04dc6c9419387d601d401c800907d60d2c00882ad0e5a0ef40c8c6bb02e3) (ReplayFast.packedGroup 6 0x4dc279835b004e1e3c3f387d10fba1f4c31e803784a60442013c4cb097a00041f585a7096a002419b89a9143e009c015c7a91152225c23c855e8053126404a83ff0c2a288c6da83ab1ae600da012c5d1093217542658023012a0ffc0078001096a00242ab83bd0a1626a427287d702ba1d8c08c82e914ca287c0128027804e20ac60886ec804f062c0d787950f9a20f2012c7a91062281c44b401f8a0a0b8c1f58009048a027400f8b2317c202e200fc00907ba14c408d858b0051003e1f585a700120034430801f001e15f42c2802700560f741878b23067a2f04012402b87d60f7c0068861003e003c2be800907d60d2c28280270212000408e866d0aae130435d87a9115221f42cf80850a11009e1f580750916007c00785850c1200341f5800907ba1684591814d0536027200fc00d00460fac00483ff0b061854228801f084614c4591833d0336085a00fc5830046003443083eb096a00242d8850f00ea278c013824b07be12a4260835701ed003e00f800d00460fac00782d5005616c432c850f00ea03fc33d854d07be12a42f2804e8057003c17182d5003e00340118009159600ac30a83f1080a046408e866d0d761ea43f383b310f9012e48784810f3500ae1c4800e804b00ac410400f803e0034430802307d6169c004800f0c2a114412480250a622c8c19e8bc110420464015c6bb0fce22a421b887c804b008c007861508a2007c00683eb001216c432c850f004a16b44988019000631641438b630c621532012c3eb004616c400786151446007c006800902f2059401281db1646129c0fb800704ee09fc07e40258b620fac00480df0a1e196459180ab094e2f7c285867b0945003e2e8801f001a21841f584b50012182c27f84050a0602741de838d164614c408c892507ba12a432c850f001e14bc0bc816504ee09fc00386391ade173433d8cea801f143c32c85ad1262003c00c80ef050e03dc03b8954803f003401183eb00120b841228095013a2c8c1ee83bd02360d2c01481d50cb216b40078024801b008c015825b0126003400f82e1048a025410585030c29007e00681310056096c2cd865b082618e44d78093061e16c4011817f003e0a1c144854f071608d41d3400d826200ac12d859b0cb6104c31c848b135e003418785b10aae160c2c2826b017900ae0068131061e16c402586310c5e19ec24580a70056155c2c180bd0936110205ec009023a02a400480010b4e1aec3d488a9112e032450f815519160442053c65b05c2314c00380a719dd00ae025848b0cf618bc318800d026216742cd85b10046002400f854f074e0ffc24c850b072e11a4003814f02a202a4004811d0012169c35d87a91152225c015852108f219cc3a4401f801a152400f827b0341007e2a4848b0cf618c400681310b3a16c432d8023000604fc01b801f0a0610c430a828907160a1a00fc62f0c62196c0048cc508820204081801f023902a635d87e6803f007c3eb4037897a0ffc24c80a90a1600dc1ea404b801a04c42cd85b10cb612f401183eb009602f42a680e907fe025424c850b009e02a400185e508560c9c01bc469006d03a632d83a7091a103c2f28007014e1ccc576804f05c22802027cb63009d02f6025800d02620c3c2d880010b4e00242ab85830b0a15141d385a1154e047433686bb0f521f9c454887d02aa2a2c079404b801a04c45178aeb0b0a08740d08d8b028d004e50f89430d190036098859b0cb6008c16a82550cfa35ac4d7842d0856104c214842f050e001c0068013064e0e9c51786090c0e17ea011c5991aca16641f583df10c21304047802300960b8c17082d50702176400084b501d2198c05e8485010a043c3e8856516ea2d6a087c00b0fad02f66e6800b0f25023e004886c8097008c2ec800900960b64172808f10b602f436084c4811f012c01182e505b21b1c087881e809716641f5800907be12f406280d6804700240118133026a035c00080230266218409a83eb0b320f7c26084a7011e012c242816c809700240b3804b02db1b1c3cb404b898a198c26e8599001218042d3804b010a10fc3b78b5b14da159442687d50236080c61d41678f32012c3744135826a0576004814b8d7621b209ac59900120fac047834b004604cc30183df0982052c0558003026a0e320a5c5d100120fac2cc802302660f7c26084a910c2023c1a58659096a05742948bdf092e16640a5415d84b600142e8800907d61664011813307be13042548861011e0d2c32c84b5050604d40a5c6590296143c1ab8bdf0cf603da0a5c22109f104d617e85d102662184320859900120fac047834b0c02176400085a7096a1d8c26e84c50cc6069c0758d1b026a1f5a055c6590156001c0b2823282671664098c3eb1abd008e2cc83eb004603866af886080470fac2cc8009011e0d2c07086590c02180c2ff85d904d200042d384b5083a190409885d1013a1f5c591838d01d6088401184a705fa142c1b0849511b204d4262850f0d760dfc0bb889702661c8404088a3090603943878d28826b002c2b280bd1822265a098c3eb0b32037c20e83eb0b320024047834b01c22c8c08782fb034620c4363881e821f002417d828d0012176426280bd001634aa070c6030b3217fc004811b0051023e04780e10213098c5e040e1811e09542e080e10212027c32d896d03fa)))) (q (q (q (ReplayFast.packedGroup 6 0x162098c38d06ca0eea054c4cb09360264054411d8ca6178c1574117800607a43ad4021897e0082089c18b1029012622886290c56130c102820d03b2045c08980430092016c52d8006823713440f240eb81d6049a088c0650761043e24f870114f1009e013850c82131274532410385c60cf407fc217071903f62478d2e814b34bc00a8612811f176400584c48057029404784cb083e12640154059898a016430a40f784860462079c1eb09b503ae0488d2f020e048a012c495004903a608c835b0ec609242028805100634bc286825305d2123c24d880f0c2a1e442ab811081c304641c380df8806184a06bc49509de2c92061c6c310d5030601185ce817b168c06040b98a96003c1d340af805a2a52055c003189608444a240a9805610e2053c56910d5023e052826d099605ca015caf5024d00a621a8ccc804f008c2858613094e13cc247402585d2142a011c00910da005635d80018012003400a84a7097a0d840618001001a00542538361098212f40048023098a0ffc1be876304ea142c2328861096a009444b883110321ea421388ec804b198c06e880f10061e4405b8b2f0571005659a8001801e003400084b5002a129c25e8747004e0094430864108d6004c43083ff001215941b080d70d8e1f543cb82030a6d00960068015097a129c013837707fe002404a802506ca04642858a230dc6185417685570b120f2c1c6808f040201aa013c009112e2204013885101ba00aa013c009111d00560048015112e00a41f5801507be0c3c01388910012225c0068001096a02543ee8571087600ae012880e803f13bc5114015804e00341ff8b1d002a185410b800d07fe0c3c0048a1f0002169c00f80a907560314454802b10b6029c24f837706e20f542778270815300341ff86150446166c004848b0a9a061c05485711a6222a2054c30f0002169c00480a9115205540b440a9861e00042d381a90d8e215418a8a4b0359007e00480a9032a007a054c00d00020eac05485db0fad02a63328009143e0ffc00f853709de0ddc1b7850b08ca126429680d70b8e156c049c68d0eda30cc41b401f9a561f9a00acb1d061e0024013800d0002169c2c1858f003e005441683f50d8e00aa00ac01f001a160c1d5858f0c12155c58e830f0012009c50f83ff00020fac2d3849f01261f5c054837706e213bc02d8cb1144a005402840a9943e219c5aa87491206029c5b6881e814f055436382250a4e20c2049c001096a02a200fc00d0b060eac2c786090aae2c741878009004e0fac00f808f093e024c27780a68153132c430846b0025029e24f83ff02320d8c5128cb107d2005402884ca811f2024519876306b60bb46a7838d05fa0cbc68284cb045211ac3ce401f804a003600685b107d60f7c0538641083a00342e080010b4e12d400484c10e8e21b419280a9003e1b4c34d868f0d8e023a054ca6d09022bda053c3eb001a16c4070400d90ce00343b0856f138e13140ca87d8801b003442f401f87d621c42358873001e166430080ea801b003400f848110c1024e2858059880a046200fc5a7096a119c43040138cca1bca006c009143e00041f585a7097a004c4e3800d10fa0f7c26988a90b32003c44b866508ea234a007c2e908f613c2006c013138e132c25a8059064a003400783a900ee224436386ed003e2142007c00907d60d2c2cc8a1f0002169c25a848b09e20ba41e688911656203c00780298d8e2142006c00900b2132c1928013138e287c00084b50cca00a4049843b06021dbc363868d08ea2134006880a8127002402c84b50002004c26583250052271c43b84750d8e2154006876306b6063c4094029943e169c049802910ed024e2d386ed0abe1b1c3478475011f029c41b4059897a0fac19b4013897a134c2658009143e00041f585a7096a0d2c2cc801311521f8443b8325032a0ea403b889100532d843b786c70efe215434d801f8d1e0d6c41b401380120fac1a585990996287c00085a7096a024c047832500b200a41d486630ec201dc42887dd0152203c1ad801f107a004c34788d4815305645954059899600241f5834b0b32023c192809300b206543ec87d508ea00343b187cf0db61f4202cc6650886002450f80010ec2238c5b08013109a1f6400f8058814f0d6c4264093801234fa03bc2e908f6244a014c19509161f7417484f0804f16c458e4025804a21841ff8023004e162430a824914460e241c38119026e142c24982a30335009e0128023012a003c01480af004d00a61f5800902122f042988b230679009e0118095004e1f5c1de85d1004a008c04a800f00020fac00485311646076c0148076804f008c04a8389004e0d6c08c87d705c60b54012886107fe003c00084b50012024c3d4883100ee130413a81ef112d024e013802307fe185417182d5004a2b2c4308095001e00041f584b500520c3c1ef84a704ea142c2788703079618c4312806b03fe14fc040804f8cc62a1a014cacb096a20840d78836804f0b8c16a8025004602541ff800f0002002407f80a904ea024a012c023012a003c0008009097a17540148557004a0b541718027009e0ba405480938d7601de2d387a91152134c4188a1f0abe05545e9818b0e921d4448086fd169a0a42027c4991315009e011800f0052009417182d50aae12642ea84bd012a0ffc004850b09ca) (ReplayFast.packedGroup 6 0x24c34685751265024e129876d0ef2240449f82930842061c3e7800b0aa1017658784e505d20be402e8825098e321c1634079814e219a02ecb0f009f21843ac863f007e11ac39d403f906e094c3ac80d100ba1f7440783f902ae0c2404486ff0e0e34146428de712021b5c2328873031209c4200806b0a1a00fc25a810b025204f2023c4d101150006000886c805f2da4697831707da0142013c49503660bcc1d140158ad2013c435400190ce00540a38365023208c40008079004e1b0c435804f080a02942858d2f09aa11946b28096804f01e40008147023200541b2823106c61d8c1ad88670c8a030c099804f080a0294331850b1a5e125c26a84650046084c30b80e3077a359401384950da2024c0a44027985a08c4013802f008a2c2c32e804703f60f7c0e584a9148a069a071c0230426219c32282ad05c20b9c1c28837038e1a341ed868f062208143b681d707be1c5c17884bd04a6052203cc001028e046400a836504621b0c4358405014a34bc29c84d50a8100060a38119002a0d94118876306b6219c32282e9091e000403c86c310d6013c2028613017a1e644318837006e208205ec23116160c5c1f7805080f3051c08c83650d8604b443540278462030c2518405004d011624d80588003051c08c8015017a30b43b182e9091e0d941188867013a09f40008cdb008a132c03c809588ca377c06440798b5e1914361886b026603a40ac805e808b034411886c310d6101404a84a3004d00060a38119002a02f4616827d06ca08c404e848f09c20ba43b188670c8a1b0c4358133080a025430980270002011424d80e917d21e4a022c27d046219742518b0b008a04541a58c010b3601e2060c79f0a46203c0c78059056a05644398465176502f60a3876305d223642478119002a0d94118835b10ce191415682e105ce038c05e883706221b0c4358111009e101404a86130d1a009c25180010ef203a449f8d4f193902f64338147002a0e1417382e10ec60ba424782f902320d94118835b0c8a02f4361886b104204cc20280950c262fa401384a3018203a205ec04300de13fc267806b038a02f2037c0430b7601bc09340e385ce0b843b1848f0f261e44361886b02662fa407140eb89ba025202cc2e715c1005643680150fad013e2ab855b00b1005600a804f10ce051c36182d30b5e0d9408c80eb0342157c4358405098a288c05240eb86ca1d8c1ad86c30ae218fc17480eb144621144178037112903ae3b182e911b20d9436182d30ae218fc0888c5a809f1f5c0a380150d861d8c16988670ae218fc0a3835b06ca04641dd810f01d6060c4178405025a06840528d2f098a12d402a8861010a013a096c40505f2123c096418382320d941dd835b030621ac04784050149060e33382d30ae218fc17481110d1a1db40c28b99030504462328479019222541ff802681d7051c1dd827d00862084088886b011e1014117800101d5043e08c836507760d6c169857101a209a40ab8d4f05da0e3417e827d1a0a043c23c81a105d2209a05ec0bd07bd06862328ced0191060e27282e9107a11e405b8ce282db1194286850707fe0ba44a1409782da2182015c7630fa1005600a802a80ab20bc26a8d648057051c3b18820802b21b43eb809710ce00ac2b882bf0cce18fc0a383650232005436187a7011e288c2028613018214342328c5a802b219c31f82bf0ae2051c08c8183051a005424d86c30336205c135805483370d945118120802b0afc2b88119064a05542d78861097610dc18086c31566217c386849f0dc62934247801510d5025e0158799028e219c0aa85710b5e0a3431f80970a421d4449f813b1011060e2d7824f064216a2015c86d028e00ac016878f0d861e9c04780e388a20d940718118805b098c17181308057051c016802b0f1e1b0c24d886b08a204861b28121023100ae14685e90056051c43386c3021d05fe27683de821f0d6c1b28119077604441fc883705d61bfa016c28d0bd200ac0a3838110ce043c3ed87cf0f1e12ec04480dd0d8600b44358dc70fb1043e14685e90056219c2b8814706ca04641dd86c30222055c191824f199e043c521888908ca04862028d9b05d2009a087c8670ae212ec04485b5005a043c3cf879b08461e9a088c817011e038a087c4bb0702022406e802d10be041e20089ee8057051c015836507760274171879881c710141208525014a0be41ef402b828e0a34015838101c61f6c3e7878f01ba09f41ad836502320eec045838c81c71b0c13e828d06b60d9408c83bb071a0bb404584c1099e21ac04784050a4a0f7a045c043024e16ec04580e3020e141a02ac49b1afe01540848aa7019d039e246814c812f0cf404b82e305020274087817f090604440c140a980ca1c42015c14704fa00ac05482ed026102a6265849b013202a421c850d02420f14073419788a22c220cac0090327089c435419185f234ba0c7c035093e2b7c42b41778456212a0bac4d50c1d05ce0ac844682db12ec289402d805a18fc2b78481150d05a6182886c82cf11dc27886e309ce0dcc02d415d89aa003a096c5250259053e24281570ae21c8c3bc88f7127e169c0d8414d85d2141a0a3c1e1109504fe0ab85710c7e31fc299413789161682096c24107bd039e28380e705d204b200ac3ff0b720054286413589de0d82099c2450b0a)) (q (ReplayFast.packedGroup 6 0x2084667886681030104034807f0ec6010443587cf063e219c2ad80010fa22fa463b87fd0fce11f42d388610ca633fc1d686a707be1354070407f80021b2c435804100d203443b1800110ce17a403f87a10ab618fc0ac882117d21f9c0c586710dee1bfc3a48a49122e07c45aa407f8bd2010433188670ab618fc0008345104201bc3e781ab02aa023c0c5886108fa017c4e485a70446184c201811880df01041a288210d2600044338d6d00de11f423886d90f5a27d443085a705ed01be0ac86630ab618fc3468c9101a60c1c1ad87d280d300040348a9a808f010417380010caa0cfc3bd8acd12ce011a02cc0bf00b101a64338041006a0b9c05f82450b1e2b7463581d3030e054426e86110b4e156c3318905142501961a280f71675018e4ff81d280c3021c0a7405d898a1f1c27840479a461a9c07986a88083212c3678000807f131452e402586861a9c35482390f5d005623e8089096e23f40574001828e000400a803f09920104012876301ce00dc19f8cdb10ce0cb441b820f05fa002443581190c7e01e404a806e802b051c0008041004a1d8c01f8037067e219c4e5800910d600dc107832d067e0bf408c8387002a336c051401599b6005201fc0250082000400481470f3202fc01f849b139a132428683e30a0e13bc174818f00b2102a01fc14710ce00040208025001201e401f81f3006d00be05f80590a0613f4017403f86c604641b2879913fa00dc19f8345106e1b9417e800910d600fc01082e9092a06cc0078dad0102024c1ef403f8b5602fc02c818f0182119463b882502e6208a01bcc2d023100964338001028e0094196833f068a20dc10782fd008200243b1836502320d8c1c3863f00f21d642f4803f006e0ba40d0868d0ef224fc2eb8808806f002403c88670c7e018c4e684c90b4e02543db8037023e200a01fc33f0bd20cb410782fd0f3200fc01082e9092a003c371850b1b5a05342ec8067099203b4077818107be02d404084ed1bce002c3e7403f8f3200fc24d84c9069e1434067806701d900fe19f85e9041e0bf4004803f10d61f3c3ed87dd08d6210a01fc32d067e0d1441b820f014e094c3cc85e905fa0e040aa803f020e21844048a43027e24ca01fc0a70f3217a425a8861007e29bc404402580820004004814710ce2c3c3b183650232009432a88df178621841c685a7096a134411e804f001e01e402381e7001e0194325899b0152033c23284fd01ca13c404086310506054453f851e808f236432a80470f321c0c042805c808f2364032864b133602a4067846501ca1a34040846c804b051c3b185e9028e00041ad811900820e340348061008e08f441b830d0ec62c3c00480790eb2009403182e90a16124c07d4063939608a405380370f6d00960348799004a00043cc800900f2051c11e88670082029c054846518ee2022023c4d1024e1ab40914041828e0e140a3804705c2000458789cb00820b9c3cc82db055a0024433835b071201fc355801505d2003c6978599012d0056004886b0b5600543ac82290d1a1de449f80ad00c62012056c769023e20f203fc14702320e241ad804705c2000458789cb00820b9c3cc82db001221ac156886709a220dc186807f01470ba40d088431011024e20384ec80ff0054114806f9086018e4018037101d01060008147008e0b9c3cc82db05c20ab40048867041e2c3c4e5806f05d20d6c1b2811906c6010435585071a5e0d34232849300c61fec08b807f106e04343ac868d0ef21dbc49f88e90bae03e203fc5bb09c6049a020c11906ca0d6c1078b0f046e0b9c3cc82db05c20ab4004838109a212fc2668837015a0414071862b0c521a7402080150eb2118c34680a30eda094c4808295016a01fc1ef406f841e2c3c17382db05c20d6c1b28119019a01bc05680e901260b9c1078b0f05c20d6c08c806f015a0b6c1b280cd097e04146c78303069a18ac314804100ff01fc0ad800681d304641b2835b041e0be4247810501d2131c35540e9841e1334071862b0c521a7403f80411b1e0774003406f89a201bc049c50715a634ba023c1470ec6011a027c6a71a4616641a34047855a0004004814710ce0e145878079008e1e64176865511be2f0c4308d23096a13442428085009e0d1c2cc800f11b201762368b5a809f14ec6c740478002051c1c28b0f02320d6c156886705c6011c02786e30126008424a800f029a36b42688837061a060402e817e8127011c0a382e30002002403c8385161e0d6c04980a78256207418388028127051c08c804f0dc60e9c00080090b2e011c1718079070a2c3c1ad82ad10ce017424584530a96176427680a7012620da053c00909a2046c697809799360d1a027c047028e0b8c000800900f20e14587838906c604641b2835b055a0e0443384e505d21384247809709a220dc186804f0255025e58782ad0012219c3548627020e212402e87d1104a0514411405d8c7e0ab4004805d060a0ab45fe85590d0901764228bfd0fa5011e0a382e30002002403c8385161e0e241b1811906ca0d6c156838110ce011c41b805d0dc6165c04b80a7004211ec24a800f029a36b4285806301c618a434e845904120ea42a3813681c714ec1ef40a7961e002418186270c4a13c42ec8092812f00ac4128803027e208a049c3a70eb218fc4308093012e31ec3464097874e) (ReplayFast.packedGroup 6 0x12740ad8183031a1a8c1ef409d867e028a04bc14b0d06025c4364041826e056c02040978186053c04b407185f212f4283405780ae01c40f087631095025e0ec809680e3015c3cc8661029607343eb82d300e22024321807b0d7e0792038c14b00ae05bc0f6810500e101ee42f80c9018901c60e6811d082606cc094817880af015c43687991042199c160809d00e213240f280e7161e032443182fd016e01ec224864303c2093c15e89410e85027602b886d012b1afc068407b891605bc04a807b0372089a03dc9cd161e041417c809d1582078417a812f00f6201c0808344812b02540f0831880e31b2c02b848b00e2078c43540958036205c19f809480e302d40db815903aa104452081bb002e050c13c89d900e107a61ad884683cb06dc0d5818302bb03dc1ef40d18012023a02bc6c50d76015a062c75d0af625aa050c0d110d5015e02b80c4812f05bc050809700ea05741d3413383b2030a02bc13300ae030a099c133018506fe4358d971a8d02ae16b81be800302ac00041e38bbe00020efcb87000104761ab8000812b025408e41dd83c60002050c0a10001076e6ad800083b3175400041d7847e0002078c0f100010756133800083a70bfc00041d1942200020e6c3b9000101ce039800081ab035400041c9886600020e3c215000105ae0b58000838b093400041c3971a00020b0c1610001070612e800082c7058c00041bf88c200020dec391000106ee3fa8000836f32dc00041b5971e00020d9c39d000106c660d8000835b074400041ab918200020d2c3f30001068e1ba800083432b54000418f915a00020c6c36d0001062661b8000830b0cec0004183994200020bcc339000105ce2c0800082df143c00041698ad600020b2c3c90001057e551800082b715fc000415991b600020abcd63000105565278000829f15f4000414d98e200020a4c3290001051618d80008283235c000413f8726000209ec3f7000104c66188000825713d4000412992a60002093c9310001048e3348000823f28a400040d981b2000208dcbe30001045e4d38000822b0f440004111992a0002087c9750001042e60a8000821328dc000410592f60002081ca85000103ee1c1800081f316c400040f78b6e0002079c52b000103be0af800081db05e400040e982ca0002072c5890001038e1cc800081c316fc00040df8b920002069c5c1000103462c58000819f16f400040cd82de0002060c659000102fe3288000816b0e5400040ad8b1a0002054c001067a2e02051cb8100010276000865705f212f420884b0812f0004245850f0afa0284517807480af0004287857d0916131408c854d0a9613c402b82490bba362c1d384e90531025628d800081270ab42f486e502e1018603087d6811f1af44354087860a2062040c7cf1032263c372407f85a60afc3c94079828221ea015c6bb02d1000600086bd005501be16c8255081a1d5452840658996375a030c2e1048a0272027c33f10d900ae01581690d7e0002015c6bb0001009613e813080030004362802510da00ac000861d15350106245851509da1532012c02510da00ac0c68040804b21b4012804f10c201043b18001096e267c02089cb10ce1d643688061003601e4346876f11d2019423f879080cb327c47e40618da21d6425b899f0ab61bca027c0251012219c02785711396000400a8860809f010401587d705ce1b92012c86d009e00944308867101201940308798809f00043658041009e006c435404f804a000454d8041005608b40d48b9708a22084047804f0c2100960008041005600943eb40498ada1aa2012c6cb046e09f44358025172e0edc1b1835b00920d040218118809309f411b80490719013e04a85928093012426a8d0a808f006c54d402b808e00ac020801b009d01a63ed80bf10490196166879880bf01943b185e8805700040158682809f2a6c000402b8082013c433800100562a6c331863f0ec6237c2d38bc30b66017c5e989b10ede0f3c3c988ef057e267c2af405f8fae09144f4404f90ce00ac00088090cc6156c31f81590f320b3447d8488805700ac023c683000100ae020802b05c6017c4338655067e1d8c07f804f008e01a40378acb10d6208415f8bfc80df010419f8bc30caa0b8c000809f153e230c161863709e2120c57684910be501a601587d7008f010419f82e301fe011c032402b80be0104000886700561b2c3d0806902aa198c16586c510fa121c222406990d601a436287e680d31e8442f8487017e31cc17e86db10a500ae00086cb0082017c0008867005606a42c980691016205c24387630bd2200c0a2855f011e20342d383ad054101a602080690ec6021a034c86b00820d1416581a901a22e24037402b90120004433804100be156c034885f090e31dc0158041017e219c000805f0ab601a442f848718ee2082034c86b068a01945c487d90f9e17a46b6848702b2099436c8d0480bf0004365807f00820004433808100d2055402f80a3051e024c3b18831012e207202fc2e3067e1d8c02f80ff105d017e46f85a7057e017c23e886102120462034c0690fad025e18684b90e150206020810310d501fe00086cb008201fc0408763012d028e36288b2812f219c0208087102e200c049c18b011e055404985a7012b0d9408c8a2301bd024e2ad863f0a3e19c43a44087863e))) (q (q (ReplayFast.packedGroup 6 0x185c1f084088003004400f80df0066000200bc0170161000600f80110002298418240018032198c00f80231502008400880c50382006c0188057060a1584404831f0002075c00980a702221c144668a910ede1a3423581130fb9004e00c8561104a093c3ed818b0025000600c8021003e127c011801100020312010c011003e037c0108033867e0d9c019402180421d8c018c011003e0342010c0190cc6004400f8799018a008c0868a810382002436880d110d6158401880210b3d00d605f86a901ce1a9a018c02308ca010411440238022037c0d5815d1399007e00886bf0d96007c43540218ef21dbc49f88e9084a05f200fc0cf01ca007a009c8150df60f4a008c86d00261aec01086c30021000605682e70001004600c805b0021006e00c82ad093e17a40568001806a2aec000806c80230eac4358683093e006c6e383ff01ca2bf4008401380421aec361801910d6016c1d5802300261d8c0f34013803221ac02d83ab004600fc00d88610976191c018879f0f1e159400940318032016c00d88610976021401885650e42218a018c01910d6016c1d587d700471a0c10980230d060ffc018801b01d6084c08a80e100a234bc3c1855c80b71a0c02bc49300830ba46768118807f1c0c6de40218d0604ca00fc2730231006e00d80a910da0064341801b093e0e0400f8021007e1aec020805710120c8436180dd020e141c17484ef112a016c2358371141a20ba02bcdc707fe039409a8cbe807f00fc39b8dc707fe039435d802302ea02e201fc49f0132132c0ab40218d0600fa00fc0c3070207646e383ff098236c469d401b8d06007c436833d0182024400d80c300320ffc07288210016176430786150046288c69784eb0235006e04a801b0fce0184061401f90da1a0c010803f003e2022023c8cd0ede02ba00fc35d0032054c19086c30aca06a46b68d0508ca1aec020886b08ca0ffc072816d166e007c28540218d0620241ae8020807f030c018c0e5016d00861c08021064200fc06e86c310d60ffc0188d2f0a1a1e3c3e884e5092618343ee40318702037410983ff006100fe01f87db00ca030a01fc0c304260ffc011803181f2038469783df0d760be2010c27d0186065c0698212803702b403a4019804219f402b816f00ba02fc00c807304aa00c4023808f05b2061406583330036037c1cf8089007e02fc12a82d9019619f4094827f01e62ffc05586a50a8613f4278403f817e01bc16c811d00ae35345b9889b08361a2c06d81028037095416c80cb003600fc094827f17fe067c451837a807f0b6412a867d02de3534059889a8063008400c801b00ba047412a80bf00e619f402b816f037a00c401f830501360b6424f81a50156023420d8129000e040c52980b3833a1712055cd4d07f602ec094409b80ae21843cc82ef016612140428577024a198433282c502aa0e941748493054a116a044c14d023e03bc094403f80ba1afc365803e8063017400c8ba701362ea200dc10f0155006600d80190062017200dc01b00320084047810f00ba02fc02b815b025e212c36786c1093e069407a810302ce106c2778bbf04e2016c003840101c60f5a00dc0190042017400d803183c6064a00dc1c3017e19f40b7818302be03c40b1894f000e06ec20c83df10961b04276816103ea169200cc021011e043c02b805d003604dc1aa8019045a20243b1831f037e34dc01882510fae0b2c0a986bd1476290a018c08910721f4c29982cb0e821de200cc2dd021e015c0ad81c1025e232424f89250062100414e83d7003202c2047c05702ee008402e87630036023a09bc04900b904be05f867d04c205ec0dd815f08320412065c99b02520a0a048cb9f01222e52055c255018219f40cc80ab02920b5c0aa80ca812b095406082d5067a0252048c0910251043e0e98035031d02ce059878e81eb19f40b784e701e9042e63a87870f21010617c84c10a0d0086023805d00420c140208226820712fc17c850681df02fc5ef810480830cfc1b380df006706d41ef4021808e01740ca804700ba040c02b8a81038200cc2f480ef03ae042c06f8009006606fc2f480c503821d64404802110d6044437f88cd12021dbc2a9857516b61a340c3879b08d60104087887280430704062831f1a9e00cc06f800900ae1f6c4448871018e15e423a8799110200840bf800e81bf02fc06f8daa821f00841ef40ef808e01740818033017e056c0c1811906c610040778d8b02be041425f819081df122c0b780410a9a0f7c2478590806703140e0848b017e015c0b7817302ca0d9408c8231006603bc09880f707be12fc17c86a9070a050400384191b1a06ea019c18900a200cc2b940ef81de043a088c31f0591042e40180d90301040e02380d100b901b603680b081cf12fc08240c5817e13441a286a8812b045c5d0828480eb0cf404a405d808e052c43680c3098a053c02e83ff027a068c03a40b98982150205bc3ff08a2034c30b405d891605bc26280b8807f122c0b7886b007e01740844047808e2eda05ac0ed000d025617080c10206042c08b8094808f011c3414049817e0d1469180bf068a06d4024409b836a135a04bc999022e001c17180ed01360b0a04ac25b0222001a02bc09700ae025405a8071893601c205ac097016a078c54d4095812a025a038c07103b502d604b8057016a) (ReplayFast.packedGroup 5 0x12cc0028100801b006406f83a900ee0ba423d84950c32141c0fc88d1002e00a40914009800201e4043800d0c8617a401180251062002441740258032062c00585d9003e003c44b80091129008e43580090fcd00860088003002a13ec3618023000200342f480210642009441187d10062209c23a8d6d054d00c600c85e900020ea403b835b03010096011800d0bd200843eb8019198e04ea010c0190002003449783a900420d9408c83bb006220bc0968405004a0292018c01906ca0eec01083230002003449786630062062c588892680630064006800110d61f64090826f09361f6a012c82f09ba009441385b5104a126c02a8506804b125406b8350804300343498381004a09f4410835b0232022c06e84cb11121f6c4dc8020801b0284006886a80471b0c00c88030002202c40b801b0f9e17a40c5801f101e12540cd401f80320f0c5b0401b81420032001c003002a1d8a001c0190022008c3cc8001002a006c33186d10062000c2b0801f1012190c041868d0ef224fc2eb8d59103a075c418401f803200c436880230f32000400a81c113d6206443e83e70ef224fc2eb81e88007006401886d10022008c3cc8001002a006c3318079010e007c2b18643010621ac001868d00121de4418893f1ab100c600880230057031443640238d8613ec00080230352042c00e40238fae21ac0508022803700641d4894300ee006a011c011002a00360008245023210140e88615001a03f200fc019000200443cc80c90aca007c01180870c86011c15940238022007c3cc800100f206a4062881911660c74423832b134a0d54176401f800206a40e088b308a2007c13e819706be2494202804300d604ac01e401f803215940e0881900021e6406489eb015e1de449f81a90bae04e44238355032d007600c866300f61e6200ac6bd0029006e064804b0f390056008802a8007006443580090c86198c000887d0f521f9c2b182cd159e006422880d3014205140b5861101aa0fc420283b5003a03ec0e782db1242087c0d3820700060132008c6cb0d7e1d8c43586830022006c00f86bf0092070405f8001019e1f0435382fd1012353c00a8823059e1f4200ac0bf019e1f046a786a705fa00040e08015059e1f5a00ac0190c8624bc1d487d9141a24a400a846508e21bfc4388873120211ec4b482b080231afc3b180190d0602fc0e0886b019e1a9c17e87c100022c5c33186d11012190c6a78011125e3414346815319261de43c7893f00a5004605f80cf0d4e0e1400840218032093c13e80d308a2046449380430e1a289c106401f855a00442f4401b85ce004600c800110d602840678109048a)) (q (ReplayFast.packedGroup 4 0xe0400182690389003e361863d0002003c03f801c801f002443586c500361f5a005c33f012d002635e886b0d76000c0d8886c800f1b0c00c800305c61f5c0d080cd0182000443580a1035a077c0938007013e071c12c81c8800b0ba423d84950a0e36b45588b22800700543b180190022000c00a80010752008400485f9000a17a42ca800b002e004c03b82e908f6125422c8dad0c6618a420a83df0262166400740178002004400a80030042001400585e91062070406c81d700e20602009c0190c860004127800d0382031418f8071002609bc43987d908d6031a006c01910fa1f9c44b818b003d002e00c85e91016206440187cf0316002c2ec800f101e008c00f40058032004400a8003004200242fc800105ce00e400b835b06ca04641b1823100c600940b8809300be02fc06f800d00b200bc35280f7017a2cfc07983df0a020012012c01905ce046461682fd06ca08c41ad8d4f06c6190c01c81a9001215842fc8001005600944188823001a011441380690e622d82012c0190c860b9c331802700b21194521868d02a21db403e81ca802f06a400880150006008400485f9070220642fe80170101008e0388a80802f0064062803503ae0b9c01c800106ca04641b18387001a018c01786a5020a2cfc07982f9000b13c40e5862f034e) (q (ReplayFast.packedGroup 3 0xc060800f05c6005c0098003001e0b8c060800b0032001c15f80090022000c00781a9002a2184320801700020ea405480050019005e0048011001e001c4108019000606a400a8861002e0cf425d800107521a4c00282bf031618f41ad802d0aca217c00f81af1079005e00c81a9002a000c17180c10002266407f81170b2a02d40b4401580060b8c0608001013e077424d88b5053e03a407680a30076019c4b082770a1610f4270813e8027002c41840118006003c04e8682800f001c00480030fae013c0094007800e003e00880030182003c19f81b51a460d9c1ef400f801e21b2009c00305c200da008c00f0d96) (ReplayFast.packedGroup 0 0x28e000400487628003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446945 : (runProg 6 (evenMask 217) (s2446945,get4 s2446945 0) p2446945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h33 h64 h80 h95 h124 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2446945 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1122,Z2055,Z2888⟩,⟨⟨Z440,Z4132,Z440,Z440⟩,Z1335,(R u60 Z2237 60),(R Z3050 u124 124)⟩,⟨(R Z646 u69 69),Z1502,Z2466,Z3564⟩,⟨Z914,Z1606,Z2677,Z3875⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u33 Z4036 33),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u95 (R u71 Z1175 71) 95),(R (R Z2139 u34 34) u41 41),(R u57 Z2925 57)⟩,⟨⟨Z483,Z4151,Z483,Z483⟩,(R u95 Z1379 95),(R Z2270 u124 124),Z3203⟩,⟨(R Z701 u80 80),Z1518,(R (R Z2564 u34 34) u49 49),Z3620⟩,⟨(R Z964 u67 67),(R Z1761 u97 97),(R u101 Z2742 101),Z3953⟩⟩,⟨⟨⟨Z285,Z4059,Z285,Z285⟩,Z1224,Z2169,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z526,(R u60 Z1404 60),Z2359,(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u65 Z843 65),Z1540,(R Z2619 u35 35),Z3722⟩,⟨Z1008,Z1852,Z2792,Z3973⟩⟩,⟨⟨⟨(R u71 Z363 71),(R u33 Z4085 33),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1277 121),Z2221,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z587,Z1431,Z2380,Z3382⟩,⟨Z895,(R u95 Z1586 95),(R u60 Z2652 60),Z3825⟩,⟨Z1062,(R u101 Z1933 101),Z2834,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u33 Z4020 33),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1126,(R Z2059 u103 103),Z2898⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,Z1339,(R u60 Z2242 60),(R u64 (R u60 Z3064 60) 64)⟩,⟨Z652,Z1506,(R (R Z2485 u80 80) u128 128),Z3570⟩,⟨Z922,(R u95 Z1637 95),Z2685,Z3880⟩⟩,⟨⟨⟨Z181,Z4043,Z181,Z181⟩,Z1200,Z2144,(R u121 Z2933 121)⟩,⟨⟨Z487,Z4156,Z487,Z487⟩,(R u95 Z1386 95),(R u101 Z2307 101),(R (R Z3207 u125 125) u128 128)⟩,⟨(R u7 Z710 7),Z1528,Z2574,Z3658⟩,⟨Z970,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2764,Z3958⟩⟩,⟨⟨⟨Z290,Z4064,Z290,Z290⟩,Z1228,(R (R Z2194 u35 35) u41 41),(R u57 Z2953 57)⟩,⟨(R Z540 u67 67),Z1408,Z2367,(R u64 Z3279 64)⟩,⟨(R u65 Z851 65),Z1544,Z2640,Z3775⟩,⟨Z1012,Z1861,Z2796,Z3978⟩⟩,⟨⟨⟨(R u71 Z370 71),(R u33 Z4093 33),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1288,Z2225,(R u57 Z3010 57)⟩,⟨(R Z595 u80 80),(R Z1442 u124 124),Z2411,Z3433⟩,⟨Z902,(R u95 Z1591 95),(R u60 Z2658 60),Z3835⟩,⟨(R Z1075 u69 69),(R u101 Z1938 101),Z2841,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4027,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1161 71),(R u121 Z2096 121),(R Z2907 u128 128)⟩,⟨⟨Z472,Z4141,Z472,Z472⟩,(R Z1362 u31 31),Z2253,(R u57 Z3118 57)⟩,⟨Z685,Z1510,(R u121 Z2519 121),Z3577⟩,⟨Z945,Z1750,(R Z2694 u124 124),Z3942⟩⟩,⟨⟨⟨Z185,Z4048,Z185,Z185⟩,Z1213,Z2156,(R u121 Z2938 121)⟩,⟨⟨Z491,Z4161,Z491,Z491⟩,Z1396,(R u101 Z2320 101),(R Z3237 u31 31)⟩,⟨(R u71 Z746 71),Z1532,Z2588,Z3708⟩,⟨Z995,(R (R Z1842 u34 34) u35 35),Z2780,Z3962⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4071,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),Z2207,(R u121 Z2977 121)⟩,⟨Z546,(R u60 Z1413 60),Z2371,Z3331⟩,⟨Z864,Z1550,Z2644,Z3783⟩,⟨Z1020,Z1867,Z2802,Z3982⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4105,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1312,(R u60 Z2229 60),(R u57 Z3014 57)⟩,⟨Z599,(R Z1469 u31 31),Z2418,Z3472⟩,⟨Z906,(R u95 Z1597 95),(R u60 Z2662 60),Z3860⟩,⟨Z1091,Z2011,(R Z2855 u103 103),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u95 (R u71 Z1169 71) 95),(R u121 Z2109 121),(R u57 Z2914 57)⟩,⟨⟨Z479,Z4146,Z479,Z479⟩,(R Z1366 u31 31),Z2260,(R u64 Z3173 64)⟩,⟨Z697,Z1514,(R u121 Z2532 121),Z3591⟩,⟨Z952,Z1754,(R u101 Z2729 101),(R u33 Z3946 33)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4053,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1220,Z2165,(R (R u121 Z2945 121) u125 125)⟩,⟨Z520,Z1400,Z2345,(R (R Z3258 u125 125) u128 128)⟩,⟨Z770,Z1536,Z2594,Z3715⟩,⟨Z1001,Z1846,Z2786,(R u33 Z3966 33)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4075,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1270 121),Z2217,(R u121 Z2981 121)⟩,⟨Z572,Z1423,Z2376,Z3339⟩,⟨Z882,(R u95 Z1582 95),Z2648,Z3791⟩,⟨Z1053,(R u101 Z1891 101),Z2806,Z3987⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4109,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1322,(R u60 Z2233 60),(R u121 Z3038 121)⟩,⟨Z632,(R u95 Z1476 95),(R Z2434 u103 103),Z3509⟩,⟨Z910,(R u95 Z1602 95),Z2666,Z3864⟩,⟨Z1113,Z2051,Z2859,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1123,Z2056,Z2889⟩,⟨⟨Z452,Z4133,Z452,Z452⟩,Z1336,Z2238,(R u64 (R u60 Z3057 60) 64)⟩,⟨(R Z647 u69 69),Z1503,Z2472,Z3566⟩,⟨Z915,(R Z1627 u31 31),Z2679,Z3876⟩⟩,⟨⟨⟨Z178,Z4038,Z178,Z178⟩,Z1182,(R Z2140 u41 41),(R u57 (R (R Z2929 u41 41) u49 49) 57)⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,Z1381,(R Z2273 u124 124),Z3204⟩,⟨(R Z702 u80 80),Z1519,(R (R Z2565 u34 34) u49 49),Z3652⟩,⟨(R Z966 u67 67),(R Z1763 u97 97),(R u101 Z2745 101),Z3954⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,Z1225,Z2170,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z529,Z1405,Z2361,(R u64 (R u60 Z3275 60) 64)⟩,⟨(R u65 Z845 65),Z1541,Z2627,Z3724⟩,⟨Z1009,Z1856,Z2793,Z3974⟩⟩,⟨⟨⟨(R u71 Z364 71),(R u33 Z4087 33),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1279 121),Z2222,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z588,Z1432,Z2381,Z3386⟩,⟨Z897,(R u95 Z1588 95),(R u60 Z2655 60),Z3829⟩,⟨Z1067,(R u101 Z1934 101),Z2836,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4022,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1127,(R Z2060 u103 103),Z2901⟩,⟨⟨Z467,Z4138,Z467,Z467⟩,Z1340,(R u60 Z2243 60),(R u64 (R u60 Z3069 60) 64)⟩,⟨Z678,Z1507,(R (R Z2486 u80 80) u128 128),Z3572⟩,⟨Z926,Z1643,Z2686,Z3881⟩⟩,⟨⟨⟨Z182,Z4044,Z182,Z182⟩,Z1209,Z2148,(R u121 Z2934 121)⟩,⟨⟨Z488,Z4157,Z488,Z488⟩,Z1391,(R u101 Z2311 101),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u7 Z723 7),Z1529,Z2580,Z3689⟩,⟨Z973,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2766,Z3959⟩⟩,⟨⟨⟨Z293,(R u33 Z4065 33),Z293,Z293⟩,Z1229,(R Z2195 u35 35),(R u57 Z2954 57)⟩,⟨(R Z541 u67 67),(R u60 Z1409 60),Z2368,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R u65 Z853 65),Z1545,Z2641,Z3776⟩,⟨Z1017,Z1864,Z2797,Z3979⟩⟩,⟨⟨⟨(R Z386 u80 80),(R u33 Z4095 33),(R Z386 u80 80),(R Z386 u80 80)⟩,Z1309,(R u60 Z2226 60),(R u57 Z3011 57)⟩,⟨Z596,(R Z1443 u124 124),Z2412,Z3437⟩,⟨Z903,(R u95 Z1592 95),Z2659,Z3840⟩,⟨Z1076,(R u101 Z1939 101),Z2843,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u95 (R u71 Z1163 71) 95),(R u121 Z2100 121),(R Z2909 u128 128)⟩,⟨⟨Z476,Z4142,Z476,Z476⟩,(R Z1363 u31 31),Z2254,Z3158⟩,⟨Z687,Z1511,(R u121 Z2523 121),Z3578⟩,⟨Z947,Z1751,(R Z2697 u124 124),Z3943⟩⟩,⟨⟨⟨Z186,Z4049,Z186,Z186⟩,Z1215,Z2158,(R u121 Z2942 121)⟩,⟨⟨Z492,Z4163,Z492,Z492⟩,Z1397,(R Z2325 u125 125),(R u95 Z3255 95)⟩,⟨(R u95 (R u71 Z748 71) 95),Z1533,Z2589,Z3710⟩,⟨Z996,(R Z1843 u35 35),Z2781,Z3963⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4072,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u57 Z1248 57),Z2211,(R u121 Z2978 121)⟩,⟨Z555,(R u60 Z1414 60),Z2372,Z3333⟩,⟨Z875,Z1551,Z2645,Z3784⟩,⟨Z1021,Z1868,Z2803,Z3983⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4106,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1313,Z2230,(R u57 Z3015 57)⟩,⟨Z628,(R Z1470 u31 31),Z2420,Z3505⟩,⟨Z907,(R u95 Z1598 95),Z2663,Z3861⟩,⟨Z1104,(R (R Z2035 u38 38) u39 39),(R Z2856 u103 103),(R u33 Z4003 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4033,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1171 71),(R Z2112 u97 97),(R u57 Z2915 57)⟩,⟨⟨Z480,Z4147,Z480,Z480⟩,(R u95 Z1372 95),Z2262,Z3183⟩,⟨Z698,Z1515,Z2541,Z3596⟩,⟨Z956,Z1755,(R u101 Z2732 101),Z3948⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4056,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1221,Z2166,Z2946⟩,⟨Z522,(R u60 Z1401 60),Z2348,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z771,Z1537,(R (R Z2615 u35 35) u49 49),Z3716⟩,⟨Z1002,Z1848,Z2788,Z3968⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4077,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u121 Z1271 121),Z2218,(R u121 Z2982 121)⟩,⟨Z576,Z1425,Z2377,Z3341⟩,⟨Z891,(R u95 Z1583 95),(R u60 Z2649 60),Z3792⟩,⟨Z1054,(R u101 Z1892 101),Z2811,Z3990⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4110,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1325,Z2234,(R u121 Z3039 121)⟩,⟨Z635,(R Z1498 u125 125),Z2435,Z3512⟩,⟨Z911,(R u95 Z1603 95),(R u60 Z2667 60),Z3866⟩,⟨Z1119,Z2052,Z2862,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1124,Z2057,Z2892⟩,⟨⟨Z453,Z4134,Z453,Z453⟩,Z1337,(R u60 Z2239 60),(R u64 (R u60 Z3058 60) 64)⟩,⟨(R Z649 u69 69),Z1504,(R Z2482 u128 128),Z3568⟩,⟨Z916,(R u95 Z1633 95),Z2680,Z3877⟩⟩,⟨⟨⟨Z179,Z4041,Z179,Z179⟩,Z1193,(R (R Z2141 u34 34) u41 41),(R u121 Z2930 121)⟩,⟨⟨Z485,Z4153,Z485,Z485⟩,(R u95 Z1384 95),(R Z2274 u124 124),(R (R Z3205 u125 125) u128 128)⟩,⟨Z703,Z1520,(R (R Z2566 u34 34) u49 49),Z3653⟩,⟨(R Z968 u67 67),Z1799,(R Z2748 u125 125),Z3955⟩⟩,⟨⟨⟨Z288,Z4061,Z288,Z288⟩,Z1226,(R (R Z2191 u35 35) u41 41),(R u57 Z2951 57)⟩,⟨Z535,Z1406,Z2365,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u65 Z847 65),Z1542,Z2630,Z3756⟩,⟨Z1010,Z1857,Z2794,Z3975⟩⟩,⟨⟨⟨(R u71 Z366 71),(R u33 Z4089 33),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1280 121),Z2223,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z593 u80 80),Z1434,Z2382,Z3388⟩,⟨Z899,(R u95 Z1589 95),(R u60 Z2656 60),Z3830⟩,⟨(R Z1070 u69 69),(R u101 Z1936 101),Z2837,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R Z2061 u103 103),Z2904⟩,⟨⟨Z469,Z4139,Z469,Z469⟩,Z1341,Z2250,(R u60 Z3076 60)⟩,⟨Z683,Z1508,(R (R Z2487 u80 80) u128 128),Z3574⟩,⟨(R (R Z938 u3 3) u17 17),(R (R Z1658 u80 80) u128 128),Z2689,Z3939⟩⟩,⟨⟨⟨Z183,Z4045,Z183,Z183⟩,Z1210,Z2150,(R u121 Z2936 121)⟩,⟨⟨Z489,Z4158,Z489,Z489⟩,Z1394,(R u101 Z2313 101),(R Z3209 u125 125)⟩,⟨(R u71 Z742 71),Z1530,Z2583,Z3696⟩,⟨Z992,Z1818,Z2768,Z3960⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4067,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1235,Z2201,(R u57 Z2955 57)⟩,⟨(R Z544 u67 67),(R u60 Z1410 60),Z2369,(R u64 (R u60 Z3282 60) 64)⟩,⟨(R u65 Z854 65),Z1546,Z2642,Z3780⟩,⟨Z1018,Z1865,Z2799,Z3980⟩⟩,⟨⟨⟨(R u65 Z415 65),(R u33 Z4099 33),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1310,Z2227,(R u57 Z3012 57)⟩,⟨(R Z597 u80 80),(R Z1444 u124 124),Z2414,Z3439⟩,⟨Z904,(R u95 Z1594 95),Z2660,Z3858⟩,⟨Z1080,(R u101 Z1940 101),Z2845,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4029,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1165 71),(R u121 Z2102 121),(R Z2910 u128 128)⟩,⟨⟨Z477,Z4143,Z477,Z477⟩,(R Z1364 u31 31),Z2256,(R u64 Z3162 64)⟩,⟨Z695,Z1512,(R u121 Z2525 121),Z3579⟩,⟨Z948,Z1752,(R Z2698 u124 124),Z3944⟩⟩,⟨⟨⟨Z187,Z4050,Z187,Z187⟩,Z1217,Z2161,(R u121 Z2943 121)⟩,⟨⟨Z493,Z4164,Z493,Z493⟩,(R u60 Z1398 60),Z2329,(R u95 Z3256 95)⟩,⟨(R u71 Z749 71),Z1534,Z2591,Z3712⟩,⟨Z997,(R Z1844 u34 34),Z2783,Z3964⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4073,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1265 121),Z2213,(R u121 Z2979 121)⟩,⟨Z569,Z1421,Z2374,Z3335⟩,⟨Z877,(R u95 Z1580 95),Z2646,Z3786⟩,⟨Z1022,Z1869,Z2804,Z3984⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4107,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1314,(R u60 Z2231 60),(R u121 Z3036 121)⟩,⟨Z629,(R u95 Z1474 95),Z2427,Z3506⟩,⟨Z908,(R u95 Z1600 95),(R u60 Z2664 60),Z3862⟩,⟨Z1107,Z2048,(R Z2857 u103 103),Z4008⟩⟩⟩,⟨⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R u95 (R u71 Z1172 71) 95),Z2117,(R u57 Z2918 57)⟩,⟨⟨Z481,Z4148,Z481,Z481⟩,(R u95 Z1373 95),Z2264,Z3201⟩,⟨(R Z699 u80 80),Z1516,(R (R Z2562 u34 34) u49 49),Z3613⟩,⟨Z958,Z1758,(R u101 Z2736 101),Z3951⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4057,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1222,Z2167,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z523,Z1402,Z2356,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z783,Z1538,(R Z2616 u49 49),Z3718⟩,⟨Z1004,Z1849,Z2790,Z3971⟩⟩,⟨⟨⟨Z334,Z4078,Z334,Z334⟩,(R u121 Z1274 121),Z2219,(R Z2998 u124 124)⟩,⟨Z580,Z1426,Z2378,Z3357⟩,⟨Z892,(R u95 Z1584 95),Z2650,Z3823⟩,⟨Z1056,(R u101 Z1901 101),(R (R Z2830 u39 39) u53 53),Z3991⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4112,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1328,(R u60 Z2235 60),(R u121 Z3040 121)⟩,⟨Z638,Z1500,Z2462,Z3515⟩,⟨Z912,(R u95 Z1604 95),Z2674,Z3873⟩,⟨Z1120,Z2053,Z2882,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4019,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1125,(R Z2058 u103 103),Z2897⟩,⟨⟨Z456,Z4135,Z456,Z456⟩,Z1338,(R u60 Z2240 60),(R u64 (R u60 Z3059 60) 64)⟩,⟨(R Z651 u69 69),Z1505,(R (R Z2484 u80 80) u128 128),Z3569⟩,⟨Z917,(R u95 Z1634 95),Z2683,Z3879⟩⟩,⟨⟨⟨Z180,Z4042,Z180,Z180⟩,Z1195,(R Z2143 u34 34),(R u121 Z2932 121)⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,(R u95 Z1385 95),(R u101 Z2304 101),(R (R Z3206 u125 125) u128 128)⟩,⟨(R Z704 u80 80),Z1527,(R Z2567 u34 34),Z3656⟩,⟨(R Z969 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2753,Z3956⟩⟩,⟨⟨⟨Z289,Z4063,Z289,Z289⟩,Z1227,(R Z2193 u41 41),(R u57 Z2952 57)⟩,⟨Z538,(R u60 Z1407 60),Z2366,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u65 Z849 65),Z1543,Z2639,Z3763⟩,⟨Z1011,Z1859,Z2795,Z3976⟩⟩,⟨⟨⟨(R u71 Z367 71),(R u33 Z4091 33),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1282,Z2224,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z594 u80 80),Z1437,Z2409,Z3432⟩,⟨Z901,(R u95 Z1590 95),Z2657,Z3833⟩,⟨(R Z1072 u69 69),(R u101 Z1937 101),Z2839,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),(R u121 Z2093 121),(R Z2906 u128 128)⟩,⟨⟨Z470,Z4140,Z470,Z470⟩,Z1349,Z2251,(R u57 Z3112 57)⟩,⟨Z684,Z1509,(R u121 Z2516 121),Z3575⟩,⟨Z944,Z1749,Z2692,Z3940⟩⟩,⟨⟨⟨Z184,Z4046,Z184,Z184⟩,Z1212,Z2154,(R u121 Z2937 121)⟩,⟨⟨Z490,Z4160,Z490,Z490⟩,Z1395,(R u101 Z2317 101),Z3211⟩,⟨(R u95 (R u71 Z745 71) 95),Z1531,Z2586,Z3707⟩,⟨Z994,(R (R Z1839 u34 34) u35 35),Z2771,Z3961⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4070,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1239 57),Z2203,(R u57 Z2956 57)⟩,⟨(R Z545 u67 67),(R u60 Z1412 60),Z2370,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z859,Z1547,Z2643,Z3782⟩,⟨Z1019,Z1866,Z2801,Z3981⟩⟩,⟨⟨⟨(R u65 Z418 65),(R u33 Z4101 33),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1311,Z2228,(R u57 Z3013 57)⟩,⟨(R Z598 u80 80),(R Z1445 u124 124),Z2415,Z3456⟩,⟨Z905,(R u95 Z1595 95),(R u60 Z2661 60),Z3859⟩,⟨Z1083,(R u101 Z1941 101),Z2850,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4030,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1167 71),(R u121 Z2106 121),(R Z2911 u128 128)⟩,⟨⟨Z478,Z4145,Z478,Z478⟩,Z1365,Z2258,(R u64 Z3172 64)⟩,⟨Z696,Z1513,(R u121 Z2529 121),Z3589⟩,⟨Z950,Z1753,(R Z2699 u124 124),Z3945⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u33 Z4051 33),(R Z188 u67 67),(R Z188 u67 67)⟩,Z1219,Z2164,(R u121 Z2944 121)⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,Z1399,Z2342,(R u95 Z3257 95)⟩,⟨(R u95 (R u71 Z751 71) 95),Z1535,Z2592,Z3713⟩,⟨Z1000,Z1845,Z2784,Z3965⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1268 121),Z2214,(R u121 Z2980 121)⟩,⟨Z570,Z1422,Z2375,Z3337⟩,⟨Z879,(R u95 Z1581 95),Z2647,Z3789⟩,⟨Z1023,Z1870,Z2805,(R u33 Z3985 33)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4108,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1319,Z2232,(R u121 Z3037 121)⟩,⟨Z631,(R u95 Z1475 95),(R Z2430 u103 103),Z3508⟩,⟨Z909,(R u95 Z1601 95),(R u60 Z2665 60),Z3863⟩,⟨Z1112,Z2049,(R Z2858 u103 103),Z4009⟩⟩⟩,⟨⟨⟨⟨Z161,Z4035,Z161,Z161⟩,(R u71 Z1174 71),(R (R Z2138 u34 34) u41 41),(R u57 Z2922 57)⟩,⟨⟨Z482,Z4149,Z482,Z482⟩,(R u95 Z1378 95),Z2267,Z3202⟩,⟨(R Z700 u80 80),Z1517,(R Z2563 u49 49),Z3616⟩,⟨Z961,(R Z1760 u97 97),(R u101 Z2738 101),Z3952⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,Z1223,Z2168,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z525,(R u60 Z1403 60),Z2358,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u65 Z840 65),Z1539,(R (R Z2618 u35 35) u49 49),Z3721⟩,⟨Z1006,Z1850,Z2791,Z3972⟩⟩,⟨⟨⟨(R u7 Z341 7),(R u33 Z4079 33),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1276 121),Z2220,Z2999⟩,⟨Z581,Z1428,Z2379,Z3359⟩,⟨Z894,(R u95 Z1585 95),Z2651,Z3824⟩,⟨Z1058,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2833,Z3992⟩⟩,⟨⟨⟨Z436,Z4113,Z436,Z436⟩,Z1331,Z2236,(R u121 Z3041 121)⟩,⟨Z644,Z1501,Z2463,Z3563⟩,⟨Z913,(R u95 Z1605 95),Z2676,Z3874⟩,⟨Z1121,Z2054,Z2886,Z4015⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446945 ok2446945)
