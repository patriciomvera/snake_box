import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125358553464916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 48933972287513) (lf 3457325)) (node (lf 14026940553) (lf 8120623145) (lf 15504007331) (lf 3408249)) (node (lf 103914654638235) (lf 106115691372719) (lf 109412288176133265261609002) (lf 16912449560)) (node (lf 125905692598437) (lf 8560226109437932765320) (lf 2040024) (lf 102266795671606))) (node (node (node (lf 10000375941) (lf 16644833400) (lf 10000375941) (lf 10000375941)) (lf 864788446912544936) (lf 1827037) (lf 3227973)) (node (lf 29139004497941) (lf 105016045559987) (lf 1062977070778040484) (lf 3211649)) (node (lf 12819095703) (lf 106115624304816) (lf 139104127590573) (lf 138548935098396)) (node (lf 100617059360931) (lf 62127843385361) (lf 17114710238) (lf 117660227125306))) (node (node (node (lf 92918464454789) (lf 17047683192) (lf 92918464454789) (lf 92918464454789)) (lf 12282388643) (lf 123709890928797) (lf 3490133)) (node (lf 30238247673875) (lf 35738221912093) (lf 1044962122311188646) (lf 14228185172)) (node (lf 1008894837821505680) (lf 97926090784102505085681668) (lf 111225898279995991999184976) (lf 136350717116456)) (node (lf 1044931881915957384) (lf 51132995624981) (lf 3350935) (lf 12885819456))) (node (node (lf 647215) (lf 3691307031) (lf 123710025113761) (lf 3408231)) (node (lf 5972959257) (lf 106115557138589) (lf 57731139051561) (lf 11274616856)) (node (lf 29140078370853) (lf 48933703852101) (lf 13651140118577370775602) (lf 138550008840236)) (node (lf 97318390292645) (lf 103367511432038939215052822) (lf 3522835) (lf 126457259802696)))) (node (node (node (node (lf 1204359) (lf 138552693194836) (lf 1204359) (lf 1204359)) (lf 26941055115281) (lf 119311441764553) (lf 3473717)) (node (lf 7674638256168252833928) (lf 8120705077) (lf 59930162274341) (lf 3506553)) (node (lf 121508719730837) (lf 140200686117023) (lf 62129722712109) (lf 98966515908636)) (node (lf 99517413499013) (lf 647245) (lf 8389615675) (lf 116560447045686))) (node (node (node (lf 13221798021) (lf 15301738596) (lf 13221798021) (lf 13221798021)) (lf 864788446778294416) (lf 122060556353690) (lf 3457353)) (node (lf 46731190509573) (lf 855786745484361882) (lf 108203214782563847118798918) (lf 10470088732)) (node (lf 35736342749213) (lf 106115489988768) (lf 1957999) (lf 100066832859176)) (node (lf 8486285992611741450374) (lf 1728595) (lf 140203706269886) (lf 12483166266))) (node (node (lf 756683911430455428) (lf 1482805) (lf 192420910841886) (lf 3473751)) (node (lf 100615985488019) (lf 68723570810909) (lf 66527500755045) (lf 1835143)) (node (lf 87650737709102135901454371) (lf 125908377182341) (lf 111225898279995991730552880) (lf 100067101294636)) (node (lf 32438613270563) (lf 12544200349672429731860) (lf 3482023) (lf 14227767363))) (node (node (lf 1433745) (lf 104465887019158) (lf 8302034753247350751392) (lf 3162479)) (node (lf 32437539397651) (lf 139101174472861) (lf 136904835916005) (lf 12482723864)) (node (lf 55528088969221) (lf 99135754527523827993837576) (lf 15168323762) (lf 105565196386356)) (node (lf 8707709976289488486540) (lf 999917878962176150) (lf 3440925) (lf 17047289928)))) (node (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 62126769446953) (lf 136903762043081) (lf 3424567)) (node (lf 14161191059) (lf 4362412057) (lf 13134568224772871192612) (lf 3375485)) (node (lf 8117414157133615890572) (lf 140200551833775) (lf 68727060930661) (lf 109961632350236)) (node (lf 1368103) (lf 6241755205) (lf 14020102025499227553852) (lf 126456051843126))) (node (node (node (lf 581639) (lf 15435956326) (lf 581639) (lf 581639)) (lf 3691405331) (lf 68725718491165) (lf 3244363)) (node (lf 117108525670547) (lf 68723839311931) (lf 131407277777123) (lf 12080701492)) (node (lf 35736342700049) (lf 811075) (lf 140203773452463) (lf 109962437656616)) (node (lf 97318121824421) (lf 14430150867) (lf 70926621089857) (lf 12885450816))) (node (node (lf 24740957888517) (lf 99517816152213) (lf 140202833862871) (lf 3514795)) (node (lf 963857191810515078) (lf 106115557187741) (lf 62129454243913) (lf 1106032)) (node (lf 15235063971) (lf 56630687899719) (lf 974931) (lf 11543371820)) (node (lf 95669055742114) (lf 990910679573217476) (lf 3178765) (lf 16643981379))) (node (node (lf 95668115996806) (lf 4362526773) (lf 1859683) (lf 3441009)) (node (lf 837756402579759250) (lf 139100905906333) (lf 136904835915945) (lf 647192)) (node (lf 88255274378863047984037892) (lf 119311039013063) (lf 7986798679) (lf 117659824472116)) (node (lf 11879702695) (lf 1777753) (lf 3178789) (lf 15301640271)))) (node (node (node (node (lf 9463472261) (lf 17047404630) (lf 9463472261) (lf 9463472261)) (lf 106114751766697) (lf 136904298930377) (lf 3350935)) (node (lf 7748434236364146507923) (lf 1531963) (lf 125909316706469) (lf 3473789)) (node (lf 12819112095) (lf 96718788228421268288176160) (lf 68726792429645) (lf 125354795368476)) (node (lf 127004935774371) (lf 778319) (lf 139104127525053) (lf 17047142454))) (node (node (node (lf 1630343) (lf 16643981424) (lf 1630343) (lf 1630343)) (lf 12550840499) (lf 16980353237) (lf 3375445)) (node (lf 117110136348821) (lf 33539064438813) (lf 131407143526567) (lf 1105987)) (node (lf 106113677893777) (lf 46734143692805) (lf 70926084202577) (lf 15033761832)) (node (lf 128104984289445) (lf 14430134419) (lf 3195139) (lf 117660629778496))) (node (node (lf 94568470126724) (lf 99517749035156) (lf 123710025212121) (lf 3457381)) (node (lf 2214797335) (lf 139100906021045) (lf 62129454227529) (lf 16912539772)) (node (lf 24741763391523) (lf 126457260597382) (lf 1007667) (lf 125355869110316)) (node (lf 90673421238059478307651620) (lf 1761367) (lf 3211535) (lf 116561655005256))) (node (node (lf 11879456909) (lf 4362526761) (lf 7181492323) (lf 3424627)) (node (lf 51129505521677) (lf 106115691405495) (lf 128108474212521) (lf 15301640216)) (node (lf 99517413499043) (lf 119310502109321) (lf 8121147497) (lf 12080513076)) (node (lf 12819226795) (lf 66526426882121) (lf 3506473) (lf 16912449615))))) (node (node (node (node (node (lf 1106053) (lf 126458065109076) (lf 1106053) (lf 1106053)) (lf 8781505959783715651750) (lf 66526426865689) (lf 3522861)) (node (lf 11879587985) (lf 8120623129) (lf 126459139874978) (lf 3424633)) (node (lf 103914654638229) (lf 106115691372703) (lf 1941613) (lf 2080792)) (node (lf 99517145063557) (lf 8560262138234951729288) (lf 16712007896) (lf 105565330604086))) (node (node (node (lf 13221601413) (lf 16913268860) (lf 13221601413) (lf 13221601413)) (lf 797232803100295312) (lf 1810587) (lf 3227975)) (node (lf 46731190542357) (lf 855787295844221098) (lf 1044961022799544484) (lf 3244417)) (node (lf 14966579351) (lf 106115624304800) (lf 16913375460) (lf 17046929436)) (node (lf 127005875298467) (lf 12396576851988690042896) (lf 17114710206) (lf 15033909306))) (node (node (node (lf 110510650499205) (lf 17047715964) (lf 110510650499205) (lf 110510650499205)) (lf 12282388627) (lf 139103322218653) (lf 3539285)) (node (lf 47830433718291) (lf 68723839311917) (lf 1071983720075411622) (lf 14362001415)) (node (lf 1008911880453079184) (lf 125908377215173) (lf 111225898279995991999184944) (lf 138549740404776)) (node (lf 1044931881915941000) (lf 51133264076869) (lf 3391749) (lf 136352327729216))) (node (node (lf 9961593105864873607174) (lf 93696104730988573316399126) (lf 123709890961569) (lf 3424615)) (node (lf 84628054144109948558278664) (lf 139101174472885) (lf 66528037642313) (lf 11543085080)) (node (lf 24741763391493) (lf 57729796874309) (lf 1859795) (lf 17047060524)) (node (lf 130304812884139) (lf 122610110881943) (lf 3375385) (lf 13422690376)))) (node (node (node (node (lf 1335431) (lf 17047388244) (lf 1335431) (lf 1335431)) (lf 62125695672361) (lf 136903762043093) (lf 3506485)) (node (lf 1204243) (lf 3557105689) (lf 13134568226422340206660) (lf 3539321)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 68726792478821) (lf 100066027552796)) (node (lf 125906229502117) (lf 876623) (lf 8255266875) (lf 117659958689846))) (node (node (node (lf 1105927) (lf 136354743648356) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 1810525) (lf 3490121)) (node (lf 46732801187861) (lf 1548349) (lf 108203214782563847118798886) (lf 11274616839)) (node (lf 35736342749209) (lf 565315) (lf 62129856929895) (lf 102265856147496)) (node (lf 8486322024707295297670) (lf 5839167571) (lf 70926889590897) (lf 136351925076026))) (node (node (lf 900799099506311300) (lf 4094074901) (lf 15101321431) (lf 3490135)) (node (lf 118209782145171) (lf 68723570745373) (lf 57731273498697) (lf 15301640199)) (node (lf 11208532131) (lf 116561655931012) (lf 111225898279994892218925104) (lf 102266124582956)) (node (lf 58827831877675) (lf 12544182333624451366932) (lf 3490053) (lf 14362001475))) (node (node (lf 1302663) (lf 100617260679318) (lf 1013431976714764448) (lf 3211631)) (node (lf 87421711769747) (lf 103915996946589) (lf 128108608659657) (lf 12885426200)) (node (lf 55528894341157) (lf 99135754527527676485877768) (lf 8121147495) (lf 109963242962996)) (node (lf 8707709976289488437388) (lf 972895731106496662) (lf 3522845) (lf 14227767375)))) (node (node (node (node (lf 1409392645) (lf 14362214486) (lf 1409392645) (lf 1409392645)) (lf 97318524526761) (lf 123709622493385) (lf 3359035)) (node (lf 10403111059) (lf 8120705065) (lf 13134568226422339960868) (lf 3391869)) (node (lf 6375596055) (lf 140200551833759) (lf 62129722662989) (lf 116558702215196)) (node (lf 56627600613411) (lf 5167947789) (lf 14020102025499227422780) (lf 12214730806))) (node (node (node (lf 1122439) (lf 136354877866086) (lf 1122439) (lf 1122439)) (lf 3959840803) (lf 15101305045) (lf 3342667)) (node (lf 117110136283283) (lf 33539064504365) (lf 128108608643239) (lf 12214919222)) (node (lf 106113677910173) (lf 1613893) (lf 16040902830) (lf 11274936360)) (node (lf 128104447402149) (lf 1745107) (lf 1729453183464243264) (lf 109964048269376))) (node (node (lf 42334217805837) (lf 103915996881045) (lf 123710025162911) (lf 3375461)) (node (lf 963870386419851398) (lf 139101174472891) (lf 62129454243881) (lf 16643981319)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 974899) (lf 116559775957036)) (node (lf 102266259734699) (lf 990910679573217428) (lf 3195149) (lf 16912449603))) (node (node (lf 1187857) (lf 3691421737) (lf 6913040483) (lf 3457393)) (node (lf 1286173) (lf 9298023808194401632412) (lf 128108608430249) (lf 14227767320)) (node (lf 95119098552483) (lf 128107668906183) (lf 7986798647) (lf 15033860148)) (node (lf 12819243183) (lf 48934106603593) (lf 3375401) (lf 15435874383)))) (node (node (node (node (lf 10000343173) (lf 15302656100) (lf 10000343173) (lf 10000343173)) (lf 97318390276241) (lf 1008925627905638600) (lf 3408193)) (node (lf 1220629) (lf 94905178124558541550665770) (lf 130307766132933) (lf 3506557)) (node (lf 14966595743) (lf 106115691421873) (lf 68726792429613) (lf 126454307012636)) (node (lf 100617059377319) (lf 909391) (lf 16980476124) (lf 105565599039546))) (node (node (node (lf 1122313) (lf 16912449648) (lf 1122313) (lf 1122313)) (lf 12148170915) (lf 14832803997) (lf 3391829)) (node (lf 117110136283269) (lf 68723570860077) (lf 127008828350631) (lf 13422878792)) (node (lf 123705863938193) (lf 55530236715013) (lf 70926084186193) (lf 125355600674856)) (node (lf 792726454291169416) (lf 1728659) (lf 3227907) (lf 15033958464))) (node (node (lf 139271) (lf 846776247694688404) (lf 123710025212065) (lf 3506533)) (node (lf 2214797333) (lf 103916399599773) (lf 62129454227497) (lf 2080775)) (node (lf 55528088969251) (lf 126458200121478) (lf 811091) (lf 126455380754476)) (node (lf 90673421238059478307651596) (lf 103367511432038939215151174) (lf 3244303) (lf 117661166649416))) (node (node (lf 14026940557) (lf 4362526745) (lf 6913024035) (lf 3506547)) (node (lf 51129237020685) (lf 106115691405487) (lf 136904835670185) (lf 15435874328)) (node (lf 125906229436579) (lf 128106595131529) (lf 13872528070710259417176) (lf 136351522422836)) (node (lf 16040452267) (lf 48934106505241) (lf 3522857) (lf 2080847))))) (node (node (node (node (node (lf 1204357) (lf 14227996756) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 66526426767385) (lf 3375413)) (node (lf 14027071633) (lf 4362510377) (lf 1876069) (lf 3449251)) (node (lf 121508719763613) (lf 140200686117047) (lf 62129722712165) (lf 92369446043676)) (node (lf 125906229469349) (lf 8560262142083443769480) (lf 16712007896) (lf 109963377180726))) (node (node (node (lf 11074183301) (lf 2080992) (lf 11074183301) (lf 11074183301)) (lf 864788446912544912) (lf 1827027) (lf 3375433)) (node (lf 46730922074117) (lf 855787295844221082) (lf 1062975421309026468) (lf 196615)) (node (lf 1318945) (lf 869299194305052832) (lf 15906668716) (lf 94569274638376)) (node (lf 127005875364007) (lf 123709085524113) (lf 17114579134) (lf 125356808634426))) (node (node (lf 110512261111941) (lf 12550824099) (lf 139103053717661) (lf 3359063)) (node (lf 47830836387863) (lf 68723839311901) (lf 1908841) (lf 14362402902)) (node (lf 2617548835) (lf 117111478853765) (lf 111225344864161882050265136) (lf 17047027752)) (node (lf 1400875) (lf 51133264076821) (lf 3416479) (lf 138551351017536))) (node (node (lf 1187975) (lf 105015642742935) (lf 123709622460577) (lf 3506535)) (node (lf 1269787) (lf 106115557073053) (lf 66528037642281) (lf 12080021528)) (node (lf 55528357437477) (lf 48933703852041) (lf 1859763) (lf 100067638165556)) (node (lf 6936768500368374268044) (lf 118211661586583) (lf 3490073) (lf 136352864600136)))) (node (node (node (node (lf 1335443) (lf 15034138710) (lf 1335443) (lf 1335443)) (lf 35737416605713) (lf 123709622509769) (lf 3522869)) (node (lf 82814444134824463330082835) (lf 8120606761) (lf 13134568226422340206628) (lf 3187075)) (node (lf 8117288054694580748428) (lf 140200551866543) (lf 59930565189677) (lf 102265050841116)) (node (lf 125906229436549) (lf 1486246156383649858) (lf 2072701) (lf 15033876534))) (node (node (node (lf 188423) (lf 138553766936676) (lf 188423) (lf 188423)) (lf 3959857203) (lf 68725718556749) (lf 3162443)) (node (lf 46732801122309) (lf 35738222026797) (lf 108203214755541699262988326) (lf 11275395112)) (node (lf 35736342732825) (lf 581699) (lf 62129856897071) (lf 105564391079976)) (node (lf 1384489) (lf 5704933395) (lf 70926889590849) (lf 138550948364346))) (node (node (lf 900812293645844612) (lf 3557072917) (lf 17114603743) (lf 3211615)) (node (lf 118209782210711) (lf 106115557187765) (lf 57731273498665) (lf 15301927012)) (node (lf 11476967587) (lf 125357748953220) (lf 1007735) (lf 105564659515436)) (node (lf 102816082665643) (lf 12544200348022960848916) (lf 3514795) (lf 1835075))) (node (node (lf 1433735) (lf 104465886920854) (lf 1013431976714698912) (lf 3375473)) (node (lf 102814874558611) (lf 139100905971885) (lf 128108608659625) (lf 548888)) (node (lf 55528357404677) (lf 99135754527527676485861384) (lf 8121147479) (lf 12080242740)) (node (lf 7449468971) (lf 999917878962077846) (lf 3359011) (lf 14362001487)))) (node (node (node (node (lf 2483134469) (lf 136353804124246) (lf 2483134469) (lf 2483134469)) (lf 106114751783085) (lf 136904298930389) (lf 3391803)) (node (lf 14161207443) (lf 8120705049) (lf 130307766132963) (lf 3416479)) (node (lf 10805829787) (lf 7084410014100092207262) (lf 62129722662957) (lf 117658213859356)) (node (lf 56628540137507) (lf 663631) (lf 14020088513050138345532) (lf 136351656640566))) (node (node (node (lf 1237127) (lf 138553901154406) (lf 1237127) (lf 1237127)) (lf 3959840787) (lf 16980386013) (lf 3178833)) (node (lf 99516339626117) (lf 33539064504349) (lf 131407277777063) (lf 12483354682)) (node (lf 123705863954589) (lf 55530505183301) (lf 62129856946257) (lf 116559507521576)) (node (lf 128104984289447) (lf 14295916691) (lf 3162371) (lf 12885549120))) (node (node (lf 9887797112474236461060) (lf 103366241173668) (lf 140202833862815) (lf 3391845)) (node (lf 13745439023113) (lf 103916399665325) (lf 57731273269289) (lf 16644104312)) (node (lf 8338730055520019054755) (lf 127008023060679) (lf 1007715) (lf 117659287601196)) (node (lf 102266259726498) (lf 972894631594852500) (lf 3326221) (lf 2080835))) (node (node (lf 5435957261) (lf 3691421721) (lf 7181475939) (lf 3482023)) (node (lf 18143888236557) (lf 9298010295745849426076) (lf 136904835899593) (lf 14362001432)) (node (lf 99517145063587) (lf 128106595147913) (lf 7986667575) (lf 125356405981236)) (node (lf 16040468655) (lf 66526426882133) (lf 3408169) (lf 917583)))) (node (node (node (node (lf 11074084997) (lf 15436873830) (lf 11074084997) (lf 11074084997)) (lf 106114751766673) (lf 1117012018962530504) (lf 3522881)) (node (lf 46730922074131) (lf 94905178124558541550665754) (lf 130307766132901) (lf 3539325)) (node (lf 10671579287) (lf 106115691421857) (lf 59930162339885) (lf 10469900316)) (node (lf 127005338443943) (lf 1712209) (lf 16980476092) (lf 109963645616186))) (node (node (node (lf 40134925950981) (lf 2080880) (lf 40134925950981) (lf 40134925950981)) (lf 12148170899) (lf 16980353181) (lf 3424597)) (node (lf 954848892909928580) (lf 68723570860061) (lf 1071984270166999238) (lf 1105999)) (node (lf 123708011454621) (lf 55531042086981) (lf 62129722499121) (lf 126455112319016)) (node (lf 1044931881915957412) (lf 1744981) (lf 3252619) (lf 125357211287616))) (node (node (lf 647185) (lf 103366241058964) (lf 123710025179345) (lf 3539301)) (node (lf 1677893641) (lf 139100906021021) (lf 66527500738633) (lf 2080903)) (node (lf 55528357404707) (lf 1646665) (lf 811059) (lf 11543642156)) (node (lf 90673421238057828838834188) (lf 103367511432038939215151126) (lf 3326223) (lf 15034024008))) (node (node (lf 10805715081) (lf 8120705079) (lf 15504023779) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 106115691405471) (lf 1117020816129425608) (lf 917528)) (node (lf 99517413531813) (lf 8560262142083443769540) (lf 16712007896) (lf 138550545711156)) (node (lf 12819226791) (lf 66526426882073) (lf 3391789) (lf 117661971955796))))) (node (node (node (node (node (lf 1335429) (lf 136353669906516) (lf 1335429) (lf 1335429)) (lf 35737416605737) (lf 123709622509781) (lf 3424565)) (node (lf 14027202705) (lf 4362510361) (lf 59930162520101) (lf 3473785)) (node (lf 103914386137229) (lf 140200686117039) (lf 68727060930667) (lf 94568469331996)) (node (lf 125905424130181) (lf 8560262142083443753096) (lf 8389615723) (lf 12214460470))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 864788446912512144) (lf 1826971) (lf 3408201)) (node (lf 46732801155093) (lf 846779546229620890) (lf 1892455) (lf 1105944)) (node (lf 18144022470681) (lf 106115624206496) (lf 16913375404) (lf 98967321215016)) (node (lf 6715398561535624495238) (lf 14027391120) (lf 140203706269886) (lf 126456320278586))) (node (node (lf 110512261177481) (lf 12550824083) (lf 1826911) (lf 3408215)) (node (lf 47832447000599) (lf 68723570810925) (lf 62129454243941) (lf 1835015)) (node (lf 6644080675) (lf 125907571875973) (lf 111225898279995991998988336) (lf 98967589650476)) (node (lf 32438747504683) (lf 12544200349672429731908) (lf 3449251) (lf 17047224384))) (node (node (lf 1302673) (lf 104465887019174) (lf 1013431976714764496) (lf 3441003)) (node (lf 32437673631771) (lf 139101174472877) (lf 62129453998121) (lf 12214255640)) (node (lf 55528894308389) (lf 99135754527527676485877828) (lf 1728691) (lf 102266661453876)) (node (lf 8707709976289488486564) (lf 999917878962176198) (lf 3522841) (lf 138551887888456)))) (node (node (node (node (lf 89070240841860) (lf 125358687682646) (lf 89070240841860) (lf 89070240841860)) (lf 62126769446957) (lf 136904298930391) (lf 3408183)) (node (lf 10134659219) (lf 8120606745) (lf 13134550210374361710628) (lf 3219847)) (node (lf 8117414157133615939724) (lf 140200551866527) (lf 68726792478765) (lf 105563585773596)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 14020102025499227553884) (lf 125356540198966))) (node (node (node (lf 319495) (lf 17047519332) (lf 319495) (lf 319495)) (lf 3959873587) (lf 68725718556701) (lf 3195211)) (node (lf 99516339626131) (lf 35738222026781) (lf 108203214782563847118569510) (lf 11543830572)) (node (lf 35736342732817) (lf 680003) (lf 13503516619794991923246) (lf 11274838056)) (node (lf 89464347790445215167578120) (lf 5839151123) (lf 70926889525313) (lf 17047175226))) (node (node (lf 24740957921293) (lf 11363464594523139899412) (lf 15101321375) (lf 3342687)) (node (lf 819742003734659206) (lf 106115557187757) (lf 66528037642343) (lf 15436144742)) (node (lf 12013838499) (lf 1630279) (lf 974947) (lf 109962706092076)) (node (lf 102815948431523) (lf 12544200349672429617172) (lf 3547567) (lf 15301640259))) (node (node (lf 1433759) (lf 855784546461073558) (lf 1013431976446263456) (lf 3408241)) (node (lf 12550643867) (lf 139100905971869) (lf 136904835915977) (lf 13422362648)) (node (lf 55528894275589) (lf 114912455614661) (lf 8121147447) (lf 116560312827956)) (node (lf 7449468967) (lf 999917328870719638) (lf 3391779) (lf 1835087)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138552827412566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106114751783081) (lf 136903762026697) (lf 3440955)) (node (lf 12013756563) (lf 8120508441) (lf 128108474425509) (lf 3441021)) (node (lf 10805829783) (lf 1581121) (lf 68727060930605) (lf 15033663516)) (node (lf 100616656707747) (lf 647239) (lf 14020102025498287898684) (lf 138550679928886))) (node (node (node (lf 1368199) (lf 17047535718) (lf 1368199) (lf 1368199)) (lf 12282405043) (lf 15101304989) (lf 3244369)) (node (lf 117108525670533) (lf 68723570860085) (lf 131407143526599) (lf 12886007872)) (node (lf 123708011454623) (lf 55531042054213) (lf 62129856913489) (lf 117659019165736)) (node (lf 128104447402121) (lf 1761491) (lf 3187075) (lf 116561118134336))) (node (node (lf 95118293082253) (lf 103366241173652) (lf 17114587351) (lf 3424613)) (node (lf 1677910037) (lf 103916399665309) (lf 66528037642341) (lf 16912449543)) (node (lf 1351717) (lf 117661167575174) (lf 1007699) (lf 15033794604)) (node (lf 1417261) (lf 990909030104334484) (lf 3162383) (lf 13422420040))) (node (node (lf 10805715085) (lf 8120623157) (lf 6778806307) (lf 3359091)) (node (lf 51129237069837) (lf 1564735) (lf 136904835899561) (lf 1835032)) (node (lf 125905424130211) (lf 128107668906181) (lf 2039929) (lf 126455917625396)) (node (lf 11745452199) (lf 48934106603545) (lf 3424553) (lf 16643981391)))) (node (node (node (node (lf 13221568645) (lf 1835120) (lf 13221568645) (lf 13221568645)) (lf 106114751733905) (lf 1117015867454570696) (lf 3547567)) (node (lf 46732801122323) (lf 94905178115550791936065562) (lf 128108474179749) (lf 3383707)) (node (lf 12819095707) (lf 869299194305052832) (lf 68726792233005) (lf 136349911810076)) (node (lf 127005875314855) (lf 62127843418185) (lf 16980345020) (lf 116560715481146))) (node (node (node (lf 40134926082057) (lf 138555109113976) (lf 40134926082057) (lf 40134926082057)) (lf 12550856883) (lf 139103322218709) (lf 3473749)) (node (lf 1237015) (lf 68723839311925) (lf 1071984270166999206) (lf 14227767303)) (node (lf 123708011454609) (lf 55531042021381) (lf 70926083956785) (lf 11275206696)) (node (lf 1044928033423917192) (lf 48933972369477) (lf 3326211) (lf 126456722931776))) (node (node (lf 647199) (lf 1499191) (lf 123710025179297) (lf 3359079)) (node (lf 48930482233353) (lf 106115557138605) (lf 66527500738601) (lf 10469212184)) (node (lf 55528894275619) (lf 44535120453701) (lf 679987) (lf 136350985551916)) (node (lf 90673421238059478307602444) (lf 103367511405016791359471638) (lf 3358995) (lf 125357748158536))) (node (node (lf 11879456905) (lf 3691323417) (lf 15369789603) (lf 3375481)) (node (lf 85837127663781805736230924) (lf 140200686117051) (lf 1049465172316979368) (lf 16643981336)) (node (lf 95119098552453) (lf 7969930299079227113608) (lf 2040040) (lf 17047126068)) (node (lf 16040452263) (lf 66526426865737) (lf 3440941) (lf 15034122324))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2116138827b0dc9 0x211e138827d0ef5 0x212626b84c91061 0x212441384cf1051) (w 0x1e7c19b83c6904f 0x3a424c79d0f4a 0x1c2425c1750306 0x1a02426c13b026a)) (q (w 0x2146349884f8d2a 0x181a429c5890b21 0x19f431848558b8e 0x215e000838d0b76) (w 0x216603380690629 0x187242dc6950c75 0x19d432c461d8b9e 0x16ea42fc60910bb))) (q (q (w 0x17622ddc0010b7a 0x403185b90d1e 0x14407480e70b7b 0x120a07fc0ff01fa) (w 0x340c7486182a2 0x23c1354863800a 0x197e34f865e90cb 0xeec2b448678ca6)) (q (w 0x21ae34a869290d3 0x1734320461b8c36 0x21b642a86968b9b 0x21be09b813f00e1) (w 0x170603185c10bb9 0x164a2eec6770ac1 0xd2c2514677885e 0x173c306487188fe)))) (q (q (q (w 0x21ce1fe87da8c1b 0x184243ac3b30ad1 0x2ec00746118d0a 0x13b425f48778166) (w 0xed42b444bf88fa 0x21ee342868290f3 0x3a43ec23704d1 0x1a14331487f804a)) (q (w 0x2206059800e8cc7 0x220e11e80b304ad 0x15fa442c86b0cdd 0x10e42cf488789d2) (w 0x9ac09080d09113 0x48c2d2488b84ce 0x1764347862e911b 0x1602447c063071a))) (q (q (w 0xa41a648918816 0x225623f85689127 0x167a44bc4f70b09 0x1ad4007489985c6) (w 0x195e34286568d6b 0x77c248889b8bfe 0x227e1da8098913b 0x1a02450c6c100e1)) (q (w 0x5f40dd48a390b6 0x1a142ff48a58432 0x229e059889e8bff 0x17f22ffc5ff0c0d) (w 0xd5426045fd8d2a 0xb2421785949153 0x22b61d583ca9157 0x124a457c23b04a9))))) (q (q (q (q (w 0x226e28d81df1136 0x952458c2ff0549 0x1a5432a48b382ea 0x22de10b8070916b) (w 0x180232ac84f0ca9 0x19ba300c6990cea 0x17aa31dc63b0d2a 0x90413545eb8b9e)) (q (w 0x194434d484f832e 0x66c180826c9173 0x196433a863e9177 0xbf617e8070917b) (w 0x168a45fc85f091d 0x132424748c1860a 0xd0c25148c388e6 0x161620b8584918b))) (q (q (w 0x1642463c6750d31 0x12b2300c1df0c02 0xd541f548c990ce 0x232e340857a87d7) (w 0x46c2d245c58b8a 0x233e1768254919b 0x148425048d182f2 0x2356173859e91a7)) (q (w 0x235e1238245001d 0x1c246cc2f904d1 0xc8c46dc3070612 0x237e177859e91bb) (w 0xbf2470c30b04d1 0x73c15342fd85f6 0xa9e22885a4839f 0xc36186830f00e1)))) (q (q (q (w 0x1eb2187c18504b1 0xb5415248e3855a 0x18be317838c91cb 0x18f2473c4fb0afd) (w 0x23a634b863d8d0a 0x1232475c3ab07b9 0x18b41c648ed88e6 0x7d403845b78b6e)) (q (w 0xc142d2462d8106 0x23c61d983d091df 0x23ce22583b707cd 0xd260c383490945) (w 0x128a47ac3b10ad1 0x23de23e834309d6 0x1c247cc3b307ad 0x46e08d88fb8106))) (q (q (w 0x164247ec187037d 0x135c288857b10a2 0x240611c825491ff 0xbe41524903859a) (w 0x1a7c3224905847e 0x12342aa85908c8b 0x242627681bc920f 0x11f41aa84eb0981)) (q (w 0x128c00f834a9217 0xd2e1a48187037e 0x24362ca85550919 0x171c2e486970cb2) (w 0x128a2e3c6070c12 0x10d42cd4347868e 0x179632885e48b93 0x181e0fb815303a9)))))) (q (q (q (q (q (w 0x99a304c1910959 0x29c1e5490f832e 0x244e27684a09223 0xf2a48ac3371159) (w 0x123248bc48f0ab6 0x124a48cc4730a2a 0x122a48dc33709b2 0x16c441e491d88e6)) (q (w 0x18c6318838c923f 0x952490c0cb04d5 0x1a142fb4923830a 0x24960cf82668bef) (w 0x175a493c61d0631 0x175e03186350d1a 0x15f2494c4190b01 0x2e412b492b89de))) (q (q (w 0x24be42f824e925b 0x1f1a2ecc5d900c5 0x173c2f34931850e 0x179e28885908b9f) (w 0x1962499c2df04a9 0x231e2458659918e 0x24d610e821500e1 0x20ba49bc3510959)) (q (w 0x65c44549398a22 0x24f6442854a9277 0x24e441e493f8b22 0x103c2c0493989ee) (w 0x250e47483c89283 0x140c25249458b2a 0xcdc48e49478666 0x25262ab83c8923b)))) (q (q (q (w 0x160a479c35511e5 0x11ec42b494b8832 0x14ac42b494d88f2 0x254645e848a929f) (w 0xeac1f983370796 0x165432c848c92a7 0x12a4aac5590aba 0x9721bdc01f06f6)) (q (w 0xac4429495785c2 0x256e21c842892b3 0x96e11c82d504b5 0x1f1a1c6c6330719) (w 0x6c0254633857e 0x1914312495d80fa 0x25861b383db12bf 0x19c24b1c0bf07bd))) (q (q (w 0x15ea341c6830d0a 0x1e0a4b2c56d09ae 0x19f4310496784ee 0x8b415b824e8c43) (w 0x25ae02381c092d3 0x242a4b6c5ab0f81 0x11447e496f833e 0x25c621085a491fb)) (q (w 0x25ce28d85171051 0x1c24bac3ab07bd 0x22e42cb4977843e 0x25bc37746418c82) (w 0x153c2bd48b98df6 0x12324b7c4d7091a 0x1b9a2bcc54f0af2 0x1c24bcc28f04ee))))) (q (q (q (q (w 0x22da4bdc3110626 0xa34394497d843e 0xc04038497f84ee 0xa3c38149818606) (w 0x17162e286929307 0xc92349c3ab0791 0x1e2a192c2cf05fe 0xfb24c2c56d0ade)) (q (w 0x133c2bd43ed86aa 0xc1441249878ad6 0x1b840b386f89313 0xa3c14686e09317) (w 0x263e428858e931b 0x264618286dd1301 0x20f24c9c9430b25 0x33413449958b56))) (q (q (w 0xfd420186f4932f 0x177634f85dc9333 0x17c2076c0ed0549 0x40b885b50d1a) (w 0x16d6065826882e3 0x184a2f8c55d0919 0x1040dd46138d3e 0x16e62dc80009337)) (q (w 0xf761d580c707b9 0x12aa4cec305064d 0xcc4ae499f88e6 0x26860fd81d092bb) (w 0x6aa026c0330099 0xdc0d341ab806e 0x6a601b81a8834f 0x33a069c03501a5)))) (q (q (q (w 0xd406840cf806a 0x12e019804a81a3 0x2342024c0330091 0xcc1bd48d18476) (w 0x268e18585a886f7 0xd4a1d1c3950745 0xcac1a040318062 0xd4e1cc84488683)) (q (w 0x256a224c39b0a5d 0x8fc134452f8766 0xf761fb83dc92b7 0x3fa4a6c3311299) (w 0x16fc00040ff8572 0x16fe2e180168003 0x18a00bc5cb002d 0x177c04640638bb6))) (q (q (w 0x2362f0808c8b87 0x5222e5c5ef0291 0x199c28041498bda 0x176e33c85608a03) (w 0x170a2b0c67b0ac1 0x1a7c0a445c38d3e 0x177e33a86288293 0x18aa2f0c6750ce5)) (q (w 0x194432545ed8ca2 0x5e32880168bdf 0x16fa30ac6950c29 0x1a542e545bf8d2a) (w 0x176e34285da8b97 0x17ea301c61f0c05 0x187c04645fb8c3e 0x187e3468668811b))))))) (q (q (q (q (q (q (w 0x16e22e9c68f0ba5 0x1a3c31745b98d1e 0x188e33e86228c53 0x22eac6190ba9) (w 0xcb401840018c32 0xe40074031872e 0x186635d800e865b 0x3a315c6af001d)) (q (w 0x1b74007462f8d5a 0x1946366800e8c97 0x3a333c6a9001d 0x1b1400746698d9e) (w 0x19d6360800e8ce7 0x3a33cc6b1001d 0x1acc007467b8d6e 0x1a1636a800e8cfb))) (q (q (w 0x3a346c6a7001d 0x1b24007468f8db2 0x1a7e368800e8d2b 0x23fa1eec57507b9) (w 0x159c1eb46a98b56 0x1cec288873e8d5b 0x8fc18582a891ff 0xfe420286f4934b)) (q (w 0x269c43986ee934f 0x1c0c20287e890e7 0x26a629181ea934f 0x1cbe399872f0b79) (w 0x88a4d5c2e304ad 0x9ec370406780ce 0x59448c422384f2 0x26b6105854a9233)))) (q (q (q (w 0xce401e81630b7d 0x95a01ec0a900a2 0x1a54054c23d015e 0x8ec0bc825482c7) (w 0x205c20788228673 0x26be28a891a8b7f 0x26c605a80af0d09 0x826104804f03bd)) (q (w 0x3061d680c10b85 0x5260e4847b0291 0x11ee194821d11b9 0x15a22e1c27f0dfd) (w 0xcdc48b415182a2 0x103c37b48dd89c2 0x3ec0ef49178b02 0x7d429949b38dbe))) (q (q (w 0x26de11b8254936b 0x344dcc0070179 0x12824dec1a91377 0x15a24dfc47d09d2) (w 0x2bc33d49c1812a 0x7f40a581a89387 0x23c06849c584d6 0x99c1358121138f)) (q (w 0x272e0b2848c9393 0x16044e6c40f0f45 0x1e7420c87a2939f 0x274e45e848c93a3) (w 0x275631f885d091d 0x123c313c8b50c4d 0x100446e49d786d2 0x1eec20787b891bb))))) (q (q (q (q (w 0x9be05f826e93b3 0x276e27784730f4d 0xca419183031269 0x72c2db85d093bb) (w 0x16de0ef81d900aa 0x3422e8c28b0ef5 0xb7c3b049df8246 0x27860ab8165136e)) (q (w 0x1f124f1c0bd04b1 0xcc42ee49e58522 0xcac1e549e7865e 0xe441e549e9865e) (w 0xbbc38343918792 0xe6c2a449eb85da 0x8dc12b4549872a 0xb8c177870e93db))) (q (q (w 0x27c605a86b493df 0x56c24649f3815e 0x82c108874c93eb 0x27de226846c8423) (w 0x1b924fcc56d11d5 0xa5c37949fb931a 0x7bc2eb83a293fb 0x16ea0f7c5430a96)) (q (w 0x2741e545d7846a 0x12241c68001075a 0x9a2000c5130a0a 0xc141334489860a) (w 0x15ac2544505846e 0xc601884ac8a27 0xf7a4ffc3050645 0x14ac2544a018c8a)))) (q (q (q (w 0xede1db85689407 0x1fc43e786cb111d 0x1f3e23b89f48d97 0x1c1a4fac23d0cf9) (w 0x62c0bd862b015e 0x8dc4f68255031a 0x2bc05a8694940b 0xb7c3834a078e2e)) (q (w 0x10143ec4a0985c2 0x1c5c17587569417 0xac415b8768941b 0x284611e868c941f) (w 0x27c2499c18b1265 0x95412e823d0476 0x18c423b85ba93e3 0x11f428987f288ef))) (q (q (w 0x144e1cd839708e2 0x19da3f9c55b0959 0x19d233bc589057a 0x1b9a509c0b5015e) (w 0x11d44e54a158502 0x28661d683ca942f 0x286e3d285110f51 0x19a638d80af0cd1)) (q (w 0xe32479c40d11e5 0x15a2287c51f0a1e 0xc8a28fc3bb047a 0x5e44e14a1d9302) (w 0x8dc4db8257004a 0x39c09380fc9387 0x1a4e1fb8692824f 0x287e11e823b0d09)))))) (q (q (q (q (q (w 0x288613f82910f05 0x9624e1c2eb1385 0xfdc4564a23846e 0x32c1dc83ea915b) (w 0x1c2c05a867c87d7 0x1c1c054862a944b 0x28165048a04944f 0x26dc514c4970ad1)) (q (w 0xb943a34a2b846e 0xb7c23d4a2d8e12 0x145c105893e88f7 0x95c0bc8a06945f) (w 0x8dc5068757136e 0x122c2ad83c6941b 0x12f40ff81a69463 0xb8412b41a78982))) (q (q (w 0x28ce28d89ca897b 0x28d642e86990b21 0x12a251bca330a36 0x8f412b4a398a52) (w 0x6240bc86b513e6 0x1d9c3a5870d13e2 0xaac15f82c3058a 0x27c64428542857f)) (q (w 0xf524f9c2e10e19 0x28ee1a184a30ac6 0x30e06280c30b79 0xf7c1d7c3af10ad) (w 0x14362868a168b7b 0x210a067c117019d 0xc040d44a17860a 0x288c43e826b0296)))) (q (q (q (w 0x271443e4a3d846e 0x12a40c9894e938b 0x56c000494f895a 0x24a427f40018916) (w 0x12140d68823094e 0x28fe4a0881682b7 0x290605185cd115a 0x23742ad81690001)) (q (w 0xcdc20080a30796 0x27b4432888a8003 0x1d840d782df0322 0x278448d85150a7a) (w 0x250413f8797046e 0x177c148836d0f8a 0x17e432d80010c7e 0xcdc145877d1482))) (q (q (w 0x13bc3f38401007e 0x1f4c36b815b106a 0x208c26286d90ff2 0x285c43e40019076) (w 0x22c4a6894e82b7 0x10ac236812301a2 0x216c05186930722 0xeac05f83df0c8e)) (q (w 0x177c1b5839d0ae2 0x4943238649007a 0x56c05f80e307be 0x1e5c11b89330ec2) (w 0x1fe43e986d704fe 0x20ec41180a3098a 0xeac2b8803f0802 0x13a441a881706a2))))) (q (q (q (q (w 0x441684f50fce 0x56c3cb403d8cca 0x19144ba80bf018e 0x15c41a8803d0bc6) (w 0x20d44118941102e 0x13d43f3840109d2 0x27943be8001105a 0x56e11f88d8807b)) (q (w 0x26f201ec28b0079 0x28f443e826b0602 0x2fc0638797046e 0x205c2b8835112ea) (w 0x1f14145877d1282 0x100401e85ef0522 0x13a427a88350fce 0xef40798001105a))) (q (q (w 0x2f2000c1ad1046 0xb5412a403d804a 0xd9a0b4c17d0472 0x197c2ef84a90a6a) (w 0x254c45686390c7e 0x11cc200857106a2 0x20b451f836d866e 0x13c427b87e7106a)) (q (w 0x20ec000874309f6 0x626280a31046 0x74229ec3091119 0x91c07645e382a6) (w 0x7de0fb85e281db 0x91e0fe81ff0b45 0xaec38789c30e99 0x178e3cd82bd141e)))) (q (q (q (w 0x145c18c861b0b21 0x250c33b461b841e 0xafa324c0a3085e 0x16243cb42bf8562) (w 0x11f426046d78f02 0x219651c85a08fa7 0x22360c181750d69 0x15fa46cc4350b3d)) (q (w 0x10543d148dd89ee 0x253e11d893a929b 0x16024dec2e31245 0x10542c0494d929a) (w 0x278621c859a9387 0xef43ce83f31091 0x276c3ce48498756 0x276e262891b091a))) (q (q (w 0xf7c1b480d50dd1 0x194c32d86450bda 0x11cc19b89530916 0xfcc1a885710756) (w 0x1cac14886e893cb 0x27943d284f7141f 0x140c3cd89290f3a 0x1e7c4a087a1098a)) (q (w 0x283a2e4c5c91386 0x1e6c2e487a709e2 0x122c45e83c68b93 0x168410085329253) (w 0x285e2268a0f8b4a 0x15fa4f2c4cb13c9 0x10542be45c98b92 0x28f628a87a89473)))))))) (q (q (q (q (q (q (q (w 0x1ba4171828b0ecd 0x23642bf84f70e56 0x10d446a48d98b92 0x28fc51e874a947f) (w 0x28f646c87a50b92 0x22642e6842b1091 0xa2c4ed87670cb6 0x13c439587a902ca)) (q (w 0x1e7451e89e50f4e 0x1e7c2c084190dd2 0x1e944a087a11386 0x172451f874b11b2) (w 0x216c32345c98afe 0x21261d583c907b6 0x4e446cc21f0651 0x4cc45b832093b7))) (q (q (w 0x22de4ed8a1d1302 0x14ca50ec3070a65 0x105c4954a3d8622 0x290628a8542947f) (w 0x12a2521c4f10afd 0x197c3124a458ab6 0x233a523c3670952 0x17243d14a4982fa)) (q (w 0x292e49a83208b93 0x122a526c2df136d 0x15ea527c37f0666 0x263e2a78555131e) (w 0x2946268835106d5 0x24fe28884d9127d 0x294e00f8029037d 0x295600d8025037d)))) (q (q (q (w 0x16424afc95f06d1 0x1612283c5070b0e 0x8dc25e458589f6 0x28c3b3870d097b) (w 0x1e9a386c09b014e 0x18241354a5793ca 0xf8c13446098cbe 0x296e18285a514b3)) (q (w 0x297645689cd0f41 0x295a52fc5550b1d 0x1ba4145872b1486 0x17243d685110f42) (w 0x27442c089cd0f52 0x24f42cb49cd8b02 0x1cac14586e8927b 0x27364e687a511ba))) (q (q (w 0x4e409989811495 0x25343cf4a4b93ba 0x59c47649cd939a 0xd441ef48ed8a22) (w 0x32c2a685570f42 0x16bc1358591017e 0x1e6c0d9888d0556 0x26c3868a2304ae)) (q (w 0x16041f8823714ba 0x17343298645066e 0x247432b86970cb6 0x1444262894d0f3e) (w 0x23743d285c90f5a 0x1e9c2bf84fb0f3a 0x1ba44e687671486 0x2236148879a8e1b))))) (q (q (q (q (w 0x1ba438682910e55 0x21f429e89c694af 0x1e8c3d78941060a 0x1ea45118a570f36) (w 0x21f229ec9cd0ece 0x8dc3d783051382 0x1ad444689cd0ece 0x14f40bd818d092e)) (q (w 0x1ba44e687670afe 0x14f63d4870d0e56 0x99a35ac5550915 0x1ebc18288c1096a) (w 0x14f427f8a570f36 0x1d9c2bf823706ba 0x27443d4870d139a 0x111c432453d8b02))) (q (q (w 0x223643586468e1b 0x286a4b0c33712c1 0x17262e487ad09ee 0x189e245862706cd) (w 0x16e24e0c64512e9 0x122a052c09d014a 0xd444ba49cd916a 0x106a4e8c573018e)) (q (w 0xc1c4374a1b89de 0x1936326835294af 0x1ba429e827f0f01 0x1e064e787a08a7b) (w 0x236c191811b0b49 0x6ea08dc21f042e 0x8ec4ae83070356 0xb7c12a825d0642)))) (q (q (q (w 0x290c10c847b02fa 0x1e023d0c57f09f6 0x1e744a6879f13ca 0x172427d87a70f4a) (w 0x1cac2bf8a4309ee 0x155c2ca453d8a7a 0x1eac2d587a88b93 0x1ad42c847818a7a)) (q (w 0x25c450e85a08d6b 0x2334316479d8842 0x1e9e18283230642 0x1c23d4c4391131) (w 0x168a4a6c1390266 0x12324e7c531060e 0xa3c37449e58caa 0x11da50ec53d0f56))) (q (q (w 0x156c245447588ea 0x25242c744778796 0x298615c829c94bb 0x1c8a531c17b115d) (w 0x23ea532c7af057a 0x8e44724115822a 0x5dc19684c091cb 0x248247dc47d030e)) (q (w 0x28437949218486 0x1fc0df4a678156 0x9041964a69837a 0x29b6217869294d7) (w 0xa14537c28b0dd5 0x29ce14386e094e3 0x342538ca710e5a 0x11c0e1411d823a)))))) (q (q (q (q (q (w 0x29de422876494eb 0x29e63b482750dd5 0x1de253dc141064d 0x29da53ec79304ea) (w 0x29e43c14a77850e 0x9d43b84a7794ee 0xa1c3b84a798f16 0xa1c3e247718f72)) (q (w 0x24c6498877e94ff 0x2a063e082870ef1 0x1232422c8450dcd 0x1444541c473098e) (w 0x2a1e17c8320950b 0x1dca544c2870f6d 0x702545c7bb050e 0x1e32546c033006e))) (q (q (w 0x1dba547c77304ea 0x1e62548c78904ea 0xf4a549c7c704f6 0x83c3ad48819102) (w 0x253c347475b8f7e 0x95c0ba8a24952b 0x2a5e38580a904aa 0x289454cc18304b9)) (q (w 0x2a454b823b0cfa 0x1c6233ec70b05de 0x2832512c651015e 0x164c2c8842f0a2e) (w 0x10bc32083c8941b 0x2d454c43c98146 0x22ce11d88b28c83 0x2a5e05486410ce6)))) (q (q (q (w 0x192a54cc4fb1295 0x14f254dc1750306 0x60c5084a9d8b12 0x284612e825702ea) (w 0x2a7e3ba82870f79 0x2a863bb82870f7d 0x99c0e080471301 0x2a243b74a8d951a)) (q (w 0x476049811c9513 0x14ca551c19f04d5 0x1fcc1ef4aa5833e 0x2a9e120890e8fe7) (w 0x14ca49dc2411275 0x8fc4d182670336 0x740e049a38616 0x28d45424aa9837a))) (q (q (w 0x155c1ef4aab8a22 0x199443585ef0b22 0x144423984ad0cc2 0xa1c3b54aad8ae2) (w 0xc441334aaf8f66 0x29a41124ab18336 0x2aac40e4225837a 0x4744d24ab39036)) (q (w 0x2ade2418568956b 0x9ec3c24ab9846e 0x9ec3e24abb8f66 0x9ec3c64abd8f2e) (w 0x2bc12c4abf8f76 0xaf43874ac1847a 0xd401b826a9587 0x29fe53f877c958b))))) (q (q (q (q (w 0x165a563c34d07a9 0xccc215848b0cb2 0x1642564c3d507a6 0x21ac1858a9d953a) (w 0x12b405f866104d2 0x2ab62b88473155a 0x2b2e288888b0322 0x2b362d4826507dd)) (q (w 0xed4425856704b1 0x2b46296888e959f 0xf6c25485070226 0x1a5c1cf83a107be) (w 0x195c31386450cbe 0xeac2b883510ca6 0x1bcc37a8337123a 0x1a9437884151282))) (q (q (w 0x144423983f10dda 0x131447386ef0dee 0x290c37d85810afe 0x141e37e88dd0df2) (w 0x189c32f85390951 0x24742b883510ca6 0x250437986f5066e 0x144428386f7082a)) (q (w 0x15fc26288e70dde 0x11cc2c083f10dfa 0x237437c8a430df6 0x167417386e28a0f) (w 0x167a29cc5030a2a 0x1bd23ceca430f3a 0x25043798a6712a6 0x1bdc37286df082a)))) (q (q (q (w 0x14e43ce82e305d2 0x160437e857f098a 0x1be452186fb08e6 0x1164432453991ba) (w 0x140c31c859b0cbe 0x11cc1f889530796 0xd442b883ab066e 0x44c2958ad090cb)) (q (w 0x197c4ba83db0952 0x194c1cf83a10c8a 0x1b8c28a891d0c4e 0x1bc405586e505da) (w 0xcdc23986ed0d4a 0x2b461a885710756 0xe7c1d086030b6d 0x83c54186270cba))) (q (q (w 0x1b8c12680ad0a06 0xbc4372859b0a7a 0x1b7c177844305ba 0xcdc1a8886515a2) (w 0x10544a086f30dea 0x15fc26286ed0de2 0x1bdc239858107e2 0x1bac37c86fd0dde)) (q (w 0x1bdc22c8a0e85bb 0x1c0429c82dd0b3e 0x237447386ef0a0e 0xb7652186fb0b02) (w 0x26c1258a110dc9 0x1444380424b8556 0x1bcc37a895310ca 0x13142c084151282))))))) (q (q (q (q (q (q (w 0x92c37b84730afe 0x290c37e86fb05ba 0x237437c88e70dde 0xc8452b83288497) (w 0x5ac12742dd8236 0x195c51842f1858e 0x141e2ca86970c7a 0xb1421783c90aae)) (q (w 0x230455282668a73 0x2302432cab1060a 0x9b2507ca430a66 0x87c0da80710246) (w 0x1bc10b8a7a9423 0xc145078a3180d2 0x11544bb899c941f 0x25de18285a508be))) (q (q (w 0x2ac452bc24301a1 0x25044bb806f1176 0xf8c06849778b02 0x22ec55882430b4a) (w 0xc9a53dc30500de 0x25dc507894d1422 0x160453d85a50afe 0xdc1364977860a)) (q (w 0x25dc508c035141f 0x14cc2d14977860a 0x44044a7b9486 0xb845188721082a) (w 0x92c3cb82750efa 0x85c19085810afe 0x169422f8a30954b 0xc841938aa505d2)))) (q (q (q (w 0x25dc2c08a7b042e 0x29ee051836c9463 0x2a963b587770e12 0x29c3c2836d0f21) (w 0x2a4453c8aa504ea 0x2a0a552c4151282 0x2a0e28a816b125e 0xba41718aa5151d)) (q (w 0x1e742c0857f098a 0xb844ed4aa59486 0x202420a882295a3 0x1df456887210002) (w 0x1b643cb88db04ea 0x239c4bb8a31154a 0x1df62c0857f0496 0x25d4518c5ef0cb5))) (q (q (w 0x208c20a8809123a 0xd442b883f10a2a 0x2cc05d8a94954b 0x1b6404d836d1012) (w 0x2fc55246d987b2 0x6cc0be826b0ec2 0x8dc26286d904b2 0x20d453f8abd0b7e)) (q (w 0x160412588e70fce 0x16fe3be857f1486 0x21f42d28123138d 0x20d60488ab68db3) (w 0x29fe22f845d0111 0x29fc54ac5330b41 0x3c05d80210836 0x6dc0da897b106a))))) (q (q (q (q (w 0x271c1358037032e 0x15fc46e86d90626 0x8dc5588a430b02 0x34404a8ab6836b) (w 0x5d4133826b0626 0x8dc0da82590366 0x6d6521857f11ba 0x24720dbc01f0375)) (q (w 0xeac28183db1462 0x105422c8a890b36 0x111c1a8857107e2 0x16042bf84c51516) (w 0x6d45578a431542 0x1166473824b07b2 0x290c2d28a3d0b41 0x103c545445988b2))) (q (q (w 0x2a5241ac5810ee2 0x8dc0da8ab108ae 0x239c22c8835036b 0x1eda22cca430496) (w 0x2afa41ac78904f6 0x1e2a51ec581081e 0x2afa53fc7b904f6 0x19f453d8789082a)) (q (w 0x13142c0827b0f22 0x290c51e8a7f0afe 0x25d406e895e954b 0x105441a833706da) (w 0x15c41a880c70f76 0x29fc55287bf0f06 0x116453b8abb147a 0x92c473877d0b7e)))) (q (q (q (w 0xfc42bf84c51486 0x6d43c740dd8b02 0x239c54f87bd04f6 0x237406e8a430496) (w 0xb8c13a877488b3 0x11644bb879d0f1e 0x92c46e80dd105a 0x1166207881a81bb)) (q (w 0xeac21780a31289 0x206c20a88010b7f 0x14f42c48459101e 0xaac17082cd0e32) (w 0x21bc40d445987e2 0x46c1948321060e 0x1e843ac851708b2 0x1b343c782750eea))) (q (q (w 0xc1c4a6445991ba 0xc823bec3290642 0x257e46d811b8236 0xd44501ca03075d) (w 0x1ffc19a8891101a 0x177432b891d0916 0x1a5c0ae816d0cbe 0x14442c88aab0d22)) (q (w 0x11cc36387ef0f9a 0x5b419a83ae947b 0x2a1424581950a56 0x177432b84ad0952) (w 0x144434886970cbe 0x8bc2c484730ae6 0x280c2ed4a8586a2 0x72c28046638cc6)))))) (q (q (q (q (q (w 0x17bc2b045018a56 0x172c330456187be 0x6540e4815d095a 0x65611784730ae6) (w 0x144313853f1139 0xeba29fc33b02da 0x65429f86630a02 0x2a142ca84310ac2)) (q (w 0x15cc28880c706a2 0x8bc2c482cb08e6 0xcdc2178506832b 0x654406840b0ffe) (w 0xfc42c4822f147a 0x1b1c3f787cd0a22 0x46a29fc2cb0ae6 0x257a08dc2cd05fe))) (q (q (w 0x14fc38b82e113b6 0x1e843ab811b0a7a 0x2a3c3c6881d0d92 0x15fc2628a430b02) (w 0x46e2c084590fba 0x1f643ed85bf0e21 0xcdc05184768a7f 0x2a122e5c6570c7a)) (q (w 0x200c3e486bf0fd6 0x172c3c487fd0ea6 0x6522e5c5110d2e 0x200c3e486bf0fd6) (w 0x10bc3c487fd0ea6 0x14442e585910b2a 0x11cc2b041958b12 0xd441d58571045e)))) (q (q (q (w 0x1c2c38d8713018e 0x162429f81950e2a 0xb7c17082cd0a7a 0x27020cac2ab0a22) (w 0xdb41a8865301ae 0x1e4229fc91d0ae2 0x1daa2b0c77704ea 0x158429f878504ea)) (q (w 0xb722b0ca9114f2 0x14fc36245cb8d76 0xb74331c6cf0d82 0x25042b081950b96) (w 0x1164288811b082a 0x290c12588e712ee 0x16041f8857f098a 0x9ec3c8411b81ba))) (q (q (w 0x29fc41a853f0f7e 0x190433441959576 0xb7638d88b304ae 0x111c06b854f11d5) (w 0x195c23688ad0916 0x10ac1ce86450c7a 0x141c49f86910d2e 0x1d6c29e85890b22)) (q (w 0xb7415582eb05ae 0x14e4558871b109a 0x1efc55085af046e 0x15fc2628a430a7e) (w 0xcdc288858107e2 0xaac16b8a9c85bb 0x195c38a8697152e 0x20442d7891d0a72))))) (q (q (q (q (w 0xcdc16e87b90ee2 0xfc42bf84c51486 0x271a16ec5110b02 0x6cc36c826b0626) (w 0x8dc2bf89b704ae 0x14e604a8ab888b3 0x2ab4006819104d6 0x8dc22c82ab1596)) (q (w 0x200c54485af06a2 0x198c16e87b70ffa 0x14440ca841b11ba 0x16041f8811b01ba) (w 0x92c521857f098a 0x253c30c42dd91ce 0x55c5118ac1016a 0xb5c29e85891556))) (q (q (w 0xeac15583c90e22 0x1f643ed84590b5e 0x1aec55787e10f66 0x92c473819505ba) (w 0xfc42bf84c51486 0x374288811b0b02 0x9ac0cb8694832b 0x2cc05d8313138e)) (q (w 0x1eea16ec2370db2 0x1624559453f8b5e 0x6cc133830b0a7a 0x8dc16e8a2302ae) (w 0x14fc521857f11ba 0x92c55f8581082a 0x46c2c08195082a 0x92c54582ab01ba)))) (q (q (q (w 0x46c2c08195082a 0x158618585a285bb 0x105412584591515 0xb7408d8581032a) (w 0x92c0ca8415157e 0x29620cac11b0b02 0xb764d1830b047e 0x247415f86591419)) (q (w 0x2a2c40e87bb0ffe 0x162455f853f0a22 0x2afc16e87dd0a7a 0x239c0ca840f0816) (w 0x15fc2628a430496 0x65608d80dd0b02 0x65c38c80b51449 0x271c29e826b0c92))) (q (q (w 0x8dc36c83130616 0xb7646e880f0756 0x222a22cc88d0b21 0x6cc0ba826b0a72) (w 0x250440082dd1446 0x1e3c11b881b082a 0x2a7c3de827b0b5e 0x37408d81950d9a)) (q (w 0x15fc2c08a4307e2 0x270206ec24b11ba 0x123c1358653017e 0x46e26281570366) (w 0xc4c31c89c70c11 0x288c04d86d9115a 0x1e4c19b82370236 0x2014239857106a2))))))))) (q (q (q (q (q (q (q (q (w 0x1054418881304f6 0x1f043f184c507e2 0x15fc2c08a431282 0x92c06e882911ce) (w 0x3741258a8111ba 0x92c4bb8a7c8237 0x27320cac11b01ba 0x1d7419b86470a36)) (q (w 0x1e84402847313a2 0x105441888130f26 0x1f8c41484c507e2 0x290c4a089770da2) (w 0x46c0ca857f0b02 0x37412588dd11ce 0x46c06e881e8237 0x9ec0da87928237))) (q (q (w 0x92c47387c11502 0x29f20cac0dd1486 0x6543ce897705c6 0x46c06e824b1076) (w 0x29dc42286ea81bb 0x22b406b89748237 0x1984332885b0bde 0x9ac0908266832b)) (q (w 0x11cc0ca84ac836b 0x6561a883370996 0xcdc4e88a31091d 0x215a125c4730996) (w 0x24da16ec3350676 0x24ea19ac4cb08e6 0x374549448f801a 0x14fe14587288a73)))) (q (q (q (w 0x9fc39345cb84ea 0x25322f7c5cb0eca 0x18261908323042e 0x18663bd82830ec9) (w 0x186413a828f0f29 0x87c02081c28c33 0x198617488b68083 0x198e398828b0ed5)) (q (w 0x12e534804b037d 0x6fe4c0899700e1 0x222a1abc03906ad 0x15940df4665958a) (w 0x1b0628b882c8cd3 0x1d04362c28f0e4d 0x174614b85d08d8f 0x2a32364c4ed0fa5))) (q (q (w 0x1b3e2b2819f09e6 0x22a236cc4f911f9 0x1b3e0cf84f30d9e 0xdce1f7837307d1) (w 0x130410f82170cd1 0x13cc0cf83550d9e 0x1b3e0bf899a8cd3 0x1d6e17c823f04cd)) (q (w 0x1a121e5c3370795 0x87c4cd40b7816e 0x1dc610f8a748ed7 0x1a123bbc19f0d91) (w 0x1b6413387918486 0x197c52283de8f3b 0x1f4e26883510c8a 0x1f8623984cb0919))))) (q (q (q (q (w 0x2a445986410c95 0xd4e32783529007 0x122327c6590b29 0xe7c1d740498102) (w 0x17b41ef852b06ce 0x194c32d86450fa6 0xb84401439f86a2 0x1eae29e87aa8fa7)) (q (w 0xd6a1acc03906b1 0x2e450940398072 0x20c65048a2c86b7 0x27e22e8c5d10d8d) (w 0xafc2f146c787ea 0x20d6265891c8bc7 0x302367c21b0d9d 0x8cc0a440c18462))) (q (q (w 0x8c618988cc8293 0x123a119c3f313a1 0x13b447d448f8016 0xd2e36c834a908b) (w 0xdb2355c6ab0e5d 0xcbc1d7436d89a2 0xebe006894e865f 0x23b236cc00710e1)) (q (w 0x131c53d472f89a6 0x92e1fd824a90e3 0x30a30dc5af0c35 0xcac16e402d805a) (w 0x6561fd81948187 0xe7a0f7c54903dd 0x1a411442dd89a2 0x27406042218442)))) (q (q (q (w 0x30600583ae813b 0x652114c2c30c35 0xbc0f741958ae2 0x7be2b882dc805f) (w 0x10bc1d583f31325 0x25a4436859485bb 0x21ac52e432b8b12 0xcdc283439f90b6)) (q (w 0xa5c39443af8a36 0x21b611d89f48c37 0x222e28d81650c01 0x11da44ec22d05e1) (w 0x1374454c33707fe 0x10de21b89f6915b 0x10da466c2ff0545 0x1df419188db010e))) (q (q (w 0x1e343cc86b3027a 0x3bc46b81ce886f 0x8e412b40ef85b6 0xb6e2a68590839f) (w 0x1f8a475c5110925 0x1f7a3f1c82909c2 0x1f8e3f184db09ce 0x3be005800701dd)) (q (w 0x1f8e3f184d90e75 0x20ac41c8511107d 0x23ee05386fe91db 0xe7a47ec5af0f8d) (w 0x23f441e439f8136 0x1ca413e874091fb 0xbf4304491d8e5a 0x1672304c2d113b6)))))) (q (q (q (q (q (w 0x232441a49378a4a 0x27b2464c47306a2 0xf617189b7007a 0x97249dc0b90979) (w 0x55c12e493f82fa 0xddc1a6494f8136 0xf5c1e9849f0052 0x257e16c8256893f)) (q (w 0x14441e388e90b1d 0x26c51148e9866e 0x6341da800e92d3 0x145c2c8497782f6) (w 0x264e1a883da9303 0x24424cdc2371379 0x187c31a4911866e 0x1c7c222883e8c3f))) (q (q (w 0x136c4e54445900e 0x1cc231ac54f0a2a 0x1cea4d1c4f109de 0x25424dec4f109d2) (w 0x23fc4a8c911066e 0x1d0c39d84010fc6 0x15442a787350e62 0x20404381c09383)) (q (w 0x254620089509397 0x11f4422834b0095 0xf4401383d2939b 0x273627689cc93a3) (w 0x1c5a484c8451211 0x210a4edc435087a 0x115c2d246338c66 0x42c211811093eb)))) (q (q (q (w 0x1d8c16388428217 0x27e62b8880c93ef 0x280e39e85710e6d 0x1c6e38a85710e35) (w 0x1efe3dc85710f7d 0xf9e1d8845707cd 0x10a2488c4011221 0x4741524a09812e)) (q (w 0x15c440c42a584d2 0x2072509c837141b 0x2832512c81b106a 0x28364128837081e) (w 0x23024e0c9c10e7d 0xa2c3a24a2d8f4e 0x26f44a88734947b 0x13c426285510a9e))) (q (q (w 0x99c0918a5692a3 0x29162d284b504da 0x296641a88bd1221 0x29763f484fb0e89) (w 0x16943d383e3141d 0x6a23d3c3051182 0x9b41208a0f848e 0xc142d283e304d2)) (q (w 0x284c06e8a0294eb 0x27fc22f85a49427 0x145439249ff860a 0x270c4e0895105ce) (w 0x26f439c873f13fe 0xa2c2e58a710cc6 0x13bc51e85810492 0x198e2bf84f1110e))))) (q (q (q (q (w 0x2546331828b1425 0x15cc3c680dd14e9 0x25444a087bb103a 0x16041438663141a) (w 0x252e277894a8cc7 0x19923c8c2410f21 0x8fc47049518346 0x27061218a6a91c3)) (q (w 0x1b224ffc3b90ad1 0x1242364c19f1382 0x1b242b4485f90be 0x2706276847d0692) (w 0x20ce40a85711065 0x20cc2b5856d1021 0x2c605880b69023 0x282a05bc5af1071))) (q (q (w 0x115452b48338806 0xc14477826d04ce 0x20542ba8795033e 0x2a9c3ce89cc9417) (w 0x1e760cf82670486 0x174441082a71415 0x1f0c1248619060a 0x198c1478841050e)) (q (w 0x198c14788209417 0xc145058811054e 0xa1c30c88410f86 0x198e1248663051e) (w 0x198c38148118dee 0xd2e276834a9417 0x1642506c4d9118d 0x15c437d49f193e2)))) (q (q (q (w 0x198c5218a138dea 0x28f43318916947b 0x28f633186ff14e2 0x295e37385750de9) (w 0x1bea506c5111419 0x234a2b9c6e70ae6 0x5dc34241818302 0x115c2d046fb830e)) (q (w 0x15fc52285a291a7 0x1e40864a45860a 0x282c5228a5694d7 0x245e33189170cc6) (w 0x284c18282a71021 0x198c48b87030ae6 0x943424573947a 0x284e4fa8840922f))) (q (q (w 0x15ce33185730dfd 0x28461828a111459 0x15940cf834b0d91 0x15b433186f48697) (w 0xa2437546c98ae6 0x23bc2b98663145b 0x282c40886c908a2 0x15cc2b786630dce)) (q (w 0x198e00689508ae7 0x7600e80290701 0x22cc12b891704a9 0x9640c18ac68d93) (w 0x5d40c186849023 0x2546155825c922f 0x19ea505c4df0af5 0x1a5251ec1750306))))))) (q (q (q (q (q (q (w 0x1c2522c1750306 0x5cc0dd82130436 0x164e2e2859282e7 0x28ca52bc2d904a9) (w 0xd62519c473099a 0xa41ea437586ea 0x8e42b44a75958e 0x29ee24e859c94ef)) (q (w 0x1e524afc23912bd 0x1f0a53ec2790526 0x29f653e87830502 0x8c1a6491d923a) (w 0x29fe31c83c68047 0x1d2e3b082b10e95 0x2862540c5031235 0x614408409f813e))) (q (q (w 0x73c15f481184b2 0x13b42514a198556 0x23dc4bb83d4950b 0x60c34649778686) (w 0x8dc5244a8982ea 0x5f411e862a9517 0x22cc12e82570306 0x2a2c0128a26951b)) (q (w 0x2a3654688b3136e 0x2bc549c0b50c5d 0x1c1439280ef152f 0x2bc05a869e953b) (w 0x19f6546867c9543 0x1c144688a9713d9 0x19f633e87250e52 0x58a546c5390e51)))) (q (q (q (w 0x1a3a0b1c8b30c82 0x32c1f4468f816a 0x22cc5134a978772 0x32c3174aa582d2) (w 0x1ca4012817904d2 0x5a412a82570e6e 0x2a92556c23905aa 0xafc12a8a9d004a)) (q (w 0xaac16182c51432 0x28664d8871e857f 0x2a9614882930dfd 0x20fa52bc23914ad) (w 0x1c82557c701052a 0x52c34a468f8d1e 0x27b41338025011e 0x1762559c9b710fa))) (q (q (w 0x5e43174ab98262 0x18aa0bcc7250312 0x5e40be81750306 0x1cac16b870482f3) (w 0x2aee48b87408c57 0x295c4af809110fd 0xfcc4c9487f94ee 0xffc2bd4a578756)) (q (w 0x4bc106831894ef 0x28d4475412f8582 0xf7a106c3370a22 0x249c345488d911a) (w 0x249e1078a408d17 0x11da51aca7d0e81 0x288c31e86570136 0x8342c881570d2e))))) (q (q (q (q (w 0x1cec47f87e3066e 0x11da3f1c7310e7e 0x164434b863d0cae 0x832520c511066e) (w 0x2d4007420d89b2 0x96404d8a4094fb 0x6f255ec4d9057e 0x3ac04c4abf832e)) (q (w 0x6c0dd40998192 0x97411d8a928193 0xbac054817904aa 0x2a7412d40eb8e4a) (w 0x2bc347425b8e4a 0xfdc500468f8e42 0x2722500c6050756 0x198c4af887f0966))) (q (q (w 0x55c106487f846e 0xafe15f8401157a 0x2ae248ac3f31229 0x334038495f8256) (w 0x13943704a93806a 0x11f40c04a9d8dfe 0x21b611b886c8303 0x10da49fc2df127d)) (q (w 0x15c419a443785c2 0x295e2b88a56866b 0x2a32542c47d1509 0x90c04c4a8d9442) (w 0xcae15b832a8133 0x5ca331c2410cc5 0x8dc55941738016 0x14062c585009567)))) (q (q (q (w 0x11d22c5c4cb1191 0x27ac33e43318662 0x1406284850088eb 0x602284c5710b15) (w 0x2a4364418189da 0x2aec12e458b85de 0x1d0445980a91362 0xa4414387268cfb)) (q (w 0x2ec059868c9193 0x27ae014800e9363 0x97412a823b06b5 0x197c0c883349573) (w 0x8e416b892c957b 0x22064e888809583 0x2a324e8c3b5158d 0x12a2546c31704f6))) (q (q (w 0x9fc3c64ac788f2 0x2ec05986949597 0x1b2644186c895a3 0x2b4e05d80b30d09) (w 0x1b2256ac27f0e15 0xb5438346c9846e 0x271c43e4ad785ae 0x8dc4e4806f03fa)) (q (w 0x2b6e23f887695b3 0x2b7611b80a90cc9 0x6142518adb1475 0x124251dc34309f2) (w 0xc34644918aba 0xb0c4714adb8012 0x5e412d474b8e96 0x96e56b870501da)))))) (q (q (q (q (q (w 0x22cc51386410e0d 0x223a320cad702d2 0x190412d48e38722 0x1d7c06e872484b7) (w 0x1a4c55646418ec6 0x39407e85e90c7a 0x190421780a311ca 0x3f60b1873881cb)) (q (w 0x1e520b1cab30f19 0x17a614a827b151a 0x18ac39180dd0e3d 0x99a315c29905ae) (w 0x8e431582a303ee 0x76400a805491cb 0xe4c1e3401583b6 0x1b0c4474a8d885a))) (q (q (w 0x10942b446c38f96 0x72405288e28f97 0x2a3400a40a58396 0x257c2e980a503b6) (w 0x18f434e86030262 0x162415885910d2e 0x16941f18580802b 0x60c51140a590fa)) (q (w 0x91c25a85328263 0x8dc13385a30afe 0x15a40c2848283b7 0x174e1488744848f) (w 0x3ac1ef851708b1 0x280c39e870506a2 0x1f8c1d588870c92 0x192222cc7370e62)))) (q (q (q (w 0x1cf638287370756 0x2902361c7ed0d85 0x13642008a590aae 0x18ee31d85428fc7) (w 0x2322471c4271349 0x64c0a448c981ba 0x294410414982b2 0x566153878d0ee6)) (q (w 0x14ca0c9c43d11bd 0x25c42cf42a783f6 0x2abc06e874292bf 0x254123825892e3) (w 0x169422a80d1138e 0x24940cb81591042 0x8dc13482670e82 0xa5413d82f703b6))) (q (q (w 0x1dea0acc2910bd2 0xa540ac82479192 0xa544204159850e 0x56440c8941134b) (w 0x952501c159104a 0x8dc4f680af1536 0x26960ac89a49483 0x654546c8dd105d)) (q (w 0x99c41b87e90322 0x1d1411b8a4311ce 0x269414889310bd2 0x280c0ac82f7062e) (w 0x2de2d680b682b3 0x2b120cac4031041 0x75c12d49a5846e 0x280e185826684b7))))) (q (q (q (q (w 0x292556cad90351 0x53453e40a58616 0xa8c07689b713da 0x8dc562830b05ae) (w 0x2466269891881db 0x246a53ec1190629 0xd8c3f24aaf82d6 0x11bc215840d079e)) (q (w 0x27c42a3839d08da 0x1a642f086970c7a 0x14a446943638b22 0x1b54426845106c6) (w 0x55c0e381d886c7 0x28641d58259002a 0x180c1b180c1102a 0x38406d85910d3a))) (q (q (w 0x8a428b820f0256 0x19042c480b71072 0xb5c1758ab10f56 0x1fdc3e8867d046e) (w 0x1dec3a0871f0da6 0xa54143829102b2 0x36422c40158bd2 0x162439f85af0452)) (q (w 0x3b41f884190f56 0x16044a0870501d6 0x56400a80dd1192 0x562f482950522) (w 0x36600a82951041 0x36406dc0dd0e71 0x162a00ac291002a 0x1dec3a0871f046e)))) (q (q (q (w 0x23240c9870481b3 0x544b880d901ba 0x17a414a82870522 0xfbc1b98358802b) (w 0x2ac42268a9481b3 0x17a4143877b046e 0x38614a82910e82 0x5f4367892113c5)) (q (w 0x8a41d58641102a 0xef405b85890c92 0x1d0409680f302b2 0xa1c3bd82370522) (w 0x2de14a88390bd2 0x23cc49089cd0a49 0x67c21a859b1516 0x61429240eb8e82))) (q (q (w 0x166c07589c904b2 0x2dc4b88a8b086a 0x2494185897b0f56 0x1d0400a80e1033e) (w 0x1dec11b86d50522 0x20842f48295050e 0x23cc54a40b7852a 0x6543f2881508a2)) (q (w 0x2ac405b840107ee 0x17a43a0877b046e 0x2de1488287052a 0xf243d5851701c9) (w 0x386148812d0c92 0x1c0a580bd1445 0x9ac18881a9001a 0x28a2072c23710fa)))))))) (q (q (q (q (q (q (q (w 0x271c0688a23012a 0x3b60518a6c81d7 0x15fa095c4110b01 0x1ce2096c5811436) (w 0x2dc06e82911282 0x76c18980ea8327 0x16042bf841909fe 0x37446480e5046e)) (q (w 0x3ae1de80f30bd2 0x1cf4070830b0a79 0x1cfc1d5827b0aee 0x23240c9873707ee) (w 0xa4400a80f30bd2 0x1ce2070c0b701ba 0xa4400a819301d6 0x382075c0b701ba))) (q (q (w 0x374148873f0b5e 0x55c54040e1816e 0x8a617688cf0b3a 0x39c07481c70d55) (w 0x15742aa829d0536 0x26bc4a9814702da 0x1eac11486410a2a 0x18fc309885d10fe)) (q (w 0x13144de89150c72 0x15dc4a5857f0e62 0x1cc06e8737046e 0x4b44d281db12f6) (w 0x1cfc07580e112e2 0x17a406e88c90326 0x5405180b70522 0x91a00ac159077a)))) (q (q (q (w 0x14ca05bc295050e 0xbbc40140e1894e 0x1c8c3158a4081d7 0x155c2c483c90f5e) (w 0x17a411b82bf0a22 0x1fa4200883d1262 0x1d1418b88fd11ce 0x5414a88410522)) (q (w 0xa443a28843151a 0x4b600a82951082 0xdb440c89411049 0x28c41b88dd105e) (w 0x4b407587231486 0x2104473883d0fd2 0xa4414a89310e8a 0xeda00ac317002a))) (q (q (w 0x2d451340eb88fe 0xc2c12d88e4825b 0xab423a8970828f 0x51e0a387ab0562) (w 0x1eac4b8830b12bd 0x2dc0a382af058a 0x9ec14882950bd2 0x192a05bc0150556)) (q (w 0x1c8a0a3c0b5015e 0x5f40a387630582 0x1d144db89ed1166 0x2dc14889310bd2) (w 0x5618b80150556 0x83c49386c10a85 0x1ffc205880c816f 0x64e22b852e82b3))))) (q (q (q (q (w 0x16d20edc5111001 0x159426042478486 0x5e212dc19f124a 0x8dc133427b9106) (w 0xabe4438a0e855b 0x53e0a5814f04cd 0x70415fc19f156d 0x107c041807d06ee)) (q (w 0x26406e80cb0286 0xf4c1eb800f113e 0x2134567818302ea 0x269412c8101020a) (w 0x24ec11b89ed1562 0xa4c37041018172 0x1baa0a1c295020b 0xd8e0a1872d052e))) (q (q (w 0xcb21b9c11701a1 0xcb647b817b031a 0xdde11b8ac5001d 0x1f143a682bb0f35) (w 0x224c12c44118e96 0x34220fc0b9046e 0x544189826b0762 0x964006814f0296)) (q (w 0x29aa0a7c2370172 0xafc13581c1023a 0x127c038840906f2 0x404567809907a6) (w 0x53c0c789eb1562 0xbac562843b083e 0x8dc12c802904ae 0x21e44f540298172)))) (q (q (q (w 0x964014817b0932 0x23e411b8ac50172 0x1cb2014c0b90876 0x2663de874d02ca) (w 0x214a080c51b120d 0x1f143a6879b0a36 0x9f4373414f8f7a 0x70613d89b682a3)) (q (w 0x245213dc19702e5 0x2cc51e42bf917a 0xd8c4e187c286f3 0x1f1a1bcc3790f76) (w 0x1bac14787c301ba 0x1da2204c3790ed2 0xde6204837914e2 0x102640580150e05))) (q (q (w 0x107e11b8aad1391 0xc3a21dc4d711d5 0x14ac563430f846e 0x11d6341857a88b3) (w 0x126615182a70b45 0x165a24fc6210c6d 0x1c3a295c5170596 0x2884396453385ae)) (q (w 0x22fc12745398a72 0x151e4ea89148a87 0x27122aec0dd14e1 0x1664478458b846e) (w 0x9aa24dc8890936 0x16662b383a912c6 0x124a2dac55d0f8d 0xe4e28e81df0726)))))) (q (q (q (q (q (w 0x1f0c3bd82710f29 0x33e04780ce84e3 0x147611e80b31021 0xcd619a88670fc1) (w 0x1886519851b0c9d 0x82c12785ff03bd 0x61c02045ff82c2 0x18ae23e89128083)) (q (w 0x165a324c98f0919 0x21ac486464f90a2 0x1364245467d916a 0x59408046838a22) (w 0x179a080c86b116a 0x24d419446ab8b56 0x52c44886648d83 0x20dc50b881c8e7b))) (q (q (w 0xb0c28d86b48e97 0xa8c4d481d08d6b 0x7464cb897d154e 0x25f23f0c00d141d) (w 0x200e19483230606 0x26ba408c0bb04b9 0x3a404e42bf857e 0x207611c88cc813b)) (q (w 0x506034806f0281 0x26b241bc2bb1301 0x8f4453484d8a2e 0x21e61698a8690cf) (w 0x243a43fc2d30b3d 0xbf2122c24505f2 0x224e1948323043a 0x179a44fc589106d)))) (q (q (q (w 0x21bc36045e78cb2 0x1b062718a768cb3 0xd413683050db9 0x1a5201ac6b3006e) (w 0x2b6c00a88a11386 0x24032806d00d6 0x1b52359c00b0006 0x2c56d86b3052a)) (q (w 0x1acc01a86b68d67 0xd414186a6806b 0x19d400a86a68d67 0x1a9e00580090006) (w 0x55c35889570ccd 0x92c04d80a70146 0x13dc3a586cd06da 0x160c56d86bb09e2))) (q (q (w 0xd435386b71532 0xc33a86b30daa 0x20d2333c00b0012 0x14540b6815d03de) (w 0x1b34357824b066e 0x290c46e88a50e96 0xcc35c86bd0056 0x1aec35986d5006e)) (q (w 0x5435b8035018e 0xce13f80348057 0xde35989410da9 0xd620f7c8870e95) (w 0x129c27e424b894e 0xe6253803886b3 0x120a23ec47d0e95 0x129c4304483894e))))) (q (q (q (q (w 0x12ce259874a89fb 0x1d2a25cc4b90e95 0x12ec3a544b18962 0x1a9e25388268977) (w 0x1d2a260c4c10e95 0x129c0d544c38986 0x6a625381a88357 0x1d2a275c4eb0e95)) (q (w 0x13cc3a544ef89de 0x13c6278874a89e7 0x1d2a276c4ed0e95 0x129c27f44e989d2) (w 0x67e0cf874a89ff 0x1d2a240c4810e95 0x14c43a544b7896e 0x12d625a874a8a63))) (q (q (w 0x1d2a1aac3550e95 0x6643a541a38346 0x6760ce874a8333 0x1d2a0d2c1a50e95) (w 0x23dc3a546af9216 0x1ade4df874a8d63 0x1d2a1f5c3eb0e95 0x290c3a541a7834e)) (q (w 0x1aee51f874a8d73 0x1d2a35ec9cf0e95 0x19a43a546cd908a 0x1b764e6874a8cd3) (w 0x1d2a413c9090e95 0x268c3a543ed87da 0x21864e0874a908b 0x289238dc4a70e35)))) (q (q (q (w 0x1e743a5486f894e 0xd2e1a5874a8f3b 0x1efa25fc4bf0e95 0x198c3a547bf894e) (w 0xdd625383748cc7 0x1d2a443ca850e95 0x6043a548a792ee 0x1dde3bb874a8303)) (q (w 0x1d2a45ec9250e95 0x24ac3a548bf9546 0x96e12d874a9193 0x362072c4a701c9) (w 0xcb43a540d9894e 0x12662538498865b 0x1d2a20fc4a7083d 0x129c2c5462b8c56))) (q (q (w 0xa9e25382a68b17 0x26d23a5c4a70fc1 0x129c50b47e1894e 0x1ace35986d4894f) (w 0x18ba33cc2750cf1 0x24001868d0066 0x270c33340338016 0xc00480370ce6)) (q (w 0xcc36886b30016 0x1b4401586788067 0x103c33983f1006a 0x1ac20a88a10832) (w 0xcc346806500da 0x1acc00580090006 0xac13f862e8057 0x2c00180090d1a))))))) (q (q (q (q (q (q (w 0xc0058695006a 0x16ac36040038012 0x15642af89448013 0x1a5c4a485948017) (w 0x93c30588550b9a 0x10bc05582c90016 0x3e001800e8017 0x1c2015c1db1009)) (q (w 0xc17e40338006 0xde001862c806b 0xc32032c00311b5 0xc4bd406b8006) (w 0x1c600188d680db 0x11ea0edc0031269 0xc4ee42fd8006 0x11ee001894c861b))) (q (q (w 0x22da2acc0030f41 0xc0df462d8006 0x199e001884a837f 0x452330c0030cc1) (w 0xc3be41158006 0x19e6001897c8ce7 0x1822334c0030cd1 0xc43b46098006)) (q (w 0x1b0600188a68d67 0x28ea368c0031101 0xc4f546d58006 0x74600181d08efb) (w 0x224a3d0c0031495 0xc401484b8006 0x207c00186589007 0x20c01940038f82)))) (q (q (q (w 0x20e19181f1022e 0x1966322865f0fe5 0x15c44ba8a311069 0x2b419847f386a2) (w 0xa2c06d409f813e 0x93a06dc8250dee 0x38446042b5856a 0x208414786f68663)) (q (w 0x9042b440db81b6 0xed441348778902 0x6da413c19f10c2 0x85c08a41b78efa) (w 0x21e417c89050646 0x2844412487985a6 0x36c3b9882305c6 0x1e3414186f69103))) (q (q (w 0xa5437b48819102 0x220644087bb1127 0x16c4107868b0af5 0x228623e85688d17) (w 0x208a453c4391045 0x22de06d87731132 0x208a466c1d7126d 0xa5c37b443d887a)) (q (w 0x208c21e88de919f 0xf221ec0db0ee6 0x94431818f0e7a 0x1cf617182551356) (w 0x1492453c8a7116d 0x167434a849d0312 0x26ac12e823b047a 0x36c3b9882305c6))))) (q (q (q (q (w 0x7bc21080d891a7 0x217411440d98afe 0xcdc1e7881f0c7e 0x24406c881b10c6) (w 0x9412880bd011e 0x28c1f888b70856 0x234c21e87170ffe 0x36c3b9841b0afe)) (q (w 0x1f7444088211046 0x2b2a06cc6f7114e 0xb8c39c80d9136e 0x208c06d87730dee) (w 0x20d4281859c81b3 0xcdc1e7863f10ba 0x36427b84f11036 0x208c17187dd0afe))) (q (q (w 0x36c3b988811042 0x28c1f888b70856 0x1c5c37b88a70ffe 0x15fc41040d9887a) (w 0x107c4f642299102 0x1d5c468827f0f1a 0x8a4277881f1232 0x206c349863f10ba)) (q (w 0x1ffc051842b05c6 0x1ce4095880d0e2e 0x1bdc45380d911ce 0x220441088b7087a) (w 0x4ae41180db0ee6 0x4ac114c4f50afd 0x1604440882101b2 0x26ba06cc8811042)))) (q (q (q (w 0xa4439c412b82ca 0x1eec41286f701ba 0x366440882101b2 0xcb4128c0b30d81) (w 0x3440338326865b 0xabc0d0800d06e6 0x2094182887d055a 0x1eea157c2371266)) (q (w 0x2b2c157843d8522 0xabe2c0840b0e72 0xaba27bc0dd1049 0x1ae40d342af91ba) (w 0x13c413f8738834f 0x8dc11d878d034e 0x102c20b83570aca 0x644332878c834f))) (q (q (w 0x1a4e01f81af04fe 0x3e40e3802d01c5 0x7640ef87cf01f6 0x22d433e85e50412) (w 0x1a4c2fa85f90bfa 0xb34170853d0e2e 0x1d5c10582910f76 0x1fbc00280110312)) (q (w 0x36440f85110f9a 0xaac12c8157007e 0xb7c21e40f984ae 0x96412b80f9031e) (w 0x1ce4157881b15a2 0x3e43318aca81f3 0xfc426284f10e72 0x105c3ee83bd02b2)))))) (q (q (q (q (q (w 0x3e62bf81a70816 0xaac165892d0e2d 0x3e42c0418f81b2 0x19940a58ad081f3) (w 0x8dc441825704aa 0x16644e483d6834f 0x10ac0c883330c8a 0x188419a89d70ca6)) (q (w 0x162428d81651466 0xb3416f853d0eae 0x132c4fc847301b2 0x69c155823706a2) (w 0xfc4565803f087a 0x1f74157881b0816 0x16040ac80f9082e 0x13dc39c40f9877a))) (q (q (w 0x8dc52d40f981f2 0xc84170814082b3 0x169c3f080e1064e 0x10bc1d7414187c6) (w 0x14f438b8589034f 0x36415582cd05c2 0x3e43ff80150f76 0x10bc05183ce855f)) (q (w 0x1d5c15780fd0e2e 0x196c2e681590ab2 0x106c288833710de 0x131427d881f0fba) (w 0x3642c0857f07e2 0x3e43ff80150f76 0x3f641284850e72 0x1ce407e88dd1035)))) (q (q (q (w 0x240207ec7390d72 0xaf43d5849302ae 0x10bc2bb85070556 0xf3c31f885d098a) (w 0xfc427787dd066e 0x36421785810afe 0x56607c87ff0146 0x106c41287a71595)) (q (w 0x3f42c0857f09de 0x14440ac871705c2 0x543dd80d9103e 0xc8a0acc0f90ffe) (w 0xbfc4588321022a 0x1eac35e8239059a 0x3640ac8589104a 0x1ffc00a87bb0aee))) (q (q (w 0x7844d0411581f2 0x207419085a3029a 0xb340a6c90105fe 0x15dc2c487ab02b3) (w 0x58e13f816283c3 0x3f40b183051595 0x1ffc00a87bb104a 0x10bc310416381f2)) (q (w 0xb8416f87170eae 0x20940f081630556 0x1ffc00a87bb01b2 0x45608a80fd01f2) (w 0x162c012808f0d29 0x3f40d689ed136e 0x58e08a881b14c6 0x2094182814101c9))))) (q (q (q (q (w 0x20342c0827f0f1a 0x165434b863d01da 0xaac07e81ad0a2e 0x14f42c482df0eae) (w 0xb8438b842f059a 0x1ffc06c80150f76 0x2b2a07cc81f01f2 0x7bc07e80f902c6)) (q (w 0x15fa07cc1151036 0x1df41ea40fd89fe 0x1a5c2e483cc822b 0x124c32d86570b9a) (w 0x1bda0a0c33709c2 0x171c12740f981f2 0xabe11f8a0282c7 0x1a0219ac4891049))) (q (q (w 0x95a205ca0b0202 0x16243d18239059a 0xd1a20bc0d90b22 0x2144004441b89f2) (w 0x262c485ab106e 0xab221ec2970e71 0xa0c3c681971312 0x1dcc07c88210dee)) (q (w 0xa543dd44e181b6 0x3e441086f709c2 0x1bdc21e80db0ee6 0x36c3b980f91042) (w 0x13ee170862c89c3 0x3e4283c8cf1041 0x156639c80db0ee6 0x162e06d82590ee5)))) (q (q (q (w 0x166611b82830f19 0x208437b8a070b16 0x138406d877301f2 0x20842cc86f68b17) (w 0x166606d877301f2 0x67c45e8a691321 0x22f22e4c4c5099e 0x9622fcc5991312)) (q (w 0x155c2c9469395a2 0x1ffc0ca842f0792 0x17242fc856b0d26 0xa5439c878d0f76) (w 0xb2c2cc82970506 0x1d5c28b86f70b16 0x3e4410881f0b56 0x138406c80db0ee6))) (q (q (w 0x15544f2857a8b17 0x195c2bc45938a9a 0x164c2c886a90d2e 0x1ce40c2881b09ae) (w 0x1d5c28b86f7052e 0x3e4410881f0b56 0x55c06c80db0ee6 0x1dcc07c81950b16)) (q (w 0x10f20cac6f701b6 0xb2c3d187170c12 0x543dd81950576 0x3e441087570dee) (w 0x65606c80db0ee6 0xe3c1a0849f0745 0x683 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76171514163677233965932569),(1,6936759493168313794624),(4,309521584181328966144806576173),(5,37782916756040582982565917),(7,10872832132),(10,5704785945),(11,129659803073003585993244677),(14,8560226109437932511365),(17,125357748953229),(20,1148535015250239645),(21,1026937271662518356),(22,1764762774112797123438590556241924),(23,500916914047733688568053822463071360368656),(24,7261909810680061145035885890830374),(25,11678236816),(26,106115691405456),(27,131403519107230),(28,14362927207),(30,76472380379407893694480530),(32,8560320680630114459781),(36,114910240514180),(37,8560190063046580011140),(38,109962438189188),(49,14610172612439680614406),(50,140200686117008),(51,797232803100295327),(53,140200551866512),(54,140200551833744),(56,12550824068),(65,7121298999747059966103),(70,130869245464505973024653331),(76,8412580083309285474341),(78,124824727087445609443172371),(79,462800802524099548774066176767828215111686),(82,9408960992109137420469),(84,103366241001619),(88,9150544416351546679416),(91,7464550724837109141155108247576621),(96,963870937719316643),(97,262473816583466763872196771846),(100,6494015113553259962501),(103,100066363891861),(104,117658348609682),(105,117659959279767),(108,1835132),(109,1835061),(110,17114800297),(112,16040444007),(114,631413499856307090424509677671),(117,125908511244451),(118,12544348967910376710169),(119,102815948365981),(124,16711942325),(126,1121521664963969127),(127,25942680003081725013854013281011702741382419578886),(128,1032480683002389265717458739241),(130,92367097438232),(133,846764701413179532),(138,65289853518012018033066130),(141,12886393012),(142,14362566807),(147,703177749821822150881258446868),(149,107598567364772951415431209),(150,465520165011050176149608300572),(151,96718788228421267281387537),(152,824258248953725061),(160,20771378184468201260301011912183021588),(161,11275280449),(163,1144013822027341973),(164,15237474508084322050083),(166,1148524020469555381),(167,7707939640083290698280769354727484),(168,100063678832664),(172,140200686084277),(173,106115422937238),(177,20771378191898561837303292866312044564),(180,102816485318825),(184,2028404381750012634529708617285636),(185,6383334649110935617672),(188,815242252061605928),(192,1139536611417333862),(199,8265100711260257230893),(201,1148557007630540954),(202,15033794645),(204,92919941062758),(206,96218610196582),(207,100616656707686),(209,100616522457190),(210,100617059360870),(211,20771662145633012813227876524625338397),(212,783718705347706983),(213,819750800901554279),(218,100617260679327),(219,59546090631134039979999365),(223,7932969247040450445456),(224,7859159752747675648040),(231,103366643851412),(232,23021193365589260484274907533723566794076499247244),(237,106114751766686),(240,9408960980014106386555),(247,16711983206),(251,11544125607),(260,742796666782169733297973993489),(262,2596457951153642076651117640908836),(264,864785694038827049),(272,105564995944616),(273,11274821687),(274,70124781871093701105991844),(276,16711983305),(280,140200014782623),(281,103366957998189880329822233),(290,869297544702009507),(291,118210252169363),(293,13423403111),(296,69218973125754596474642534),(301,8560181067393338253414),(311,855784546461073431),(312,1116998272919437432),(317,6752287546632903573640),(338,7896062250843532353714),(339,16040419431),(342,104465887043750),(343,140200283398310),(346,93089465064845414636953620),(351,279804977465557526442846486548),(365,14020102025499026227260),(366,2596457951152682773895092763861012),(376,93091900251237576618647572),(382,1148524019999678624),(390,869298094457856160),(391,1031424932129874068),(402,9408708775136103604384),(405,37782916774040687840886804),(406,69218973125754597682880614),(407,262469585527588075253608267780),(408,1148524020133904487),(410,1008912431685451926),(412,103366241132707),(416,3099417835540070924292),(419,8560320698774203957381),(420,8560320698775009304709),(421,1031424931995656294),(425,27381194782),(426,118210990497894),(427,14362935495),(428,1117020815994978407),(429,815240603533221972),(433,12886278265),(438,279805582444985181619504750612),(441,117658549936274),(442,128106460422247),(443,824258248483946628),(444,959372284820365376),(445,128106326261897),(454,1837526927318548546),(456,12544182333624451440660),(457,7221280614359363798183568682098724),(463,1032487029973717286405496569941),(465,1513254010118275088),(471,20771662145633012960815346511126167597),(475,15168364722),(484,2596457946921479298736985873817625),(485,102762421305909871135760404),(494,12617996332616766644249),(499,1148536666665427142),(501,7969961824275611672678),(502,8191327264457543041126),(516,17047388225),(517,21270183533376267081382243733627838505),(520,1135012671697289277),(523,940902136824045873514010214460),(525,8449626709787021705349),(527,64684283672957540946321511),(539,869294795788623926),(541,107599010176718108034105380),(546,9150580424255361155100),(548,1648378493627318318),(556,108203214796076295335501894),(570,13614273653678325694552),(571,7221379650771543236786418746949652),(573,106114550341789),(574,15369789542),(576,15235047526),(577,125359560605799),(580,1148524020133937302),(583,117660026478755),(584,13134568224770857787428),(588,9408695264887715545191),(589,9335119982517194260693),(595,17114603623),(600,131407277744230),(601,128108339716198),(602,131407277252710),(603,131406874861670),(604,131406874599526),(605,124807925784678),(606,869295345544437908),(607,1071982616738316390),(608,1044959371652808806),(609,1071980969417031782),(624,1835171),(628,136904835899494),(629,128108474212454),(630,128108473950310),(631,136904835670118),(632,136904835407974),(633,128106594902118),(635,16711942313),(637,869295345544536221),(638,125359560630375),(639,1049464070926041191),(640,126941380505638513257439277),(642,1148524020133961894),(643,16644833321),(644,32644797613785568709779494),(646,13134563722822712401961),(647,15053106174029034176557),(649,13208900205893397577807),(654,65289853518031260761792659),(655,15168086163),(661,114852675792884723244965917),(663,139103120826522),(664,140203772993638),(665,7084401007450525270044),(668,1121501872545857561),(670,16711630906),(671,819747494782476313),(673,2109620692288900978903601092263956),(675,2109620692289602067779389063725076),(676,13577380161131920351280),(684,1835176),(686,140204444221493),(688,140203705983159),(697,974901),(706,136903493492905),(709,15033794724),(713,316949828990609012000148881444),(730,136902083084341),(731,27404360046375877854049095322733916357993647177732),(732,14499438098204019703812),(733,14647012050793696116740),(734,31240913386209110030563433625758671538044578873348),(735,2535603290470288584192343247396889),(736,15089787958356128956422),(737,136347495358505),(738,14056995511447354933336),(739,765084727195193116863389728804),(741,100066832850969),(742,3514709),(743,3547417),(744,136351522816025),(745,139649251549209),(746,3350797),(747,119988322832710093093519364),(748,14462598659850004201478),(749,15532708014095745040434),(750,15237560108916392214578),(751,3481929),(752,3481969),(753,864793395318464573),(754,3514649),(755,107901352330105554702475324),(756,12214345753),(757,3547421),(758,3514697),(759,100067639099417),(760,13134568226422339821604),(763,3449129),(765,3547433),(766,3416365),(767,2292179698396967274341391570993164),(768,2596457951153457424542452978843660),(769,3547437),(771,12483649703),(774,3547445),(776,3449143),(777,3383611),(778,3416379),(780,136351657132057),(781,819747499278778393),(782,3547457),(783,3006801),(784,309521885859327508242703425577),(785,3252551),(787,2190757759251544668352068463411268),(788,1769972932907991106),(789,1062975417483559014),(790,869298094457823389),(791,756693807639068712),(792,1783483731790102594),(793,1144052856702607413),(794,13134617770966043172905),(797,103065648997597245069918256),(798,3449173),(800,94566053412904),(802,3383639),(804,59153242270379607570387240501977481252),(805,139648849559684),(806,26307452958),(807,13909421561056030588988),(808,1026909785281298532),(810,3088741),(811,3449189),(812,8376927351593282970459234346778646),(815,3383655),(816,1139516820879122589),(817,117660026429542),(818,963870937517965458),(819,99517145063570),(820,7933005281335363051622),(825,1148524020469465245),(826,954852191243370580),(827,14020102025496744124445),(828,106114751733918),(829,864780198695960640),(830,1032479775680835256241600561188),(833,107599010140682713744089156),(834,1116981777828708472),(837,20106967040385967671505755085683925024),(838,89070240825368),(839,9297974253752610160668),(842,123156175143044),(847,89070240825456),(851,125352446599271),(852,309521886523486867637536489532),(853,114852565098913881561800764),(854,990909029164671124),(855,1031442525658071142),(856,1031441426146426982),(857,117110136389781),(858,7708197101385844333972135791304749),(859,1121526064956604518),(860,16711491686),(861,136903493492838),(864,69218973125754596474650726),(865,64681442446477639754694672),(866,810740300023922713),(867,12618117933655130808342),(868,74961259975859756508455032),(869,68912682878179236649353232),(870,8449369985366539518054),(871,779215655408902277),(872,8117540287063797440674),(874,8449581680389965389993),(875,1135009372893569078),(876,8560320691077555454115),(878,8449509598604322553958),(893,9150616477794412150904),(902,886442141503232741825787453510),(909,963856090151051292),(919,107599010140683813456879657),(926,42041886251248269083771852736945258652),(933,1148510275164594279),(941,106115422937254),(949,7121204412059384684677),(952,8560194579840548241553),(955,1031433178601300070),(958,108312969625746),(960,102263239450682),(968,1116993324915392632),(974,74961850280677313663139942),(976,869298094457856157),(980,139102516682933),(981,12483231802),(991,963875881360351296),(997,15168430258),(999,13134568226422339739683),(1001,1144020420372275357),(1008,16040468583),(1009,1427417852666956546035325347934166358295781396),(1017,267426182052135883570458206230),(1025,869298094457823392),(1032,959370086870974597),(1038,9408708775686597681322),(1043,8449568153096731041894),(1048,869298635421351964),(1049,954873080286224409),(1050,13134568225872584286281),(1058,1121524407165583400),(1059,136351521972279),(1060,292182262422707962826025648148),(1061,869298094726291616),(1062,911162559152462532824600518697),(1063,100616656674966),(1065,14020102025498287636539),(1066,3449141),(1067,262466865186185459019685085188),(1068,864796144299327633),(1069,3416405),(1070,3481957),(1071,11400574281844173340708),(1072,8449568167940607778918),(1073,1026915284316102803),(1074,1148524020133937321),(1075,959366236768223379),(1076,15168061587),(1077,3416445),(1078,99517815881782),(1080,279805582444985181619504783385),(1081,117661166936153),(1082,15168348338),(1083,115461003173990),(1084,1139516821147672745),(1085,3449209),(1086,104465887043734),(1087,139102986444987),(1089,117110606307475),(1090,3121521),(1091,1031432078150107238),(1092,16980287676),(1093,2596457951153199170125421045161996),(1094,115154538146259425812856854),(1095,262466865186185465617560240134),(1096,16711868629),(1097,15033376833),(1098,125908175700131),(1099,136904567357609),(1100,139102986444981),(1101,2535558722512516134796365530431500),(1102,93091900251240875354857492),(1103,14020102025498623172653),(1104,125908175700070),(1105,3088725),(1106,7121258459103539544200),(1108,7221379654700699738004498948890644),(1109,114852565098906732856778781),(1110,881516071130456509336536031252),(1111,103366241058979),(1113,103366241099939),(1114,3416421),(1116,69218936097140862746165272),(1117,869295345141883030),(1118,855784546461098086),(1119,824256599686299750),(1120,140203706032311),(1121,13134626772667739963428),(1122,8560320698775009566884),(1123,14056905430107817787460),(1124,136903694819430),(1125,15348267596607023546456),(1126,139103523274797),(1130,139102986444973),(1132,869298093518225553),(1134,16711983273),(1135,139102986346653),(1136,140200283398294),(1137,1148540513076830378),(1139,16711753897),(1140,21270183535850635891957489159732084809),(1141,107599010140684363212816420),(1142,1135043460841013357),(1143,140202632290487),(1146,124259244089522),(1149,1116958683990237205),(1150,139650862686333),(1151,1026913082406707240),(1153,106115422920868),(1154,869298094726373530),(1160,102762421292397422382063641),(1162,12544240881519320178708),(1163,9150400305012298367096),(1164,13134590743870720811049),(1165,107598567396306945705582628),(1166,136352328237224),(1167,139646634762305),(1168,118209782268051),(1169,1031427680909017257),(1171,911162558709727164258098618413),(1172,2190757759251544686370865824809028),(1175,13171245513746675957780),(1176,139650863104025),(1177,1031430429688086701),(1179,139103523274924),(1180,9372067513856114532461),(1182,2596457948433374528592112544874544),(1183,869294245496037524),(1185,14056833363716612964372),(1186,2535603290470436162648534027829268),(1187,1031448570488528965),(1191,103366240018453),(1192,99516809379901),(1193,267426484283635823224025587732),(1194,309517654655852345188011106340),(1195,869294244891959444),(1196,14020102025498287677499),(1197,104466155495574),(1198,109961968525449),(1200,160630559199384287956843076351652633583686),(1202,113643749955255696165109847),(1203,864791192133959733),(1204,100617461989397),(1205,8560194570494699421841),(1206,864762055344726080),(1207,7627067462971090118860004261560356),(1209,125352715067437),(1212,12214804533),(1215,100066833408053),(1217,17046642741),(1218,117659958976631),(1219,13872528070709923864664),(1221,1026913077574279192),(1222,11275280437),(1224,106115691372688),(1225,846786653983331405525146026057),(1226,139646634795129),(1227,968378385771675807),(1228,117655865073749),(1229,9335083931726855446697),(1230,1148524020133920928),(1231,108203214782563847118823462),(1232,131403183644834),(1235,139651399491673),(1238,911162558709718157057434427433),(1239,107598567364772951415431204),(1240,959366237305085976),(1241,49849214165255673119252566406924009493),(1243,103366375415972),(1244,954852741670412434),(1245,116559172567189),(1249,16711950549),(1252,963870937517965461),(1253,1044950023857815697),(1256,68916741670850387210559620),(1257,12581165904211053658148),(1260,1121515617112473664),(1261,16980353052),(1263,122609909031058),(1264,16980476117),(1267,1860053724232704050),(1268,1531272257522393108),(1270,103366375415956),(1271,1139514621720789020),(1272,2596457951153642117196160751337520),(1273,7121294495048188510236),(1274,17114521790),(1275,1144052855360430133),(1277,98967321780248),(1278,116556353404969),(1279,124259243802771),(1280,93393873388691400723472406),(1281,1148520721599053990),(1282,8449478081104518152220),(1284,999920077649633427),(1285,113643749955258444944179241),(1286,115154796513274146086002756),(1288,140200686092471),(1289,136353871806584),(1290,100063678636056),(1294,12482723893),(1295,1116992225403764856),(1297,100617461989524),(1301,8597214178124657778869),(1302,105561236873240),(1303,2596457951153642090159166871412777),(1305,13134644787066249257001),(1306,1116998272919339128),(1307,2596457951153310035264936822022185),(1308,136904768757973),(1310,7084364968756828586048),(1314,1008905833676054674),(1315,19608344260406572436250161416688418884),(1316,1139510223473844393),(1318,869295345544568996),(1319,59155027327946957275708018381730652258),(1320,812122821726039217393512292360),(1321,1044943426788049029),(1322,1044928033423794309),(1323,12618036868861838139465),(1324,267426182052122370021991555097),(1326,1144051210186719272),(1327,14020102025498287956060),(1328,777463219196379063835288641562),(1329,125906699329699),(1330,1144016570403495997),(1331,116551789551637),(1332,1044928033423917201),(1335,105557411668009),(1336,12886278197),(1337,92363339243560),(1338,68916741670855888258506900),(1339,113643749955258445145481289),(1340,963870387895713817),(1341,1139538814198841509),(1342,7084410014100092207265),(1343,15200531496286605164612),(1345,279805582444863566835836362772),(1347,869298094726373552),(1348,815244452360765464),(1349,1139511323186798761),(1351,123157517598745),(1352,954863188640956441),(1353,968374536876777616),(1355,999917878961954963),(1357,1144013822497169554),(1358,1116985074148778008),(1359,1026926280237154329),(1360,815240603533222000),(1362,16643530793),(1363,104465886945443),(1364,1044931881915957381),(1365,316950433490434824910536146980),(1367,881447464110546499220133027885),(1368,1148518522240229545),(1370,9408803350728748122263),(1372,846776246755106900),(1373,9150400302811999830056),(1374,15237762762653488046153),(1375,8560113505701406736547),(1376,117110539198621),(1377,7084252354570109820987),(1380,294039359974751091526189386406822727663676),(1382,631421359313133768743383916711),(1384,1008923426667380885),(1385,9150544426797242687608),(1386,819740896840089625),(1390,7896053240895095750813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6543ff818f0ead 0x162c2ac8a45047a 0x20820c7c0db0ee6 0x36c3b980f91126) (w 0xccc1f883d4871f 0x195c43d843b12de 0xe3c3dd84170d2e 0x6141da881b031e)) (q (w 0x1ffc5688559148a 0x13842c58157032a 0x36440f85170b56 0x1dcc07c88210eae) (w 0x68c282418f81b6 0xe3e0d48266832b 0x91c49083010351 0x8fc1858498882f))) (q (q (w 0x10f608b895a8877 0x7060eb82df0381 0x126610c82df0641 0xcdc1e6855b0d05) (w 0x7940e881d4879b 0x2f418f802106e6 0x66c10c808f04ca 0x24fc2c688a5066a)) (q (w 0x3cc45782371246 0x1eec0e082df02fa 0x1bdc1478773052a 0x36606c818f035a) (w 0x6c34a808f0669 0xb7c49f88af01b2 0x1dcc3dd817d046e 0x1bdc0c7828f052a)))) (q (q (q (w 0x36427b882081b3 0xa0c07c882081b3 0x1bdc06c878d151e 0x155442e868281b3) (w 0x84c01943358c7e 0xbac31642138436 0xa543b9878d0f76 0x13dc410828f0506)) (q (w 0x63c06c87170dee 0x63e4c8832081b3 0x36606c85070e71 0x1dca0b1c95502c5) (w 0x36606c80f901b6 0x11ec0ed82fb0641 0x36e167884b0266 0xf5207cc3fb14a1))) (q (q (w 0xe1210dc37106de 0xa3c51642fb87e2 0xe5c1cd84a886df 0x36425387fa86e3) (w 0xf6c2ad837088f7 0x18941b8c6450cbe 0xe5401f84d506d6 0x291a24fc399072e)) (q (w 0xe5423984cb066e 0x1fd2253c39b072e 0x129c3f844a98a22 0x132e23d86b8894f) (w 0x36226ac3ab12c1 0xa2c37844e19386 0x362265c4cb0e66 0x28e406c44198832))))) (q (q (q (q (w 0x1fdc14786f089ef 0x100c37844cb8996 0x13061aa84c08a0f 0x36221ac43501b1) (w 0x4f406c44138826 0x105620a80d8827b 0x362207c40f01b1 0x110c06c443f887e)) (q (w 0x4ee09d80d88887 0x362220c44101b1 0x113406c445188a2 0x113e22780d8889b) (w 0x36222ac45501b1 0x116c06c445388a6 0xe961d280d888b7 0x362230c46101b1))) (q (q (w 0x117406c446588ca 0x103620680d888bb 0x362203c40701b1 0x118c06c445f88be) (w 0x10ce21980d888c7 0x362225c44b01b1 0x4d406c4137826e 0x4fe09f80d8826b)) (q (w 0x362233c46701b1 0x11b406c446b88d6 0x11a623480d888db 0x10f206cc46f01b1) (w 0x1454557443d8232 0x15662b8899288df 0x22620a7c411029d 0x10d42cf4411886a)))) (q (q (q (w 0x1ed400a86f08af3 0x16661f885808b17 0x1fdc06e82910e65 0x15e417187b50ff6) (w 0x1ed414a84cb0eda 0x132c3b6857905c6 0xe5426a45c98de2 0x1b0a26ac399072e)) (q (w 0xe5c1b845f988a2 0x1bc21b8c5710732 0x16c44c34609852a 0x1a4e20785808c5b) (w 0x119a34ac20101c1 0x10cc042c46b010a 0x168409082010066 0x101c1d883e90b4a))) (q (q (w 0x10cc1e841218ff6 0x6140c680488d7b 0xd0c358838306fa 0x1fda024c413065a) (w 0x139c27187330d72 0x132c3b680490fae 0x105444b432d898a 0x133c26987f70e66)) (q (w 0x1aec3eb432d865a 0x135c26c84c70fee 0x1bc2196c32d0fe2 0x21ec4b2837d87fa) (w 0xe542d585410ce2 0xcb409087ed0736 0x17243fc87f50a22 0x134e27087f68707)))))) (q (q (q (q (q (w 0x3621c1c7f10706 0x169c032813f00f6 0xb7c0f381eb054e 0x145c10287510316) (w 0xe542a085490a06 0x1fd42e487f90736 0x19b41be837080f7 0xcb4265876d00f6)) (q (w 0x13843fb85ab0fda 0x1fe43fa81210706 0x13ac024407b8b92 0xea419986bc8093) (w 0x19142f683db06ce 0xfe42bd867f0d12 0xe5403d80490fae 0x132c3b68399072e))) (q (q (w 0x16ac3f6856d065a 0x4841c184e10fee 0x1fec2e487f90fea 0x12430487b48093) (w 0x1cca024c4e10fee 0x31c01f87870eee 0xdc42f683e106d6 0xd5c33f86890c8a)) (q (w 0x104c2bd86f10fae 0x15b42d5804907e2 0xcb41c184e10fee 0xe543fa81210fda) (w 0x17243fc8399072e 0x15b42fc87fa8093 0xe24030805f00ba 0x10941e8407b8716)))) (q (q (q (w 0x251c2a041218842 0x17b42f0851306ce 0x19fc34486870cbe 0xe6c1cb83950af6) (w 0xd9e2e487f90b56 0x6141b384050de1 0xdc614b86f086d7 0x1ec1b583838e66)) (q (w 0x4821b5c4cb0eda 0xdac3eb84130686 0x1243fa832d09a6 0x1fb41be857a8243) (w 0x1fec338845110f6 0xe5428885ab0a82 0x1fe409087f10736 0x1fd4024807b0b92))) (q (q (w 0x12419687f48093 0x135c2a0404989a6 0x1fe41cd83950a22 0x135c23a807b8b92) (w 0x166424f86f08243 0x1ae446e84a6865b 0x189a1a1c0490fd6 0x135419b854f0952)) (q (w 0x1243f58397072a 0x16021b5c5c90ff2 0x103c361437d8832 0xe5e0f786ca872b) (w 0x103c3f6857106d6 0x17c02e85810b32 0x1f5c1c5838900c2 0xe662bf84c506fa))))) (q (q (q (q (w 0x1741b586930d85 0xe2c1c4806100be 0x15fc262837d0fae 0x1604196839486d7) (w 0xe24030805f00ba 0xe641be87d70716 0x17c02e836b072e 0x1ccc1c5838900c2)) (q (w 0xdf43eb83990686 0x138c1b3405d8b32 0x1fda02fc05d0fee 0x6f2030c05d06e2) (w 0x248c45e819f0636 0x1e1c11b831b830a 0x1ccc26582830eda 0x1bc400a87b500c2))) (q (q (w 0x1fdc02487eb09d6 0x13b418d406180ba 0x1fdc1c1831b846e 0x162c265876d00ba) (w 0x1fd2196c0490fd6 0xa04399818500be 0xffc19687870ade 0x1243f5805d0fee)) (q (w 0x1843eb84cb0eda 0x18622a85a680bf 0x12344b783c314bd 0x22d4435887b11d6) (w 0x144426b866f0ce2 0x1243f585ab00f6 0x1743fb85c90ff2 0x17c3f881570fea)))) (q (q (q (w 0x12428387ea865b 0x26da024c05d0fee 0xb6c3c383438556 0x1db402481210ade) (w 0x144433784cb10d6 0xcb43fa85ab00f6 0x17243fc805f0fe2 0x12623d805d0fee)) (q (w 0x264433c80470375 0x5d40cb8aa7036a 0x4fc06c405d846e 0x4dc019405f874a) (w 0x165c0ab895080f7 0xcb63b886ee8243 0xd9e37180150e99 0x2bc34682eb0671))) (q (q (w 0x1bd21b5c015016a 0x88c373437188ae 0xdae1b583668447 0x19ea1c1c44b0851) (w 0xd9c175836b0672 0xdfa1b5c0af016a 0x1bc033437f874a 0xe2617189b680cf)) (q (w 0xd5a1c5c19f097d 0xe563bb819f1242 0x201a1cbc14b0351 0x12407f439991f6) (w 0x18e024806281ff 0x17621cdc0490c61 0x1242e043c38092 0xe36024838c87a3))))))) (q (q (q (q (q (q (w 0x16da1edc0490c51 0x12444743e18092 0xb6024802c8843 0xcba212c0490b79) (w 0x124061432f8092 0x10a602488568187 0x27a22bc0490a1d 0x16ec03140498092)) (q (w 0x27e22685a080c7 0x1ff223ac2370ad1 0x4fc01a447b87fa 0xd6167884b0642) (w 0x1e2224fc1f90065 0x1e82253c1910a0a 0xc2c40544a985ca 0x4dc09f80328997))) (q (q (w 0x1356226880a89a7 0x1edc18582790f11 0x5a40a687350b4a 0x5a640584d505aa) (w 0x1bca26ac58d0a45 0xc44070450784fe 0x202c2d2850f8b42 0x15fc27484950f96)) (q (w 0x237439a4513846e 0x144c3c485078a0e 0xa0c379451389aa 0x162e28988070a93) (w 0x1bca2ccc27d0f6d 0x16f63db85b7852a 0x1cd22e0c18b149a 0x17043c445c98526)))) (q (q (q (w 0x135428988070b16 0x1234238847489ab 0x62411e86748a27 0x170617685788b17) (w 0x167226ac4d51012 0x17e626a85d985da 0x1cd4400817d0c55 0x182627284d7099e)) (q (w 0xa6a08cc119093d 0x62c0e288010be2 0x7160f581e902ae 0x71403b80651015) (w 0x1a4434b86130cae 0x5a43cf85890b22 0x17e440485ab05be 0x71617b84d50c12))) (q (q (w 0x71415e813d0e25 0x5a43cf83210652 0x5a62fc880905be 0x1e2418682311015) (w 0x8640ed87350502 0x4620b4c2df02d2 0x4660f581e700ee 0x5a62de81691009)) (q (w 0xce412e858b04ad 0xe5c2598474838b 0x23c43e826b0602 0x29340c486750122) (w 0x9fc3c482370afe 0xce437981c5035a 0x79e0b4880705be 0x126410c81190651))))) (q (q (q (q (w 0xb7c0f3873502fa 0x374403411989aa 0xa4437941e79016 0x1edc0f381e98e6a) (w 0xc8208cc1690232 0x4dc09f81db00ca 0x129401380bc82d3 0x71455c8565047a)) (q (w 0x7160c582df04aa 0x1edc0f3c8dd03d1 0x1764404802b038a 0x1e220e2c1190a06) (w 0x71440381e98a92 0x7142db88068463 0x24cc01541c58f6e 0x4641188237038a))) (q (q (w 0xac2ec88088057 0x218a015c1190a06 0x4f409b803d0cf2 0xf64db83210646) (w 0xc8419181370cf1 0x4644fe87348233 0xc141408788838b 0x8c62de81c51016)) (q (w 0xc064c8813f1005 0x19433c813f0651 0x8c439a880b0612 0x7a20e2c5bd038a) (w 0x16f440581e9860a 0x14a4460880a8463 0x127e2d584d713e2 0x4fc0198ab11015)))) (q (q (q (w 0x127c1028327026e 0x16242a48789046e 0x8c42de82e31012 0x200401587530a2a) (w 0x1cd40e282ab100a 0x124c1b083408463 0x1a042a786571416 0x28bc34b804f00a2)) (q (w 0x227c4458101146e 0x1c4c40485890b56 0x135c28a82e105c6 0xd8610581650556) (w 0x8c41b082930f6d 0x20040158753038a 0xa9c47141c5900a 0x22f440585610b4a))) (q (q (w 0xa4c39a84cb0472 0x7143cf82cd0f6e 0xc2c21d88bc8463 0x7143cf880b0472) (w 0x158440542a78462 0x1edc15385c886c3 0x10f401b8360854f 0xa9c17c8a870646)) (q (w 0x8c60e2879f0462 0x462153c2d90af1 0x1cd42cc82cd05fe 0x8c440587890502) (w 0x1cd20e2c1c50f3e 0x202c40380dd0522 0x1092118c6f3038a 0xb603a835f005a)))))) (q (q (q (q (q (w 0x151422483db0cd5 0x1f3c0e3833b005a 0xe4c31a84930a1a 0x22d433881d903be) (w 0x17d42fb86450bfa 0x59415d85150be6 0x6bc13f84a6805b 0x59401f84ff005a)) (q (w 0x200435f87c9035a 0xb63ec84c5100a 0xb403ac0dd0e69 0x15fc1f8802b0ea6) (w 0x1a4c3fe85810de6 0x8c43db81c5100e 0xb41058074805b 0x1d4c0e28807100a))) (q (q (w 0xb84339402d8056 0x160420c802c80eb 0x1e7a016c1c5100e 0x8c43db802d02b2) (w 0xac49b402d9016 0x1edc016880905c6 0xaec429402d8462 0x201c0f3802c82b3)) (q (w 0x12f4531835a838b 0xee405e41e785c2 0x298c515818d083e 0x8c627489b713da) (w 0x7fc4ce845f0b4d 0x26e20f8c30503e2 0xe5c0d48a230e96 0x202c18282ad03e2)))) (q (q (q (w 0x15fc46e84e90b02 0x7143db802d03ce 0x141c40341c5900e 0x7160e28789005a) (w 0x79e2c482bb145d 0x71219dc4350b35 0xc6c3db435b8506 0x1e2414b82950e6a)) (q (w 0x714379802d06b6 0x4ee09d803286b7 0x19e21afc9fd0389 0x1692030c7e100c2) (w 0x1cd4030832708b6 0x7140f4835b06be 0x11ec37940619016 0x7a61f8846708a2))) (q (q (w 0xfe403283a50fb1 0x114423087fd064e 0x21403285a686c3 0x1504102852906c2) (w 0x202c0f4839d0a96 0x178428b84cf00c2 0x21ec4c383f10d32 0x240c3cf889f0d2e)) (q (w 0xb41af8735030a 0xd6c2d5802b0ea6 0x2022015c1c5100a 0x7142de802b0822) (w 0x169453e846c8057 0x124c1a0854a805b 0x210a030c5e110ba 0x48432441e9932a))))) (q (q (q (q (w 0xd061d684288243 0xd6e1ce8535149d 0x10ac21788991085 0x11da1afc0a3079e) (w 0x22d442d84d70a22 0x543e987c686c3 0xd7c39143978e06 0x543e3885b072e)) (q (w 0xa0c420435f8e06 0xee61418798872f 0x1ae43f482331031 0xee442088e70d26) (w 0xd7c32387030f32 0xee652e857e86bf 0x6b41af8337072e 0xe5a1afc7030f32))) (q (q (w 0xd7c417870311ba 0x1604420435f8f32 0x1c0c1af83f10806 0xd7c270880a86bf) (w 0xd7e3cc8703072e 0x22cc54d88110c95 0x165a1cbc2e31106 0x15444a244258a36)) (q (w 0x10bc20185110d52 0x24fc405882f0136 0x1c0c0d681c11266 0x1fa20e0c35f046e) (w 0x19a407481cb0186 0x2064530829b0916 0x25942a9854f02ba 0xbdc26b86a912de)))) (q (q (q (w 0x261c18d88bd105e 0x145c1af82370db6 0x21ec32b86910c26 0x7043b1889f0d2e) (w 0x192a061c5ab0b12 0x11cc56480bb0166 0x19a441786a700ba 0x202c40c86d50762)) (q (w 0xfc420189a707fa 0x7043b185170186 0x16241af87030b56 0x1c8c3d78a65107a) (w 0x206449c85be80bb 0x15fc27081c507e2 0x17442085810d26 0x1f1c3818a650b12))) (q (q (w 0xf202ec7af0e46 0xb8c4cd8a8b0602 0xf63e3835f072e 0x192c0e8802104b9) (w 0x56c08e80931536 0x241412282670336 0x8dc17c82cd1246 0xf4421805d06be)) (q (w 0xd7c3e384fb0f8e 0xf414a8702807b 0x210444880c080bb 0x2ec059800f00ba) (w 0x1c0c00a880b1446 0x1472049c35f007a 0x1744208585082a 0x202c0498a9b076a)))))))) (q (q (q (q (q (q (q (w 0xf6381803d002a 0x1b441eb84130699 0x176002800d0166 0x7d410986cd0449) (w 0x209c1a581b5076a 0x67c430838b09da 0x30e27c88c48127 0x51c325818d12ad)) (q (w 0x27fa074ca630152 0x36c39141c1847a 0xadc16489f70f5e 0x67c3ad40db8b1a) (w 0x1d9421b870a838b 0x4dc33c832083a3 0x1282122c8030602 0x61c20d430188fa))) (q (q (w 0xc6e4f9879a830f 0xc6e18d82cd0a65 0x1bcc3748ac10dbd 0x12040cc84c0869b) (w 0x1ac1008a7c86bf 0x1ae2d085a500da 0xf9a100c3b5001d 0x75c292438b880e)) (q (w 0xf9e22583e8872f 0x2a0a0f4c1e91081 0x20bc3b1841b8566 0x10a641e877f0f5e) (w 0x44c29683d106a5 0x197c32c8559095e 0xd4e1a885710c8a 0x210215ac22d0569)))) (q (q (q (w 0x8b420d4437860a 0x16242f3848a8837 0x131c23985af0a22 0x10f611b88be8877) (w 0x19fa210c0e70841 0x19321a9c62d06a6 0xe461c8845b87b6 0x1186226843508d9)) (q (w 0x1e42233c52913e1 0x99a23bc565030e 0x1b3c3c8847b886e 0x284c1b9449f833e) (w 0x22f41368243064e 0x67c10c849f1322 0xe64497846e893f 0x201c116816b0566))) (q (q (w 0x8dc21b88bc88df 0x7143d5846f0ef6 0x1d0441c849f0ebe 0x264437d8a6888df) (w 0x67c3ce84ed072a 0x284220871e8943 0x136428a85c705e2 0x20fa253c42b0566)) (q (w 0x941eb84a70872 0x159c12187910efa 0x22f4553877b0456 0x1bfc0ab8437055a) (w 0x1d7c0e287ab033e 0x20ac2378839093e 0x10e63a0835d0942 0x19e4091811708d9))))) (q (q (q (q (w 0xe9c529837b0376 0x2842091c76b06ba 0x48c1eb80b105ea 0x278441f84a71082) (w 0x2a9c13685670f22 0x8b40b58437117a 0x1eac0cf86ff0ef6 0xd74250882b038a)) (q (w 0x21da058c49f0ebe 0x272400781238762 0x8dc51180bb0166 0x20ac23784390162) (w 0x20e40cf835d0942 0x19e44b540b18e82 0xe1a1bdc3031322 0x93a10dc21b0826))) (q (q (w 0x86c1cc88071402 0x15cc1a786ff02d6 0x1e74415421b8566 0x11452a8a530436) (w 0x8ac2b38791017e 0x22f4136825b0ef6 0x13cc40a837b055a 0x7143d5819f0cd2)) (q (w 0x3220e2c49f0ebe 0x3263c886ad004a 0x1f9425085250161 0x2c63a0849f038a) (w 0x2a2c049852513c1 0x1bfc3e18015100e 0x272409186848127 0x5f43678a230166)))) (q (q (q (w 0x280c014809305e6 0x8dc45e806d033e 0x5440386c91082 0xa1c3bd86ff0f86) (w 0x1bfc3a080b10f86 0x10fc04a805c8127 0xd741ac82251576 0xbcc13580931562)) (q (w 0x5440380290d92 0x1dec11b87411406 0x1f0c42086ff050e 0x1acc1d888948163) (w 0x84c058830f1392 0x1dec3a08237036a 0x1f0c00a8807050e 0x2b4c51140b18dfe))) (q (q (w 0x2c4091c1970362 0x5414388070ef6 0x2c637f87410f86 0x6c610b83311081) (w 0x2c20e2c5a51081 0x2c604987410362 0x19e418184550389 0x64a0d8c7411082)) (q (w 0xa405989c901e2 0x64e11b8a03036a 0x248401c84130709 0x64c12c81b91576) (w 0xcc179807f010e 0x2ac40da8a030426 0x8dc09180290d92 0xa1c42088070ef6)))))) (q (q (q (q (q (w 0x1f940d887c3002a 0x24c37f87410162 0x1fe27e85688053 0x6ec0c28abb076a) (w 0x24c0da8033008e 0x2ac400a88070052 0xa1c3bd8841046e 0x2c63a086ff0f86)) (q (w 0x2aec1da823700fd 0xa1c3bd8093030a 0x1bfc3e18015100e 0x2b4c12c807f8e82) (w 0x8dc00a8807032e 0x1bfc3e182870ef6 0xd640de41238e82 0x288c4e48ad301d6))) (q (q (w 0x8dc09180b100fe 0x5414388070ef6 0x24c37f87410f86 0x10040d3407f8052) (w 0xfdc28d85be8163 0x1fc282884081d7 0xc8409e82f48247 0x210418282af064e)) (q (w 0xc9a0c9c1d70b1a 0x7c06483d508c6 0x1e440bf81bb0036 0x64c3af82670ace) (w 0x1d0403f8029086e 0x4fc193401f8246 0x1e4437d876a8327 0x10fc06441b18486)))) (q (q (q (w 0x90c1208791036e 0x7c41f843704ce 0x7e3a0807f0052 0x20e40bf841b0ebd) (w 0x11dc022882b0376 0x1163c8823f0f56 0x173c0718125064d 0xec28185950d3a)) (q (w 0xd6437d81bb094a 0x10d441f8589056e 0x1eac2b2826d017e 0x1e440db8aa9047e) (w 0x1f9420082430482 0x1bfc4038399008a 0xacc2a140c98856 0x1d7c0ab8473066e))) (q (q (w 0x6c4367876b1056 0x8fc3d587910456 0x4f4172811082ff 0x80a0d8c42f0e3e) (w 0x12ac18f852903c6 0x38c5498145024a 0x179432f881502e2 0x1a442ad83ab075a)) (q (w 0xcac2ca89450d36 0x20fc2c482b70362 0x1b4c3e8875f0a42 0x9b405f80110ae6) (w 0x6400d803b090a 0x1bec25285030376 0x264406483590aca 0x1f9420084c502fe))))) (q (q (q (q (w 0x1eac55480450dfe 0x7c4038399047e 0x6dc04981230ef6 0x1fc12182410f22) (w 0xe0a008c7410052 0xc9c08b837301e2 0x75c293824505d2 0xd6437d84a50022)) (q (w 0x5fc4c8826d0192 0x6dc26280450fca 0x8fc12087911552 0x24c2b285670486) (w 0x201c3a0807f0052 0x48c00f877b0732 0xc9a008c07f08f6 0xc1400cc19300f6))) (q (q (w 0x1fc008819b1082 0x2382008c7410052 0x3dc2ca401f956a 0x180c34b829f03ba) (w 0x194c32e86570c26 0xa615d8589091a 0x1d7a01dc4191191 0x16043af40458d72)) (q (w 0xf6c062864c80f7 0xfec1a883df0ab2 0xd9c270875280ff 0x4b425e40938ebe) (w 0x3163a387071062 0x246c2ca81570685 0x254c42e86970aaa 0x10bc051863f0c7a)))) (q (q (q (w 0x13fc33180c501da 0x1d1c13f87490afe 0x24c37181ad0516 0x10543a9840f0eaa) (w 0x1d7c20c874f09b2 0x3163ae87590a22 0x28c3a3883113d9 0xdb4064ca590136)) (q (w 0x1d3c04986e30d72 0x10543a983ab0832 0x38e3af840f0eaa 0x1d2406387f30d71) (w 0x1444062872501c6 0xfc43ae86e30eb2 0x10543a984190e9e 0x3163af840f0eaa))) (q (q (w 0x1d8a071c75f11ba 0x28c424844711de 0xa2c3a38a05085e 0x38c392827f0e92) (w 0x3140f7857106a2 0x10543aa874f0ea6 0x1b8c1f8840f0832 0x1d1a062c75f0126)) (q (w 0x3142c040e38516 0x23743ac40c58ebe 0x31c13f87f30e4a 0x103c3aa83f10dc6) (w 0x10543a984190e9e 0x48e281875f00f6 0x1274392838901c5 0x3143b0857f11ba))))))) (q (q (q (q (q (q (w 0x1b8c09187490126 0x3244a940e38ebe 0x1314071875908e6 0x1b8c09187490afe) (w 0xeac20c874f0126 0x103c3aa84150ea6 0x1ee281875f00f6 0xb8c3a3828b0c81)) (q (w 0x24c371807b0b3a 0x1cf203dc0c50ec2 0x9fc2218749046e 0x1b8c14587471132) (w 0x24c03d80450e4a 0x7bc3af80c50ec2 0xe22022c75f00f6 0x30a03dc2e314f6))) (q (q (w 0x13cc1af409388fe 0x31611b88748187 0x199c12c848f0d65 0x3261d883b5046e) (w 0x11437182950e99 0x48e22685a481c7 0x4b60c8899f033d 0x38c0a2c44d11dd)) (q (w 0x5c6120889481c7 0x5fe0cf84f306f5 0x452071c0e30ec5 0xc8208ac3b1048e) (w 0xa0c02240838106 0x11637180e30e92 0xf4a071c3c10bb9 0xf520c9c3b1080e)))) (q (q (q (w 0x1920d8c3450176 0x103422889f500be 0xec420383e6836f 0x6f600887948373) (w 0x7161b785b50f85 0x92430c89790dfd 0x17444c686fe83c7 0x186437242038492)) (q (w 0xa0c375421783c6 0x4d609a813a8437 0x147209dc34d0dc9 0x1bd43728a890762) (w 0x146c0ac422b8de6 0xb3c17387ac8483 0x96e14186de848f 0x1c4a14fc28f0dbd))) (q (q (w 0xb9c02242b389c2 0xcc60368266863f 0x166a1a1c5d50719 0x23a21a2c435072e) (w 0xeac19b83c7066a 0xb3c022433587e6 0xd3646a8044859f 0x1dba1acc0150dc9)) (q (w 0xd7e3b4801509c2 0xd9e12f80dd0bdd 0xd7c1b381450ec9 0x1c3452b435f8dca) (w 0x15c41a886450cbe 0xd7e1af877e86cf 0xdce1ca819f0db9 0x14021a5c34b1179))))) (q (q (q (q (w 0xb2c1e4437b88f2 0xeac2d585170707 0x1cfc37087430e0a 0x1d044cc87410e6e) (w 0x213444285968713 0x543fe438d8a2e 0x120400743958dea 0xeb600a86f88733)) (q (w 0x1b921eac1d70a4d 0xf9e1af877b052a 0xfee206845100bd 0x95a21bc2cb0201) (w 0x24a1bcc25506f2 0xed410083570d9a 0x22e437c40938762 0x1bf426b8a9d09c6))) (q (q (w 0x15b437a856b0aee 0x29a400e868c8403 0x13cc19889cb1242 0xd5411b819f0186) (w 0x742828362803b 0x1b94381856d0dea 0xd8a061c56b0ae6 0x741f5868d032a)) (q (w 0x1b94381856d0dea 0x1bd4206856b0ae6 0x13ac1a3401d8ada 0x15b41b84347831a) (w 0x12d41c243578e06 0x2a4c2d48043074a 0xd5420683ed04ca 0x15b437a8357034a)))) (q (q (q (w 0x15ac00e80c30e06 0x12ec25c8acc803b 0x2a2453440438ac6 0x168425881050187) (w 0xd5c02185050dd6 0x1c0c03685730dca 0x15ac2b686f50196 0xfbc25b85a08087)) (q (w 0x1bd41ab85630086 0x27d4381856b0ada 0x10e2b686f50e06 0x2832065c5a50e05) (w 0x13b437c86ab066e 0x1b840cf89210186 0x15ac2a7854d0526 0x15b437a85730dca))) (q (q (w 0xac4036801d0dde 0xc2c37483050dd6 0x23d437940c38e06 0x8dc2b686f50186) (w 0x32c02185730dca 0xf2c294863a8187 0x130c107809b0a2a 0xf940228a230df2)) (q (w 0x22fc5248a890dba 0x4143778237033e 0x23d423a86f307fe 0x16c406187010382) (w 0x154406583050dd6 0x1bd438182010ad6 0x15cc37282370ada 0x76021801d0dde)))))) (q (q (q (q (q (w 0x1294021c18b0089 0x72061c5030a2e 0x15b437a870308a2 0x13cc534401d8dfa) (w 0x1b428780cb833e 0x32c01c84510dc2 0xbea082c06d0dc2 0x1a04256857b069e)) (q (w 0x70632988b50cbe 0xe041c3840d0071 0x11cc0e088c30666 0x118201cc191033e) (w 0xd9c3294125824a 0x299c15f41c1906a 0x1b94174816b0dbe 0x1bf437988990b3e))) (q (q (w 0x103c37a84190dde 0xd3421a8581082a 0x44c22d4201886a 0xd4452b837b07be) (w 0x19141d586ed03de 0x93c029860510aa 0x237437081610bfe 0x1bbc1f886fd0a06)) (q (w 0xaac20786f50832 0x1b7c53382e7008a 0x1054379857305d2 0xb8c372822d0b02) (w 0x1be42bc82d30dd2 0x1c0a029c33b0402 0x7020b0c0530aba 0xaac4d941c188e6)))) (q (q (q (w 0xf1c215859f11be 0x197432d86030b9a 0x1b840b2812b057e 0xeac1f981c10d72) (w 0xcdc28a86930dea 0x83c38186f909b2 0x1b9437e80530dd6 0x26e420f41c182c2)) (q (w 0x127424a825910d2 0x1604207833b046e 0x7bc2bc82ef0afe 0x1b940e088dd0446) (w 0xef402986eb02c2 0x14c1be86ee80a7 0x7061cb89e080a7 0x15f424d80530de6))) (q (q (w 0x14c379841513c2 0x8062e0804480a7 0x584372405380a6 0xdbc37f405380a6) (w 0x5fc1a5416180a6 0x25e40a2870282ff 0x1b9402986ff02c2 0x88e1d2841c82c3)) (q (w 0x135c4d7865514ed 0x9962e08160849f 0x32418781711361 0x58413289e10a4a) (w 0x416082837e82e3 0x29a422884b10b41 0x26ec241819f1392 0x1b411b82ef04a6))))) (q (q (q (q (w 0x9f437381710e06 0x14c37f83630dd6 0x94e0b0857905c6 0x71c0e4805100c5) (w 0xc640ec81df0252 0x22c32e861d0c06 0x9640ab8a890a26 0x1a94376856904a6)) (q (w 0x1ba417786df0556 0xd8c10785b105b2 0x1b9c0368073046e 0xb8c37582f704fa) (w 0x135c38181610af2 0x1be428a80530dfe 0x18e13280450dfa 0xe9402381b30071))) (q (q (w 0x93c04a86ef04d6 0x8dc00e81571512 0x414036403989ae 0xfc4092868a8117) (w 0x2a9415583a50116 0x6c01384d7003a 0xbbc4dd80910d1a 0x1be403180391446)) (q (w 0x1c0c03681710de6 0x1bf413280450b62 0xbdc13e86e706c6 0xb8c37580530dfe) (w 0xf2a045c1610af2 0x1bbc1ff8a771146 0xe4511809b0116 0x1be426b80630752)))) (q (q (q (w 0x1bf42d88265008a 0x1bcc381806d003a 0x1bac13e86e702e2 0xb8c02986ff06c6) (w 0xd4a01cc1610af2 0x1bd44cc89c90322 0x221c1db86ef098a 0x1a3401381870946)) (q (w 0x1a942b183a90122 0x61437982370dfa 0x1b9c0b8830f1376 0x1bfc1b186eb04fa) (w 0x15e417782e300a6 0x38404f406382c2 0x1cc01c80631142 0x1b9c11b806d0622))) (q (q (w 0x1c0c02986ff04fa 0x5842bc82e30dd6 0x26b201cc7030246 0xbb402240538a2a) (w 0x7fc0a981a880c7 0x7e1578561003e 0x9b412183e313bd 0xc1446084b504ce)) (q (w 0xe4380406d91de 0x246015876e8117 0x1bc18480670031 0x163406d863280df) (w 0x27e0f28044812b 0xd0206dc1cd0089 0x22ac2ee850b0a32 0x5bc2b98589045a))))))))) (q (q (q (q (q (q (q (q (w 0x18f434b863902be 0x38424388aa81c3 0x18f43068697056a 0x162421783cf0c86) (w 0x41606e883c81c3 0x1de2092c3a708d9 0xa5437e4153851e 0x57e08288390f82)) (q (w 0x1e4c0af88651079 0x57c11b815282bf 0x1e4c37e81051072 0x54c14186fc82a7) (w 0x1cfa0a9c1051072 0x134a0afc153052e 0xe7c0904161834a 0x57c37e4121916a))) (q (q (w 0x56c166808282bf 0xa0adc2f90eb6 0x69413488630606 0x2a8420f808f0462) (w 0x944e4814b0d3e 0x1a4c0a989ed136e 0x57c41c82370afe 0x340d481ee8007)) (q (w 0x1bc2df80d112e6 0xb7c0f8871d008a 0x141424482ab05c2 0x204c3e0800303c2) (w 0x1bf41f8840f002a 0x20140a982370b02 0xe0af8839107a 0x54c39f827f0df9)))) (q (q (q (w 0x25a2001c0030f26 0x162417982dd0316 0xc41d414b8532 0x57e16f80448007) (w 0x1120b7c2eb0089 0x874022417185ca 0x5f60be80448317 0x1120c4c1890089)) (q (w 0x75c17a41a985aa 0x7360eb82f28367 0x74a0f0c1eb0089 0x86402241d383ae) (w 0x1660eb805883cb 0x1120f5c2150089 0x2294022405780ae 0x8660eb89a0842b))) (q (q (w 0x11210ec3250089 0x75c10841db83b6 0x8c617e80448423 0x7da127c30d0089) (w 0x75c11241f783ae 0x8860eb8220844b 0x112077c0ef0089 0x604022417382e6)) (q (w 0x2660eb80988303 0x1120a7c1d7029d 0x75c431425384f6 0x9b619c804484cb) (w 0x11213dc4990089 0x75c03342138426 0xa4e254804480cf 0x10a201ac0350089))))) (q (q (q (q (w 0x5a4022429983ae 0x116123804482d3 0x2b0a037c1d700dd 0xdac38741d78562) (w 0x138420442478cee 0x8f40c4864a855f 0xb56136825704ba 0x272216cc27f0f31)) (q (w 0x8dc127841f02c2 0x9b438182d505b2 0x1f1c3a2869302be 0x151a0b0c2af007a) (w 0x434742d5866e 0x5a411842df8e02 0x1c3a0b4c16102be 0x8c600a87b90b7e))) (q (q (w 0x14e2172c3ad0f79 0x144400142e7802a 0xb542178555128a 0x1bbc36f82c50756) (w 0x50216ac6eb0dea 0x23842f18511085e 0x1f043d9872d0e1e 0xb7c16a801505ce)) (q (w 0x26c1b580bd011e 0x5f40c48157098a 0x584015804305ca 0x1a4016408f82d2) (w 0x27b40e7802d80d6 0x1604232845f08c6 0x95411c802c80d3 0x167c034808f136e)))) (q (q (q (w 0x5a4231845f08ca 0xfc4136857f09c2 0x5842c08419081e 0x7e40f9809e805b) (w 0x7d40fd809e80d3 0x1baa034c0690b46 0x1ae11889f10b5e 0x1ac28880c305c9)) (q (w 0x22429482050006 0x115418a80330b46 0x13141f8802b08ba 0x89c3f086b880d7) (w 0x168442c81d5013e 0x16240eb806b0b4a 0x103c136857f05be 0x1eac2b289b7005a))) (q (q (w 0x6c01385770472 0x8f405e802100d2 0x13840b4802b06d6 0x58412a825d0b02) (w 0x173407640218402 0x246c054865b0e1e 0x1ecc3e2867b0a22 0x9e00a87c10f72)) (q (w 0x2a412b809b05a9 0x9c3468701047a 0x10c0c482e50402 0x1064262802102ae) (w 0x9b401583f1081e 0x5a427085810afe 0xb942d783348043 0x5438081ef0006)))))) (q (q (q (q (q (w 0xd9c53f40278056 0xb61d58473066e 0x16bc13c814b0dcd 0x1be446e80030dc2) (w 0x1bd43778027005a 0xfc42078419098a 0x1b7c21785810afe 0xac00a82ab0e02)) (q (w 0x1eac0b7806302d2 0x5842bb80210352 0x3e401f872c804f 0x10c35b88dd0bbe) (w 0xb743de863f0a76 0x1ecc281851101da 0x103c20c82310f72 0x16243e082ab07e2))) (q (q (w 0x6a43d580630f8a 0x5bc38780a30aee 0x9c375802b0042 0x86270858102d2) (w 0x2002013cad50dbd 0x54c39f402d85ca 0x34121838e8087 0x1bbc00a87d880c7)) (q (w 0x7e052801e80d3 0xd7a005c51b0015 0x1ae15b82bb0042 0x18e432282330d71) (w 0x1d0c3cb80a3122a 0x3aa047c701102e 0xb2c05840a58596 0x150c2af8a588153)))) (q (q (q (w 0x11cc19b816b0a36 0x124417840b1814e 0x190c31f860d10ba 0xbc2061c16b0a36) (w 0x24442af855b10be 0xcdc053816b0186 0xf4422b40c38a36 0x1e6413f874481d7)) (q (w 0x146c165867c8297 0x79401a416182ca 0x37606e8722806b 0x1c12080c2c30201) (w 0x1b7c0b4c0dd0516 0x22d409582b28313 0x6241af80210bea 0x6a606e87050e3a))) (q (q (w 0x9fc0e885050e45 0x6bc14881910e1e 0x1c4436f803f0352 0x136c105857f09de) (w 0xd7c01081650e3a 0x6a606e87050312 0x6a4242835d01f9 0xdf438840fd81ba)) (q (w 0x223444f40fd81fa 0x7c072853d017e 0x1c5438d83ab06a2 0x103c3898711004e) (w 0x160427084f507e2 0x1c1438e87230afe 0x6241af802101ba 0x18a00fc0fd0e32))))) (q (q (q (q (w 0x141418280d103e2 0x1604270802701ca 0x1c3c391869300de 0x1c1438e801f0b5e) (w 0x6241af802101ba 0x7e07e871903de 0x1c3c13f806d03a1 0x1c8c2c086df002a)) (q (w 0x1384389857f0492 0x1b7a031c0dd0e0a 0x1c14031835f0516 0x5a41af406381ba) (w 0x9c00a870f00f6 0x106438984ff0dbe 0x1c142bf858109c2 0x18c00f872101ba))) (q (q (w 0x9e0fe81aa803f 0x1c7a031c9ef0af1 0x1c7a036c01f053e 0x1b7a06ec01f04b6) (w 0x8dc4328705052e 0x1b438480dd0e16 0x1b6391801f0e3e 0x22a206ec45503b5)) (q (w 0x22d442d891b129e 0x37410e40e589ae 0x36c17f84d30b4a 0xf5418040db903a) (w 0x1c7c14a86de81bb 0x90200fc70f003e 0xb0c21240fd8b5a 0x7e036801e82d3)))) (q (q (q (w 0x146c26485c502b1 0x137c205406d8ad6 0x6262038a9682b3 0x2b740a384ff0345) (w 0x7c17084bd01d2 0x206403585890b7e 0xfc420c853d0e06 0x16042bf815b0d26)) (q (w 0x8441e8517007a 0x51e01e85d281d3 0x28c00f84bd05b1 0x202c3f482bf0136) (w 0x160427088190832 0x5940a387c70d26 0x8401e8745107a 0x3a442141479082))) (q (q (w 0x13840a5880b00f6 0xabc01e87c70afe 0x1c0c4208147105e 0x3a609e801e80f7) (w 0xf43a282970e05 0xa2c381403d80f6 0x58a03dc03d0efe 0x51e164842f0156)) (q (w 0x43e087842708d9 0x20bc40580c30fd1 0x237401a84e111ce 0xf43bf870303d2) (w 0x23f4421807b0e8a 0xabc00840359086 0x21e43e3814b923e 0x1ec3a28799006a))))))) (q (q (q (q (q (q (w 0x1ec0a58798806b 0x237414c86b88297 0xc7c01a87af045a 0x198400f80a1048a) (w 0x1f1c381803d0efe 0x1e6403d87450296 0x58e14788408297 0xf43bf87030296)) (q (w 0xa4c070801e8297 0x1c0c05880a70802 0x1fa435c84c7066e 0x10c47e882f1016) (w 0x4446e84e111ce 0x52c4218095132a 0x1f5436d80350f5e 0x1d143cc803d0efe))) (q (q (w 0x29c3f1403580f6 0x202c3f486b90a22 0x237427088e7105e 0xf43bf8095006a) (w 0x210c03d80430e8a 0x110400f40358e06 0xd44c18840812b 0xdb201ac03d0efe)) (q (w 0x7c40c880b0142 0x1a4c27086b90772 0x24c402180110cc2 0xf43bf8703051e) (w 0xd403d87450f32 0x23740b14035905e 0xd43a2803d0efe 0x24a01ac07b0e06)))) (q (q (q (w 0x67c23e88610692 0x7a03dc77709da 0xc7c2bc409381de 0x3860b8801e8163) (w 0x1dfc01a82750e05 0x5ac0054035807a 0xcc0d083308017 0x260048042807b)) (q (w 0x1cb4077c0150dc1 0x1b820b1c2e30297 0x165434b863d01da 0x1eac39b842f0b12) (w 0xb841668693003e 0x1d0c28b80ef0e5a 0x1d04010804302c6 0x39c07540ef8556))) (q (q (w 0xa6c14e8595038e 0x39e2c486170d2e 0x16ac28b84e313e1 0x14a400c82050086) (w 0xc1428285a703fe 0x15bc004401988a2 0x1cdc2c480190e52 0xd40db8731006a)) (q (w 0xf641c440098e6e 0xb343a1872b0012 0x1cb4171815f05c2 0x50c07785770556) (w 0x50c396400981de 0x227c27185c481d7 0x15b402180ef8b56 0x101c20987370e62))))) (q (q (q (q (w 0x57c004873507e2 0xb8c3a182cd0e56 0x19620b1c1430e5a 0x1014370417186a2) (w 0xa0c37041a98e62 0x1b820e7c729036f 0x7562d5898707fa 0x1acc4b286c10e75)) (q (w 0x754370866307fa 0x75e2d583b10e6e 0x259431782510e75 0x1b841ec83fd0cc6) (w 0x18bc0ca803483d3 0x16ac0f4873707d6 0x1bc1fd803c832b 0x18ba01ec737006a))) (q (q (w 0x75439b803d082e 0x8dc0eb81b1032a 0x58c0048735039e 0x1cac44f869710f6) (w 0x10c2d5815f059a 0x50c39682e30e86 0x642b78728807b 0x15ec2b680350e6e)) (q (w 0xf439884e30352 0x16ac44f869710f6 0x1d0c39585890086 0x1cb4171815f059a) (w 0x1d0200cc2ab0286 0x2439a801909c2 0x145c2ce87428013 0x43a00cc0430a06)))) (q (q (q (w 0x42c04d89450856 0xc8c0328079010e 0x16fc00f8075027a 0x1a4c39b86e10756) (w 0x8400c82bb0b12 0x16041f884e10e6a 0x2401a814d0f56 0x10443a140198aee)) (q (w 0x138439a814b0032 0xf605c801e8033 0x1f02032c0db0069 0xd2037c2070422) (w 0x113401a40758246 0x2e62d28034810f 0x46a06dc35f0ef5 0x9242ae836f0022))) (q (q (w 0x1082085c285006a 0x43e14d8a61038e 0x45c067819301a5 0x45e0cc8154819f) (w 0x1dba091c3fd0f15 0x1652050c0a30142 0x1f0a09ec42d0a32 0xe2c01a414b908e)) (q (w 0x794303809e829b 0x139c3d9409f842a 0x44400f41558f82 0x58e18580348223) (w 0x15cc2c4822d13cd 0x6ec01384f0832b 0xc5c2ae40278386 0x2442db8807006a)))))) (q (q (q (q (q (w 0x6a616b801e8123 0xd20d8c28907cd 0x20c1344145828a 0xfa2041c237055a) (w 0x7a066c0cd08a6 0xa0c3e14135826a 0x1eda0e1c7830a72 0x17a40e140918122)) (q (w 0x73e11b88bc8387 0xd1a098c0bb0261 0xfcc3f941d588fa 0x1761da805c83af) (w 0x14a0f4c2b10875 0xfdc2df405389b6 0x79e27281e683e3 0x69a0b8c57102e1))) (q (q (w 0x146c01441a78596 0x7ce29b835a8053 0x1fa0fac9e90721 0x21ac090407f8ae2) (w 0x39e15d80e68243 0xd2087c2b9021d 0xbfc01a41f9860a 0x7f6298803483f7)) (q (w 0xd20ffc3130069 0xc1c01a42118622 0x8761848034842b 0xd2113c5a70069) (w 0x168401a42318b46 0x2be057801e806b 0x7a119c2e1003d 0xbbc00f423985d2)))) (q (q (q (w 0x916168801e8483 0x7a09cc139003d 0x40c00f41098212 0x41e083801e8207) (w 0x7a05ac0b5003d 0x4cc00f405780ae 0x5be0b7801e8267 0x3c200fc10d003d)) (q (w 0x3cc02c40f181e6 0x2f607980bc80b3 0x732086c0f30365 0x14a401a40f381e6) (w 0x75a0d9c5e10a82 0x116403f41cd8a2a 0x1fe1a886450cbe 0x224236844f0065))) (q (q (w 0x1fc31280f9073a 0x4242c48595085a 0x2f418d8103020e 0x3400381a1009a) (w 0x1efc20f89c90756 0x26dc511840f0f72 0x7bc0e18581046e 0x55401f828b01b6)) (q (w 0x15dc3d882290f66 0xef40d682210f82 0x44c06b81f4809b 0xd442ac83df08b2) (w 0x103c3dc87bf0756 0x1ecc20084d10b02 0x1a4432f86450f82 0x8a437586970c7a))))) (q (q (q (q (w 0x3400380bc80ff 0x3541b4400d883e 0x10041a8836d039a 0x196c2f6833709a2) (w 0x1ee205ec515106a 0x1f043de80bd0d26 0x2f637587b30042 0x5ec24b851f06ed)) (q (w 0x1e0c511857f031a 0x13206ac6eb04fe 0x298c0bd82ab00fe 0x35413f8783083e) (w 0x1f043e285170d26 0x6b405e86eb0042 0x9fc0068782809b 0x134031869301aa))) (q (q (w 0x6b405e86eb077a 0xd434a80b8801b 0x3446e872c806b 0x19ea006c37d017a) (w 0x1eca026c0b5015e 0x340f7403b8076 0x1ecc15f89d880c7 0x16042bf809909de)) (q (w 0x843de800d0d72 0x199203fc09b0f82 0x288c0d782650322 0x70c2fd8693046e) (w 0x1bac095803f0cba 0x136c037809900fe 0x8400686b90e5a 0x3401d87c10f7a)))) (q (q (q (w 0xe94044400d80c6 0x1ee41b686b88077 0x1da43e080a70d26 0x1ef447387b3001a) (w 0x1da2031c6eb11ba 0x18c396800d0516 0x1054048400d8dd6 0x8c2006c581001a)) (q (w 0x21c01a406382c6 0x1aac15580e4806b 0x122c12685550ed2 0x22d443583610926) (w 0x1f0c1ff851109ba 0x2482037c337001a 0x9741b18a3d033e 0xf2c16d809b0556))) (q (q (w 0x196c32b85cd0d2e 0x1ee434187690f06 0x153c2a885730ade 0x1a042bd8965130e) (w 0x13741ff833700de 0x144400687c30b56 0x140c456406f8f7a 0x1c9c140876480ff)) (q (w 0xa040db409992fe 0x2d430d86e6816b 0x2f60fc80b8816b 0x232a06ac16301e5) (w 0x193c2bd40d78242 0x1be414a87bc81cb 0x1b9c13e86fe81f3 0x259a081c1c30dd6)))))))) (q (q (q (q (q (q (w 0x85401941078362 0x8cc1944109843a 0xffc377411381d2 0x29bc39641219066) (w 0x1600289d082ab 0x1aca0bdc175157d 0xfe4398418d9166 0x29d41d886670e6e)) (q (w 0x1c02002c3f1000a 0xc9a0d0c7970506 0xa1c1f341b783f2 0x73411b85e8839b) (w 0x4462158110839b 0xa8c0fac1f704cd 0x99a0fbc1a902c6 0x5d432842218422))) (q (q (w 0x58c13441758306 0x3e618b80f88307 0x20ac18b84e10059 0x10443de40f981f2) (w 0x26dc013422981f2 0x16240fd8780804f 0xfdc0f881190792 0xb2c349880f0756)) (q (w 0x220c12b8801015e 0x8a44168973047a 0x3e43de86f90042 0x6c0138320815f) (w 0x2bc0ba865104ba 0x6e07c87bd1166 0x1a4c40780ed0df1 0x1a5c31e8229105a)))) (q (q (q (w 0x25cc400842f0b2a 0x162411982ab0042 0x3e43de82cd0f4a 0x422013c229105a) (w 0x9c00d8119043e 0x6e07c87bd09c2 0x8cc3d2858903e1 0x1a4c40782ab059a)) (q (w 0x25cc37c84e11002 0x1ef4114882d0042 0x9fc3c7402781f2 0x2be00d873b0df2) (w 0x198c01282650ca1 0x9c05789ed136e 0x16042bf841909fe 0x6e010801b0d26))) (q (q (w 0x20c07c81f90f79 0x2362012c0f90f7a 0x1ef40848027827e 0xa0439d40af81f2) (w 0x1e3c00d882b015e 0xdc1184025804a 0x464190832300ce 0x9607c87bd004a)) (q (w 0xc8419181eb09a5 0x1ef410a84d2815f 0x62c084411981f2 0x9405781190652) (w 0x63a012c0f90f7a 0x93c099813903b6 0x20e0fc80828233 0x4ce00d82971055))))) (q (q (q (q (w 0x1a9c11385ab08cd 0x19e4227882912e6 0x66c26981b7040a 0xab4099873b039e) (w 0xaac00d882b03f2 0xb343d2858902be 0x1e3c07c87bd004a 0x6c141882a804b)) (q (w 0x113c05c401b804a 0x6e00d86f8804b 0x1ef400d84111059 0x5143c7401b81f2) (w 0x9d437c413384ee 0x2c209cc01b0eea 0x11aa0bac33b072e 0x42405c418f810e))) (q (q (w 0x1ef414386f8836f 0x5d600d877502ea 0x1dd208cc0e10231 0xc8a099c01b0266) (w 0x76e07481fb048a 0x19e209cc1390f1d 0x960fc8327004a 0x6440b841eb81d2)) (q (w 0x58c0c18267017e 0xa2c37c4171847e 0x81639d801b0eea 0x6c0f58a9f0df1) (w 0x6da10fc2050272 0x112c05e41b780be 0x212422380bc8453 0x1be4407840106a2)))) (q (q (q (w 0x10bc055802d0452 0x239c40087df0d72 0x5d4416857309c2 0x81410f801b0eea) (w 0x4cc3de401b8272 0x6e00d882b01f2 0x90c05e844b01a1 0x134c0cd88bb04ce)) (q (w 0xb601281f9026e 0x1a0445a886b0d69 0x4ce00687c281f3 0x2a9209cc2410b3d) (w 0xa141f381758042 0x152102c3630266 0x226c00985870686 0xcdc15f83a1041a))) (q (q (w 0x19bc19a8053085a 0x103c08086ef072a 0x16bc26d86f30832 0x1bf437684e10b02) (w 0x6c0b282c3154a 0x4cc10282070522 0xd8c09982910116 0x6453880da8027)) (q (w 0x4c39681430e82 0x16ac28880d68027 0x24a2029c3f50ada 0x146c19b83af0aaa) (w 0x58c0fa82a880ab 0x50e1b181328203 0x152029c42f00a5 0x11220fac3ab07e6)))))) (q (q (q (q (q (w 0x24640f683a30c3e 0x7641c9850d0256 0x1a5c30186570412 0x19bc49381690d3a) (w 0x10bc0b085af071a 0x136c160820702ca 0x5d437241618a2a 0x54045828502c2)) (q (w 0x6c04880150dfa 0x2a92009c1430026 0x4e0a1801309c2 0x1cb400c8a7306bd) (w 0x3ac3a041438026 0x1e6a009c0130286 0x24e02682470126 0x4cc075c36f0ed1))) (q (q (w 0x78403f87b28287 0x15c023863d0cae 0x2a4c10982530d2e 0x27240da80930422) (w 0x65c4b6826704d6 0x26c02681030476 0x50c0be816f04ba 0x4cc00680130036)) (q (w 0x16ac4b2404d8122 0x15444a1858e80ff 0x28c20180d70a9a 0x16ac26b8511085e) (w 0x50c09986eb0127 0x1f0400d8091009a 0x35e0cd8220809b 0x288c06080b30cf5)))) (q (q (q (w 0xdd412941618262 0x19ec109839902f6 0x53420380cd08ea 0x288c06481610166) (w 0x50c0be81030262 0x1360068013009a 0x1343e2820101d5 0x984284404d8266)) (q (w 0x155c02a40b383ae 0x15621782cb034e 0x40a029c4d700a5 0x864151400d801a) (w 0x53c18d816300c6 0x1fc340886b113e 0x16ac00d87b9091e 0x33611b87c50266))) (q (q (w 0x67c0e782110449 0x28f43cd806d09e6 0x112c2068a9703ee 0xa3c3b48237019a) (w 0x6c2d5806f0f66 0x100c006804d0026 0x1be3e286eb0266 0x1f02066c1ff132d)) (q (w 0x3aa037c09100de 0x1bc4ed80eb8272 0x2af4135406f8266 0x124c08e8653087a) (w 0x1ecc01184dd003e 0x55c3dc8413026a 0x64c1e980d70666 0x32411b83d71446))))) (q (q (q (w 0x146c1478769007a 0x4cc009801b0f8a 0x25400686eb009a 0x25409980eb00de) (w 0x4740c1401f80de 0x24c3e040238202 0x4cc201800b0ed2 0xd143e2406f8dd6)) (q (w 0x13400f809100de 0x8c079406f8036 0x7143b4823706f2 0x1bc00f800d009a) (w 0x3cc0b18aa68047 0x4c411b83790cf6 0x8c22581890286 0x7c006804d0026))) (w 0x13403781c100de 0x1b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76171514163677233965932569),(1,138552693661808),(2,4624916812542285873918532410613800),(4,103915996905512),(5,37782658501623551048917021),(6,15302393920),(7,10872832132),(8,136351723749416),(9,15302394024),(10,5704785945),(11,129659803073003585993244677),(12,136901345738792),(13,1867876),(14,100613435088920),(16,16711589932),(18,106115154387104),(19,106115489931409),(20,20771297054831599083014455196343631901),(21,14228562004),(22,12953510057),(23,500916914047733688568053822463071360368656),(24,7261909810680061145035885890830374),(25,11678236816),(26,103),(27,131403519107230),(28,2072600),(29,7416383839136319111304),(30,117110136283164),(32,8560320680630114459781),(33,917544),(34,869298640253304876),(36,56494238589367620699950238495420882950),(37,8560190063046580011140),(41,448172077617791644801973264413),(42,309516445619293715474004942877),(43,79724055724060),(44,77524428496925),(46,1026941675615199379),(47,999917878022512785),(48,4739082598037157136290821113590499427693494276),(49,15973441719),(50,869298094726357036),(51,97318054649901),(52,116561654906945),(53,136897586765883),(54,316950433453496299666459287597),(56,12550824068),(58,190),(61,1031441424938508390),(63,113643639274791253907800151),(65,106115490046133),(66,122060556402833),(67,223),(69,1015832),(70,130869245464505973024653331),(71,41875732717109506776588149125152047133),(72,14228652116),(74,14832803868),(76,100067639099513),(78,124824727087445609443172371),(79,3914970575181272789438627425878060),(80,954862078995406869),(82,309521885785477477703784570905),(84,2535603289261842370909833189892121),(87,106115624304684),(88,16980123692),(89,32644797613785568709779511),(90,12215189625),(91,7464550724837109141155108247576621),(92,1818814),(94,14899749047),(96,963870937719316643),(97,37782658488106155097038873),(98,124259109626037),(100,959382731389051049),(101,7416415369282788139110),(102,118209782366367),(103,990909028224999575),(104,117658348609682),(105,117659959279767),(106,76169411045737387432189981),(107,100617260753065),(108,122060287901856),(109,12080578612),(110,9298203974168252039213),(112,106115556016156),(113,1022575349041095358548436992021),(114,2596457950851595120723841470103612),(115,571695147480755868290649956702293539815430),(116,12953329692),(118,12544348967910376710169),(119,309521584181328967794074017837),(120,837756402512576541),(121,9298023808194400591901),(124,933445479859558843726065836077),(126,114852565094399283596582957),(127,3166831053069703132748883200831401373210902534),(129,16644571318),(130,16711491696),(131,864791196093849653),(132,12953575568),(133,12885434421),(134,9298010295745848385565),(135,3501383071578177821898116451357111458084290566),(136,6936696429028427145244),(137,106115020226588),(138,534855084593257325020419735700),(139,68310876614821645363994726),(140,106115153362972),(141,12886393012),(144,954873080286224469),(145,7896026185206296133657),(146,999920076978389136),(147,703177749821822150881258446868),(149,107598567364772951415431209),(150,886420382720331309042683936869),(151,96718788228421267281387537),(154,11678261276),(155,12953329823),(157,378334258026217496),(158,114852565098902884566278204),(159,12953329809),(160,20771378184468201260301011912183021588),(162,1581239),(163,309517654655852341339250524189),(164,15237474508084322050083),(165,1116998272784728119),(166,14430150854),(168,100063678832664),(169,1384560),(170,105564391079989),(172,2596457950851595089189845837652009),(173,106115422937269),(175,106115557138476),(177,12819325111),(183,103915995889692),(184,1022594996483767852950291669065),(185,6235747184072773926956),(188,815242252061605928),(190,99517145063468),(191,8449514115399230496870),(192,1139536611148349484),(195,1031448572972048517),(197,106114751537196),(198,959370086871015573),(199,14765719712),(202,1860055370077528117),(204,92919941062758),(206,96218610196582),(207,100616656707686),(208,138550679928953),(209,100616522457190),(210,100617059360870),(212,103916399665180),(213,819750800901554279),(216,12080586817),(217,128456559264945958812450896),(218,100617260679327),(219,122060287844545),(220,14430150806),(222,136347495350312),(223,7932969247040450445456),(225,12886392857),(230,12013019161),(231,855784546662424678),(232,869294787264938012),(233,102266259726381),(234,1031434827734229094),(235,32644797613785568709779478),(237,12953542684),(240,8707709976288884260908),(241,16644489269),(242,106114751733804),(243,316950433453541324115914629161),(244,37783101291044111588532283),(245,106115154386972),(247,16711983206),(248,309521886043731894736724926489),(249,59155027310614887743848137278914052177),(250,2535558722513401700129436372271149),(251,6899906541816929165340),(252,12953575607),(253,12953575611),(254,16040452198),(257,16644374581),(265,97318121750572),(266,12953575599),(267,16644489396),(269,105561236963383),(270,12953575583),(273,9150562459341049962641),(275,15973728446),(276,14429986999),(277,534850549498007648352139116568),(280,1949886),(281,106115557138460),(284,139101174472732),(293,13423403111),(306,1026913085091373101),(310,103366241050668),(311,855784546461073431),(312,1116998272919437432),(317,869299193835233324),(338,7896062250843532353714),(339,16980074677),(342,104465887043750),(346,11363460090922572947476),(351,279804977465557526442846486548),(359,106115557187628),(365,14020102025499026227260),(391,1031424932129874068),(399,139101174472748),(405,37782916774040687840886804),(406,70124818742059450730348568),(407,32039744327097051387052036),(420,8560320698775009304709),(428,98961751285812),(433,12886278265),(439,12885893173),(441,1031434278112927846),(445,15495773987504701005869),(446,2040009),(447,7969898772232433442952),(449,2596457946921479298736984867184665),(458,117661971955777),(461,217710416461890),(465,1513254010118275088),(466,14027399313),(481,1765436344710070278),(486,7221379655909810011544118534676500),(490,16913375277),(493,216061149020226),(494,12617996332616766644249),(496,3345258794391108064207753862736873961671491588),(499,12080128052),(515,14564384981),(518,14564384969),(519,16711885015),(520,16980123829),(521,14564368585),(522,16711885013),(524,16711885001),(525,34155954888288459867660308),(537,1810645),(538,2072797),(539,1032480683002389265716452073501),(543,16980353237),(546,9150580424255361155100),(549,1827031),(564,999920078052524192),(565,122060556402848),(566,122060556337312),(574,15369789542),(583,117660026478755),(607,1071982616738316390),(617,12953436321),(624,2040021),(628,136904835899494),(630,128108473950310),(631,136904835670118),(633,128106594902118),(635,16712007893),(644,32644797613785568709779494),(655,15168086163),(661,114852675792884723244965917),(663,139103120826522),(671,819747494782476313),(697,974901),(713,316949828990609012000148881444),(732,14499438098204019703812),(733,14647012050793696116740),(737,136347495358505),(738,14056995511447354933336),(741,100066832850969),(742,3514709),(744,136351522816025),(747,119988322832710093093519364),(749,15532708014095745040434),(750,15237560108916392214578),(752,3481969),(757,3547421),(759,100067639099417),(765,3547433),(768,2596457951153457424542452978843660),(769,3547437),(774,3547445),(776,3449143),(777,3383611),(778,3416379),(780,136351657132057),(782,3547457),(784,309521885859327508242703425577),(785,3252551),(789,1062975417483559014),(798,3449173),(802,3383639),(811,3449189),(815,3383655),(828,106114751733918),(830,1032479775680835256241600561188),(838,89070240825368),(841,2040023),(852,309521886523486867637536489532),(855,1031442525658071142),(856,1031441426146426982),(857,117110136389781),(860,16711491686),(866,810740300023922713),(867,12618117933655130808342),(875,1135009372893569078),(876,8560320691077555454115),(919,107599010140683813456879657),(980,139102516682933),(981,12483231802),(1050,13134568225872584286281),(1058,1121524407165583400),(1063,100616656674966),(1068,864796144299327633),(1075,959366236768223379),(1077,3416445),(1078,99517815881782),(1080,279805582444985181619504783385),(1081,117661166936153),(1082,15168348338),(1087,139102986444987),(1089,117110606307475),(1092,16980287676),(1102,93091900251240875354857492),(1103,14020102025498623172653),(1104,125908175700070),(1123,14056905430107817787460),(1126,139103523274797),(1139,16711753897),(1142,1135043460841013357),(1151,1026913082406707240),(1162,12544240881519320178708),(1163,9150400305012298367096),(1166,136352328237224),(1182,2596457948433374528592112544874544),(1196,14020102025498287677499),(1198,109961968525449),(1218,117659958976631),(1221,1026913077574279192),(1228,117655865073749),(1240,959366237305085976),(1252,963870937517965461),(1257,12581165904211053658148),(1261,16980353052),(1270,103366375415956),(1272,2596457951153642117196160751337520),(1277,98967321780248),(1284,999920077649633427),(1290,100063678636056),(1294,12482723893),(1295,1116992225403764856),(1297,100617461989524),(1305,13134644787066249257001),(1306,1116998272919339128),(1307,2596457951153310035264936822022185),(1339,113643749955258445145481289),(1340,963870387895713817),(1342,7084410014100092207265),(1348,815244452360765464),(1352,954863188640956441),(1353,968374536876777616),(1355,999917878961954963),(1363,104465886945443),(1365,316950433490434824910536146980),(1380,294039359974751091526189386406822727663676),(1385,9150544426797242687608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xe0c217855101c9 0x39200fc2cb0806 0x46a011c4d70a22 0x13600a86ff0042) (w 0x244026801502a1 0x194c0b887aa809b 0xcdc1f9883503d2 0x239c03486b909b2)) (q (w 0x6b400886fd0a22 0x1b1a037c0150116 0x14a4223812d04de 0x58c11f80630172) (w 0x197c43589590dd2 0x144433f86810c8a 0x15b400a84d700fe 0x1bc0a985ad07ea))) (q (q (w 0x540458395009a 0x1a4c37f404d8122 0x40a031c091002a 0x24e031807f8aee) (w 0xccc256834f06fd 0x6ec239848b0322 0x11c065865f0cae 0xfc409086910d2e)) (q (w 0xb1421780230b2e 0x7428884d70b5a 0x782011c0150116 0x8c0b780570a46) (w 0x33406b82130066 0x24c0d8817d046e 0x6c009804d00c6 0x4c0a9800d0122)))) (q (q (q (w 0xcdc07c8a768047 0xba026c5ad09ba 0x12b418c812f0252 0x7cc113834f05ee) (w 0x122c05b833d0a52 0x197c30e86570bc2 0x1a4434e86970d32 0x16bc263852b127a)) (q (w 0x11cc161851b041e 0xb6a017c42f0036 0xcdc026854f118e 0x16b4161851b09ba) (w 0x75c13086e6809b 0x103c1ca806f0a12 0x1ae4473858100d2 0x54045851b0dfe))) (q (q (w 0x58c0d482a480af 0x1aa402985890dd2 0x54c11b856d1332 0xb0c372839500fe) (w 0x22c009810b00ae 0x6c0488023002a 0x175c31b4063801a 0xefc1d1815d0bb6)) (q (w 0x1a5c555833d067e 0x162403681e9127a 0x11a4374842b01fa 0x1a94376813503ee) (w 0x1342d682c30a36 0x8dc00a801d0116 0xbc10784730992 0xe94065804702a6))))) (q (q (q (q (w 0x334544803300e6 0x7411b8a9701ae 0x18c225840d00fe 0x1b9402b804d00d2) (w 0x6c011810b0116 0x3404880150026 0x24400a80388047 0x40a011c023001a)) (q (w 0xbe011825f09c2 0x6b401784e10379 0x362019c0230026 0x5cc023895d0102) (w 0x6d422584071526 0x1acc0cb884f0182 0x5f411b8a2301ae 0xca026c2890dca))) (q (q (w 0x171202bc00d0512 0x4ec51180fd000a 0x16b41de81ad007a 0x1bbc26e86e5003a) (w 0x55c51140058036 0x21cc35986a90b26 0x73a031c5ad091e 0x8ac125825501aa)) (q (w 0xef41ec814d080e 0x18c0a94069846e 0x1bbc26e800500d2 0x134161851b003a) (w 0x3400d80230066 0x4c02b86e50e02 0xf4a002c02f0dce 0x27b201ec095007a)))) (q (q (q (w 0x13245644063831a 0x73c55384710d66 0x18c07981630ad2 0x3240028413007a) (w 0xb0c02b86e5046e 0xbc373804d0a36 0x4c00d87010b5a 0xa540198023001a)) (q (w 0xe2002c00d0066 0x340198005052a 0x361398740800b 0x36c009c2730dc1) (w 0xbe01086fe8047 0xbc01181190dcd 0x10340db4033800a 0x97c2f78032807b))) (q (q (w 0x15e13f8740809b 0x13602680210066 0x13406d81190a7d 0x1e52019c0050066) (w 0x13401980210106 0x1d0a019c00501c2 0x9d4011404d84e6 0x26c088402381b6)) (q (w 0x1bd437782bf03ea 0x136c0b282bb04fe 0x18c13f808a80c7 0x1eac084841900f2) (w 0x44c0ed83230b02 0x3a400c86930006 0x1d02031c02b0466 0x6c01180630b86)))))) (q (q (q (q (q (w 0x122031c033000a 0xf141f085dd00b6 0x4f42ca80ad0782 0x180c2e68697113a) (w 0x196c32b81950c1a 0xcdc09586530cba 0x146c163816b0ae6 0x1bbc2c4822d0416)) (q (w 0x1400d81db0f56 0x194c07186208093 0x1cbc20d822d0b12 0x76c27787ab08e6) (w 0x1b8402484190b06 0x1bf404582c70de6 0x15cc01980050036 0xa2c06d404981b6))) (q (q (w 0x2112034c04900b7 0x10643d585830836 0x29c061873103b6 0x1a43a187350086) (w 0xcc002801b0092 0xce06d820301b6 0x924119808303a1 0xce00280630066)) (q (w 0x3a404a8415031d 0x36c10180050066 0x1d042e187948087 0x8cc04184e10093) (w 0xce00280330086 0x59c26d8511028d 0x1bcc031c6fd0087 0x262a034c0db0516)))) (q (q (q (w 0x1eac2c4832b03e2 0x8a40578737059e 0x23fc21780ab03f2 0x8c03487350e52) (w 0x36c002801b0592 0x24541be87e68047 0x11415a860b0b9a 0x7e411480af102e)) (q (w 0x59c055804d0f2e 0x6c01187431012 0x8e06d8033000a 0x1e22009c2750025) (w 0x18c3704045828a 0x4c00d8005008a 0x1cda022c03301b6 0x1ca4005822907ee))) (q (q (w 0x4c022828b0e6a 0x36c01980050036 0x5143cb400b8046 0x2c002804d0027) (w 0x15544e9400b81b6 0x1bbc3ed80a501da 0x4045402380aa 0x136c1f884190046)) (q (w 0x5942c0857f0a2a 0xac00c86930006 0xcc00d800b0042 0x36c02188388003) (w 0x192001c7410036 0xf43f2400b82be 0x20e440a844b079a 0x165434b863d0cae))))) (q (q (q (q (w 0x201c051842f03e2 0x23b400cc589057a 0x1400d800b0f56 0x20fc40380030dfe) (w 0xf72005c0330002 0x112c33e88150c8e 0x20e405c84db088e 0x10bc00c87ab03f6)) (q (w 0xb2c28d8165100e 0x103402f81be8033 0x188440a81a50896 0xab43d58589014a) (w 0x1e540fc823702b6 0xb2c0a087e50032 0x28c00581650a36 0x201c21780030dfe))) (q (q (w 0x6c0008741107e 0x11aa000c033000a 0xe22581b9019e 0x1bfc005c4e10001) (w 0x8e00580570033 0xe20384330005 0x174401ec15f0105 0x6401180050f2a)) (q (w 0x174400c40238016 0x101c08a40438016 0x11403380d0808b 0x134c511832704ca) (w 0xab40d181a515a6 0x8dc00281f904d2 0x15441978030808b 0x188c2dd8235011a)))) (q (q (q (w 0x14407d80f7007e 0xdec0ef81af0736 0xc62fd86030416 0x77411a80510b75) (w 0x1a841ed81cb0052 0x180c01885b30d46 0x195c218865f0292 0x188451b86530cba)) (q (w 0x1142398a33099a 0x1eac0c880bf0b12 0x8dc0ad82ad04d2 0x15c3ca81f90086) (w 0x59428d82cb0032 0x1f44369883f0046 0xcc000800b0e82 0x600283170036))) (q (q (w 0x4005c2810dc1 0x8e0e5810e8033 0x14373803d13f5 0x2662014c0190002) (w 0xd9411380610896 0x6bc2948051009e 0x17d44f886010d32 0x5642c4889f03ce)) (q (w 0xaac3748191086e 0x20c0ad82ad0466 0xa342d5820b0dca 0x7e40b284df0a36) (w 0x1b8437386fd003a 0x6400080050036 0x1400c80130052 0x4c14b80008027))))))) (q (q (q (q (q (q (w 0x7614187288033 0x1ca436280090105 0x400280190506 0x131c05440018026) (w 0x1ae4089802b0fb6 0x29e408284e111ce 0x30c3c24009902a 0x29411980db04ea)) (q (w 0x4c0158a908027 0x162009c4e111ce 0x6ec27981ab000e 0x2cc35c40078112) (w 0x1bd437986ef0dce 0x239c082851109c2 0x7c407040198d26 0x138453c8a910026))) (q (q (w 0xa634981050a22 0xa401080130011 0x9c2c4806b0032 0x87408487ab0cf2) (w 0x2f405c869303f6 0x6c04386ff0013 0x1862009c0050002 0x37c00b40198226)) (q (w 0xcf42dc83cf02da 0x3fc08783c301ea 0x49c0e481cb038e 0x2742f5829b053a) (w 0x1a4434e869b0c26 0x10bc07385950c7a 0x146c11785890146 0x5c0018806802f)))) (q (q (q (w 0xaac00c861902be 0x6f436987d1004e 0x1eac0d680090022 0x10c4011400380e6) (w 0x184430a80e70536 0x6ea00bc5890c1e 0x11b4040805d122e 0x5c13181910866)) (q (w 0x18640af80a5100e 0x15d401382ab0032 0x4c0018815018e 0x1cc09f8589045e) (w 0x87408487ab0cf2 0x1b4c3e882f703f6 0x21c0048011037a 0x40d6801b000a))) (q (q (w 0x4dc01b400380ea 0x2b4a004c3230642 0x15dc10b40118332 0x1bd2009c6790226) (w 0x3bc377401780a6 0x1c196401990e6 0x2a241ae83a5008e 0x34c37488670032)) (q (w 0x4fc33c80170056 0xa0c36b4007930a 0x1aa41418122802f 0xaac4c28007002e) (w 0xa003c027021a 0x410e81f90026 0x57c10b4013800a 0x1a6200bc577004e))))) (q (q (q (q (w 0x10ac1ce85970366 0x200cc08501b2 0x4240fc8003002e 0x28743b34017800a) (w 0x11ac111846c8043 0x1c078842300ba 0x9c086813f0aee 0x15437740078036)) (q (w 0x1034203802b003e 0x434003801907e2 0x42d584d7004e 0x8740fc81fb0006) (w 0x14084813f042a 0xb2c00d851b010e 0x40a98013002e 0x44c06d400380ea))) (q (q (w 0x19e4380808f04ea 0x6b40fc821d0f2e 0x239c3f384e11012 0x1c02003c83f0d26) (w 0xc8c11980db04ea 0x6b43cb808f01d2 0x239c3f384e11012 0x1e003883f0d26)) (q (w 0x7ac35c88710e01 0x1a4c3f38817000e 0x41427088e71012 0x400181a1107e) (w 0x4016801b000a 0x16c3a04001800a 0x62c46680008007 0x14084813f0652)))) (q (q (q (w 0x260048230800f 0xe2003c005000e 0x140fc80010b96 0x400382e301b6) (w 0xb8c0fc8099000a 0x1d40008005000e 0x9c0848008800f 0x4e01c80008013)) (q (w 0x36c20d86b90c31 0xb4c010831f02a6 0x2417182390142 0x5c2bb8618802f) (w 0x4c00d800905c6 0x140008007004a 0xb8c2708618802f 0x4c00380250012))) (q (q (w 0x60028001002e 0x24000831d00e9 0x167a000c005000e 0x27a002c58d088a) (w 0x7ec084807700fa 0x7940af827b0652 0xa5c50a400782fa 0x2ec141886c8013)) (q (w 0x9b412a825d1362 0x4e0af888302f2 0x4276818501b9 0x4e30c8013003a) (w 0x1ac412c80110095 0x13b41a48185143e 0x11f400980db0e82 0x2600480118002)))))) (q (q (q (q (q (w 0x44004827f0f29 0x37400040098386 0x4e00486e48023 0x26c4346823d04b1) (w 0xd240c2804b0332 0x1ac4000847d09da 0x1bfc0058001030a 0x2600980090dce)) (q (w 0x2e000817f06e5 0x1da2009c1450011 0x4e06d80130362 0x200bc1850001) (w 0xd24000401982ee 0x7636c80008037 0x200fc0410001 0x13a40004021861e))) (q (q (w 0x9635780008047 0x2013c47d0001 0x12fc00040298c56 0xb627680008057) (w 0x2018c1870001 0x75400040339142 0xf60f78000806f 0x201fc3730001)) (q (w 0x1ec00040418302 0x4c01380c48003 0x1f0a004c03d0012 0x3c2009c6ff050e) (w 0x78c0044043812e 0x86c3c140458b1a 0x13602281a08097 0x25c3b480f10471)))) (q (q (q (w 0x14bc0e682a1023e 0x222404388750172 0x1ea414a804a809f 0x10a028c027009e) (w 0x10e05c852f023e 0x21fc11c808710ea 0x222402882870096 0x9c026843f0072)) (q (w 0x1363d4883e8097 0x1f0c0e683b30065 0x12c37f80db009a 0x8e4002404d808a) (w 0x21c0388042800b 0xb400d83b30066 0x92400980050006 0x12c41f86ff009a))) (q (q (w 0xe02283bd004e 0x80a000c00102a9 0x241b780030016 0xc0a28012800b) (w 0x13a002c009000a 0x1401c8027018a 0x51400040098006 0x1401c8009050e)) (q (w 0x8c27b40018006 0x67401540018002 0x1600b80288007 0x1da2001c1fd0005) (w 0x1da2004c10707ce 0x44003400b86b2 0x40c003c02d002e 0x167a008c0b5042e))))) (q (q (q (q (w 0x72009c9db0472 0x11c01d40198032 0xca00dc03100b2 0x7c00783bb1412) (w 0x6c00c8435010e 0x1d410e81090cf2 0x9c016800309a6 0x4e00980b10002)) (q (w 0x2600480110132 0x5c013823b022d 0x216453e8124802f 0xdc21a80870172) (w 0x74c00b851f001e 0x9c0208003054e 0x247400880090822 0xe00880090822))) (q (q (w 0xc10b80070091 0x260018271000f 0xbc1ea80051469 0x1c3e180150012) (w 0x160018001100e 0x36c3ca80130019 0x1e540a580050006 0x5437f40078006)) (q (w 0x1c20880098f86 0x40018807000a 0x2a002c1450007 0x4002809106de) (w 0x8401289c8800f 0x2e11b819f007e 0x1c005814506c5 0x1400440038006)))) (q (w 0xf40008003100e 0x6a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h48 h58 h63 h76 h109 h120 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),Z2238,Z3531⟩,⟨(R u71 Z367 71),(R u28 Z1403 28),(R u121 Z2529 121),Z3859⟩,⟨Z681,Z1584,Z2722,(R Z3958 u76 76)⟩,⟨Z903,Z1867,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4034⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4150 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1230 u120 120),(R u109 (R u101 Z2304 101) 109),Z3635⟩,⟨Z452,Z1474,(R Z2589 u122 122),Z3888⟩,⟨(R u71 Z748 71),(R (R Z1654 u92 92) u128 128),Z2797,Z3978⟩,⟨Z954,Z2030,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4057⟩⟩,⟨⟨⟨Z179,(R Z4166 u63 63),Z179,Z179⟩,(R u121 Z1276 121),Z2368,Z3713⟩,⟨Z496,Z1514,(R Z2644 u123 123),Z3922⟩,⟨(R Z806 u76 76),Z1734,Z2880,Z3996⟩,⟨(R Z1021 u92 92),Z2124,Z3328,(R Z4075 u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R u28 Z1349 28),Z2470,Z3786⟩,⟨(R u28 Z565 28),Z1538,Z2663,(R Z3940 u76 76)⟩,⟨Z875,Z1829,(R (R u57 Z2929 57) u58 58),Z4015⟩,⟨Z1103,Z2195,Z3410,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1194,Z2251,Z3568⟩,⟨Z386,(R u28 Z1407 28),Z2560,Z3863⟩,⟨Z697,Z1589,Z2757,Z3962⟩,⟨Z907,(R u37 Z1873 37),(R u57 Z3112 57),Z4041⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4154 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1234 u120 120),(R (R u109 Z2325 109) u125 125),Z3656⟩,⟨Z458,(R Z1499 u125 125),Z2615,Z3898⟩,⟨Z761,(R (R Z1658 u92 92) u128 128),Z2806,Z3982⟩,⟨Z966,Z2064,(R (R Z3263 u123 123) u125 125),(R Z4061 u120 120)⟩⟩,⟨⟨(R Z188 u76 76),Z1288,(R (R (R Z2406 u45 45) u48 48) u63 63),Z3721⟩,⟨Z531,Z1519,Z2649,(R Z3926 u48 48)⟩,⟨Z833,Z1758,Z2884,Z4000⟩,⟨Z1028,(R Z2140 u58 58),Z3335,Z4085⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1390 u92 92) u123 123),Z2483,Z3818⟩,⟨Z605,Z1542,Z2675,(R Z3944 u76 76)⟩,⟨Z880,Z1842,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4019⟩,⟨Z1126,(R Z2219 u123 123),Z3454,(R Z4113 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4142,Z35,Z35⟩,Z1200,Z2257,Z3575⟩,⟨(R u65 Z422 65),(R u28 Z1411 28),(R Z2566 u58 58),Z3873⟩,⟨Z704,Z1597,Z2764,Z3968⟩,⟨Z917,(R u37 Z1910 37),(R Z3180 u58 58),Z4045⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4158 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1251 57),Z2349,Z3665⟩,⟨Z473,Z1504,Z2621,Z3904⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),Z2850,Z3987⟩,⟨Z997,(R u121 Z2093 121),Z3282,Z4065⟩⟩,⟨⟨Z264,Z1322,Z2414,Z3763⟩,⟨(R Z541 u76 76),Z1529,Z2653,(R Z3932 u120 120)⟩,⟨(R u65 Z847 65),Z1773,(R u57 Z2921 57),Z4006⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2164 u122 122),Z3372,Z4097⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R u28 Z1395 28),Z2488,Z3828⟩,⟨(R Z646 u69 69),Z1546,Z2682,(R Z3949 u76 76)⟩,⟨Z887,Z1849,(R u57 Z3013 57),Z4026⟩,⟨(R u71 Z1161 71),Z2223,Z3488,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4146 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1219,Z2266,Z3613⟩,⟨Z436,Z1447,Z2577,Z3877⟩,⟨(R u71 Z739 71),Z1630,Z2770,Z3974⟩,⟨Z947,(R u37 (R u7 Z1973 7) 37),Z3204,(R Z4049 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4162 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1268 121),(R u109 Z2361 109),Z3707⟩,⟨Z485,Z1508,Z2633,Z3913⟩,⟨Z798,Z1727,Z2867,(R Z3992 u48 48)⟩,⟨Z1009,(R u121 Z2106 121),Z3319,Z4071⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z1338 u92 92) u122 122),Z2462,Z3780⟩,⟨(R u28 Z552 28),Z1533,Z2659,Z3936⟩,⟨Z865,(R (R Z1814 u97 97) u103 103),(R u57 Z2925 57),Z4011⟩,⟨Z1098,Z2170,Z3384,Z4105⟩⟩,⟨⟨(R u71 Z363 71),(R u28 Z1399 28),(R u57 Z2499 57),Z3837⟩,⟨Z667,Z1580,Z2689,(R Z3954 u76 76)⟩,⟨Z895,Z1859,(R u28 Z3061 28),(R Z4030 u120 120)⟩,⟨(R u71 Z1169 71),Z2231,Z3514,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4135,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1177,Z2239,Z3534⟩,⟨(R u71 Z368 71),(R u28 Z1404 28),(R (R Z2537 u97 97) u117 117),Z3860⟩,⟨Z690,Z1585,Z2753,(R (R Z3959 u63 63) u76 76)⟩,⟨Z904,Z1868,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4035⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1231 u120 120),(R u109 (R u101 Z2311 101) 109),Z3645⟩,⟨Z453,(R Z1495 u125 125),(R Z2591 u122 122),Z3889⟩,⟨(R u71 Z749 71),(R (R Z1655 u92 92) u128 128),(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z3979 u63 63)⟩,⟨Z958,(R Z2033 u48 48),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4058 u48 48)⟩⟩,⟨⟨⟨Z180,(R Z4167 u63 63),Z180,Z180⟩,(R u121 Z1277 121),Z2371,Z3715⟩,⟨Z497,Z1515,(R Z2646 u123 123),Z3923⟩,⟨(R Z809 u76 76),Z1752,Z2881,Z3997⟩,⟨(R Z1022 u92 92),Z2128,Z3330,Z4076⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1367,Z2474,Z3787⟩,⟨Z568,Z1539,Z2664,(R Z3941 u76 76)⟩,⟨Z876,Z1830,(R u121 Z2942 121),(R Z4016 u63 63)⟩,⟨Z1111,Z2203,Z3432,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4139 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1195,Z2252,Z3569⟩,⟨Z387,(R u28 Z1408 28),(R Z2562 u58 58),Z3864⟩,⟨Z699,Z1592,Z2758,Z3963⟩,⟨Z908,(R u37 Z1880 37),(R u57 Z3123 57),Z4042⟩⟩,⟨⟨⟨Z88,Z4155,Z88,Z88⟩,Z1235,Z2329,Z3658⟩,⟨Z459,Z1500,Z2616,Z3899⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),Z2807,Z3983⟩,⟨Z969,(R u57 Z2067 57),Z3275,Z4062⟩⟩,⟨⟨(R Z189 u76 76),(R u28 Z1300 28),(R u109 Z2409 109),Z3722⟩,⟨Z535,Z1520,Z2650,Z3927⟩,⟨(R u65 Z840 65),(R (R Z1760 u97 97) u102 102),Z2885,Z4001⟩,⟨Z1032,(R Z2141 u58 58),Z3336,Z4087⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1391 u92 92) u123 123),(R Z2484 u128 128),Z3820⟩,⟨Z626,Z1543,Z2676,(R Z3945 u76 76)⟩,⟨Z882,Z1843,(R u57 Z3001 57),Z4022⟩,⟨Z1128,(R Z2220 u123 123),Z3458,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4143 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1209,Z2260,Z3589⟩,⟨(R u65 Z424 65),(R u28 Z1412 28),(R Z2567 u58 58),Z3874⟩,⟨(R u7 Z723 7),Z1598,Z2765,Z3971⟩,⟨Z921,(R u37 Z1912 37),(R Z3181 u58 58),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4159,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1253 57),(R u109 Z2356 109),Z3670⟩,⟨Z476,Z1505,Z2624,Z3906⟩,⟨Z787,Z1712,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3988⟩,⟨Z1000,(R u121 (R u109 Z2096 109) 121),(R (R Z3289 u48 48) u63 63),Z4067⟩⟩,⟨⟨Z267,Z1331,Z2415,Z3775⟩,⟨(R Z544 u76 76),Z1530,Z2654,Z3933⟩,⟨(R u65 Z849 65),Z1787,(R u57 Z2922 57),Z4008⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z2166 u122 122),Z3373,Z4099⟩⟩,⟨⟨Z334,(R u28 Z1396 28),(R u57 Z2490 57),Z3829⟩,⟨Z652,Z1550,Z2683,(R Z3951 u76 76)⟩,⟨Z891,Z1852,(R u57 Z3014 57),(R Z4027 u48 48)⟩,⟨(R u71 Z1163 71),Z2225,Z3508,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4147 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1220,(R Z2271 u76 76),Z3615⟩,⟨Z440,Z1469,Z2579,Z3878⟩,⟨(R u71 Z740 71),Z1634,Z2771,Z3975⟩,⟨Z948,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4050⟩⟩,⟨⟨⟨Z141,(R Z4163 u120 120),Z141,Z141⟩,(R u121 Z1270 121),(R u109 Z2362 109),Z3708⟩,⟨Z486,Z1509,Z2636,Z3916⟩,⟨Z799,Z1728,Z2873,Z3993⟩,⟨(R Z1017 u92 92),(R u121 (R u109 Z2109 109) 121),Z3321,(R Z4072 u48 48)⟩⟩,⟨⟨(R u7 Z303 7),(R Z1339 u122 122),Z2465,Z3782⟩,⟨(R u28 Z558 28),Z1534,Z2660,(R Z3937 u63 63)⟩,⟨Z868,(R (R Z1817 u97 97) u103 103),(R u57 Z2926 57),Z4012⟩,⟨Z1100,Z2191,Z3385,Z4106⟩⟩,⟨⟨(R u71 Z364 71),(R u28 Z1400 28),(R u57 Z2503 57),Z3840⟩,⟨Z670,Z1581,Z2693,(R Z3955 u76 76)⟩,⟨Z899,Z1860,(R Z3073 u58 58),Z4031⟩,⟨(R u71 Z1171 71),Z2232,Z3515,(R Z4130 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4136 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,Z2243,Z3563⟩,⟨(R u71 Z369 71),(R u28 Z1405 28),Z2541,Z3861⟩,⟨Z694,Z1586,Z2754,Z3960⟩,⟨Z905,Z1869,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4038⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4152 u48 48) u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1232 u120 120),(R u109 (R u101 Z2313 101) 109),Z3652⟩,⟨Z455,(R Z1496 u125 125),(R Z2592 u122 122),(R Z3895 u76 76)⟩,⟨Z758,(R Z1656 u128 128),(R (R (R Z2802 u102 102) u117 117) u120 120),Z3980⟩,⟨Z961,Z2055,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4059⟩⟩,⟨⟨Z183,(R u121 Z1279 121),Z2374,Z3716⟩,⟨Z500,Z1516,Z2647,Z3924⟩,⟨(R u1 Z814 1),Z1753,Z2882,(R Z3998 u63 63)⟩,⟨Z1023,Z2130,Z3331,Z4077⟩⟩,⟨⟨(R u71 Z319 71),Z1384,Z2479,Z3791⟩,⟨Z599,Z1540,Z2665,(R Z3942 u76 76)⟩,⟨Z877,Z1836,(R u121 Z2943 121),Z4017⟩,⟨Z1123,Z2211,Z3437,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4140 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,Z2254,Z3570⟩,⟨Z410,(R u28 Z1409 28),(R Z2563 u58 58),Z3866⟩,⟨Z700,Z1594,Z2760,Z3964⟩,⟨Z910,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3158,(R Z4043 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4156,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1242 57),Z2346,Z3661⟩,⟨Z460,Z1502,Z2618,Z3900⟩,⟨Z770,(R u37 (R u1 Z1672 1) 37),Z2813,Z3984⟩,⟨Z970,(R u57 Z2074 57),Z3277,Z4063⟩⟩,⟨⟨(R Z191 u76 76),(R u28 Z1302 28),(R u109 Z2411 109),Z3752⟩,⟨Z538,Z1527,Z2651,Z3928⟩,⟨(R u65 Z843 65),(R (R Z1761 u97 97) u102 102),(R u57 Z2919 57),Z4002⟩,⟨Z1051,(R Z2142 u58 58),Z3337,(R Z4089 u48 48)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1392 u92 92) u123 123),(R Z2485 u128 128),Z3826⟩,⟨Z631,Z1544,Z2677,(R Z3946 u76 76)⟩,⟨Z883,Z1844,(R u57 Z3002 57),Z4023⟩,⟨(R u7 Z1145 7),(R Z2221 u123 123),Z3477,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4144,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1210,Z2261,Z3591⟩,⟨(R u65 Z428 65),(R u28 Z1413 28),Z2568,Z3875⟩,⟨(R u71 Z733 71),Z1600,Z2766,Z3972⟩,⟨Z932,(R u37 (R u7 Z1962 7) 37),(R Z3183 u58 58),Z4047⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4160,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1254 57),(R u109 Z2358 109),Z3689⟩,⟨Z483,Z1506,Z2627,Z3908⟩,⟨Z788,Z1724,Z2862,Z3990⟩,⟨Z1003,(R u121 Z2100 121),Z3317,Z4068⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1336 u92 92) u122 122),Z2418,Z3776⟩,⟨Z548,Z1531,Z2657,Z3934⟩,⟨Z859,Z1799,(R u57 Z2923 57),Z4009⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z2167 u122 122),Z3380,(R Z4101 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),(R u28 Z1397 28),(R u57 Z2493 57),Z3830⟩,⟨Z654,Z1551,Z2687,(R Z3952 u76 76)⟩,⟨Z892,Z1854,(R u57 Z3015 57),Z4028⟩,⟨(R u71 Z1165 71),Z2226,Z3509,(R Z4124 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4148 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1222,(R Z2273 u76 76),Z3619⟩,⟨Z444,Z1470,Z2580,Z3879⟩,⟨(R u71 Z742 71),Z1635,Z2772,(R Z3976 u120 120)⟩,⟨Z950,Z2011,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4053⟩⟩,⟨⟨⟨Z157,(R (R Z4164 u63 63) u120 120),Z157,Z157⟩,(R u121 Z1271 121),(R u109 Z2365 109),Z3710⟩,⟨(R Z488 u76 76),Z1510,(R Z2641 u123 123),Z3919⟩,⟨Z800,Z1729,Z2875,Z3994⟩,⟨(R Z1018 u92 92),Z2117,Z3322,Z4073⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1340 u92 92) u122 122),Z2466,Z3783⟩,⟨(R u28 Z560 28),Z1536,Z2661,(R Z3938 u63 63)⟩,⟨Z871,Z1818,(R u57 Z2927 57),(R Z4013 u120 120)⟩,⟨Z1101,Z2193,Z3390,(R Z4107 u48 48)⟩⟩,⟨⟨(R u71 Z365 71),(R u28 Z1401 28),(R u121 Z2516 121),Z3854⟩,⟨Z675,Z1582,(R Z2694 u120 120),(R (R Z3956 u76 76) u120 120)⟩,⟨Z901,Z1865,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4032⟩,⟨(R u71 Z1172 71),Z2233,Z3528,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4137,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1193,Z2250,Z3566⟩,⟨(R u71 Z370 71),(R u28 Z1406 28),Z2548,Z3862⟩,⟨Z695,Z1588,Z2755,Z3961⟩,⟨Z906,Z1870,(R u57 Z3110 57),Z4039⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4153,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1233 u120 120),(R u109 (R u101 Z2317 101) 109),Z3653⟩,⟨Z456,(R Z1498 u125 125),Z2594,(R Z3896 u76 76)⟩,⟨Z759,(R (R Z1657 u92 92) u128 128),(R (R (R Z2803 u102 102) u117 117) u120 120),Z3981⟩,⟨Z964,(R (R (R Z2060 u102 102) u103 103) u120 120),(R (R Z3262 u123 123) u128 128),Z4060⟩⟩,⟨⟨Z186,(R u121 Z1280 121),Z2382,Z3718⟩,⟨Z503,Z1518,Z2648,(R Z3925 u48 48)⟩,⟨(R u1 Z821 1),Z1754,Z2883,Z3999⟩,⟨Z1025,(R Z2138 u58 58),Z3333,(R Z4078 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1389 u92 92) u123 123),(R Z2482 u128 128),Z3805⟩,⟨Z602,Z1541,Z2666,(R Z3943 u76 76)⟩,⟨Z879,Z1839,(R u121 Z2944 121),Z4018⟩,⟨Z1124,(R Z2217 u123 123),Z3439,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4141,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1197,Z2255,Z3574⟩,⟨(R u65 Z415 65),(R u28 Z1410 28),(R Z2565 u58 58),Z3868⟩,⟨Z702,Z1595,Z2762,Z3965⟩,⟨Z913,(R u37 Z1906 37),(R Z3179 u58 58),Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4157 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1248 57),Z2348,Z3663⟩,⟨Z472,Z1503,Z2619,Z3902⟩,⟨Z772,(R u37 (R u1 Z1677 1) 37),(R Z2832 u63 63),Z3985⟩,⟨Z993,(R u57 Z2080 57),Z3279,(R Z4064 u63 63)⟩⟩,⟨⟨Z261,(R Z1313 u58 58),(R u109 Z2412 109),Z3757⟩,⟨(R Z540 u76 76),Z1528,Z2652,Z3930⟩,⟨(R u65 Z845 65),Z1765,(R u57 Z2920 57),Z4005⟩,⟨Z1054,(R Z2143 u58 58),Z3339,Z4091⟩⟩,⟨⟨(R u71 Z330 71),(R Z1393 u123 123),(R Z2486 u128 128),Z3827⟩,⟨(R u109 Z635 109),Z1545,Z2681,(R Z3948 u76 76)⟩,⟨Z884,Z1845,(R u57 Z3003 57),Z4025⟩,⟨(R u7 Z1148 7),(R Z2222 u123 123),Z3479,(R Z4118 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4145,Z61,Z61⟩,Z1213,Z2263,Z3593⟩,⟨(R u65 Z430 65),(R u28 Z1414 28),Z2571,Z3876⟩,⟨(R u71 Z736 71),Z1606,Z2768,(R Z3973 u48 48)⟩,⟨Z945,(R u37 (R u7 Z1971 7) 37),(R Z3184 u58 58),Z4048⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4161 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1265 121),(R u109 Z2359 109),Z3691⟩,⟨Z484,Z1507,Z2632,Z3910⟩,⟨Z794,Z1726,Z2865,Z3991⟩,⟨Z1006,(R u121 (R u109 Z2102 109) 121),Z3318,Z4070⟩⟩,⟨⟨Z287,(R (R Z1337 u92 92) u122 122),(R u109 Z2420 109),Z3778⟩,⟨(R u28 Z549 28),Z1532,Z2658,Z3935⟩,⟨Z864,(R (R Z1813 u97 97) u103 103),(R u57 Z2924 57),(R Z4010 u48 48)⟩,⟨Z1076,(R Z2168 u122 122),Z3382,Z4103⟩⟩,⟨⟨(R u71 Z362 71),(R u28 Z1398 28),(R u57 Z2497 57),Z3833⟩,⟨Z661,Z1553,Z2688,(R (R Z3953 u48 48) u76 76)⟩,⟨Z894,Z1858,Z3052,Z4029⟩,⟨(R u71 Z1167 71),Z2227,Z3510,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4149 u48 48) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1225,(R Z2274 u76 76),Z3620⟩,⟨Z450,Z1472,Z2583,Z3881⟩,⟨(R u71 Z745 71),(R Z1653 u92 92),Z2773,Z3977⟩,⟨Z952,Z2023,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4056⟩⟩,⟨⟨⟨Z161,Z4165,Z161,Z161⟩,(R u121 Z1274 121),Z2367,Z3712⟩,⟨Z493,Z1513,(R Z2642 u123 123),Z3921⟩,⟨Z804,Z1732,Z2879,(R Z3995 u120 120)⟩,⟨(R Z1020 u92 92),Z2119,Z3327,Z4074⟩⟩,⟨⟨(R u7 Z315 7),Z1341,Z2468,Z3784⟩,⟨Z564,Z1537,Z2662,(R Z3939 u76 76)⟩,⟨Z873,Z1819,(R u57 Z2928 57),Z4014⟩,⟨Z1102,Z2194,Z3401,Z4108⟩⟩,⟨⟨(R u71 Z366 71),(R u28 Z1402 28),(R u121 Z2523 121),Z3858⟩,⟨Z678,Z1583,(R Z2696 u120 120),(R Z3957 u76 76)⟩,⟨Z902,Z1866,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4033 u63 63)⟩,⟨(R u71 Z1174 71),Z2237,Z3530,(R Z4133 u48 48)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
