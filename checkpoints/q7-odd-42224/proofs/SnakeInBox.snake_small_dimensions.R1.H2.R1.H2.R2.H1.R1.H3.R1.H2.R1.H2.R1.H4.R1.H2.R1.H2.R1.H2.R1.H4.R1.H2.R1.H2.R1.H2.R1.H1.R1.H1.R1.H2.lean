import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2478472 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10470088732) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 7315529805) (lf 16175194289)) (node (node (lf 1433735) (lf 117658213859356) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 14967038163) (lf 70927023726687)) (node (node (lf 7896026205551422750854) (lf 125356808634426) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638576050203) (lf 15101304993) (lf 3178785)) (node (node (lf 18143888220177) (lf 15034122324) (lf 18143888220177) (lf 18143888220177)) (lf 96718788228421268019740704) (lf 62129722712165) (lf 3424599))) (node (node (node (lf 4630618117) (lf 1695751) (lf 4630618117) (lf 4630618117)) (lf 10920724719606218145800) (lf 909391) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 116559507521576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 1008923978503880856) (lf 140203706269886)) (node (node (lf 720660063086346376) (lf 138551351017536) (lf 720660063086346376) (lf 720660063086346376)) (lf 2072769) (lf 64328745918501) (lf 3440941)) (node (node (lf 7084274890716363292816) (lf 17047486590) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55530505183301) (lf 139104396091627) (lf 3539301))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 6107603027) (lf 7986798679)) (node (node (lf 15944596496389) (lf 116559775957036) (lf 15944596496389) (lf 15944596496389)) (lf 12550856883) (lf 51132995575837) (lf 3482023)) (node (node (lf 10477894764999764770828) (lf 15436636262) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 34638576148527) (lf 13208400242012121219110) (lf 3440961)) (node (lf 12013838499) (lf 98531217821735768159698950) (lf 1957999) (lf 3408241))) (node (node (node (lf 24740957888517) (lf 125354526933016) (lf 24740957888517) (lf 24740957888517)) (lf 11879702695) (lf 12544308438262509879316) (lf 17114816747)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 93696104703966975552176150) (lf 69825364451415) (lf 3277077)) (node (node (lf 6375596059) (lf 14228774996) (lf 6375596059) (lf 6375596059)) (lf 140200551833775) (lf 1080990369708572840) (lf 3244363)) (node (lf 11611218085) (lf 876623) (lf 140203773452463) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 11543830572) (lf 1597573) (lf 1597573)) (lf 100617059360931) (lf 100344827939109294114897932) (lf 974965)) (node (node (lf 927837191354318982) (lf 131951865233436) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672337) (lf 1761493) (lf 69826438225983)) (node (node (lf 31337759301653) (lf 139650460008506) (lf 31337759301653) (lf 31337759301653)) (lf 12819325099) (lf 7181475939) (lf 3309861)) (node (node (lf 10625473221738958618640) (lf 138552693194836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115624206496) (lf 59930565189677) (lf 3359067))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 10000375941) (lf 10000375941)) (lf 11342766245) (lf 1958095) (lf 2056419)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 6376087579) (lf 70927023743041)) (node (node (lf 50031738724379) (lf 1695811) (lf 50031738724379) (lf 50031738724379)) (lf 16979959965) (lf 13134568224772871192612) (lf 3408183)) (node (node (lf 8265006124671490523280) (lf 139653278580836) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 55531042021381) (lf 139104127639725) (lf 3457383))) (node (node (node (lf 40133852209157) (lf 94568200896536) (lf 40133852209157) (lf 40133852209157)) (lf 11068532859376786292772) (lf 6107586579) (lf 8523849851)) (node (node (lf 10182728842672787832836) (lf 126455380754476) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1466533) (lf 123709890977949) (lf 3178765)) (node (node (lf 14832345243) (lf 17046683715) (lf 14832345243) (lf 14832345243)) (lf 69823216705567) (lf 16040911015) (lf 3547567)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 69826572574823) (lf 3539313))) (node (node (node (lf 112710479126669) (lf 139648178307096) (lf 112710479126669) (lf 112710479126669)) (lf 12819226795) (lf 14832804051) (lf 2072701)) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (lf 104465887019174) (lf 12913288357382577569822) (lf 3408153)) (node (node (lf 86441664369572614550798358) (lf 1835215) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1581121) (lf 7315742763) (lf 3440973)) (node (lf 15369347237) (lf 1679555) (lf 70926084202577) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 15906480325) (lf 958515)) (node (node (lf 3288473609) (lf 100066832859176) (lf 3288473609) (lf 3288473609)) (lf 62126769446929) (lf 1761481) (lf 115457138711704186097745982)) (node (node (lf 10330320810210796666888) (lf 12885549120) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953542829) (lf 15504023779) (lf 3424553)) (node (node (lf 123708011454623) (lf 126458199326806) (lf 123708011454623) (lf 123708011454623)) (lf 680003) (lf 62129722662957) (lf 3318163))) (node (node (node (lf 13221798021) (lf 1835143) (lf 13221798021) (lf 13221798021)) (lf 11342749833) (lf 12396576851988690042896) (lf 1728691)) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (lf 3691405347) (lf 16846151899) (lf 3227907)) (node (node (lf 981871590655615122) (lf 14228676692) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244527) (lf 15906676963) (lf 3522871)) (node (node (lf 6644080675) (lf 138554572243056) (lf 6644080675) (lf 6644080675)) (lf 125908377247941) (lf 139104396091597) (lf 3441003))) (node (node (node (lf 40134926016521) (lf 10201096216) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 14698602707) (lf 8523833435)) (node (node (lf 10537345173) (lf 102266795671606) (lf 10537345173) (lf 10537345173)) (lf 1499191) (lf 123709890928797) (lf 3211535)) (node (node (lf 10537312397) (lf 117661166649416) (lf 10537312397) (lf 10537312397)) (lf 96114251522628260181950494) (lf 1892553) (lf 3375433)) (node (lf 55528357404707) (lf 1477224663142154308) (lf 61030076833839) (lf 3473779))) (node (node (node (lf 647199) (lf 102265050841116) (lf 647199) (lf 647199)) (lf 16040583343) (lf 990909030104334484) (lf 14020102025499227553884)) (node (node (lf 100615582834835) (lf 12482797626) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 140202699612375) (lf 3522841)) (node (node (lf 10671579287) (lf 15436734566) (lf 10671579287) (lf 10671579287)) (lf 35738356162593) (lf 16040960235) (lf 3375445)) (node (lf 30239321546787) (lf 1925327) (lf 70926083956785) (lf 3408255)))) (node (node (node (node (lf 872488965) (lf 1105987) (lf 872488965) (lf 872488965)) (lf 89462576903014139050622984) (lf 1695823) (lf 974899)) (node (node (lf 10805715085) (lf 13087604776) (lf 10805715085) (lf 10805715085)) (lf 106114751766697) (lf 1745049) (lf 140204578693311)) (node (node (lf 10330428900450345582600) (lf 15033958464) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16980074669) (lf 15504007331) (lf 3309867)) (node (node (lf 123705863938193) (lf 15302656100) (lf 123705863938193) (lf 123705863938193)) (lf 1728707) (lf 68726792429613) (lf 3391845))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 132506252353681) (lf 7852564565)) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (lf 1499315) (lf 68725718605909) (lf 3293443)) (node (node (lf 18143888187405) (lf 1835203) (lf 18143888187405) (lf 18143888187405)) (lf 35738356211743) (lf 15369543845) (lf 3277119)) (node (lf 6644129827) (lf 8412634141899923931268) (lf 139104127393965) (lf 3244399))) (node (node (node (lf 7379454313395251101828) (lf 13892780056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468971) (lf 46734814781461) (lf 17114833147)) (node (node (lf 14295474325) (lf 109963377180726) (lf 14295474325) (lf 14295474325)) (lf 34638307581975) (lf 121510330736797) (lf 3326223)) (node (node (lf 2214846491) (lf 131954818023496) (lf 2214846491) (lf 2214846491)) (lf 140200686117039) (lf 1876137) (lf 3490121)) (node (lf 55528357404677) (lf 1477224663142137864) (lf 140203907735787) (lf 3449251))) (node (node (node (lf 1302673) (lf 109961632350236) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 12618104422856248672326) (lf 16980599005)) (node (node (lf 118209782145171) (lf 13893058618) (lf 118209782145171) (lf 118209782145171)) (lf 35737953443865) (lf 123710025212113) (lf 3391773)) (node (node (lf 1318945) (lf 16913129596) (lf 1318945) (lf 1318945)) (lf 11806208975238511067168) (lf 16040943787) (lf 3490133)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 13577380161132323012656) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 11274616839) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 6241755205) (lf 16175177937)) (node (node (lf 1433759) (lf 15033663516) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 14430134423) (lf 70927023726655)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 11585104751532957909034) (lf 1013431976714698912) (lf 3359011)) (node (node (lf 35736342732825) (lf 125358553464916) (lf 35736342732825) (lf 35736342732825)) (lf 11806492703664302850080) (lf 68727060930667) (lf 3473751))) (node (node (node (lf 4630814725) (lf 1105999) (lf 4630814725) (lf 4630814725)) (lf 10920724719606218129416) (lf 1712335) (lf 811059)) (node (node (lf 1204243) (lf 117659019165736) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 1794139) (lf 1148555359906676926)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 1417373) (lf 59930162274341) (lf 3457325)) (node (node (lf 8264866511433774596240) (lf 126459138850916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042054213) (lf 132507057873069) (lf 3359079))) (node (node (node (lf 1630343) (lf 17046683655) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 5704933395) (lf 7986798647)) (node (node (lf 46731190542357) (lf 117659287601196) (lf 46731190542357) (lf 46731190542357)) (lf 12282388643) (lf 68725718556701) (lf 3514795)) (node (node (lf 10478164982626875818004) (lf 16107044931) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 34638576148511) (lf 13208400238163494748198) (lf 3473729)) (node (lf 15235063971) (lf 7896134315035445444742) (lf 62129856929895) (lf 3441009))) (node (node (node (lf 42334217805837) (lf 126454038577176) (lf 42334217805837) (lf 42334217805837)) (lf 12819243183) (lf 12544308434414017740820) (lf 17114816731)) (node (node (lf 47830433718291) (lf 15033876534) (lf 47830433718291) (lf 47830433718291)) (lf 93696104730989123407757334) (lf 52232909938719) (lf 3211543)) (node (node (lf 4228112407) (lf 14362001487) (lf 4228112407) (lf 4228112407)) (lf 140200551833759) (lf 1925227) (lf 3260747)) (node (lf 11342749829) (lf 876635) (lf 8855513644349823500462) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 12214255623) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 14027432133) (lf 1007733)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 15101255881) (lf 115457138711704186634747998)) (node (node (lf 31338296188951) (lf 12885450816) (lf 31338296188951) (lf 31338296188951)) (lf 12819325083) (lf 6778806307) (lf 3227943)) (node (node (lf 10625612834976808796176) (lf 139652204838996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1597507) (lf 68726792478765) (lf 3211615))) (node (node (node (lf 11074117765) (lf 14362001415) (lf 11074117765) (lf 11074117765)) (lf 11879653543) (lf 1712209) (lf 2056403)) (node (node (lf 5570256915) (lf 131952670539816) (lf 5570256915) (lf 5570256915)) (lf 8855301943827363070096) (lf 6107586587) (lf 70926889525313)) (node (node (lf 10404368998033204142098) (lf 1597519) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135012671697289372) (lf 13134604253569890156580) (lf 3424567)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 97926090784102505085681668) (lf 139104396091621) (lf 3506535))) (node (node (node (lf 40134925950981) (lf 100065759117336) (lf 40134925950981) (lf 40134925950981)) (lf 11068532859376786292748) (lf 14430150867) (lf 8389615723)) (node (node (lf 10268876947) (lf 131952938975276) (lf 10268876947) (lf 10268876947)) (lf 1466517) (lf 139103053766869) (lf 3195149)) (node (node (lf 10805813397) (lf 13422420040) (lf 10805813397) (lf 10805813397)) (lf 69823216672815) (lf 1071983720075411622) (lf 3227973)) (node (lf 1351717) (lf 40136939708425) (lf 62129856897071) (lf 3359091))) (node (node (node (lf 774704907479523460) (lf 92369446043676) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040452267) (lf 14295916741) (lf 114852675792889672658419804)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 104465887019158) (lf 140202833862875) (lf 3424537)) (node (node (lf 10805829783) (lf 15301640271) (lf 10805829783) (lf 10805829783)) (lf 35738356228145) (lf 7449960547) (lf 3178833)) (node (lf 15369281669) (lf 1794253) (lf 70926084202545) (lf 3539325)))) (node (node (node (node (lf 1597603) (lf 12885426183) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 13758931085) (lf 1007735)) (node (node (lf 5435957257) (lf 102265856147496) (lf 5435957257) (lf 5435957257)) (lf 132503030849709) (lf 1761433) (lf 115457138711701987074490430)) (node (node (lf 10330428900450345598996) (lf 13893107776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1532077) (lf 15772459235) (lf 3457321)) (node (node (lf 88521223381137) (lf 131955757547606) (lf 88521223381137) (lf 88521223381137)) (lf 811075) (lf 68727060930637) (lf 3342687))) (node (node (node (lf 1105927) (lf 15301640199) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 12396716465226540220432) (lf 137454121795762)) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 14967070875) (lf 3252619)) (node (node (lf 981886983952621714) (lf 14362001475) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356244511) (lf 15369789605) (lf 3211577)) (node (node (lf 3422871587) (lf 139654083887216) (lf 3422871587) (lf 3422871587)) (lf 125907840311429) (lf 132507057627309) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 13087473688) (lf 40134926082057) (lf 40134926082057)) (lf 15906218125) (lf 14698569875) (lf 8523833403)) (node (node (lf 10268876933) (lf 105565330604086) (lf 10268876933) (lf 10268876933)) (lf 34638441930775) (lf 139103322218701) (lf 3244303)) (node (node (lf 14832345237) (lf 15034024008) (lf 14832345237) (lf 14832345237)) (lf 140200686117051) (lf 1892521) (lf 3408201)) (node (lf 24741763391493) (lf 12101424440460528091144) (lf 69826438291503) (lf 3506547))) (node (node (node (lf 647215) (lf 105563585773596) (lf 647215) (lf 647215)) (lf 1450033) (lf 1761367) (lf 14020088513050675347548)) (node (node (lf 118207768879251) (lf 13087752250) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558569) (lf 8265145767599913156766) (lf 3195163)) (node (node (lf 14966579355) (lf 16107044943) (lf 14966579355) (lf 14966579355)) (lf 70922862583857) (lf 15906726115) (lf 3391829)) (node (lf 56627600613411) (lf 1794243) (lf 13577380161132323242064) (lf 3441023)))) (node (node (node (node (lf 2483101701) (lf 1597575) (lf 2483101701) (lf 2483101701)) (lf 10920724719606218145828) (lf 663631) (lf 1007715)) (node (node (lf 11879587985) (lf 109962437656616) (lf 11879587985) (lf 11879587985)) (lf 132504104607917) (lf 1843401) (lf 140204511707358)) (node (node (lf 10268893333) (lf 125357211287616) (lf 10268893333) (lf 10268893333)) (lf 16980074653) (lf 15772442787) (lf 3326251)) (node (node (lf 123708011454621) (lf 15436873830) (lf 123708011454621) (lf 123708011454621)) (lf 1859779) (lf 59930162339885) (lf 3424613))) (node (node (node (lf 581639) (lf 16107044871) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 8855378520966094717072) (lf 8523800679)) (node (node (lf 15944596496403) (lf 109962706092076) (lf 15944596496403) (lf 15944596496403)) (lf 1532083) (lf 51133398294557) (lf 3326211)) (node (node (lf 51129505521685) (lf 15301640259) (lf 51129505521685) (lf 51129505521685)) (lf 69823350956087) (lf 1062975421309026468) (lf 3350935)) (node (lf 87650737709102135901454371) (lf 56630687899719) (lf 9298240007368016167084) (lf 3285391))) (node (node (node (lf 7379454317793297612932) (lf 116558433779736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228243495) (lf 51132995510293) (lf 16980599019)) (node (node (lf 14295408773) (lf 12214460470) (lf 14295408773) (lf 14295408773)) (lf 93694038668630720082395158) (lf 8265136760400524181660) (lf 3490065)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 140200686117023) (lf 1974473) (lf 3539273)) (node (lf 10773096719422698307588) (lf 647245) (lf 140203907735783) (lf 3187075))) (node (node (node (lf 1433745) (lf 10469629980) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 12618104422856248672278) (lf 16980484317)) (node (node (lf 118209782210711) (lf 116560715481146) (lf 118209782210711) (lf 118209782210711)) (lf 1405154423445192728) (lf 15101321425) (lf 3440925)) (node (node (lf 18144022470681) (lf 17046683727) (lf 18144022470681) (lf 18144022470681)) (lf 11806492703664705568816) (lf 15772442795) (lf 3539285)) (node (lf 56628540137507) (lf 1679437) (lf 13577380161132188794928) (lf 10200743943))))) (node (node (node (node (node (lf 1204357) (lf 11275395112) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 5167947789) (lf 16175177905)) (node (node (lf 1695903) (lf 125354795368476) (lf 1695903) (lf 1695903)) (lf 35737416605713) (lf 14967038103) (lf 69827243663455)) (node (node (lf 18143619768341) (lf 131953878499386) (lf 18143619768341) (lf 18143619768341)) (lf 11585104751532957909018) (lf 1859683) (lf 3391779)) (node (node (lf 35736342732817) (lf 126458065109076) (lf 35736342732817) (lf 35736342732817)) (lf 12953575601) (lf 62129722712109) (lf 3490135))) (node (node (node (lf 78582687194285503361908741) (lf 1695879) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 97318121824421) (lf 1695943) (lf 679987)) (node (node (lf 1543675923) (lf 15033761832) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 6376104027) (lf 70927023841393)) (node (node (lf 32437673631771) (lf 13422362691) (lf 32437673631771) (lf 32437673631771)) (lf 2072749) (lf 13134604257418382426180) (lf 3522861)) (node (node (lf 8265006124671624773784) (lf 131956697071716) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 46734143692805) (lf 139104127639781) (lf 3408231))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 59926672416805) (lf 6107619411) (lf 7986667575)) (node (node (lf 46730922074117) (lf 15033794604) (lf 46730922074117) (lf 46730922074117)) (lf 12282388627) (lf 68725718491165) (lf 3522821)) (node (node (lf 10478164982626875768844) (lf 16912449603) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 69823216705591) (lf 13208400242012120989734) (lf 3506497)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 69826572574827) (lf 3457393))) (node (node (node (lf 9887797112474236461060) (lf 131951596797976) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040468655) (lf 102762974726246480931749908) (lf 17114816699)) (node (node (lf 30238650343447) (lf 125356540198966) (lf 30238650343447) (lf 30238650343447)) (lf 105015642841255) (lf 69825364418591) (lf 3277079)) (node (node (lf 6375596055) (lf 14362992726) (lf 6375596055) (lf 6375596055)) (lf 7084410014100092207262) (lf 7449976939) (lf 3293515)) (node (lf 15369314469) (lf 12175328519692063703106) (lf 1974385) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 14832771277) (lf 958563)) (node (node (lf 5435957261) (lf 139648446742556) (lf 5435957261) (lf 5435957261)) (lf 62126769446953) (lf 1843415) (lf 115457138711704186634747966)) (node (node (lf 18143619751945) (lf 13087801408) (lf 18143619751945) (lf 18143619751945)) (lf 9224227823600260169882) (lf 7181492323) (lf 3375401)) (node (node (lf 88521357631641) (lf 15034138710) (lf 88521357631641) (lf 88521357631641)) (lf 565315) (lf 68727060930661) (lf 3244383))) (node (node (node (lf 13221601413) (lf 14362402902) (lf 13221601413) (lf 13221601413)) (lf 11342766217) (lf 62127843418185) (lf 2056371)) (node (node (lf 82814444134824463330082835) (lf 138549740404776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 104576584825608357357961242) (lf 3187075)) (node (node (lf 10404369013426501148690) (lf 1695939) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1564735) (lf 107598678076771388835266596) (lf 3473719)) (node (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (lf 117111747322053) (lf 132507057823949) (lf 3539303))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (lf 11068532859376786243596) (lf 14698586323) (lf 8389615707)) (node (node (lf 10537312403) (lf 138550008840236) (lf 10537312403) (lf 10537312403)) (lf 1351829) (lf 121510733455517) (lf 3326221)) (node (node (lf 10805813389) (lf 13893173320) (lf 10805813389) (lf 10805813389)) (lf 69823216672799) (lf 1892581) (lf 3211591)) (node (lf 24741763391523) (lf 44535120453641) (lf 69826572574767) (lf 3391859))) (node (node (node (lf 918828892453707908) (lf 94568469331996) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 14295916693) (lf 14020102025499227619436)) (node (node (lf 47832447049751) (lf 139650191573046) (lf 47832447049751) (lf 47832447049751)) (lf 100617260679318) (lf 140202833862871) (lf 3473689)) (node (node (lf 12819112095) (lf 15302516836) (lf 12819112095) (lf 12819112095)) (lf 35738356228129) (lf 7181459499) (lf 3244369)) (node (lf 8412490009117514285188) (lf 1925325) (lf 62129856716849) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 12886007872) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 15906611405) (lf 974947)) (node (node (lf 5436088337) (lf 105564391079976) (lf 5436088337) (lf 5436088337)) (lf 106114751783081) (lf 1843413) (lf 140204578824415)) (node (node (lf 10330428896601853558792) (lf 116561118134336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1532061) (lf 15369789603) (lf 3506473)) (node (node (lf 106113677893785) (lf 138552827412566) (lf 106113677893785) (lf 106113677893785)) (lf 1614019) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 132506252353741) (lf 8389566565)) (node (node (lf 14161207443) (lf 105564659515436) (lf 14161207443) (lf 14161207443)) (lf 3959840803) (lf 9224371956933029675162) (lf 3260675)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (lf 69823350956091) (lf 125909316706469) (lf 3359035)) (node (node (lf 6644097059) (lf 139654889193596) (lf 6644097059) (lf 6644097059)) (lf 125908377182341) (lf 139104127590605) (lf 3162479))) (node (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 8043744303020015894674) (lf 8255266875)) (node (node (lf 14295441557) (lf 12214362166) (lf 14295441557) (lf 14295441557)) (lf 31339772698647) (lf 123709890863261) (lf 3260687)) (node (node (lf 8117288054694580748428) (lf 125357748158536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691372719) (lf 1974501) (lf 3424585)) (node (lf 55528357437477) (lf 1477220814650114056) (lf 110620845065368920025317422) (lf 3539315))) (node (node (node (lf 9961593105864873607174) (lf 10469531676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 52232641470487) (lf 14020102025498824900700)) (node (node (lf 100615985504407) (lf 109963645616186) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558553) (lf 9371950412022486253726) (lf 3244315)) (node (node (lf 12819095703) (lf 16107823216) (lf 12819095703) (lf 12819095703)) (lf 70922862583841) (lf 16040943843) (lf 3424597)) (node (lf 30239724216359) (lf 1925315) (lf 13577380161132323242032) (lf 3473791)))) (node (node (node (node (lf 1409392645) (lf 13422362631) (lf 1409392645) (lf 1409392645)) (lf 10920688686960707141640) (lf 647239) (lf 1007699)) (node (node (lf 14027071633) (lf 11274936360) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 1843353) (lf 140204511707326)) (node (node (lf 10805780631) (lf 126456722931776) (lf 10805780631) (lf 10805780631)) (lf 1581229) (lf 8634112179769926238370) (lf 3375405)) (node (node (lf 123708011454617) (lf 16107962480) (lf 123708011454617) (lf 123708011454617)) (lf 1613893) (lf 68726792233005) (lf 3457381))) (node (node (node (lf 1122439) (lf 16107233392) (lf 1122439) (lf 1122439)) (lf 10994736881380318601250) (lf 1728595) (lf 8523800663)) (node (node (lf 46730922074131) (lf 11543371820) (lf 46730922074131) (lf 46730922074131)) (lf 1466531) (lf 68725718605853) (lf 3350935)) (node (node (lf 51129505521677) (lf 15302418532) (lf 51129505521677) (lf 51129505521677)) (lf 69823350956079) (lf 1892455) (lf 3375425)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 9298226494919463764140) (lf 3342703))) (node (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 12544308438262509879364) (lf 16980599003)) (node (node (lf 7822122132367603810436) (lf 13893025846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93696104730989123407855654) (lf 9298154428528259072156) (lf 3358995)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 140200551866551) (lf 1974441) (lf 3162443)) (node (lf 11342749859) (lf 745549) (lf 140203907735727) (lf 3219847))) (node (node (node (lf 1695889) (lf 13892812828) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 12618104419007622332438) (lf 139105000063196)) (node (node (lf 6715326495144419672198) (lf 117660227125306) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1531963) (lf 15101321377) (lf 3522845)) (node (node (lf 35736342749213) (lf 17047347326) (lf 35736342749213) (lf 35736342749213)) (lf 11806492703664705568800) (lf 9224444023324234498218) (lf 3359063)) (node (lf 56628540203047) (lf 5436448837) (lf 16175194349) (lf 10201653272))))) (node (node (node (node (node (lf 1335429) (lf 11543085063) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 7315496973) (lf 1085498367919390896)) (node (node (lf 1695919) (lf 126454307012636) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 999917328870719638) (lf 69826975227967)) (node (node (lf 13745439023113) (lf 138550948364346) (lf 13745439023113) (lf 13745439023113)) (lf 11585104751532957843482) (lf 6913040483) (lf 3506467)) (node (node (lf 35736342700049) (lf 131955623329876) (lf 35736342700049) (lf 35736342700049)) (lf 12953575585) (lf 68726792478821) (lf 3539287))) (node (node (node (lf 11074084997) (lf 14227767303) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 1827023) (lf 111830139851395718072385586)) (node (node (lf 1812111379) (lf 125355600674856) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320616) (lf 6241869907) (lf 70927023841345)) (node (node (lf 32437539397651) (lf 13423370312) (lf 32437539397651) (lf 32437539397651)) (lf 2072733) (lf 13134604257418382426148) (lf 3359031)) (node (node (lf 8265006124671624741008) (lf 138553766936676) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 55530236715013) (lf 130307900350637) (lf 3424615))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 59926672416781) (lf 5839151123) (lf 2056315)) (node (node (lf 46731190509573) (lf 125355869110316) (lf 46731190509573) (lf 46731190509573)) (lf 12550824099) (lf 139103322218715) (lf 3547567)) (node (node (lf 10805813403) (lf 16913031292) (lf 10805813403) (lf 10805813403)) (lf 69823216705583) (lf 15504007335) (lf 3522881)) (node (lf 15235080355) (lf 1646665) (lf 62129856929839) (lf 3482023))) (node (node (node (lf 9887797121270329483268) (lf 138548666662936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745452199) (lf 12544308438262509764628) (lf 9372081034554964132026)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (lf 105015642742935) (lf 12913148743045081579550) (lf 3375385)) (node (node (lf 6375858207) (lf 1835087) (lf 6375858207) (lf 6375858207)) (lf 9371810785588751483038) (lf 7315742819) (lf 3342667)) (node (lf 11611185285) (lf 1695949) (lf 62129856946257) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 12482723847) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 14832738501) (lf 958547)) (node (node (lf 2214731785) (lf 94569274638376) (lf 2214731785) (lf 2214731785)) (lf 62125695639569) (lf 15101255833) (lf 115457138711704186634616894)) (node (node (lf 31337759285257) (lf 109964048269376) (lf 31337759285257) (lf 31337759285257)) (lf 1581243) (lf 6913024035) (lf 3408169)) (node (node (lf 123705863954589) (lf 125358687682646) (lf 123705863954589) (lf 123705863954589)) (lf 581699) (lf 62129722662989) (lf 3277151))) (node (node (node (lf 13221666949) (lf 1835015) (lf 13221666949) (lf 13221666949)) (lf 11879653541) (lf 62127843385361) (lf 1859763)) (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 14967070931) (lf 3195139)) (node (node (lf 87421711769747) (lf 14227767363) (lf 87421711769747) (lf 87421711769747)) (lf 35738356244535) (lf 13134604257418382180388) (lf 3506487)) (node (node (lf 2885984291) (lf 139653412798566) (lf 2885984291) (lf 2885984291)) (lf 125907840344261) (lf 132507057823917) (lf 3359083))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 14295916691) (lf 8389615675)) (node (node (lf 14295408787) (lf 139649520484396) (lf 14295408787) (lf 14295408787)) (lf 11946721428) (lf 139103322218709) (lf 3162383)) (node (node (lf 14832378013) (lf 116561655005256) (lf 14832378013) (lf 14832378013)) (lf 96114251527134608856825886) (lf 1974503) (lf 3227975)) (node (lf 55528088969251) (lf 44535120437257) (lf 69826438324327) (lf 3424627))) (node (node (node (lf 647185) (lf 100066027552796) (lf 647185) (lf 647185)) (lf 16040452263) (lf 14832803989) (lf 14020102025499227619420)) (node (node (lf 84023517438318590189256710) (lf 105565599039546) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465886920854) (lf 140202833862815) (lf 3490073)) (node (node (lf 14966595743) (lf 15435874383) (lf 14966595743) (lf 14966595743)) (lf 70922862583865) (lf 109412288176133265261609002) (lf 3342673)) (node (lf 1368103) (lf 1794255) (lf 70926084186193) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 1597447) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 8707854109071898083468) (lf 974931)) (node (node (lf 82209907429036952849055752) (lf 11274838056) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607919) (lf 1745097) (lf 140204578824383)) (node (node (lf 10330428900450345598984) (lf 117660629778496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 2072763) (lf 15772475619) (lf 3522857)) (node (node (lf 123705863938201) (lf 139652339056726) (lf 123705863938201) (lf 123705863938201)) (lf 1630403) (lf 68726792429645) (lf 3375461))) (node (node (node (lf 188423) (lf 15435874311) (lf 188423) (lf 188423)) (lf 32438613270563) (lf 132505178579089) (lf 8389566549)) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840787) (lf 1810525) (lf 3285391)) (node (node (lf 51129237069845) (lf 1835075) (lf 51129237069845) (lf 51129237069845)) (lf 35738356211759) (lf 15906676901) (lf 3391803)) (node (lf 3422904355) (lf 7822338331541218279556) (lf 130307497500845) (lf 3211631))) (node (node (node (lf 92919001391241) (lf 10201194520) (lf 92919001391241) (lf 92919001391241)) (lf 4228243499) (lf 1744981) (lf 8255135803)) (node (node (lf 10537312389) (lf 13087719478) (lf 10537312389) (lf 10537312389)) (lf 30239992635415) (lf 139103322218653) (lf 3293455)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (lf 140200686117047) (lf 1876169) (lf 3457353)) (node (lf 55528088969221) (lf 1477224663142154248) (lf 110621361574202983892762670) (lf 3252619))) (node (node (node (lf 1187975) (lf 13087506460) (lf 1187975) (lf 1187975)) (lf 62125695688749) (lf 52232641372183) (lf 16980599021)) (node (node (lf 100615985488019) (lf 12482895930) (lf 100615985488019) (lf 100615985488019)) (lf 31339772715033) (lf 15101321437) (lf 3277083)) (node (node (lf 14966579351) (lf 16912449615) (lf 14966579351) (lf 14966579351)) (lf 70922862469153) (lf 16846282987) (lf 3473749)) (node (lf 56628003282983) (lf 1925339) (lf 13577312605488510795824) (lf 3506559)))) (node (node (node (node (lf 2483134469) (lf 13422878792) (lf 2483134469) (lf 2483134469)) (lf 10920724715757726105608) (lf 778319) (lf 1007667)) (node (node (lf 14027202705) (lf 13892911144) (lf 14027202705) (lf 14027202705)) (lf 106114751733905) (lf 1646745) (lf 140204511576254)) (node (node (lf 10805780617) (lf 131954281152576) (lf 10805780617) (lf 10805780617)) (lf 1581213) (lf 1876069) (lf 3391789)) (node (node (lf 123708011454609) (lf 16913268860) (lf 123708011454609) (lf 123708011454609)) (lf 46734412161093) (lf 110016382146554406048989228) (lf 3506533))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 5839167571) (lf 8523800631)) (node (node (lf 46731190509587) (lf 13892943916) (lf 46731190509587) (lf 46731190509587)) (lf 1466515) (lf 68725718556749) (lf 3391749)) (node (node (lf 51129237020685) (lf 15435874371) (lf 51129237020685) (lf 51129237020685)) (lf 69823350956063) (lf 13208400242012121219142) (lf 3408193)) (node (lf 11476967587) (lf 98531217785703672605851654) (lf 9298240007367613317292) (lf 3375473))) (node (node (node (lf 24740957921293) (lf 15033630744) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 12544200348022960848916) (lf 16980598971)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 93696104730989123407855638) (lf 1826911) (lf 3522835)) (node (node (lf 4228112411) (lf 14227767375) (lf 4228112411) (lf 4228112411)) (lf 140200551866527) (lf 1646761) (lf 3195211)) (node (lf 15369281699) (lf 745551) (lf 140203773485287) (lf 3375485))) (node (node (node (lf 1302663) (lf 116558702215196) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 12618104422856248573974) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 15033909306) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638576115739) (lf 123710025113761) (lf 3473695)) (node (node (lf 35736342749209) (lf 117661971955796) (lf 35736342749209) (lf 35736342749209)) (lf 11806492703664705503264) (lf 1941613) (lf 3408215)) (node (lf 88858040197222780681601030) (lf 6241787981) (lf 16175194321) (lf 10469212167))))))
set_option maxRecDepth 524288 in
private def p2478472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b362bc82408e971f5c3a54acb81be11f2564c3d108f22b1e3be8750958b26bc32188ec9587276c3ef4ac18a86276c38647678ece0f9255fc11714c60e0a55ec50714aa29fc2934a2385da0bac1368a22957710fc1d18463144e149255cc5c303312ade286850f03312ad617a832f055e0de44eb8aa09567187423046b180ea1b4c36787d70fb61ac438080010176062a558c0e501c22722557c1ef05d92ab61bd83830442056c0c381f703f20d42540c3a315012aae3128460955318dc3398aa7948a1182552c66d141a17ea551c20314212a86074864505bd28b61dd85428f3b28b43ce46ef8fd21bba54fc6350de3163433646eb8fb21baa363c6c70de12a7632c89a114ee12544c546d18da201d254dc3bb1533141c29f4a978e821cac52f4a778cb2268432c8a770e27126c4ae46c18d821c4a54ac0750ed61f6c3674a938ef61d1c1bf4a91840e0ba24e9c62d001e02bc4e982ed04da0baa547c9cd04451c463ec871094ef196453b8321124529de32c8a77135215644578a8f05f22a0a547c6591506196453b89a90aaa26cc2ac88af051a197c484854d135e18b40298a8d11da0c9c44681830186299c08c81ef0d871bbc11086c30e292a36157832f03f2297c50c822095170e044e6c9cd0e212a2651384628ec31d841f24a8783060df2542c28d05f2014c111811913e71c4c3e386ec8ee727cc3b94a7f8f321c3a53bc65914fe1e74360877714ee0c9c44680c3150721a424e89a094ef18e453b4a7f874618e432c8a7f064a233c0ea88af0aba154c4d989af0b222a06283852494ff19641d186390a5614bc28389af0a9e26cc2c88325119d29de53b89a094fb0e8c2974a6b816629aa53dc5070b22149a53cc52b0c42118a53bc49b091a25744cb8a758746287a539c053023129c610182e88ec7074c11146b787ca1adc3b14a6f83de150a536c1f506820b72535c171026529a63ca86ee937318a428989b90cf9299e17682e901be0cb40898a6586f2298e4e686ea94c319cc30d852694bf190c0fc82dc94bb0a1c2ca86ab14b7193c197866d14b3277c1bd4a578a4e186c3364a338c6a28ca52ac1f90435270e30f86191385294e0fc821e94a30cec354837a8efb1fbc3be46ad812a086c111825b00ea1b3c35687010ed60624029843086a301d41a887398daa1eec39c4a4f86760dea4f8c9f10e6929364ea87de946f196451b429785460a5c044475d8d5a1d741f24a4b8a0e149a233c6490cd906a631f833b0b92119a0d2c1a500f206a2349c43f08f5024e1ea809307a11a4634986130d2129263298302948f186430f868e832b06540cb8918948b1f943bac7d90ee9290e31f834505bd1d7e3af83e4948313b434f46bd8d7a1d9a51fc35d05d528f650387de942f0d641ad80888f47285c3d14a3b840a022237cc7e30df110461b182ea881f1044207867c9473196433e4a378bb61a7251ac665061928ce32485990cd928c64ee8542945f27742954723849a1c8c3364a2d8f8e1f9a515c20305860bb2514c3570d39289e3ce87c70eed2896102835505dd1fa63ca87e884c7098c511c16d01111bf636386fc8e471f9c3e38722852b0a540444a218f821e663f1879891e7166412688f30a5d287e21f84628de71f74379471f8fc61c7a14cc29903c208ca4f0c9e10f3128764f086f8926324c400a4a1b83ca2552504c82912c202224fac44f016d27ae126852d11e71c843cdc7d90f352046479881100292766306853e938727d41bd461193ee253c31b895b0642243c193887913d60c5c47a8325117618e44aa86110c1618242a689570ab2155444d895904fe27644e1865912ba0cd42e486a9141127ae0c189eb10a9270e4fb894f0c6e256c50d867d0c7225542ac854d064e207c49388d90572270c1f683f70a26136c319848d08aa003c05a82ed05d609b410849c3924e25344fb894f0c6e256c4e18a1b93ee253c31c89550ab2153431b895b062e23d41938321121e0c9445d894d124e16942da85370a620fe44f5889b12ae21e4308881f10aa060c4ec88d905720b3c31984510162284406e80070422020c13680ff05d5276619789d894332754386417382e604c250bc7ef0f7d1c9e39387ef0dcd285603a83e50da2284e3ee875e94230ba4176817501fd283e4ef8382941b1f843e04a0b940e1efa504c37f13eb1a343f6c9f50fd91e9e3ec87a68e631b1c3984a078fde1fb2502c0e912a1280e3d387d90fe5280615c82ea93ff060c1c149fd8fe61cae3ec872a93f711ec4fcc7f30f031f643c049f7892a254a4fac7ef0e7927ce3f186e88f97189c33787cb13e31fbc3ef49ef898619ba4f6c7cb0c4d1b6603a86bd0db127ae24e895293d31b0c3bc49e7891a11844f2c43f12a1278e4ef837c93c31f8c39f49df8e7e1f863f187e093bb1e5c4edc7ef0f45276632182f304fe07e41bc82dd13af1cf44eac7ef0e4d274e00a8211015e0bb24e8c005001e07b24e7c1c30a3927363ec8740939705140a18061024e04944e4c00100ea1abc3ee86d0938f0004359c6b30d6127163e3879c938719f44dc895293831dec4dfc3790e8f1b1c3a349bd8e7e26ee3f187729373131c26983f8833300041f286b10fae1d820c7c199031e0222307c8f5120223ec1d1845c87eb0fd400a446783f20bcc2a0862305b9117e22f860f08cd26de0fe85cb0a81) (q (ReplayFast.packedGroup 6 0x2a844a0c8a310ef12344524097904a025c4668849116221dc19088b490ef0bdc43688770936231204bc825012e23ac425886f0e8a1f8e19088d28e8b030c17c827f03060e0c3a086eb0232014c46c849b11c5025e412894110ce213442280970a230c8442740979172025c24d885e812f0cbc157827f06f61cf44ea8a5f10c6098c3f187450e7e1c7c42b87fb10a2215442f848d10ba0f0c322843f05be0b7407680eb03de07c42888a770cfa1ae44e386bf030a025a35cc0c700c20e9402581d30d71025e2bf805100be025c126842f03aa21942d588608a23281c329868d0b82152c28285110d7a18e44304941904a27b404f493183ea250204fcacd1262222c04f8aed8936267a566c93114f6027c24d8acc94f70c84439493191de0c84483409f855e030c17b8a7b12b62484029899f091a265432280e9126204544da86e713aa1df455082e10fa20cb40fc84df0d420e244d685030bfe178404f82a894f7030c53d832101d20abc17b890f00a624c408a8a7712461b9c4ea877d15421f4419684df0d3d29ee53d848d15992bae1a087e2959b0c8448c4a7b8642245a4f6c9ed09361244441827f05ee030c0c183830e821bac0898a3581d226324f6c27f05ee21dc43882af065e0dec39e89d51542274e440848d11051ace25486b2928f08d44e4494183e22ac249ec1d5149524e62c889358642246a498c1150e4e290a496c3a508bd24ae397876508f9249e14185fa921b07c40e6821e91af075431c8a7a91730bcc17a884690ef030c0c18877065e22cc47a827f00a622661c18a63023121de1be873d0e7e1d044ea82630dd6044c08c804700a60134492894b117623d43f182af156207c40e6823705ba1854369482591f6216c450898911be21fc460882510a70c8448a483180f20aa2412c18304fe2ad44bf881b891a260240bc1d50445200629b81ec8fdf18fc16e47e3855e07d411a82dd0c260c0a3eec89d112e27222efc27d0b0628522bec5df0a2e15f23edc5130c651f66160835d14691f5e453858d11551f5600887ce8d5b056c35647d38016274a3e8c64513d9005641880148f9b21043e647c78ffa1f1a3e2c80d0f891eee40a87ba8f9f20a449847b5905a1ed23d8c8390f611ebe40087ae8f5320d43d44795900a1e523c8c8090f211e2640f878887f320941fc476990461da239dc0330e750e5e0218396871720641c543c3884a0f0a1e2c42507891e164128784878310741e043bf883a0efa1dec41d07790f061c783c0877f0e3c1df43bd871e0ef21fcc81b07f1004e00983f8801300241fc401180220fe200ac93900291f364a380148f8f214c00a47c591ae00523ddc90d00291ed649a80148f63250400a47af90ee00523d4c93d00291e5644c80148f2322e400a4789924e00523c2c92d00291da649580148e77205c00a43f387e600521cbc39700290e2e1c5801487330e6400a43e987d200521cac39500290e6e1cd80148d771cec35d46cd8e761b321f2c79107c901d63c8807480031e4400046b58f761ad2385c7d70e151d3e3eb874e8ebf1f743af46af8fba1aba365c7dd0d951b163ed86c48e931f6c3da40ad8e9202b2012c74900491c5e3a487168e4b1d2439246df8fb21b7a3aac7d90ea91b763f186dc8da71f8c36946b98fc61ae239bc7e30e6d025e3ca80968ecb1e543c247598f2a1d623abc7c70f891c1e3e387a88e0b1f1c3ab46db8fde1b6a256c7ef09591b5e3f786d68d9f1fbc36746278fa2189a381c7d30c4d1bfe3ea86268dbf1f3c31346dd8f9a189a2b7c7b10add1b6e3d7856e895b1e2425644098ed210221f2c76507c906ee38381ba8daf1c0c0dd46d38e0a06ea0b4c6ff02d102b636f80ac8d9f1b7405640978db6025a03ac6d700e91b1636780748d7f1b4c03a40258d8a009235cc6bf0049000635c80008d6b1ad400046bb8d760002356c41b0d591ce6146873893a700444e94ab1806e2ac253cc63914f123ce31a88f293cf126c4f34ab787262ada55dc63915752a361798a8c94fb18e453e49b9873626e24dbc643136d290e1578a42840300e410041ff807207fa2eac4210ba9175e21085d689cf107c27344e9883e13a21d5c38d07550f0601d83c0877f00ec1df43bd80760ef2218c41b086110ce20d843281df00dc077473586ba1cd21dbc395076d016601e80588877108c21d40ff807e03fa080c03f020103f601f80fc8423010410845e38852178a107c041041d11561cc845487730e541dc49cf8736273a28ec39b0a3913d621384f489e7109c27943c3872e0f0a1e2c3970789016e01e805a84d709ac5664ae98b922b9e283854094270d5c1c449ed887e03a423d46d58daa01d239ac6650d451c6e27383e514261e2a357c6af00011bd61d183d484c71fbc39a409b8136098a35ec7ef13d90a4e14e829301111ace09580010d661bd211dc23b07ca1af438d4ae58c5a1a7a571c03f00820bc2570c62d05d11056553866e881b103420a860695bf13942708a148e0301d436787db0e012b762e4854495b7192433744dd87ce0fbc26e473984f60a3c1a7c34f0e7201d236ac7bb0da92b662d9860695af19243474ad5887e118251dc2eb05d203d451d4295853e0a522bbc6a10d3e10a4316857705d2081c2f147e986c20d8c04447798ef21fa433a4ad3853e0222568c43f08f92b3e2cc85951349) (ReplayFast.packedGroup 6 0x2e342c88a7d14fe08725cac55109222e4e108800f01fd2cc61418b8a9633194c58c8b93134e15342ab89ad12b6172431d8053133e12344ca843f07762cc25c9c653057218e45c6899f093612344ad899500a60e8c21f863d08c61dc43bd8777140e1c5c38289c5043a0f6453e81ef0bce0ba4196868c972316444664b8f81be0cb45004b8d83aa2e2e18e88cc97131c2c1004b878b9218ec3454b858b8a16042fa4b8386921a3a5c0c42b082d2dfe50585f490a71d9c07386d88d9f025c367885311bd1f5600487d496fb0cd45434b778bea0cb42e0869c90a7216c19288c116ee261c2ad8555129e260c02981d510a60c9446082f904fe088c360874307062dee0c18b79864e21fa5bbc85b064a230419083270506245443f82f903060e0c3a086eb0e222d74029894f09362602178c1ef01be0bc2584c91316112dd62a58970961f2c3c48c4af380122bca5b8c037006a04525b7c0e3138d1f8e19e833f0d7d1b3e04b87e30d9d1dbe10a83828e8b1aec3b746cf8d9e1d141928321123e22d42aa854f1236247431c850703aa2d542ad8917121e0eec0298b3387462be61ea852b12731e643a947458d9e0be43a28b33064a0c9c5b7849b16e215542a7893904fe231c45d88c310da23241d180530306030c1dd8af892732dc42a7855505f224e40c1886d10f2221444380530c720e8c28381d516ca2dce3d0852a96e3232c444827f030624e25b7c4a116db156c4ce4b33891a1244192832716a624e4581c27f118924e615c82f907061d04375871116ba014c4ac855516651f8e04b8b030fc61b3c1908b5506420c9c43980c3064a22d41418917087e246424d890f00a62db449c891b0c7207541d18a89951229f25b6c3210936243c48b88150bca153448e8641077610ec33e8647153a1724598cb6b166217e25b5c3bb0c821efc3e1877d0eaa2da623c8b2f07ad2d9e2e483bb0c8210fc3ad87870f5a0f5c1ea847908fa14fc21683a509c2038c55b4b658e2e1b1c5ae443b864e0ae433b85b50a6e14c416786330162284422a80dd095e001c281821100f610ea5b1ca270a4d2d56246891896071b3c14682f9160623445aa87410dd61c445ae805316c323d45adc49b11fd2d5617c828d064e0e0c0c188709677123447f4b038d9e1d145aa82f9051a179415c8325064e2d6c39f87410e861e6437587110eae2d740298b0314ee19f42bf85f50bf617042158b3b0936140c43c895d129a2ccc275818301861a741b0854d0b6a1694533801304212cee15c82f916a612842a8855716c2030c0898a6701be07bc175821b04da072c1088b3b059d2d864368887110a18e449e4b5f83aa149a581c2f9051a2c9c581849b12ae15345994b5d8572088c11081cb03de0b3c17680b901be0452599c2f910f22ccc0c180c316992c0e58184a096b70dec1c1832d066a060c1748a77111a19f434e854904de15c42f14b5985d20bb40ba8b57815e03fa5aac2f9051a0c9c246849116a60e0c3a086eb12a6220c0618a7296a7060c4414b5180a6254a3a2c325064e22c43a2886e969f2374009800900221f125a6c21b03de299a5a5c77d0dcd2d2613681bd0421288651085f4968f0ae40ef81eb0f7603e45a2c2eb05da2d0e13682109683263c0ea88c2967f0c940f64b3d84222cee0078b39800e037259bc327110d2cd6329809e966725540ea832511752cc6215850309be27e634589f908f12ca613285e2964f194c19a87fd86f61fb63f6809e8d9f212c4268b2b0a22217421f885f0936215436788650a9e155443188610c820eec31c83a30a0e2ca429587970f3e1df43ac8479165e0f42367c2b910be126c42a885d087e1ff43678b2710c2153443183bb166221a453b867d064e14c429b8633059e02c406e8a1108aa001c27582110d3609c434f4b318c82194c19a85c9013e1fdc3fa87650eae11e42fc8b2f89be10ac2814b278c720e8c5938b2914fa1e843cf872513d2118c22e8325064e2124596c845027e0932595c48d10bd1b3e14186ce965307543674b278b221b3e1928848813f18ec2e4868c812f025c3678989013e219a592c6bf0e9e0efa591c643163d2c863aa87c2963f07e458ec5070a852c6e1d18a78813f248418e831f013d070e0e186329633030c58bc31f11152c56061888a95eb002457a4b0d80a6088a367c097161a1442224c34306821b6435f82af049a09240318061060208dc11c8767138e2ac422486ce8daf08dc28786d696270a0402f824c9623110c2304b0d86420c945868914961f123448b4b0d864e027a584c013002200243dd4afb8e2e1d6a04bc8b9012e241c57d88cd10ce0cbc15789ed0e7a27545844b0b8b2229f257dc32f055e219c4c488b90646222c0c180c315f62a1a584caa1160f2654582c48d133d2be6582811886531c143764097812e0ca457c4b058dda1c141ea4af995f2025a581c5511335025e19380969603230c24688c495ff1e2c27349ed84fe0dea412ca070d19025e1688825012e20244f687fc95fb297c50c821a95f322e457c8af1064a222c48380c303060abc197837d15f71cf43a089d50dd62a8453989950922256a57cc32510cd2bde00980110f8d2bd6009801110212bce00980110f5d2bc619289888fab004c3ea4097812e224c448886b115a2b34577c32111292b3642382af11720cbc543873d13aa))) (q (q (ReplayFast.packedGroup 6 0x24042a689030c822dac18e88b30b2a0a0c60f85f50c3e191c30d864d0b82172c5ed8a290e621c5c468828185ee0a0260fc8ff091a23f421f83bb0c8218dc24688fd063a307c4594c438b1a2dc430d8abb1883030c61fc31f10e130f66158c3b863a22ca429c8fb10a623fa61ccbdb11f930de2338c35941a17d2556cac707ad214e14682f911ee23c44078c351202155c2a688f51206014c42986130c361924326848d11fa2f6c3a3871715592f6e1dd80530eb61e1c3d683d507ae2b442a1853f074a0e7c21780e301ce07cc2e3485380a60a3417c863711ee23c4407885311a207e4110870f0d821f843a1866f0cda2f6c5f3837b0972160c3af8339066e1b42429c0530c6e23dc478880f091a2d9447e87eb10a619bc45984c3064621c261ac2f90c6e23dc478880f0b1a126c47a8b710746186c29287a1138a1e643a387e70f822fba619c5c10a7d30c66158599185f27143f3866c985b1a8434f86610bc5302e3368a0d0be5214e32083bb0b2a30743368c1f085610b421787df0c421114281877d13b6150c29f84df03ee170c429847e84330ae408b811901be02e41768c1703de072c10c490d8c6e030c2618c0b17fd0a06029864303f2294c48682e10442074c1408ab0985716645af4c2988c61dcc08a4c2787463096292862108b9308e17c80c3030629ca610c637088212e4604866e983f165460e866d08561f7c281877d09be11e260ec59505062a92495c643087e0eec074892b05c1306e3b2872e9833266c24689908f63221c06b87b08f8b21bc06b87c4982f0ae41674c15883610745d28b2107ad304e382877693ff0a344ff4c1185ee0be44694bc1824a05ec0a14b7180a618dc2c683a30cda1f943f387550eea1e6c3ab83d507b222f42978bfb0a4a2dc401d838f085a075c310845d08c612e45e04c0f855e0d1452f89fd16690d0e507866e86830d0c1a086be981b114c15f863298171f943ba845e98131f943ba845c97d3259c5f447b1910e03343d84bef851a2fbc2fa4c078a122d7a602c3c107ad2ff61998bfd06f9300e15a850b0db9300615b84430db92ffe32789ee97fb05641824bfb8a121492536c2af14d92f0e15780e517852fe6310854297ef1764330869a97eb1d8428589c697e71ffc43a8a1497e309e419e837a97df2f9c336867507060dec325864d097e05fc12f8a148f671e644dd83a903ae29e22cfc3450d190f962cf83e50f652fb6220845c97d720ec4a18a1497d320bc49b8a1497cf0a2c0c3838297cb222419188ca97c7220c19188c497c30d5c1754bdf863e0c744364bdd9106033406b801497b712fc2c9866a97b30afc3e24bb187220e3422e4b71883610842f948bd8a162ec245bcb7117222852403c8bd100e22dc50a4bd792d624ec4198a1497ab170c29f4bd38efa11f25e7cbcf17a3271c3b1c0470ec52f3e0e681f104352f3616e893105bd2f2e27686a09793061c35f4bc7808e075c1114bc5844606b411042f185e208825e1c34305bd2f0605e8198977f0ae45dec35705d116062c785810a461d9c35d8443017a118a54aca9508612eee4bc8013001200443e647d592c21f5257bc65d0cb621640048af6977316ac33e4bb7886a140a5dac0df155d2ece141828d11692ec60e78526975f033406b8810975b01340c38118840306b41004af790b2196c32e8af68037086c00d82208b8f1abc4e386d10b8e1d825d5c8c503d226625d4c037006a045a5d3c321064e21ca5d2c41b084217e25d1c3ff07fa117a5d0c325064e21b25cfc399073618ca5cec75f0807118420184629737110409484bb0d1612b25c8c391071a118a5c1c17f06660df25bbc27906620dea57fc6af15fd2b361458187070120160bf816502251a2e22084a508c110ee32981651705062e380818a868f108420f868a848b194c1a385cd0d19025e04b8893115a09144488aef159a2bb2122c8a1108e224c58c843b11562bbc2ad85550a9e226c45388a90c720e8c283880512821ddc12289c5066a149453b857f0cf92506231843f128109163bd87770e8e27141bf85250a5609145c8480583062bb221dc8930572227c4508847100a1794577832710d6060c5bb8639114e155c2a68b9d14ee19f429b85310b6a16941678633016203740048451087612825bbc5e5108e228458c8805173e226c452848d114610fc5cd88af14ee19f4192857f111e0a1c5bb84630746229c2a6843a973710fc19a8b9d114e0e8c2318b9b0ef52e7e24d88a496ef1dec3bb87470eae2ddc1bf4b9d866a153445486cf0ff22e6e3a3837f172f0a1c5c8c325111d2c660618aed864e21aa367c3351669025e04b86cf11d626244338aed13622c6449082f90ab6256c02985550a9e269c4d686390746141c4cf848d132a19041dd83d50ea21d6c3a989db16ca1e642a18b69842a14aa58cc5550ab6153c4d3895b135a18e45c683a300a6141c295879f0eb20f541dd8b0695db23ac483886713122c6449082f9051a2bb44ad805316ca1d6c3bd87870f422e444d3854d135a267c2468995087e0eec3208b6897230ae431c83a3133e12344ca843f08c602e406182cf1116072c1918b9114f92e560298b5c9633262415c85e510ce2cc458c89b506ae28041c482e904c207bc18e831f119a0aa403c8b9512b6014c5cb89a70a9a0844007800703be2e6606e82ce972f) (ReplayFast.packedGroup 6 0x316e2c885f48f471e8c29f42178efe1e0c3cc87050e0e14ac1ea82170a852ade21f846108f22a164dd877e876f0c841db45ab8a4a103e513845c876f125447d88ef076e240c2a8854d0aa623d44808893093a0e8c4268327064a21c445981d515090ede1db849511f6123447e857f11de126c47a8ab9120216ac2ac89051126316c017880f11e223dc55b840e95730eec320843f005e141c1d18abb0a4a1e5c3cf877d0eb211f41ea810718b52ade55b8c2293731e8438b8b0c876f0edc307c49511f50ede1db88ef1572240401788f9091a23f421f849d0936213447a83a30c1e19f4316865d14ee196c57a83fb1372118c05c82ce93730e8c24688fd087e00bc40788f111ee1dec3638c65120626e42074c658eee2714382877113b61df431e85070776149423c853f012615942e98ade8c1f23d424688fd120212dc26b860f10e21dec06186c71372308c481889315ba15744824c57830611845d7c77302252ae61db88ef0396240424e849b109a23d41d1840f150b123447e843f005e2a1406184628c1f10fc22b802f0c1d2a16017877b0eee1b1c4e289b91206141c29583a3094526e62a8855311ea224c24e8c2310990ede24a88fb076e156444943b798ca316c47783b70947126c47a43b7876e103e1938870876f014c17c828d0186060c61186ed0d821534110890303de07e455c88d0805f2a14637889318e631ec4268baf18ee21c447d86370c72241c48089b9094623fc24d88f506420b3419288ef0a7622cc633802f14ee103c1db44a398ee23ec31c89010c6e241c62b8c7711f618dc48384a318730c8447744a398ee23ec251863912022a146398baf10e231ec4268c79120a31bc449860d0c12203c47888f711fe126c47a854d1846240c24686c7187126e663b88fb0c7224042988c7711f618e44808637120e23e44dc88fe98f731cc54280d30196204263ccc7711f618e42aa890098ef31cc54280cf01b62042639cc73120e18dc6364c75877623f2639cc53000e003c542832701ba31c624e88fe84cf1d040298266969711ec5a5811295470af45514c6f8ab2240431c8c6d98a623ea635c6590c652a1654288fe95b30eec56c4c698eca1eaa5a1cc4916862802542ca8518b712744264a8598a623ec31c89010c6e241c2ac8893064e21c419288b3064223bc306880f11e223dc061818305f215342aa85571206241447a8c23150a072c0e981cd182e316c4684c67830609fc61182f90dd61d041c186a918cb15544824c638e820de2630c053044627cc08b4c5f83c607744084c5d85f20a345864c3398661a6a62bc8f90b4a16d457a4c55939a0882547ca8f0705314e24a88fe98a32a745dc4c4f91a2193c4754aa78c6e030c2618aa717fd30b6143859506fe2f6e4ef866c971b0c8c45a4b8b84da09bc34e42678dd60462120c26704812cf65508c1b0fa109060e282409663020c1ad817718590d56061899f18a626c41aa88ad0abe154c2ac895b135a269c62a8add874618e4283864107762aec50f87710eee276c382853f0bce0f4235cc2b905d10d56109899f08ae04d40818b8b134e15342ab89ad12b61ae453487651846248424689950c820eec56880df01d223ac15c8c5114020bb41aa8b3c956f1ba44dd86e70efa1b1c0618641087e0eec56a8a1f08062b4425d83a501c62adc5ed46b98e2a2e2c4d3855712b6014c2a689ad18a626c406186b912420be40c1828d044207bc0fc88eb15730ae453346b98f562e2c4d3855712b615344d68c531362267c24689950c820eec35c86e70efa2b4406f80e915ba23aa35cc9950e2a1eac5c589a70aae256c62989b101862cc45c589a70aae256c2a689ad132a0eec21f864100a6314c4d8899f018625dc4a2883f05ee23ac15c831d119a2b7406f811108fa05e43bf87830d721c141eb842b157218342a1853f03de172462782e89573190421f80df08fa1dfc4dd80c302062b5420184b70976140c0bb80ff01462adc55c4add85722804176835703de2b744da4b8b98a626c44cf8977128a20fc31c8c5d135a15444ad83a318be1e7c62b877b0d8e308c4908b8d14fa16445c54b3180a6045459880e916ba23aa62bc3a30c72030c22f8463163612ec31081d718ad317e06189e9143e315262ec51f0426314c4cf853d0936158262dc28d03f2190c37386ed13aa276c36089b70442013455882e105c6307c19c86d098b3050c0a2815f00ce1b2c3684c578a4a073c2c04c53933e153c2ae855b0aaa26b4456895b134e141c6294c55891a2652629c6390746030c629848d124226546118773143d314e31c848d171a26542958a27143d2ae62a1853f03e62ae2628c2b9182e280417681bd06aa0842627c357136931360fc8a5f0a8a312e383872c980f011c06081188b1316246034c4985720bb2623c445088e0662622c47d08fe111c4e384e38ec2138c35f4c4381ce038c4e44c1f85620acc3574ad98c862b64311862114be306c23c4ad98c8607e417985430f5a1eac398876514be189423c429d853a10dc56c4b71941e19d22f9c905109a23ec42988ef183e24242f98b6b8b2a30ea2f9c64916b623d40298b711202153448188ff0be62cbe24688fc8be718ec2e4843f07762dac4fc8b2f0be52dc63248b70983f23ec426890510a623bc5ad88f500a623dc478880f11fe123447e843f1886)) (q (ReplayFast.packedGroup 6 0x18945ad8903195e0bdc01780e911fe126c2a688f51202125402988fb074631046144c898aa212825adcb5b04ce234465782f703f223d459d8c538c8603a41dd892b08fa189431082e11896150a495c6430f0e1e0c398870705c2188c2a143bd995e099c46882f7076e241c1de86ab11fe241462988fb0936123447a88fd0c8a153c48181f9077631b449587830c461c1c2a14c758c4a11f2638c587039e0662636c64301d22fee1dd8ad096ff2dfc3464bcb8f321492597c22114320b8a590c1150be702f406286ae877b32bc13388d105ee0edc483802f101e23c447b83bd120615442a6854f11ea240448280530b1a0a342f98337067223fc24a88fb074624c4216842f0da22c84363871704422f145e382d90d5e02f408a4b2187461dec3d08c2717f62b3625c8a14926317ec59083d88be70ef4481854f120a0a341db89070a9a24042c68caf0aa223d4029826711a20bdc47888f7159a08845e38b2f0e7e1d043a189bb0f321bac3ab85fb085e23fc498860f076e241c482858d195e014c13388d105ee040c0178457184e045c25b81790be52cbe65783bd1206153c482826711a20a3417b837a959b0ef4481854f120a0a34657826711a20bdc3888abd8e820dea1deccaf04ce234417b880f11e223dc32181f9077a24142ad855511ea24040298abd165e1d1c3988717159a0b74171821f04420ac415980e503ae09e44e44b2f877a24142ad88f50aaa2404283826711a207e432187ad0a860eec59d4abd8a0e32bc029826711a207e4321880f11e223dc196833b1212128c3d685410a8617043508c7509da23fa251c339066e0bdc3988717043e08840eb81cf05162ac43688c1f05c10ef613388d103f2190c65782f7051a0ef447a805304421c344ea84a30c462cbc17044a3995e099c46882f7051a07e41de88f500a6088438689d513b606a448487110e82190c2a085430b820eec47e84a3065a0dea251cbcb11fd0ef6146826711a207e43218caf05ee0edc483802f101e23c447b83c70aae24042c68507157a075c0e78c6d066e128c39687e7077a0b84560c61f0cd90ef60fc864305ee03840748ab10d5e01343a68221077a2b02636c26711a207e43218caf05ee128c39682e3165f23fc0748b2e8947155c4808507076e241c2c6828d04ce23440fc8643195e0bdc36087070eae08842a185fb094623fa62fc09f0b922dfa619c7e10e1d304e3be8ad09273149449c83d097df0edc483855d0ab232244824b6b8c9a19ba5b0c5c919192b261d18ac896631f843bf48118e0e1dda133ccaf102223bc133854f12061554480855b11ea1574449805311fe123424a88fd11f60eec1d18c4107aa304c653481198da2044657489989be30ca408c2670aaa24042ad88f50746153c4818507005e20443bd87a1194e14ac05c88538396305a408c2670aba224c17c855b11ea014c3638b65184609fc64a426796c224141338c71109a317c15c83b7120e0f1c40889010ac2214c4778899063e21c447f848d092a23f447d843f1882130c55448998c8e1924484835714521524174485384ce31c44268c5f11260edc483802f0d560be447f8ca1092a1e843f588fb0cda0e8c30d85249023241462f889318e221340298267076e241c017880f11e223dc42981cb03be07a40f58533102222cc141889911de1aac17c8c5d11fe2d9438884950f921fac3a08bef11f5226661f8c71109a22645b58c4118d922661338c71109a0ae41db89070d4a23fc484848d092a0d5c47e88fb140210fc26180c3016a2aa4323863290a715344828c5f112631c44268053076e241c60b80b91132214c477831f10e22dac35288ff121212341ab8a0116622d5a5b5cc6d04ce0edc483802f098619d43f2877511fe2b54597485398e2213462f8893076e241c1b486ab065603640a9814b10a5226660b80b918e2213462f8893076e241c191831d10e223bc0c186ab05f20a3444c426798e2213462f8893076e241c2ca858d16d622cc48088ef064607a42ab86ab05f221c460b88f513fe060c05c826698bf317c657cc711099317e01785531206157c47a855912020edc483858d18a623ec540879b0fca1e7c4f487970efa0e8c15c8ca70172310460b88ef0452317c35582ed0cda037c07c86130c3a23f4656c3bb08f932ae1ab82970c0228a4350862d02ee1042654c6a10cc613ca572c62d0cc2198c17582e909e603fc350800f0a9208442ae85e282df05ac0b78ae4994f00bc50f8b3b967623f2652c48505d529be4ed8a6f05d9328e35284669573157c2a988f51572240a650c28d00a62d924fcc44509c218f42e483bb13f1327e19e833f142932762c18c9c8bbf09f42ef8a15193b192c3364c9b8b9a171450a4c99958e0f5264bc37d14c6045a5b5c3b716d6241a64ac871064622ca649c58d15493246028842f19162c842fc4c8f8b920cf40fb8c8d813e280c2a24ac38b1a2a6c561846699170eec1eb4a998c76172454c4a9b8c7a172454d4c898b1a2402643c4670676278a251c3cd09452b9657282ea990b31a423f43b7876e23fa641c09f0c3614fa640c3bb0a8927ee17482ed065a037c4fd869098ff1b143648064955f0ab45574c7d887e11e263dc3d10a7e31e64ed875098ef188429f45178a2e18ca639c32d06f131be4ed853e98cf09fc1bc42178a0e085a632c4df0d35) (ReplayFast.packedGroup 6 0x2c45cf80db0052128427d869b0bc60fdc2ba8cf388aa18ca27dc4fd09f60282058c659019e02c425086330a3a15d42b9869b09ee19f2678c2b919a2280466cc57702ee2d5a650cceb0aa62b342af895b135a336458382b919420b3c11481e105da233406f8cf0994311cc42080b915ba262406780db194133c61dd86410b22267c24a898919df2a045688ced8eca1e7a675cacd06420c7c44583551909333e29f847f18cb17046324ca581862b72642c98915cb12544cf4ad38c860eec0748c850a7d05be1ab816f053f00fc02082ee82df0d5c5698577084e0a7c0b74ad386ae020c5128cd10c5a0b1434f848501fd0a7e246829f0106289466882c501fd0a7e1ab8577084e13f42778ad3142505be0b7829f045602240bb82ee82df0d5c2bb838902de333c3168ca515c9333e1ab838902de15dc2a98a290bc60fdc66784f299d3130c3bc861d184b19cc3f287750f363092566c55310c615742ac855f159a219c430886510aa33a442f4a818c722a02674c495091a216c42e8ce9064e2112674c3bb0c8210fc1d186390a0e21443fd8857064a21242c88a8112721e5c3cf842d085e1df44ed89e915a211e429f845d02ca170c2e584bb1429339e1d186390a0e339c5404acd8ab221842a988630a0e1574432855f10aa18d42c68acd10be1254246885b10ba0e8c54086410776339e3cb893913b617a429f4acd8aba21942ac88610aa6218c2af885510be163431a850710a21fec42b8495091a216c42e83a3150210fc32083bb0f2e1e7c3cd89390efa276c4f487e5085a10bc23e84790a7e117464e81650b962b32672c44f19ca18c41674ce583ba078c1cc4ce383963312670c58d142207bc664c6410a0e33242a180df0f4a0bac3f0835d197b32f43364cdf807e01041764cdd8c9e334a66dc2bf019a0b3a66cc8eb05ea248266bc90f05ea2362669ccd30c6a26622bdc2b90c8e193c319802f0a3a0d742bd8a0119ab2ae43ec4cd3933233144cd4cd1840a0d841744cc386ba330c667c485140133360e582ce9997190430d861d0a8631a423e4cc98c82163428385430f4a1eac3f087650cda331e30e847c998b16346178b6a998719941ae82c10e6a0ba417582050906178c5fcc5750c6529c61618a708ceb2fe423e46718cea182c3384cc18b2a119a55cc0b3157132fe31d833d0ba61a3265ec64f005d32ee31a858d186d025631a80948ef318dc06184c30ef2118265cc1cb03ca292c4cc4cb7818632d62618414996718dc337866d098616545f147ed93361fb41bf4caf8f5203344424ca7864e21ba650caa30f99105631b8414991b245c14388c29883245414388c0987b247414388c89877246c14388c6812b163404a8b6a97ff248c17a88ec97eb246417a88e297df0d642ee869c96d718d42c68a4a88b319ac3f2879b0a5a11643e54b5b8c762ba259dc63717fd2c9e21484270d352bce2ad891e8def1b5437b8a15025619541824ab982e203fa527c63714b9293627586630d3d24c61578a5f149a19ba482c2c304160bb2412c6490c7617242338c370fbe0dac41248f789862b5247ac9a1133e1a944ce48f193761e6453c480f8c7a263239cc87d15e51716324863d0b1a2dfc2e285cd0c6a19b464987df085a10bc5038adf0d1d123e3548b26872f0bd452840fd87f200440098399072e1ed42768487091e03f2358c64b0b0e19b2307c4630c421492284c50917e9178625e8b6a877b17841ac869c876f1c2c35f434f89da1a6a13dca5f03f2188c2a042678c96162c336418b8d4e293a017c02f112623fc2ac8bef1202123447e8ab90c1d02563ce8466805f32bc13388d105ee2d6c4818c411676153c2a8854d120a23d4480805311fe1ac4646875b005e02541a785f119410256074870d0e2a27545348ca6805f0edc4838b5b1206153c48286b10d4a0ef44778caf0aa223d4029854d12022cec620826711a20bdc40788f7005e1b9c37689d50d8230ea017cb5b12061534480802f076e241c2a789050b1a32343d088bd0f921e1c35886a512120ef44778caf1676154447a805304ce2344074864518820bdc40788f111ee045408b8c3d0c4211ec26f80950e5a1b041a7828f04f6062a1a7ccaf16b6240c2a888f500a6153448083bd11de099c46882f712610256074864505ee2a84170832d0e7207d4350834f0b8202542fb4c8d876e241c5ad89030a9e241435886a5195e2cec2a888f500a61534480826711a231041de88ef05ee203c47b87310e2e32c461dcaa10e7224c661d82228d6332bc59d8b5b1206154447a80530a9e241413388d101d2191462083bd05ee203c47888f7126210bc64686c70e6232c43584c958f1613a2646c7a1077a23bc1db890716b6240c2a789050a9a24042c6802f191a14bc61dc1d5187532365ad89030a9a24042a888f5192a23fa498c8ff16b6240c2a789050a9a24042a888f5195e2cec029826711a2310417b8931051e3234658875b194132c607486c70e62329e08b815b154124c647f83b7120e2d6c481854f120a1534480858d0aa223d46578053192a24c2646c3bd11fe2d6c481854d1202154447a8caf1676014c13388d101d21914620880f11e223dc646870519430f6464ac3a30c1d323617b872d0dda1ac61708115022e07d40f8818b8d6203040c549c983ea07c44e44c4196760ef4477826711a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f3a2e3c4210b8d2f3617b8bcc98af18dc62b48258d4a2092612c6371849323e31d8c8e92630bcc4984bcb871a2f2a307c6390c1d324e2108c9a990f18d46494c4d8d4e321a4e4c039139109ee321827a988700dc6214c478c863132271c41f09c52b7e20f8ade984f18e46134c2d8d5630b2618c635186130de3528c369737195c5cd4a118c822842615c6a5197527e631a8cc48ca319444fc43918722311a5f5c97317d52fce43d8bf28fbb200c3ee4a2399be288a04ac6a501292a8e0068aa2984318d46154c138c9a30825f3c2f917cd2eb617c8bac8daf0ad436b47d3800a1f4a57ac2f718251ac631a86b08163040c05846cf8d521b3a2bec6610af90f1647c8af48087010c1e24cc3851a086a65ecaa10e621bfa62bc4c318ad32ce2838639087e0eec1d18543102320442314caf8e2e086a194c329022d32861dd87970f3e1df45fa875908fa170c1e8842d188d32664ed8b1c9263193c197893098ef1e743394c1383f2314a5ffc741070127fe17c89fe97eb0eec508c77d13b631dc23e43c38b2a269a118c7a7045f1fcc59a422d99be28420b7c043078502c62ae80290abe335c5ff8c130aa608bc2ac80b117ea18ec246823115360eec0b78495045905be31c83a302dd28f651e8b34982723a417a891e9547003c5514bd5819e0052516c50714592f2e1d083a703312b3628383a30c7231b4537cced0a551eae1dd83a30c72141c3d5482d892a217a3d5c16f0a8515ee176817505d105be3d287ab13761d9450f810915a102c648d82f511c900a62ae816f016226c419080b102de26c42a98acd0abe247c17a802911d105be0b780b1090315744ce416f81622b342ac855f090215742a9848d02de25644d284951356264c474831d0c6a261c2838c6d11960e8c3bf8599179512060588559021e18d42ac8acd0162043c2af855d0aa6123448f8959092a26ac4c982f5130e141c32083bb11d20e8c15c8481182e02e46788a1f06c61dc45ab8a6e8903072c114852b05da1e5c06f8c12821f15744d240b1959a15642af85e50aa602c4087848112aa20d44d1891b05ea1aac47282b9133212542468983131e18dc32083bb105a305c11481dd03c20bb450888c701be02d42ca8ad10af627ae598866c905b15644c7843f057233c41b1835d16ae00bc1768aa7040620a644280d7195d120608780b10aa61794566855f090212342448bf51986254c017864f0dbe16344cd898115021e7465944db8cca0d7434e44818162043c2408495159a2fd424a86df0aa6156415c84db182e072c11482e906ba337401746df8d56246226dc2b90bca33c406780db06c62d5c176820300291206058858d0c6a043c2a98acd0abe120426d881f12ae243c4a789510d5610fc3bc8879062a00bc3278cc50396305c66d80d715461e2226dc55f159a154c08780b10b1a120425086350ab21b7c26d891512fe261435583bb05723384664800f03de0bb405a80af0af6338c60b44db8b1a18d42a983a309b6245c4c886ab150233a43cd88810fca1c0e18a8cbc89b70e8c2c686350aa6136c4b8891d0d560ae46748cd1110e063c1918315187a00bc327866d184a324c3ef87e5096e10ac3be87750f36140c50f852509be042430a86928903335c118822d09b608be48e82f511cd043e05885530bca2b342af816f021e120424a848d045d1b7e41c8829105a136e540864115ba0eec3cb8109182508be2c68635063a0c7c187802f0c9e1b7c117888110de221c43f80e9077610fc32082af0a0e15ba117c64f0b1a18d426d866d0ce6130c46f897f11822614497882712be08ba26dc58d0c6a1f9438188df12fe23044c2892f104e257c26d47038f361dd41d180c30c1d1b7e4a78951045621e2240c10f12a6154c471899b063a2314187802f090217c618f88828903190c4178967126e163431a864f055e1204117898d091226041d184c3184908be157864f0a0e190c2c6863501d20eec26d8673098a15bc36985f1045e13c462345f1874e076403089390be227aa369c2af0a0e190c0fd823703a2150c36987a48adf11f43b2870289e3170c11c856e845f1e9c11786de89b70eec157864f0a0e190c2c686350fbe1f944ed86bd0f36150c29f8b6b0a4a07ec2e181d90742311a240c507105e259c49b858d0c6a19b466287df0fca07440ec89db0d7a1e6c540852513020e84244898d077608be5ea8c46821f156418e88c70b2a0c7c1878885005e193c087898f133212544c1822b887e130c0618aa8821f12344cc40b18ab2043c4d383210ab2043c4d385530bca2b342af891b05ea2394014c029091a1224058806c821f154c566855f19d632841158cd7045e08c4240891d11a619041dd80e91232125411683a315ba2b440878c988903154c117823105ea239c6538ca511be12545fa4231922e0bd4470422f891a2fd2116c8df05ea2452036c6590d3e1a6c138806c845719642a985e50abe0ae40148cd1091a1224058869b00db178c1f683f70ae201b2058c489091a0ae432c85530ab21214278848105da18cc101851d07da15cc036c32709b619f2014c659164e154c2ac82b9064a00a41678327045208bc0ee81e304620ba41768363007e03fc3f480b50c6614741f683f70aea01b434d84fb09e500a615c8cd10cb22c9c2a9855919e20d8c5ab82ed0082080c116822b0fd2) (ReplayFast.packedGroup 6 0xa4e011829288df008c511429780460a5a044c0230111063e011818e885321bc3218886884f23ac3228994884b154c2a688a6884712c431944198d82087a1f7c6150c1216445af43c594fe317214dca7f0a55093e3a4876a841f0b0417642078aba26aa011c96919fe108c2a9897107de25a424e8859004625e4211824f0ab2157c4b6894d194a0c9c43e41db8e161f8a03eca9b13ba2a02011c3c512da18d412784230aa6157c4b8894d004625f43528ac307dd008e011891300fa0e1c4b484951a2501f621384290d41008e1278023117e0a1c1b48207078a25b4107897119c20a6a011c4230832081c46e831311f20cbc32782af078a25b431a824f0d56163433687df04c60c0c18287e50f36090c03e89291042141c5b586430a4a1af401181af01560006000870903b5108e03e889e8833154c4b843f1850e165461b4207840e0f144b643ef92ca12344b443c580fa156444f42078c6a093c35583c50b1a19b43f2879b00fa227c103820f12e2141c29283ef12c20e8c2af894c87df01f444f848901aa033c06d8aa30f09081e31a824f0d560f142c6866d0fca1e6c1f7820712e10fbe12783c50d56214c4fc4207857201f444f84250852081c2a58505199a149a1f3c3bb08f1083e03e8553113d06862c98670832f0a341bd40878b2a19b2042c0b9182d01f64b48cf9122601f446e829b0676093c35483e707de0fc404387391252208420c849d10b2060c24d8495129a2a2c4b0407d810e093c67c8913051a2ccc042807d0846109c15c8d0d10b206844b484950936140c4a684dd00a619e418b8b2719e21aa4237408792d233e44898b33091a2594107819710b233f412780870c5e0c9c35589788c5f014c0bc828d02963334547420f891a259467c89130846109c281849b092a127426b894d12c221644bc80870c6e093c35584b70646054c18a88bf059e23e42ca81cb0c9e19ac6198c5c810f084c2128087085218bc15c82bd11ba083c57a8b7499f30fbc1f883e719f20c7c39c4cf99a1a21644b4848d12ca340c4b08cf911ba03a459980c31a0e014c57a811512e21ba42a689bb12da29d631c8a749a0f25a467ec49b129933e6687896919fa25f42468495093633e44b24b339a1a216417c82f7122623746838969091a2594686885905f2244c17b88dd092a2ccc67cc94d00a6342c2a6896d1a2605e424a8961074618e41f783f107ce066c39c80c3143e1dec3638cf89a1712544b0894d091a25941278821083225c45b386c71a2605e46854d138846109c2818321063e1372685c49512c20fbc1f883e703361ce40618cf98222037c1c38a009667126c4b449758c6e0e8c2c6845d0e6b2914335429b8e6a25f2127c969049e127442c424f92ea10a42118cf9049e244c2ad894d0a9e25c44b4848d12ca0eec2ae889f1a1625b4303829b117e07542838053092a258431c8b329a2310fc688424f92ea15741b4824f1a2625e2688c21708f1093e12788dd113e25d42a7855b12e225344b4849d091a216457a89648e6b021c042842708521a84593866506c90a9606f847e849f0a94127894c854b156c4ba424f9a22108c67c842912ea181c127897d0d4e01f40438369054a09cc44f82b91a1a2164029831308df25f41b48087010a23e41b3833505d20dec0f78c54849f01f40438369054a19a421384290d421cd4127846e9a2733e44ba808700fa108c2148607064a0a92688c9750aba227c17c8d0f90b2343624e89689a1715544ba4d0983f20b6a3f7c2af0fdd341e67e897c9a0b1f843364cfd884e10a467e4cf992ea33e42aa896c9a031e645404cf999f225d4680854f12e134062bf8d009463141c1dd8a3115013406680855b1299340668089611a0712544b44d0195020e8c3cf89690eb2127442c805307aa12341dd896488df25a4043808500fa108c2138323063a12741b281a1182e140c23784dc99ff12544b043c587de0fc421383e70852193c32483c50e6a25f267ec3570d4133e667c889e99f70a1450a4cf98aba25d267bc1831569062e0c589df08cd33d615980e105c133c621484270d3625f2676c37b13be28ca675c6370c6a260a671cce313661a9c48f4a219442292a674caf512b1286650c8a5485c713dc34d42db85c6186416d49f380a608844f9811499c71aac352892297132e243f144e781d2139a670c5c918553376452828d1339335e2dc85a9002533262c6852e998b1824309866c8fdf0d143f747b3818a1eca588c0bd162128862e48a208e4718d42cc81d50e452f6615e8bd88e0316641d18c248ccf26a419d88e487eb130c21f841484d315ec17481c904d20d9a1f9cb9f07ea0fcc33341898e020622602c72705bd2a2e146805305f20e04545874103f207d40f886eb0eaa046408b80c50be603a4558874d085e301265dc71118c5328653f8a7c99370d544454c91865a0cbc34f8665005d323e283863f03f2150c3d687a70e621fcc523ca4714bd315e08b872705c52a2e5458220894707e43218053094607e432180530e621c5c52f82e314a6088415881d7051609e455844cb953a132c33e4b478c8232822c0c6ab0b012b660618c568f571aa464745df851e32422dfc2f315b116ee0f28b4687db19043d542ab8b760fb42df42a7854e01ec15545818522177a290c5210b01116631b845893f718f44fd4bcf85ee)) (q (ReplayFast.packedGroup 6 0x1d1c4e48a2f0562271a4ebc8e30676127c4c08493131a10fc4a988a505e61b944cd854d0a9e266466e83a3062e23fc157865306f61cf439f826313760c142318137826e1172372c1f905e60cec18b832511fe23144f689d70fdd1b8e31b89e315b500b601683b884d304d402c88e3114a246419d82f3064e267c3538be3062a09a413f88ff0e7a33b415789d51332297c370c54d13351ad63f5874713d9032635a86e10191174e0e5852a84d327b45f140ef93b6275419d81f914be2344684827b05620acc0b285d301de1b8c37282690d5d16a62d4801100121e224e4c2dd05be03ac4e44a47875214aa468c9d5140e291a184c33b066a2342134c6d50516006a101c0df17a507261018a710a2a09a418481c8853f1a4c23f83bb129d083e01f804100fe020414f820f06cd348e4ca8649132a228c4c8898f11860bbe2838c30854b1df415282ee9a0f0a342474c7986262332517cbf11a4a0df469483829457141c610405980b226822efcc7907a901e622380a508f9016602c80790926127c24c899b131a254c4c08d07145631240f78a2f0bbe305a517c1cb03ca266431c8507074628bc5164811887e0e8c4088a9a9a431a9c6904d078926263424f8953077612644c080df15a21e0c3838b438ab215744cc8a9b13391eae4ce850715361a16383862683bb07740f180148bbf032c069801485df281c17744bb81a60b3a177c77d13b611e430e86210d1e0bbc2a1405780ae064c090418d831a341a118c61b0d0a150202cc9a100b2246208ec6391a6901662498499131a260402c899f0d4e192408e8c17017203441fa8882823b01644cf86490d4e01e44cd8493131a127c4a983bb0932260415c82310986220c5f1811d1a46037c0788ad10efe1f84519899903d6077c00a4231839618dc21f899b077619bc20787df13321df40ef8ad101be2d0a02cc493131a12644c0843f00f2266c24f89530776229419288c500b21aa44ce8555133218e428383a303aa085c29584790f2e1a046374059862e00bc19a80791336124c4c6849f12a60eec24c89810976183431c899900b2046c62481ef0aaa150c118899c80b3016460b44bb914a0c94462827f062e00bc19a8653064e220c03c899b0926263424f8953077612644c08d390976130469e8c170172046c5008c4903de09b465983671332055c2aa899d0b921eac62f85850bbe2fa269ec99b0776072c69e87f70eca2b4406f8b4994022d246244d3d866a194c417893712ce1b3c65f868f0d1a267427285cf0aaa28544cc81850a0e0e8c1bf89e10a5534e618b802f0926263424c8981087e01e44cd849f12a634e405c811b08c231243b881ef140e32cc36789991a7715544ce4d3992a6305c0e5840f133201660f581df002a03c45008c4904da0162207c5070746103c2954d23940231241368d229a6f267466e848e9a6b0e8c10b4d33893225fa698c37b06fa0a2c0c4408f811e0622697c8871a5b0eec43c4d2b806211c202cc2b905d60c5c1b38059059d348e06882b905d6348c0904d2985161f8a692c17d030a1afa592c41d1649241601b803b15a220aa03cc5531209016603c816d0242009c02c4d2381a20c541678367004e3492482c54f1232127c24c854d1a46124c4d0898d12a626044418999133a337421f86a9120a305c0e58d29133e192426189749a531aa41d18639062e0c9401788c5066a04e62c88b0b0f421e7c3a3872513d20dfc126813908c5241606580d30236241400a4d23893e124c1938315123200bc2a78d229a4f1e742974d2580f20162691c54d134226344b38937105e254c4cc899f133a337447a83350b89348632483f4823b04740c9846e9a3f262c31e897e8417003c1054d1d92ba18f44a84d1b911a18f44404d19819e036c5cf4d17922e0be44514d0b8012004c6854d158cc2198c0094d13936618f44c94d0f936a18ec4d6480f901e2682686c9b50c7a2652685c0110f8d341e0c9808881fb002407e4d03912219144514cff8cb21a721d8c6630761137666f862f09b933f619685c109be1a8267cc85d0c82218a07accdf0c5e0ba4175820d01ea0222678c4f30d45335e61a866c958b2b1431d863f11cd3336491863f11a532ae434863d10b925e64bc863b0c7a26422b1c563142930ce32c869a96eb169429d47db8cc21f6a593c4d3164d2cce004801100261ed21dac0110012004c00a43b1876a0ec41fc801100260e52593c5b514710d3e2ed834e947f0b0451f420b841608b2561c0df022d2a2e009878894ff184c30486ab0de128ee4bc8029117d288e5c58210929b25344a9848d1225227e2448495113d285e4cc8a81133525e64bc89ae92fb037c177c1ef065a0bba4bcc641132d25c6355899c92db266c4b4c64311c525964c289618c8225fa4a6c4910936227a429c74910a515a648b864112390f962b483e49253220432088869227255c320895091f326ac46ec641132522fe45486411145227e4cd887d8c82263242cc98f0c82268a3a4c6430e91214e473864513212086474864513251fa6474864313550a5614a89948f0b230c32088c88e9319044704739891212544c6864511c50a5632089ac8047008c14a47098046335a07ec02301f919ae0118caa8013008c004401180460042009c0230025026e011809a8c5f008c3f445058046285a26ec0231475) (ReplayFast.packedGroup 6 0x349c32486530fc5349e04f8b610fee0b543b28ad0999301f46418c5b9172212a617c28718b52cfe4ca898f05f6264a557c9db0a0e2c7455786bc96632cc423e4af789362542523ca330b32075469347338c6e1cca4f7c637134a22241d187338986302427045c58c6e0e8c2c68c2f1991151e2cb8ade89c318dc4f7407d990601f21b3c43f07cd0bee2c6882480fb0b440db834306ce084c2ae855f05f6219442a87330aa6218c2708867064a12342ac884910ba21842c8807c89c3215c42886490c6e027c41287f10b26160c3f0875f079b12e43374367857206dc1a18369108e1714433848d0936217442a843f0bf2218c2a7854d04162194430828d151205b4116820d800a2cfa0b6c84710ce126c42a848d10ba10fc2a788650a9a218454481cb074618e415c867f10ae21443fd845703de08342a38317109a194c1e68a0106ce05b404b84b709a6131c22e8af70ee21dec3bb8633140e1c5c4e284550d1e0874294852b014613840258a46879b072c06f83251092164458587970f421e6c3be87170f862b4410e83cd0bf52a261d18639064a305c42480b90b22075454445f98686126c42a848d10ba211c15c853d0bf221946aa855501be218467dca0113f70bb413681ef042232cc0de80848bf30d0c246885d093621541dd843f108e0ae442b88510ff60a342e482bf0f7e33ec17689fb01be139449e8ad103ee1e0c38385f899f717241dd81ef0a8a1e9c3f98b3519f517160db83431a9e218c24d854f10ca0a34246886510aa215c42887fb10ba17146abc54d10c1353e3248637057206dc1a1845905da037c6aa8865051a027c2e48d4f186e1fc442685950fc22cec4248323108935562ad848d0aaa215442e88610776354e08e8ad09a9f2094634c3130b2a212222cc6490c6e07bc63487970fbe19bc33684c3108a0c8c424859508b22194690c55510c131a64ed8a07013e21942ad848d0aaa215442e8a2d10c117e61dd85c90ca217e42fa853f080210bc2868a14927b172449e4c278b1a2a02510c59513cf172461b41b7836e0cd41a1849d0fc5224e31c8892927b0eec5688c690a89224e0ea87ed8b2228823f1c84d062e219a255c893062a21aa22cc599127906de64181b68797264c4128990836f12ac0e586370c920cd442687ed062a2114261866f0fca1e6c15d833b10960dac19682e903de06f40db88470aba157c0f2886510aa2c2c43041b7865a0cec4258a0101be072c31b8649098619bc3f287750fd61c5c3ef877d0486084c0db87c703da03e42ab885d10aa10fc22e847d079608720dbc1cb0c6e1924261866f0fca1e6c3ba87eb0e4a215c42887fb0686005c0f588610e46166402f82490fc6279c05f89c70a1606dc22c44ab866a213418a8845184e0d0a096c4ab088604b2613c33b1096305c05c8d2093cf309c4f34d219a42352e246885c98f30c5c63c47ed866a1fb4641c49d06851fb6426831310910d0e33f836900b20d0c452885f0abe15744a9899d0d52320c1438d4b133e351c18b8327005e2d4c2a986530fd9352e4ce86370b2a119c2a985590fca1e6c50b4c83918a2f8c1928313133e00bc2ac890d143b0e8c4cc434386d219fc02c885f08ae0be41a18d4f118a09fc1098c83133e0c9c44181a516a6030c1bc87410dd6308c50e8952990719fc1b4805910be0be41a18d4f118a09fc31b86a719060dec676873f13321f846a587029aa3061c3684d4f864a0c8c641899e9a9b15544cc4d4b8b2a34ea1a1c3690cfe016442f82f9066a23fc18b8313062a267c462888316a618dc353864904fe130c1a147cd8f9a222a6a4c55511c92f4e0628bd28f9b035c3e64d47866a2db618b802e943b28743548b6c943b0c5c47f86530306229413f83790e7e1be439e8a07105e24dc33480970d1a12dc50e8bc1028a04a402f80630ab6324c4ce4d458a9e266a6a1c49112a53506058889097ff1bac5ff4d3f93762aca69ecc1f179928761c18a1d02852ace3058ab29a7309fc40b4d3581860be437486eb0df226ec3a0814508be0e0c1be8bf117ce0084202827f18b134a619a8cfb862e21322a0c25b0a81330e1338cfa99071a9c4418b530dc7130c3714bd3808e04625a1c7070dd9291e2c7850880b301644d04a1983f2330a3d5ca1914bd016624c8059133e24641348493131a26045a187df093e291c3d54b758986220a5a1c6370d4e2b6c23384c317c616542404a4792a6276c5a147ab8aa6266a02cc49900b10afe2e489db140e320a02cc05911c609a4249849f131a0c5c47f85591332254c4c0843f0ca60abc31c87aa81970afc06582ce8f57154c2ae87ab13351a1628386848a27144c5ba49fd8b22317a118c6350d4e0bcc146858d031506a6179833b046206a2294c5290c1a14ba4f1c77108b908c611889e30c3e297a4f1c5c9013e08c4501827a8d23194c3f789fd0d1d08c639587f30e5a1c1c0fc8231013d06a619d85c90d221fe43fa87310e0e06a24ebc1f915cd27260fc87ee8dcb075c5234269893209a2370c1f9145909a6134805911c6229448c89811106124c24f898d12a6275c4e486370c72267c4cc86e50dc1275e179833b0d521a9c4ce899f0a9e266c2df83bb0d02311c157831711fd2726249898d114a238c179833b130220bc49b896713ae267c26186e315b634840c2817d0fbe1fac06380bf13aa))) (q (q (ReplayFast.packedGroup 6 0x1534472433d80fa14f419e8335005e192417d854d06fd0cf62c6828d0c9218dc33687eb0e8e0e0c5f387e50f361dd438b833f067a0cec45e8aa50d22088401c8b888d2300d40868ba307c915962b281c88b9b19243ef87eb140e1d1c3468ad706f60df42e6815d052206222b2c637025e243403e856519060a341bd873f0fc2119c2c68d568acb0cec1a18565093a212a2b2c335065a1924486807d068600bc16082e903de0c5424e828d108a13843f587170436072c60b80b907ea352a273c0530441039619d86490c6e01f40728bf106fa2f9c0bf86d90f261a4427387df08ce19bc25f8a150aca1a343fc87f50e621c1c13d44e793aa23442738d088d2318dc25c84410cde1f7c4ea8d09020a1052072c6490c6e1cf439f89d5140e23443f08d090d1a19bc07480e50b9e12fc25c871a87cb01340298a94868f0d1c5058ba4825f243409783e5115a26c44d681a911d50f96097890d0c6e19241f28891115622a419d809f0fe21f8466084e108ef21ac1f9c323111d0f96097890d0c6e01f41f98973128626ac474833b03f211dc37188890d22147c18a802f0fde24c4157872913aa12fc25c87370fc21cf44f6864906060f94233469180fa0cec4d584770dc619243c08be488ef07e419d89731076192431b807d0d6a00bc34887ef12622754261873d08ed1ad618a83131112232c35a84e088ef2fc41be815d1a6103be19d873d0e8227544ed88d10e22342458f847701dd0fce31b807d07e6239c14686490c6e29440c5873f0b2a1f8446484e10646221a1f9c1a90b920fc44588d07062600ba097c90d025e22b41f988a88ddf1bbc08947ed830e013c55f43f391561724324863718b619b43ef8a070d9e00bc18983f1111d04be097890d00fa0fcc4d689ab0c6e192417d8887062a0c8c01788c9066a27b44ef8cc087e704bc486807d07e626c432487ed005e0cd437188890646232c13f89ed0f021d042ab86eb0e222e544ac46e383061b8a3f6c313119609fc3c0855712b2014c5b287eb09c21f8e18a88888f030bbc4d243f3825e243403e828d091e00bc1f987808f63308c53189fe8f0325dc41f8c791126269c2ab895b00a62d945b38b0687e7172431b864905f60fc41e5c313062a21b21bfc31511090bee4ff822f93be13820edc1db03fd080e14687fc825f04bc0e4cc83108d04be1a1807d093a219c43288630c6e0a3468385c9109a31a461b402580c20764024802516e502de07b812f016d04e616780b9105101f61b4807d05f20bd46a08343091a126c101855d0aa615640e486a90271072615c8103135625644c989a5077618e41d1850707da07bc1768b5901be305c56881cb14dd04e61a181c9040615642a98325093604e44ab88bb12aa172461787bf140e0c5c367802e82730da403e82f905ea35041a181c9040615642a983250aba123415c822f182e0c5c0e58229005e0c9c176833501be0bec4d18991119230f44438639074610fc09c42fb866a2cd43fb87f50eca1d5c5fd87e2845f0da403e82f905ea35040818343039212341018aa30ab2154c192855d057202e45ac81ef062e00bc19a822f134626443d88c3d14ea060c549422f866a194c59a8b610fea0eec3ab87e284070d0c1b4807d05f20bd46a081c90936123415c8b191a2e226c10188ab0d5208ba101c43f0a9e155445488a707760fb453a81ef0ee2080c176422f80fa0be41a1836905ea35040e4849b1136123468b8b19045e109453a877b0e8e0c5c0178335064a0c9c447886b050e060c1bf422f91360ae445483bb0fda0cb417d82ed01be0c5c568802f0f0208ba17dc32d03de2d84107c65316d907261b4807d05f20bd46a082b90cfe083c1a188250aba157c2a9890d0796255c4ac895b0c22192417d89551436305c0e4848d12a210fc65b83f310f1243635386a913610fce18a80cd01ae0fca1e5c07d068620942ac83ca8fdb0ae450082e901be07bc49e43cb868601f4412836905f20bd46a0855d0aa624341e58c170396078452289ad134e233431c82870fd9291631b86490b8a268c61d88c70b922b3c61b490d935626c44d28a330746232c1898323005e243444443cb80fa0d0c4128553091a0f2a414c6370b1a0e8c33687e50eea1e6c30743cb8172040c2ae836905f20bd46a08aa3079626544d68add134d0f2e05c86490796263c1fa88288797192431b858d074619b41e58a45143d20961b482f905ea350445686a70c9220942a78d5b893635662a68d25913622ac31b88a70fae0e8c2e2866d03961f9460b87750f3602e430748258c921a9c1b482f9115220942ad8555091a226c4538d1719f728cc1d1888f1a4e0c8c4354825915218dc455882518b722ac32486a70b2a223c191831310d600bc270833514791cce269867c80fb01f435483430e66320c62d855d10c91cce24e88650ab615742a78555091a2154423886310c221746aa82b901be33ea232c58d0746138426187e50b8a1dd43cd85250c42142c23280c7017e00044e38d25185906de3248732826f149430786230c4204dc182407d868601f40db849d0aa6316a6a7cb9b0331349e21f8732836f320c0db4d018abe2542519ca330b3233263f2879b15012cfe61785911a021f023f1c9930b92263c31c8c2f167e0c9446141b7999201f40db83431096218c2af88550aba2194246885d0776) (ReplayFast.packedGroup 6 0xc9443c88bb0306030c13f81d506f21d04388831b11b233dc246895086370ae45a642158686039403e8317005e0cd418d8347055e0cd410a8053064e2e8413f88170e1a27542468aa111010c6e18d8347864e0c9444288c70306308c13f8a64863717941938325063621bc43a87ff10da12341a3888086370e8c0618c230dd226ec3cc8a7514f212345a040478636011a1cbc8bb0e1216a2023c959051a1aa44aa881d124a02a4072807d008e236419d83970e7a1d044ea8263140e1c445e38317005e194c1578bc30fde290c3478aa1060a07c407084a915fd011e3088959051a1aa44aa881d124a252c054834301ca01f42b0848d0a7a2bdc6a3843f05360dec023804d0e7a1cfc3be8a07062e00bc329824518061a3c62184e5164a2b4218dc0a901ca01f41a1843b01ca14bc4d2828d0d520d0c03e87b1072e221439e831b13aa00bc52180e9091a263a297c0e500fa14bc18b802f042a0c9c44442158676060c0618c230dce1ba437589d513761e643a087ef163608541bc45f9984617565318b7c8a5f0e8c19d805300fa1aa4146837b182a1cfc3a087b30eaa0f641ea838f0e36175221dc053087626944728d47053510ee21d88e90d521ec4653443b891a351c029829b1076250c4c9834711960c8c44480c30803308c3b98a74868f0e8c31c805304fe075440b83a916ca1c3c3a0875b0ef61e843d9837907b2287c295852f030e100421980bd0a161d1214dc6a9051a10ea106c53d0ac102a664180a882db09fc0ea87ab055e2db2054c0a90aaa0d0c07280a9064a212442a807d10c218e41d1816d109606a42a788628353141c13f81d5053629520b6c86110aa153c1a382b910c612346aa885d01be27ea054c34302da02a42a6849d10ca212c0d48862815305b41a180e5093a02a20d4c6a9035102a643287fb10a2215c42a884b10c21aa46948317015221320b6c34301ca19a41b4849d10ca2154354828d1a520ae424685f910ba218c2a6843f02da082c430822d041a2a22097caf5135903961a1812f01ca2c1c6418867115a01f424d895b0d6623ac57a854f13591ace3598555134d1ace1d180530a9e26b41aa888b160e0c8c1dd88cd07aa09fc5b2875a81cb04bc1a180e509360d0c44d85df8c921a9c2a788a90aaa12344538cfb11450396097854f0686126c097855501c9116638b827f0ec603be3a386c70e2e2f9c5e286d118862c82072c0ef025e11641a185e5091a03922c7c5df163d039607289a312aa263c0c5caf511c90396353818b12ae252c46c8925103a03920c5c58f087e1924353863700fa014c1d18c130d6620dc4b7893f11ce03a40c58c290b2e161c05e80c50ec214244e381f10562073c10f87170dfd1ace35386370746291c029843f0c922bd41dd88db11aa22c408e83d506262b443a8875b0ea600bc50387470f66300c65f86b28b1f1a9c4c8896311c220ac49980e488b303bc22c858e8d672f9c621458f80fa1a9c3718343091a1acc29686490c6e163c0c446b392aa1ad402988c704fe27b4333c3a90e81163e32486a70b1e255c2838c31064622ea2c7c43f0c921a9c31b80530746291c19188c9077604741ea858f15a1062621f888710f22214697818900a60e8c1ea858f81be2abc3a8452d9a460c8c4404459866a00bc19686490d4e01f41a18a01091a037c0ae8315110a22040c4c43f110e21e4697811d08f905760c180c30dde1382077c12f0aaa04bc2a7812f0ab604bc22c852d0686123424e86490d4e01f443187fb10a2215c425886110aa217407783a307760dec1be8bf11a4e323c145815d0311116629686a70686127415c88631aaa037c22c82ec8a5b155419a802f0676192435383430cfe163c2a7852c8b1f199c18a886f091a156c47088d90746349a296c32d06860d1e24e8a0110c6037c6aa433d82fe2f2211dc3a318ba23c4387412f867a0d0c03e890d025e22b411d83470a5a23ac4d8858f0a9a269a2c7c28d00fa0dec3a087110e7a281c13189d5128a20fc5e3858f0fae00bc32982af17861fbc52183050d1e07c407086b28faf163c3e6c31511151ef644580cd0f991c6e146807d06f61d043888bc70eaa1cf44ea805307460f642f3842f13862f322eac6390e7e1e6439e89d5074610bc29286231799163e3a086eb0686308c2b5c49b12b514b64d8828d0936256c029843b957a0ea6375871116b90d1e4d8828d065a0cd419d802f11d60aec50082e90936037c0f7831512b62c544f9423b867a320c43340a9855e194c146807d06f61cf439f874313aa098c50387990eae2e143f78a6d14860c0c182868d0d1e07c421d84a901520d1c2c7859104750d1e53e85fb03ae10bc21685c6867b04bc486833d11560d1c2b2834283170cec324863700fa19b4626818b0fbe1f940bf818704f22754503879b0db21b4469e868d0f7a0ea40eb85d50ad614b22b2c973107618dc2a6849b134a25641d18a4711960c8c4448183098634d461143479906219219ec12f121a159419e8343068e153403e86e310d6192431b87d70cda1fac3a3837b050e0fca1a3c6490676356c448433d8c9224341468347121a1594097833d0e351fde3f587e50fce1c5c3ba875704421a442fd47819942317238dc64905f60a3431b807d06f61cfc3f08cc108ce16342a688c70d6b0c8c442433d921a159419e812e867f)) (q (ReplayFast.packedGroup 6 0x1d043a187990e221d5c2948223079e17ea2f6c27f0bd909a637186e104d2126433f83691142154c3788984835b18d4353863b03591c2635489fc84d31b8410986e30cfe0da438482690c7a124c6994709893a1b8237fc6350a0e14ac3ce866e8de318ec24e80588dc31b8c343c82d10b518fe06981eb059d00ee01d80390a85183e2cb852486870bd46028112821f043c33f80470c7618f41a1843b9336154c4524343891a228c2a98978861317cc0ed410f8612043c1a1863f11c5043e18486e305f2043c2f2867f008e18fc56285510a9a10ec46c452183aa1e0211dc0c30746308c11d86e9039e075c4dd879908c6183c22085208bf300240098b9e87e31b1c6114309861212342488953021e0c5c01783350dfd0c2633f86a90dc6043c023863d062e00bc17c83271a3617e4370410f808e18fc33f810f158a0c242a9889086130da4371810f008e18fc209867f158a23ac354828d07e20c241bd873f0fc229fc19f43f18d521b8c02386130c7e043c47582fb062a21ba087c5e5008e18f430986a9021e0fc42a988a3115a12446ac43f1821e0ae4023863b0c261aa433f8d0f12f222a42488957015215644d1410f808e184c30486e30d520be41f8802f066a1a1c37884910dfe21e44ad8323021e22ea37fc6e305f2014c14d46f1805e0cd431e86090d5219fc4ca8d1b021e1bbe19188c287e30c5435486e3008e184c1f8868705f21824445810f0dfd1a1e17d835487e30c5435486e3008e184c33f863d0dde124415c832d05d6037c17481ef0de21a1c304888b07e21bfe189886c8de30be414682fb018627cc4ad46ef8c26265417d83151a351b8e023863d0dc61274372c49313191b8e023867f165632aa370caf7101d128e13a8cc281830bdc25140258182009201ac41b00691b3e3208a3089e3161427846b58c86275a1f2c645197900961d38024806b00d41f2440f8c72103a346c63514ad195635386e2857f18ec15f429f8c820a7a284c3930a1117b63538cec8ba719045fa44f18caa13c22e6c2f31431139631c86e485871914370420b8586082a247c641196502de16280b6882730446a043678c820d9a107c641145900b6209802c81f70ae45ec403f807e03ec0444185830a0e0a089c1830186044a09bc8050d1622da087c28714b23302047c035011d03962e48c2b051a06b203ecaa1183631b2023c0470ab2011c09b80e5134601f408740e58aa6011a03ec13701ca01f41b48325062e30ec247802e826f0394023820f09ca157409b45a98306030c5d78a7489cb154c2af8956826f0e8c023807d0aa626ac35485530c720da41928d47187a23242c88317005e194c1bd873d0e7e098c4dd8799026e2cda232c49d10c5083e072804708ca15741a1848d008e01f410784e51a0216a4354855f12b116a62af88d912b20cec2e485cd0c3e194c550802f0e5a0c4c2d445738ae614722e6c33b0d1a1fd419285a98eae30bc45d44e5841e01f427285a901d231b43c38731062e290c01745a98c7223a465380c31021083e1a1849b0b5225641928d470d5222ec1438591041e317a2d4c4e5041e14be21f83a30a0e18e413e831b01721e5c2e98c1689cb264c35485c9064a1392232c0e50686119402344e5967e230a232c55d0936127442a88650d5217241928b3f109109f621f863914ea0c6c3b840e584fa039218dc3bb0efa2b2c557427d8aba011a0edc17f1aa106b62e4858d0c92119c04a8ce118161f7c148827d0836276c5038ae90d1a00e40d6833b03b504e638581fe81cb2434023807d01ca04e44d889a508ca00bc19a86e306362f92232c9a5008e0c4c465831b86360dfe2a989aa86370d0c519849b12b104e60728047121a01f41a18139005e0c6c4d3837f0aa6268a1bfc3350dc60da424786b518750c6e023890d00fa18e41bf84e50c7200bc19a8653008e01f41a186f10fbe1fac3f28a070e8e1d54346837b06fa17b4232849b063511961d18829021a0f621bfc02f0ca6172436787f90fe21fd43a387e10eae2df461786f1119a0c8c4454139921a0da41898139134e231c61d863719821fac3a3838303060dfa09cc90d0272126c486846509cb154c4d6446585761924054831b8aa6255a09cc313062a126c09c40e5921a0d0c072802f06361274432431b86860c6c24e886086370d0c24e8639066a194c023821300fa0d0c43387fb10a2215c18d87df0b9a126c5038855048a119218dc6f110cd039624d82bb01c904e609c895b12aa22ec1438ce0827304e44458885146621b209cc5c90272269c463863707e104e62e48b3f119a1924270858d19910396486849d10ce215443288610c9202a609c81cb0b89011e05485550152011c072807d062e00bc455854d11522e5c24740a9808e0d0c072831b064e21ac054849b1136229c03e848d11460e8c31c8183018625043bd86c70226037c07488910572153c17688a903de32ca18dc34301ca011c054807d062e00bc19a88ab0d52229c31c849b11360e8c57680c3150e26f44a041c9813e280c54d40a98392011e1a1849b0152039403e8047042b15542a6821512ae2564146848f16d908562a68327062e0c9401782151112341c4434215866a060c61185f90dd61aa43a08c671195011e054834301ca01f40238215062e00bc19a8317005e0c6c4aa434780220024545431b864e) (ReplayFast.packedGroup 6 0x1c244cd410f81ca156407281ad0aba260408780470c760dfa0d6c0e50b1600e433f848d0aa617b44bc804712fe260c4c28317005e194c2b286a9039103960728489035a09a44c080470c763512134c0e5035a122415241ad891a03962c5803904d206b418b802f01ca2294451863d008e085624a88a081cb155410a83c513ee039410ac55505f2085424a829b0a9a341c4c241ad8b1600e41348317005e06b44fb8617114a0be4029832716a626642f08381864a2312072c32700a60be42ef8b5319ba0e0407287410dd61c4410c8a3511c51a9e47285e1116119564c785e11185185e24a81ac8c1322044378af5110d06b608185ed035a12821e2c6e1078917b633f8d1d008e253a0d6c67f035a1aa414d8475008e22844c182f900a60c944608b7b0bc309fc65d881685371b840238986835b19fc14d8475008e2284029832711420be44c1887f030606b419288c085371b8402388a112fe261c0298b79051a0be467b829b11bd177e354899c8b17351c01c45658aba261a2a3ca7317a602f435d452d8b3a162c3b342f18d8e1c5c1788114866b12e42208414835b07540d642038d8a1dac21940398072267c01c820305df12544c442038cfe011c2468d0c807300e42ac820281b7036c5ea4203866a080c01c826905de00bc452854d05f2266c2aa8d3685df153445282ef0912148e4a9898d11c62bd44cd44678a1a14fa177c31508ce2d4c35382ef06fa1d043758711114a254c029831316060862233c315065a2294500831301be231413f82f90d4e2d4c5a88abe839f03a40e7441980a60a3411041cf93aa1df40e7441380a6060c55f433b86d20bd42094335892a080e10180391302043c69d42ef85f22292101c03904d20cec01783350ab20bbc2aa84190406228220cc6a7021e011c455863b0aca26aa19dc55906760bbc2aa84191142080c20cc10f0caa1f8a101c6490d4e261c101854d13090cee33f832d0676106446f810f008e11d447444198ab20bbc20c88a11136043c2ef88aa883310640c186a7091a15543708047129e261c0298a01051a10ee06f8abe883312342aa86e1008e0c5443f42ef85f2209445042918e7a0df2118c8a51522266a10fc291085e321a072cbff022d00e601c80e5133d06b613f8a8e81cb12540724039807206b407242178efa0f9a0e7cc75154106b624a8998807300e407281ad092a10ea0d6c495035a26740dbc55d114900e607289f7036e039401c8495019e08c447140cf9336153c4ce4039807212240724039836e039401c8495110609a417c8315005e0cd42f68be2807300e424a8936807309a40c1805305f21a9c0678a8f007209e4145807107b60f7c1f0849517d1033e13482f90206072c0ea8467182e232406d80cf04161e4201cc18300a60be435381cf01be148c08b803908321bb20e7c2b914020bb419681ef06fa273410f41b784d20be431a86490d4e039431d82ef091206dc492881d11b2254419d80e91a121ca44ea872b0fc21cf43f9866d0d622f9c5f8854715ad06de13486a70a0e18ec29e8213039e085c0db852d15ea163e24a88e2842f014c1c7838d0b1e23520e7c421083e258c56988da836f06dc31d86490d4e073c57a880b042d073e0db81cf03ae060c31d82f90c6a1a9c470882b067603040fc8c4d06fa1fac2cb85870e7a17844ea876105ba0acc4e341b78306014c17c86a70c12236c46a880b036e2382304c33b14a627341be42ef81ca27dc072848905dd148e0c182f90c6a19243538c97157e045c14586e90fc2182433642ef84d2039430b86a70c920bbc24a8be30d4e259c1348053039618ec29e86490a4620bc49b82168a4709a417c821308ce348a10bc3bb039e075c17c863503061b8c33686b10bc2148c2cb87610722085c4e380e308f91b8e3ef87eb13b61d1c3b7820e8c2f125424489530d4e19241778be312ce24dc0c185070c760be430b803b16862ea230bc1b71319182635885e10b2e327a1ffc6350742165c1ff89388bab12942228478836f0eec029850705f21a9c0c18a8f04f20a2c0db84bd098a1754373870d180e045c10f81f31885175631d86a713b6281c29f85cf15be327c56b41b78306014c17c86350c921a9c37f8adb074e1f7c3f589db0e8e1b1c1078a2f022e07cc5b740e5836e03942ea863b0c12154c4c24609821e12020dbc0e50baa26044cf88a5133218244a982430d4e185c1d181b717c518264a986a70c120e8c52388c48bab03941e2c04713010a964c0810f13390396152855d054a039424686e081cb011c4c18047131218d44c3890d0aa603944c242a584d20f1433f82a508eb153c2468978854b09a41e28047129e26244c188a1054a237c246897f15ea153c4c242a584d2011c45082f90c6a192435380530a9e12344c2897f05de0eec460832310fe060c189802f066a2df464b873d063611d4152446784d2060c60b8313017200bc2ea8118878b24341e28467021e011c4d288ab13622564309861703aa232c19189ee88cf24344c489831142261c324863503aa1634460832310fe2f6c4ff43c5921a119c30486150c760f144c388ab135615944d843c5821e253c4c48983114216341e2852688cf2434023894f1312260c45089870c6a163462e870f0fc2119a370c67f1a3e043c6894185851606121cac031072917ee2c881d50e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x6fe196833106660cbc471815f8206290434f869d09be13bc0af82b914022d5c07f82e9182e003c137854902e708a4108415f91c210fc553886f02be0c8c458415f8c9e057c448843f154e202c46a88db067618dc13f817311d21654336801f141d05ce40588d511b60cec2ad85db11b2239c029836708b21e1a0afc55d0ab2154c47488e50abe239c54f88d90fbe1df41b3412385f20a3431b866d0fd61d1c1c187e50eea2a9434882f1018a03ba048c52b066a285200fc6370c9e19b43f287750fd61c940c381db0d9602cc1258091003d02ce3278637047208dc2f985de80330cb4023801912f619940598967008e25ec332841f083a18dc5208963087e0c5443d80c3098632d43098ab68033011c1b480190d5602cc33286ff19c6156c091895c8167011c1b480b319c6156c4ae855d115e048e18a888d0186130c61186e91376117c1d1876281670dd41b786ab057618dc196845702060c54189869f0d3a057c007826b061a048c0598a0102e6030c26181430df61bac3ba8ad5037e26742ae855b114a29cc4a941bf9482264c35d855b14e625420b9c69d0e36220c4448a410936176c0b8c60910f1057e15d815f061a09ac00381bf1731057e2598172826f035c3e28ae3173d04b6499882b142901d625f8742803300640c183cb0032060c15d832d008e040c12180750d62057c2398315111a21bc50082e915721a74120830c812312fc202845c80eb04b400c836d06e2061c0bf818305fa0cb40238337012204dc0b8863704ce0f3432280e90daa01d436286d90f1e1c64364876b09d21f443c3877f0f061b1c398872513761c140f885950b3a14b42198beb116e0e3c1c6855b021a0f4c49241f18c6e099c33686710c3e12fc170801f03e208f20dac9a1026312344cb412d80320dc40c3817f03060bf431b804702621c6c2ca817106a206d41e68267034204b418a8874825b095c09641b584be165461a4171862a1ffa0afc32d012104b63ae86c9003e1c7c3e0812c803f092c124801f00c904c600c8183030e05fc31b832d066e04c40af8137079a099c0d0831517e504de32280e908e60cdc0c3817f008e1f7c3be87d1120a2b4436a838f0f1e13a41ee83e3026d057e00c81830e3504de32280e9087e11cc19b836d030e18dc3ef87eb0fca27543be86c70eea1f444828339026e076c32684b9018a17cc60f81b50f9504c6023818301231ac435440198206011c00c809105ea0be419d82190986030c1b582fd0262191c33286ff09c2210c2ca87eb0dfa050c0a2815f02e2017c1a841318986030c31b832d026210fc56a8cb70ef21dc43bd86130c9619342ce877d0dfa050c0af8a0101be1dbc34941318986030c09a824305fa0cb428481310b2a19c43f587e70dfa1d5c0a1814502be017c096835082e3130c33887e70eae04b2098c2bb0de228fc174869d04820c340b880b3026212cc34f42418af2090210cc2fd062a12ac014888c825b097c2fa4091803218dc19682190186130c048843f15aa1de420a815d0ef61dd42ce864d006e037c0b180e90e8e1f943d584a30705024610c84c30186024400c8255050a086426182fd065a011c284812d0dc2058c0ae412d84aa130c06187eb0dfa050c0a2815f048e1b44379812d0ef1086600c8637065a011c3a283830e7a1cfc3be87e1079a099c3d882190b2a331433686470e120ce418a888d10de280406f869f09be1a4a19cc04706721f44074876f89d22b443c5838f0ebd1c26023870884331dbc38d874507061cfc3f083cd0e821c443758791062a08623d8c637097e16745b84219911221bc2ad821900a621e23d5ca0111a91e461c187410dd62ea439e877d008e0cdc19c87d101d213a455f878f009a1b523b7c74507061cfc3f080190c6e0cb4023876f0d511e0652088e08edf191c332866d136616643b1c55513511d1600c827f050e1c6a370c637079a1b843a1c59d0ce11c6e17e84ab062a157444441b58c2a06d41704709865a1aa237fc6650de322bc2ae89b28dc715644d446e184fe0a14143826717d61b84251855d10051b862ae88968d77157445146b18cca0c5444646a985fa0c5416e888d1482220a00cc0470206006417c86178626101e4678029111d006619683cb080e1cfc00c82550705101e26180c30c6e011c4dd8ad5080d006600c83ca880f1f8427086470626233c4628a411185006626180c3003202461c1873f13761f8455984e08033057401b84c30186101c3f587e50d8e1bf43ba8119028a117c0488019080a3162203c15d006e130c06184e10ce22acc3bd86c70dfa04640a280910032101c62c415d82ba187456c45ed879a1ac450a84bf0b2e19c22efc335080628522c5c52b0c6e0a341c1873f0e8226ec3f086eb079a32740d088b68a572eb45318be68a13210c417882b0cca29021e6c6370799068625f81a0879b19341e6437f86fe14242958c710a490f1632e84c717710dfe25c8bec85bb23f418a8880856b0b7416f81fd03f62ac2152c637082a1f2c15a85f282db05b4462429b97ce28520d6c2b916b2020c1368b571401011e01c84910072125c0d689810cfe203c02342698c922a7a0e4c1d50a5106b624d8038821f014c2f040e59336238c1dd81ce807303942ac80e50aba043c24a899d00720394087858b062e00bc24a8553064a194c4cc88c5050e) (q (ReplayFast.packedGroup 6 0x5ce15c88ad154607943de82ce826f071c0078cf2821b00240af8473026e043433286630cc22eec004832d08e605cc4d882b905d207bc50080df08ae040c4cf849b06aa256c445832309aa23341438069115a014c110871514d2045c0bc8375012d01a650082b900d105ce0818a010572210422b855d0aaa0d542ad888b04ae1282086c10300120cb40b982b905d228044cf869f0d3a2e2c2778549021a2e4a0b9c0090aba22b42ad86b312b504de00488eb00120cbc483813701d20cb434f84df0fa21e1c36381130f99057e0af832f065a011c22b810302e629dc10088e105e208f615c8a01047a1a7c174817716ae03fc27b8b8b182e0014007867d021a0c9440042f1808e29dc14dc45702060a1634e869f047a13dc2fe867c840305cc0af832d065e0802133c44108c1095600885f8848f075410d4201808e29dc0f88200848307340f986d68403011c53b8a4111c505ce004899500122c120afc02f062e057c004899e82bf002409b832d14820c5c4ca41378cb21994483412d83de123a03ac41f02bd007e53a8a8506cd00664b1812c80130cb40238019026e18b4323800912120cc4199832f11da011c4d08a0101be011c484894912f6210c31b8369002626cc671848d132e10fc553888d0646233c1438595003e19b43ef87eb0efa1d1c1c182f9115e2a4424d89af12f232b44ae40138ab611d42a7855502e5002609b86610cc618b400c832d08ae040c017832f00121aac1b7837506e601d4471899d0aba156c00982e880eb198433186470c5a18dc08180750426048c5718a01091a037c174849b03de080412a895900a61b0c08b420181862b644f989e4824718dc5a7880d11d2156c46c854f11ce1234470885301de0d9c26f812310de030c2618c230ee62b52091c43509aa091a077c3bb012304746a44075807e280424682e90936092c2ae806999a2043201fc8e90aba224201aca2b03aa32bc3d04009803200bc1998331026e191c316832d012203bc00480350bca0ba40f788a505f6220c1918240806b00240778091026e1984331862d065a115c08182e9133a156c009c4a1140203e424884850d4209bc2a48211007e178c00381bd002610dc300805b182e03740a58068801303bc09b862d065a024400c802f06660cc4323848d00ea280406f82e903de126c0ae82f9051a0bec00483fb006a21d43ff887b10f208042734009851a0be433086630c8e18b40048b331a2a00443c4873b0ed20e2c02981230442164c100403587f60c8c14682f90c6e00d45b28abf0fd6061c1e6866d193a16544034035806a014c60e88ba82bb179431b88a31136349421f854d154e22fc454886b07760fcc23e859513d501d63168ae30c8e18dc50080df0936092c17c815d04aa20ec4a189731326256444480530646232c13f84590fda1fac36c83cd00ea099c3b34255893618b41748a010cc2198c081854f0aaa095412b8d150022084404180fe84af10d426a824709de2d5c07f82cf000a003c19181ec84ab191c44089290311092e45588a31136153c2aa88bf115214bc45342478d42140c2ee818e840318dc38787110fc21d041e68c9d053503be09b862d065a02443238103152229c417580df01de00a42ae815d17ba0b3c4ce81cb03ca334a077c32d012204dc31682eb05d203bc24685e519a2040c086c577045213bc5ab8c1681df18b454886470aba126c24689ab132623e42ac89590a5e2692034c0690141024600c802f065e238c09b8661065e198c5a783fb1016235446d833b06660cc4323862d0c6e091c448848d11c210fc553886f09aa092c0bc818704aa02441e68c9d14290246198833d0e160dc421f8aa7065e0ccc3f582010122031408680ee84031fac38b86370b06335c55287f70b860804356425591220fec40588db11d2080c2ad843511b2153c281805311ce137c1dd8aad06cd092e44883fb1016235446d833b0c6e092c146858b070602f4062873f0e821f8438883cd193a066450a804d1789092e44883fb1016236c19d863711d2156c46c854f00a6239c1dd824b0cde09541c187410dd61d54539845b07a9095640588d511b60a2c2f68d488497014c3f587e50e8e1d545f3820307ad091e2ae855911d223942af80a911b1057e20e8c7d12c504de00c832d008e0da4017864f06620ccc197815f11da04dc67185551342156c23a854f02e712344d4895d135e14bc4cb4137808e268402388ed1402037c017848d132e10fc553888d0646233c09b88af04fe0be421f8aa7008e25244bd88430936257402987ed157e116436c801f0fd60f34296413791da0ae417481ef1522126c09b89af12ba336c0f289a90b321b3a0afc019005e0cbc1998331065a040c0af86ab0d3e1a7412382b9140207c40bb82e90a922d5c07f8b8b182e003c0b942478d3e137c34e88db11c62034405878111d22934277855d0ab6176c2ee85d9112223644738089169e014c1dd836701160fec3c18203037f1c141eb415f803200bc197833306620cb422b810302be06fc0f8823c84830be43278637133a0a344b388c50b2a19b43f587470fee0e0a07bca0105722a445388137016a03dc66d863303ca14741fb857519e108f615c82e914021a7c34e8b8b02ee152425084f30ab60fdc2f14137826a0ae45718a71173e04dc0f1c1e3182d07c650084850d3d) (ReplayFast.packedGroup 6 0xe8c2cc81c8835b05e421f864107760d9c23e83d709be04142158ad5096e140a0a2c49b12a2014c0a28993032f0a340b8c6670135051624d895100a6153c2aa8991131e0c8c461812384fe28ac5b287a080bf06b4108401b816618dc004801b08e6017c43a87ff10f621bc074812311121aac04d873d0e7e1d044ea87e10dd62a8416d8c9d03420f3415982b103ea1d843af89c703b62f4a091c55b0a9e05c202fc01b00be048c471405f803602cc023800900be048c47486ab01361cf439f877d0fc2051418a8c4f153e0cfa0a2c1a1079a236c46a8637193a1adc3c7843f08e6214c473849b11b20eec1b3847d026305942744123808e00240708315005d038632286370261026e355819680bf11cc00485e50ab6153c42980e1101a23640298091028a198c3308b4f0246017c34b8179013616cc2d686a6828b203434d85d90bba063c02f8b4f099217fc28140918a9e239c1dd847310a6137c0488c7c81c318dc0048047062a06ea00dc9d3016605140708971131a038447182130c6e002449b8967133a337400d837b0a7a1cfc3a087e10eaa32740d083cd0ec21d3c1e08d4300a6153450e83d48037084c31b893712ce20bc4ce8cdd13360dec0fc873d0e7e1d044ea87e10e22297c64e81a1079a006c15982b103310386004855b062a00bc32788e3126e259c4178953055e014c2a7896d133609ec0fc80e114be0a2c13c83770e521cb43978c570e6e1b04534830314a62f4c0d78ab084f7002432788e3055e20bc4b389370c6e25b44cd893101c2297c25c84bf051609e439489d50e6e1f8439e8bfd0dee19b450a8567180103860fc80530c6e00241108b2f0e1a1c3c38880e113aa276c4dd874114be09ec1bc86250562061c082846108c6100c25c83a5156217440cc4145816600240a2848d11c2264c355828d06f61cf439f89d50fc20b7432782af153e297c4c7854d13210bfe52f8c4b16450bee19483d48537193c4f68acf17b505162ad848d0a9e2544470899100a60b74546827f0ddd02ce059886b028a274c4418553110e190415c855d1112126c2ac8879110a14bc2c6864f0d9e00bc0f7828586ba0ba20a2c0b310d6157444486370012011c43781450c8a06e44368313037700bc098c64f026105164e980b38c6e00240a281bb08e60c54017864f053602cc1428be2816706ec2398315005e193c004829b087e126c17d8803112e227445584770d5616540ae80e301650bee18a802f0c9e0c8c23986370aa61564152827505eb232445d88c70f0a14ba13ac6ab159e0a1c13a42a588e626944ac89ab11f214ba14dc5e50aba156c12541bb8c6e002418a802f0c9e06ec5f188a50aba0a164ce86ab050e165413ac37b13be1c0a0ddc2b9091a1aec45189930ab2126c355898f015225420a2c6370012011c0a28473062a0c8c017864f03762244681813083770024327843f08e618dc02385530abe1564429813111aa202c46d803f1162236447286ab0b2a20a405e80b2826310fc23980e9055e0b7c59e83e50e521cbc20f83930e6e26ec3b28303060a241409841b98d560a1c2ca837b0e7a1cfc4ea87e115822a8203ec2af00f9051631b8315064600bc0958145091a23844618a5d132505165f1899d149e238a095c55d10ee1aea059c64f0c6e002433687df0fd61f9413187470eea0df41bd8b83030e09d40ed86f301660c0c18386190c4604ac25c82a482870ae466f4131895205842b681b909d21e2c2f98b9c806f0df41bd817f006d026e02f84350136181a02fc4d5176d00de0d083cd0b0100260988047006e0cb400482f9067622bc15c85530abe0ba44d7895d03de0fb4371400980be0a140238131001200dc4da832d0cf60c5c48489a1065e23b415c8a0105d2037c24d81ef0226257437685a90d8226a42ac8c51115e10644d9405f808e002401b89b514ee19f425b82850186060c0238131006e252400489b512f6210c1968317064a24244678331065e23b415c8a0105d2037c0f781130dd229a437c89bb0286051456a830105fe017c3068639139626a40dd8559039a22ba142c037008e22340238009006e0c9c4da41438306030c0a14131806e011c4d08037008e04c2135c69f19fe28fc55c817706321f6407f800f04d500de0238103001200dc17c825514ee0cec196845703e208f6142823c84ab00a4456415f91fe0cbc471410d8a3a18ca01bc15f006e0432077c55f094100de0238a7708e60cb422b810301de179411e803701de011c53b832d0d3a0c5c017833106660cbc46a880b064e21bc0c181130dd2238c526829a82c70fe412a403781d2238c074804714ee0cb467f832710de060c34f80df0f56058c01b80ef149a0c5c017833105361ba417a429b864a22c4193886f0186236c37c89bb053612dc269814502862d3c02f80630252158a14dc32710de030c33e8571169e2c9c472829b14ea154446c42f585ea15c427b8a3885eb0c9c4378b4f164e239414d855309362244178cc2311b10a6e43780c311ce2b7424d88d881df011c53b8473065a115c08180ef047a011c53b84730535095e1088201801e071c31984af08a903be077832d08e6095c0238a77087e1a7c19384df0402060c0618b4a84af214c51b8820840321bc1978b6c81df011c53b8473065a03a401f88e9146e1a7c473885309be156c46c80ef06cd))) (q (q (ReplayFast.packedGroup 6 0x1f40b8cb5701fe305c05a853318d504be21f82b90186060c0048559064a04bc0b8861112ae252c45d891312aa0a1c1bc8a670e7a1cfc3a081ef13b626ec3758ae708062e6c08985c30b96039c45b41718186060c004836902e22b7453a8c3d138105c621f80c3030600241b48833127630ec42c89a312d60de453383bb0e7a1cfc3a081ef0efa276c4dd86eb0a862b4408c860d0a1e143407180490806353a097c0c312b226ac4d285a9176a123a095c43f0002030c0c181350012115c081815d15b2037c51f807d005e156432782a48217010c01a849b091a0ae402380010186060c09a800908ae040c4c98951132205741aa8a77047a042c03e88a305ce0a34533410b86d21564192898f11863234059c59106f227845404043806a126c2468047000204d422b81030aba1554021843f00fa037c56c835514ee08f41b1832516ae03fc4e88c1680fb0ae450082ed06c208440078007037a037460b40438aaa0004061818300121aec4a8898f1846014c1d186e90caa26ec22f84c3064a0d5201ac04300fa000401a85530936153424681050122235440588db11b2224447480b311c902463228090820b20ac4b1893313262544451898f016718e411d4035893601f4021848d10a600040c18009006a02cc04888d9112223a405ec28d021502ce470899312a2264445181f9051a014c059403580fa010c24688530002030c1098559006a0244473803f11b22b744724091820a2db201ac8530002030c0c1800911c2258c499899312a226444c786390a0e0e8c18b802f055e024425b845f0ee200d43bd409186d228e42bf83250a4a32344df87a0808701f400083690a9e011c53b804310a604bc2ad85e501860c5c01780bd020a00fc46c8c230dd202444dd8bf714ea2d3c1e288e4820b002415780e9068502f60b8812a80fb00041aa80090002060c061807d017a1aac4748105091a264a0bac2af05fd05ce45588ad02bb1aac05e407d8186153c2ad855d091a01f431b84c302ba05cc21f8ad515b21dec07486c705e105ce061800911c226444a88c230dce1ba44ea89bb1556297a0b8c00911c226444a882af18461c9c52f415d8bca00fc082812a817b130c1be80bd1a7e1cfa07ec2f9008e040c5538779005e165430b4043948213b4619827117ee0d3c09780fd06ca122c0ba8043090e18c4228816281fb04bc2768bf7148211cc1af80fd098e114418584b4825f16c4399403593aa1b1c01a410b86f2298c6114035806a0462082c43f01d22b6205ec22f06f9000600082f9020602f412a802915d902f600082f9020602f401488a4817b18dc000833b05f200240818029091a21ac1f98315093600bc327824b0d5630b4085815c80370d7413540018002006c44140758c8a073a00dc3270035000600d8009064e01d44448ba100020a1c2468881093621e405e886b00a6065c5b283a9110a1d6c3bd87870f5a1d042a6837906f6221c4948d2f02e502f624d887911020a1c2ac8553110a221c4948d2f025d00061938ba100ea2224004800110d602f44428197093621e205ec86b0936153443c848d0c11000643787ff10ea084c2ac8553091a157c4428429110e220443c83bb159a314c56e81cf03f602f40628797000216445404075864e1ffc00485e50aba156c435887900a612342a785551102221c49488850c722e842f0827f030e014c1dd810508362ab403a41058776014c023817f031226ec08281f704421c3438a877d0eb206b2082c641077610fc0b886d90ea21e4c3be836708fa13a4082868a83131c3c3a9822103ee05c61ea83d7073e080a01ac04f00920ad200dc01b111600d419188cd02e2267c13f8009091a2c1c24d895b00a61acc1d48b6513621d043ad877b0f0e1eb41bc89ed031215344d381978b2214820c4c9ad052a0eec0b9cc8b035a17a44ec41718036267c00d888b006a0c8c46688ad0aba26c41438009020612342a9849b160e05cc14a89ad12b6269c1dd812f8b22339c54089e106f500d600d888b006a267a059cc5506f100d6475894512ee20fc0048035115a01f44d8828d062a241c157848d132a109c0748ab515421cb439786c114d215ac146800900a62cbc5e2811503ea0c2203ec8ad11d62c1c2ad854f025e256a01ac315091a157c2a98907132a256c03e89ac803702cc00d8035110600d4004848d093621e40298171032e22220b8c879110210fc31b854f0aaa221c4948d2f110a062408e847d0c9e037c091ca3f005d00d601a81230c6e002422b810302e20c54250802f0aae0c8c462899d0d560a6a0b8c213001212444a9899d19ba014c0b841238aaa153c2ad89991336254c029812317c50516332835d03e100d6004848d09360c54017864f006a05142a681af0d560a3404d873f0e821f841d48a9f00a625520d7c32312b2232c4d2805304fe2b3c1d181d516ca1e8429441458012051424d8637064606bc39f87410fc206ec1d4805312b222ec3558086837709fc1468be4835f18dc004809b12b226ac465805304fe2d941bc875b0ef61e1c0d6403580120514327849b0a9e155419182f504fe00d41bc873f0e821e641d4805312ae28ac4aa403584fe10fc3278637035e244c492894b103a255c4aa8507145600d43cb87a103e607dc35e8717067a0adc5e841af8c6e014c5b2875b0ef61e1c3d081ad1346) (ReplayFast.packedGroup 6 0x60c46081031312042c034c55919d60ae42ae85650abe1aac250812f00d100fe095808b007e03f40c18171092a0c5c47188c500020a1c05e816c82e305c40c1800106d2237c620897f062e02f20b8c4890227000440d40fd81ee00040b940bd956a00ba01fc08b0cb2000401f855d0aa615644c387e9040e157c24489a5062e141c4ac8993005e02f407483bb055e2a84396872f0e0e1d94667408b81ee05c40008173190a0004089800102ba060c07e85950d56060c14383830e7e1f84662873d0efa157c24a89530ab2154c4cc848913362a7c4c683bb011503f6000898101fa154c24685590abe19944c2897f130633ac4a78507017a06e20b9c87f092a220a0b8c0010aba03020b6c9810912263207bc32701ee00040aec8c1092a2312097c32d06ba0df4017873f0c9e341207bc0f702572294000821481ef03dc2ac855d159e26c42c889a6821726242cc898281ef042c095855901ee18b4323855d092a00044cf8999018218d435582870cda1fac3f287470f360dec196823101b232e416740f7821604ac2ac855d092a00044cf80c1092a266431a855d05a209d4244832d01ed04ae00089890aba042c2ac800102062604246898719d60ae413a832d00d301a4174410b864e000400d8001062a00bc08581138b1e237a085c113133e23142ae810b1339044e0008113092a2302089c00105de00042ae8559092a03046758a5c815718d42cc864f055e190c28382df0e521cdc3cc87e10dba0c0c18285250ce602ac2538239046e2f2a07ec02f0002157406080fd092a267c47188c50217297431a81058ab2266207ec00106d2237c4c08c41091a2ad44bf40c1930e12544ce40bd865a324434e84df0b822b4a054c287185e0f0c2fa408b81d2331a00dc8a100271254452400998961ad2000c0470002002417c88af0aba157c4d9895d00260c9c4468553018626bc2ac89a915ba06d2009c0470002002417c88af136a1b8c00080470012040c17c88af0aba0da4671855f12ba26cc19d82b90152163430e864f0ef2086448440098002011c4d08001008e004c4d9801b115e00244da8327111a02f438940098002011c00989b3003622bc146848d132e25244bd800906d218dc671809b0e7a1cfc3a087e10dd61c441e681a1193a1d7c3b3808b11da0304389408b8e9a275400480e900ea022c68483be80370004023848d132e004c4d9801b136a0c9c2ac855f0aa622344d4895d194a26ba00dc001008e004c4d9894912f6210c1b4863719c6006c2a9849b135e25742ac8c271351030602983a881170a34023894912f6210c0298bc5044207d40ed85468027000402389a1011600040238012816712c427a40138a9e004c2ad855d091a15544d7860b0c362574457899713520eec02983a307aa1d443ad875313b62d943cc8b69041d022e02380011342011c00088ed0ab625742ae88af091a265c57a854f135d010e3a883d4806f163455d861b1051006e00487a10f361d1c3f280368003002402384570206000409a80c300360be419d8029008602cc45580c101fa0954644814308ae29dc11e862f011600a4451849b1136109453a87710eee098c4e28317005e0c94203859116162aec0d881d90c46186c1828303024a049c11a87dc81fb040c00d802905f2000409a80c30676010c05988ab0d5603f2060c103003600a417c80010086030445240fd8206006c01482f9000204d4061833b0086228c05988ab087e03f2060c10308ae04d4023833b005201f406f82f9115228ec06188a301660ae424d856111360eec568877f137600d412a8a77047a0d8c0b840b39146115c2f285550ab6092c2a788a71136184c454807d077629d406f8a8515a1010e00d810300520be443b401b80860ae400480010306030c00d80b30182041402384570206267c53b823d01de0d840958cdd0aa2299c12b806c8183006c059845702060302059c0b30a9e00042a9801b022502ce085801b000202cc089c491025502ce00d899b0166042e00d855b0086157400081350206060c004845700fa155406f81130dd21bac4dd874106f2030c4a988a5133209fc1d188c508be130c048c325133d010e021801b000202442a88553025502462a78043801200040c180c30036010c085810511c62634048899e8217006c4cd84910216010c00d80010257254c45280bd1339042e021801b016700040618183001212442ac810506aa254c4cc899d07020a1c059410582ba2672060c55b0941010e2ae801b00861554192899b0012238c4cc816d1149010e2ae801b0ab600044cd89530aaa030c49b8967105e267c4718999114a130c1d180c10ef6117a01ac0c30c6e23da00dc035008e0004061818300120ae4246849b0036154c2a7854d020a010c53b810b0256226c4aa828d06f2299c3a081ef0a921c4461982e3048e13ac51c88bb0b720e5a095c001006a126c00d85530a9e153424681050216011c15c8cdf08ae010c53b8103047a18bc0618183001202f445385a914ea037c3bd82ed0e8e1b1c2a48379023230cc1718273050e011427d8a3904a6223a05ec183001202f2085c0c312b2269420088aa8087030c0c1800906aa05cc31b84c302ba2b544ac83f10ef5006e01a80470572337c24d848d000204d422b81030086042c095835514ee08f400d83630c5e00bc045812f0ac2)) (q (ReplayFast.packedGroup 6 0x421f87bb00661e5401e805305ee1ea41d186391852030c18f87ae806700340058003093a1f1c03b808100fe1254504849b091a1ed4019855d1079096e29e8b28839f14f40e741c98a7a072212bc53d1691017e29e805e807f14f401f407d8a7a01f212ac53d0a45094e29e860883872a440e1424b8a7a2532105c20b038503d607a81c2848f14f42b4423f8a7a285a11ec53d19f108ee29e892884630ef40e1406d8a7a01b2117c53d0b7508a629e87d2844f15240e142258a32070a10dc553038508662a881c2842314f410842158a7a178a103c54b038507ee2ed81c283eb153c0e140418a9a070a01ec0fb15ea153441c40338002205407d80e9103e010401e8819104600cc2a985590532070c41a8809159a0e8c2c881d903a22d1c54041f18972099a07dc80d000603ec66f41e390ca22ac4c98ce911d1074e3ce8a9e810f193c04341c78c9a0cd20e1c99b092a070c48e81c71309068e2ca892680f701ec04181a28387266c24e899b063e221c19089ad061e240c327831d1192074c4d585951832070c43141d39336074c23241db89861c020e9c30f12060c844d6864f063a232418f8887133630642aa89a30b32070e11581c2806300c458541cf893e1582057c0af059d072615c800f01e22d120e3c00110c612744cd41c3892a261202bc0f1058a015c26e415b860a27c433640e580520392047c7170e8e0dec10d822302b6096c04741c18fc21e640ea802c837718d42c6852483731e643f08a60836b07340e9819883630d5c07882ea832f18d40cb8a2a835f194c1828a49024a049c4a341ad893212744c041a79842065e2cc8c76831f111c22283911796183a0c6c20f13ba292a0c4c66117f21a720b8c59b049a1014294416b8c6210f456582ec82c3172c0fb854482ab01441478220829f172461b85f50c1a1e8a0a6c6530b3d05261dd8af8825b247c2ae8af316aa243c097884f123e155448d8149123a225409689170ad20eec57a88d3182e2d2406f8919092a354c48a41498a9e247a062c0c5125904b648f812d0ab6243a096c12d1231051e5a1820e80eb03a43be8075142233f423f412d825e125448a8149123602e448f82cb091a245c0a3854f16b204b448e41498aaa247a0a3c12f109e02c446983a30c7210fc0748a7518521dc4029877d112a31b42a9891c816302c4608889482670c544394059999a0162097c49d123104ae2ca867082271d2c3b6410d95ea25fa07cc349060a058434740d98b86119a02fc2b900be2d62060c04713160004434409d893a196402c40618e1a1c3c4ea871f14da2f0c589824d0da211240308d3c8063289c53a402d8b321a32009c91b116a075444a401181b20ae400882cf002611c4225844f005a06f424c822c805b036415c82cf19be00440098471089e00b4672832303da00ac226844b062a125424c809d02aa2ae42088132805b07ac06040138572337c06c82cf0022004c0ef8535072a113c07c401381b20ae4167803106460c5466f80110912043401683b907d6102c0958013028e07b4097800f022605ac07f83610319043606c82b9059e00c4191855f03da0eb415c80d9059e11ac0a640f988e21f6c1d886328183077c1cc401188d2004205bc2b919be2e7a008c1490646136426684d1057203640a78189001e02dc00889f50cc205c407c8633021a15d406086a283130ae41da866102e218cc28d818903c6000c2448499007d062615c8cdf0735053e26c84cd09a20ae43ed83b4829b34540e140c1891213642668011089e0ae433086330aea13441b180c0828705ac07f409d82861134227862b0026036418f82b9062a305c66f822d064e0c8c0a7814d073200c404e81a702d611ba04ec07b013a084411f854f0556105c2be81628287004c15c814282e3198428b414381b20b3c191814f1a5607b2009c31f057233440a18323031a063c009410d89e612c41fb810c8027084c01489190026217a097ccdf13ea0bb40de83e882570ae40aa8a6b06460bac1768cdf0c5e06f40f68225044e0282089c1bd03820ba2085c54d0422042c041826f1951042e2a68a2281fb129423d40e580d20c94009406981ca229424a806881df32643a840e580d2004c08180e5092a122455180db01dd03960348ae500d2004c07e8489092a1574191855f12e22d4c2a98853000205b44a9815f01ca0a4207ec313002503be0f08c1680d300044c488a100260004081855d0626261c01780ef11be0c8c43f8183022615744c3855900d203de2c6898281df193c3558001065e0abc089897f15421ca43f080bd953e15644c14049874e012417d408b8572003c11681bd038e305c2368c6a807f0ae468c8c1703da0014511822c802700fc009808a807f03bc045803f0206154c55180bd0cb212542ac867f0572050c68c8c1719ca08a4319857b0ae6273c2658575018313cc34d40bd81ee022c01f849516a615742a980ef0182231415c8cd1050e157c24a85590aba267c4c6889f12a6266c4cc8acf0d560eec31a8383025e1cf450085770efa02f2060c001018103be244808b800203dc01f88a10aa6044c4b2897f130a21fc0c188c1020615644c1850701161964077856509360a1c4a783bb057208f419683790e7a1df44ed820f0a7e07bc2e082ed186602f606f84df08fd022e000803f1142156408980f710fe) (ReplayFast.packedGroup 6 0x104012896911c6229428f8bab01be03cc4c680758006004442f8499130218dc0fc849f12a60eec5688ccb0efe24ac3f082f312320c7c2aa8883133a130c2ca8672804b03c412b40118156266402080ab133234ec00889810006000448c831f1106130c187802f0c9e0c7446280ab133201d41098637020624dc4b385e50b2a0a0c33987df0fd61f944ea82630e2e1dd401a898d0aae254c08588e30572279c4d08357004a01f208ac2f71391042e17b82af15d60a02055c0ab00ea00444c080011232000c082831f063a220c46284c3032d02ae00889810002246400180ab020b193c06dc30f005d02ae00889810002246400180cf0b1a17c40088981000608644a9808b8746130c6124075914a01d4082407b8c6e130c39a803480eb22940088981000224642af8953063a2314008898100022464001830f063e00bc44180618c9e076a012c48509061a840c4825b042a0e2418f807a8023040c001866908ae022c4cc863500c2122424b816d10fa254c00888a502162464187831f063a00bc44188c50c9e166406d8115004a238c15c8c170aba072c4ce89f9031a23d40f78bbc804b000c31a8507004a193c1dd882f126e259c07482af0da615bc22389c701560d141a089a1009e060403a86e7022d0456452855d0052267409d89a081b7000c04589990c6a125c4a98011114a042c48c831f11060184283831d118a0094187802f0c9e115c0b683bb091221f4081882f126e02e406d81ab1546238c07482af0ade111c4e381150276120208ac0e90776040c001882f12ce2684014807501561b9c1a0804f0229004622b816d00c2125c4a983bb01162664244887d0206000c334821304aa014c15c813d1232011c17c89a1002206945a9826b065a03ec1ae8091065609cc09f82cf01722d6408c81ef028d04fe081825704a2079c06f805b022e0284376842b037d04f615c83bb10fa141c0018635061e0c7401788c50c9e16640ea8a2b032e063457c8797096e07bc1ce877d02d62d64238413b8b92000c352858d008e246431d86490c6a20bc4b3830f063a338465189f9005e231414482770fbe07444ed8a0716b6027c0a68b8703fe059c1db406180c2122424b816f12a6115c0b680030116266431a810303ea086c4ce88a50b1a014c09d82250416238c39c80e905ee04f44628283102e1c34387871113aa1df43cc87c316be188c31082e108fa07bc10385c103aa14a41e485f6827b090c1898be3063a00bc48c8cdd19ed04ee4528053133a022c4cc800301b60b3c0e5813b03da0c7419189190dbe2d4c17c8cdd151d04ee16781cb00a6000c4ce858d0c6a24dc4b38005002e079c462828302762464187831f005e220c0a1870f0e2a1c7c3cc81b914d22c4c124824d117a04fc09e8235188604420a1c0530206205c10e82f703de08b4471413b92e231740e0870e80c3125c4a9845702da000c04589990c6a0ae415d88e30e7200bc0fa821b133a22942c682f700c2246436f8cdd14b50186001863501d2163417b8053105e24dc4b38143063a0c7c462888303aa205c630870f00c204ec0dc414385060c74462408b80821564045410b8206011c07289a08117115c0b6849712a60eec244887d0206229412a80530116246402382f9134200445a9826b065a02442aa8cdc81230be41d48c628117229443e80030aaa0c744ce88c50b2a0a0c045835714021ae40858209001e050c07f88310711022e4ce80030cd2268447a814e80db268431d80030cd215642aa88a5133a23d41418595029d000e14a8919133e011c036885f0002260419389a10006155407288a5092e254c0298cdd16a60be4244816d062e00bc55a88e300820ea443e83bb04d61d04639406d80060a5448c80471342267c14784930ab212640208555131a229424f806d12a6137c04588e302be16fa045c2951232011c4cf80030aaa268424c804100da15642498a9d05720a2c0e4801503be080460b811b1891000e14a8919008e267c54e89a1133202442ae8325114a23140ea800310be124c24c855b03ea26344c0895310fa0eec21f840f023a31f425b84df147217f434d4003852a2464023899f153a024419288c50aba26644d081030002260418b823f03ea122404580028123266414a8919008e26844cf899d0122231414382170932217c07288a503aa0be41938b53062e08fc24b8953021e2e3c630423f852a2464023849910be267c1938b531342039445282f902be043c13c40e58426039210bc999133a02444628591052a246402389a1133e2604000885f0926263424f843f12a60a5c452821b10fa01b411f84df042e1e5a14bc2951232000442f849f12a60e8c4cf8493131a10fc31c899d01222314143859103aa0a4c01887a10f3e1c944f4845d064e093409f8882852b0c844cf429383aa2c2a148c9b914f90a3e18b899e85170ae431f427b83f61a6a0bec33302fa0df213cc49712a509d61dd864119dd09ae15c8a0105d2037c0f781170dce00fe3be89db0ce9000e001803e8047000c0114267800619aa07dc0030c5d03de00185048113000c149408180060a5a03fc003011101de07b8986807b00043e78495002900ce2ee83590d41003655986728017187c3128aa88007002c001800d002a03ec040807f00ee0034001800b091a125424d849d0f6a28243c487c701d2)))) (q (q (q (ReplayFast.packedGroup 6 0x5b20bac0cf17ed05be44e855917ad015620f841d083601520b5c16b02db013442b416b86422444000806d12bd057e31a837e82b7190413541598c6a063a0a7c64106350536320827c828f1a940a740f98ca603e20a1c635034d043e17c810e827f0bcc0d4413d8c6a06e2085c63b021504ee32083e681cb040c07241398d4a09a2001c5030005048e0cf800282430644001411f898e000a08cc5010005044e0ce8002820313f400140f58872000a079c4ff000503c627c800281ab13bc00140d389d6000a067c4ed0005032e21a80028157134c00140a989ae000a053c4cf000501d6246800280db125400140618336000a02cc49b0005015e11382e880ab10fc564404d893a000a01bc421083a106c28383a318f500ae20f841d0836014c1eb87510efa276c23c8621083a108429f40278eee186c4e281ba804b141c06c8b1d0a7e1d8412e8138801b1f844dd84c30019005e5e78221009a1afa00ac21105d100461fe83ab022610c2002c2c10509000e00a80cf0022217c10c8953000a0af40018493093201044c689811332163401286df002e00dc3f280b90f360b3c0e58a7c804b004442f80150082266424c89810432254c001830f063e0c74017888300c2231200ac015114a1204008885f000a0af40078015114a077416780d5017215644c0801110be000c4cc855f0b1a141c4a98abb0dc90056008885f01e2001400a82bd0022217c001802503be0b3c05c80d11106130c01586df00aa193c0178313118a009c09540558056001400a80030dbe004442f82bd004a077c16780d11106130c05c86370cde009e3f28775000618dc013402b8006004442f8005057a00940ef82cf01a2220c26180b90c6e0054187831d005e231432785950ce61f943ba802789262b544c640258022217c24f8024802f000c31b8016804b00542f282130419005e0128670802b004442f8003133a156c2498953131a21f41dd8499130200544718555133204742978ad10c92193c06f812313410056008885f092621f44c6899d0ab6254c001882f126e259c6a6863703f20eec28382c3023a1b3c24783a30f4a165c03c89bb0f3213941bf40058022217c00180050196005406984bb182e0ab415d88e3005e193c00b899d0ab607d424985550aba12644a98969131a2664452898119d610fc34282c2802f004442f80050196005425d82bb005e034c60b88e30c5a000c2f2802712a6005c4cc8499130218dc2ac88a50082015c12185950506279c4d0802b008a015408f8a8d123203dc1c4869d04ca0aa2015c003000a004442f80cb002a034c60b88e309760aec017802712a6005c4cc849913021564452804100ae16540fc89690c9e124c015898d0b820eec03a854501be1e9409087e101e5015e0018637118a2f8c18e84c312321b7c498402b800a004442f80cb002a12ec0698c1711c6009c4a9801713321564452804112d2124c4c683bb0c5a01d403680df0d361a7409084df065a0e1c2df8918804f004424f885e802f000c2c686350022217c00280cb002a12ec15d802f0c9e0ab40698c17002e20bc49b849913020e8c61284b9098612fc4418be3063e246436f828702be087c2e28cd7105230b40ad81d102b2029c2e3400580ae086c00240258e062dd2002c02b11c602ac4cc80250022217c02b821912a6000c31a82cd0cd2229409d8005002e079c01388c5050601644d080f512321b7c17981c114ba17ec3e0802f06f60e0c0548665065a05e42e086a3024205dc249810081eb004442f81190005016614188e30006163431a801110be20bc49b89670cfe011c32486a5194601646188aa50fbe0c3c18f86230a1610bc131802f11060d140d7402b8022217c02b821912a6009405589990396000c10d813b0056192435280f48277004442f80570432254c01280ab1332072c00181ed063a0c4c36f802f0c9e03d62e280f189322602015c2c900ae004442f89a101ea086c0558999004a08644a9800303ce00ac01388c501e2046624c831f020a26040ed888281e3229446285e51332000c33489190dbe0a9c0e087c10152068c2e0842b0142064c26d832a80af02ac4cc8003004a17940e5801110be02544d0811911c6073c16482cd0022217c001866903c2077407881b100ae28fc1954119800626640e58b6b0f361f943cf87590f2e276c3be85070b1a004442f8643136e0464249898d093226042af895307760e8c1b380d919ce304c049827502ca06845f441198bca00440e7885e804b02ac4cc801110be000c4ce855b03ea124c4a9898d077604642cc88c503c20c7418981e7114a24640178015004a238c0af82f302e90466008885f092626344ce81f50ab6254c1dd887d0a0e000c31a81cb0a4e06343cb877d0232238c2ae82570932037c5688980823326740fa81f9036d02ae0f580ab0029042e3248595050617243528b7e81570794020801110be00944b488e30156004442f82cd03ca124c4c6849f12a60eec45280030932260431b81f90a3e2eac0e5855500da26742ca82830232042c0908045043a1c34387871513b61f843ac85450cda17a4645410b821603ca08cc1f90006186c082854312321eb438b85cc82170eec0fc87df0fd61df44ed871706ce15142e684df0b8224641c386a081e7000c31b866d0ce61aac2618195110502ae008885f03ca) (ReplayFast.packedGroup 6 0x74402288df057233445f0835719b2305a022c94f0776141c413892f055e314c07481fd03de15bc2228447138e1e34022804f02ee13a4217829f158e322a027c2af0a0e2f0c658872b0f4213c40ac4045808a013c119817702ae008a044c3bb0a0e164452589f90f2e1e843cf879b13aa1df44ed87250eb21f94278853f049219cc2f485cb046e0ffc2ea8c8b0032063c0278bc3031101ae4a7867f19d6261c4c18827125e084c0ea8053041a01ac586821d05ee05b2035c1d50b221c3438787110efa1c7c3cc813d0f860924126817107de14a46108589117a08d41d3862100d617dc2eb87b90f6e271c0c780e301f901ae04683c9032a065a02bc983001223044c380471316013442d80e51142075417c805713121aac0e080590132253a02bc04d10b6011c4c580e51142260c4c380091182075403588fb050e16444138059129e3174387871f0f32092412681710a5208d41d38057021e061c0c1817f0335015e4c1806b11f6011c4c5804d10b6039402c832d065e33fc46f82b9041a015a03bcceb010d01ae00488c1130e0c5c18a898910fe01ac35580471316039445089ff03821cfa034c023071101260938129033100de11c819280130c4c47d803701e2245400488df055e0cbc0fa80f1122a157445082f314be1cb4383810d10b6124c24f855512fe253c1618982801300dc0788915062623ec004804713160c944c4864f0aba2284413832310fe156c0fa8555129e260c67585870a0e013442d807d05f2060c02980df022e1b9c37489db0f3201d44bf83bb029e083c02481f302b100de004831311f6261c01b8325131201dc0f48041063a2454191887f0ab22284146806711be305c2ab894f00d20cb450080df0236216c17c841280d30a34035818300a60242033c2af065e0bcc54b809a806f261c19289890d560492004c125008e00dc004898b064a262435589870aba228402681f50ab601d442d810d129e25fc17c88df00a60eec191887f00fa060c06f815b022e03ec1b186e701ea02242e08a10806f00dc18e891500ce228417c806a80cf011c4c5804d005100de01b898b008e049201bc125064a262401b88df00ce261c05e806900d502f618988fb051a05a46758a5a80cf0c4c47d803711be0cbc15783251312193c2ae88a100ce19b42aa8cea80cf1f7c4ea8a5f03e900de18988fb064a26243278243104e24bc191887f006e261c2b2855b03ea1554450894f130633ac283866d0fd61f943a386fd0f3605f40c28b77117a292c29281790312072c0eb83a10d92305c35780670172049c0a0804d0306216a01bc31311f60c944c4864f006e058c05e4037862623ec191887f11420a344c4864f02c619b46758557008201344a7885b00fa060c029843a80132bc4004803711be00e60b48559114100de2db85a70faa16bc15c831d0aae01042988915007200dc4c586630d3e1a6c1b0821482d301ac086804080130024092c31d122900260928ceb062623ec3278009130e1aac33681638fd61d1c355832310fe013442d80e513fe22820a1c2150d3500260b5800911be03c448a85fd008e262c0698162801305ac18988fb0aba2284157898301e22454023832f05e6262c33180d304f61a6c52f85c100110496023898a8113022430341238242048c03f410d80b201d408640f181e2262c413892f03ea18ec2ae855b0aaa22844a789830a0e0c3c47d8653063a0c8418f88c1131221fc0ea8c31184216640a187970f42271425e84c500ea276c392897f16260eec107853f03ee1a0c2e78681035a064c42d812501ce05ec0b440f181e20c74460410d821a253a078c1a51312196407885fd0b62168434d80d30fa906962aa89830ab6253c2ae88a103ea28ac3cb89db00ea25fc10782c302db07bc5df88de81e3196451c80ab023e1f542ec8bf70d3a03c41c2860682d716cc2d187d482c71a8407d869b17ee0a7433187d48167033c34f4071823e02ac038409d804a1694319845302c50266387828d161a01ae026885a804b02740f28a9d008e2bbc0208a9d008e02742ab8321121e04bc4278053025a07a45d981eb0cb61974038865f005e05ac0e586590c5a18ec2e4816d11a608bc48b8679064e14e4012870d0ea2087464581ef085615ec20b80b300d602640014025877618b44ed85d3176a151200cc0190049005e00c8016811f00640474159803205620d0c019035d067e00c81b482bf00640af4199803206620cec0190405066e00c8c7e832f006462241958032310a0c9c0191429064600c86b6831f00643af418d80321d9a0c4c0190da105e600c86c482ef006435f416f837a08420b6c2af068a07e417b8afc82d714dc04ec559013a0c8432f802f153a011c32e865b0c522c2444a88d3025a04bc2da884f0a76010460883af03f22724487872d00a61b041108325176502760208a9d0c76011c036865d0cb618a460b867706420c9c114853b013a2c241d980dc80e7020c4184071808e2c22037c0d1064600aa02acc0f11a500de25784228057212400088b480330f841ef83db00e601c4037802b12d601644a5803700ea006201bc16b12ee01b44af8637083a106c02a83a30c2a190449c81f50b1a25ca015c557008201d44a589630c8201b44af83e107be0f6c039807100de05b401b802b02dd05b6036895f008201544b5402b8056)) (q (ReplayFast.packedGroup 6 0x3cc47482b9009a01644328959061e00bc18f831d111200ac01a8aa704561dc4567877d00820eec05d8bb508f903ce0b48987009a219406d801f11560bdc03a899301d226cc5218729137600d4068c31f111102ee1dd877d13b60d9c3408544812708c4094408984e2085200fc01f123e05a40728036803f007c01bc04d10c9007e00f85591349007e068831f1112086c06184571076147c31c8507064226c426180750abe264c46e8959087e2b54044801f07760e8c3b8877715761df44ed87050b2e11f429f8093006e0f42056c2b7024e02ec22380ad0f0e11f2068c06d02d502f6189802a80e7020c1ad8073015d00ce0918bef006603cc0684005800a136c05e826f038a0842055c591124d027604e80a7864a00aa04ec687013a016442a409d88ae0c844278047153a21a40538559062e211c4268041013a212c45c82af065e02ac03a885c81570eec2df8c65188d027602083270642213c0238a9d10d20ae403e8075013a19f408f80ab0fb602d422a409d857214dc29885b5059e027459c805e814f029c4328321109e0a1c0238a9d10d2218431c83a30b222cac42e843f02ea086c42381d5052600c43d0879f0e4a27a422e8327165905d62838174814f029c43480470a2105d654081390f2d029e0538659147216c42d085fd1a16034c34d40a7814e02ac42d817510ba156c42a85550aba07d45fb8861108e08f41dd84df0c720e8c68840ab823e02ac685416f83d200aa0b6c1f3043905ae078898682d326cc023812c82c726a4023891a82bb0004430415b90ba00044bf4159850628820abc595034628343384143825e213a0a0c50d09e104a605781290d3d03be07786f4827319041dd877d13b622641b341338cca0d4c34e412981aa008a013c43f074611740138974824b1b340c640178b9207e432185950506042c2fa834b069a1efc3e489d50e2e33d400b4117822e07fa00cc21310ea2214092888b0c6a1634327855f00ea086c43c88810a0e08ec1dd806d10fe1b3c1d18a81087e339c3cb893904ea25d435e89db085a12e416b81b3003104961b48ba68237271c07681768233097c2a041178e1605da086c515058e18ca07cc0330246000a068c69501aa0204303402b81a22334190802a81a304342f2802b01a201d402c806d118622ec4608637022e010432083bb0232223c57a88b117be00d426180c30eea2adc18787e509be22cc59d80f90d4a233a08cc559022f0434463858d00b222ec03688c10c6e01d4461802b01a22f7c01a84c301861dd455d87e50c3619ca086cb01119604342ae888e821b232c0868555118d043e57a8040821b232c01580d103ea156c08688bb11620c7c187806d10da22cc460864f01860532086c0d103ea156c57a88ba81fb099c509402b81a2040c015815c81f7192c2e18cd681cf0eec2ea847d0276063c0738c9481f30d5c34f86a10c5a198410a826f05d103460268848804318d409c87df0fd61f94392879b004102663528098817b335451f40af82460e2204dc1190711010e1dd80110085026651e8086812f1664115409588061a2c048c18f1929023628386350d56163432781d30a4902264ac8987091e269203bc077061e04ca03bcc3f11dd01ae18b8c3880af06443c7404f863e21ba01cc5990ce100de0b2825d033900462e489db14220afc4be85448013002446f80390021002601b8915009a004418f8557129e00244608029130e1564450828300820ae419089890b2a01d44bf89610776051c4c5835717c21ae4022816f0422305c0578b38808b0d5c130826f1426040435040378022155c4a78009118200a44c3855911420a0c0208827125e0da4023898b008a216c17c805307522d943a087e50f861c843c3804f0396088c38a8a6900ae0c5447d8327131201d42ca86ab034625fc4b0867104922f9c5c18b77085a0eec2ea803680af228442d82f910fe01f40c18ac2809f2284141885b05f2014c5b287ad0eb60ae460b807512fe258402f8b590776322c007800703de03742a18545062a054c0a5860d0bd2179c3818096808b00440208559057200a4004828b0392124c3e781df182e034408d8a3f140231241958361004a04dc10083f7028500a62aa8011809a0024460801101e224542ae88a104fe260c0ea885b05f200a4022894f00a634e438787991456262402788df1142216c17c804713160c9c43f807d0306037c630404f802203c448a800911821574450885b0052260c17c8045129e014c69c870f0f3228ac4c4827f151a0c5c47d40458ab60042014c1f50023015c48a801106422622008c983001223044c38591104e24bc675802913161a94324804511f601dc3ef87eb0fca276c392879b0042228410d85070b9202544f38a990a4a302c0ec828907920042010ca0704c61924352859103aa0a0c60e8c310e460fbc2c488bd02e214a461b86230c420234122802101f2324c0cd81a1009212f434484ac808b015c18789148053015c48a8029061e23ea014c059129e00244608057122a04146758983130e164403a897f009e0a0c450821b0a0e25841dd8029149627e43cb85eb18dd00a603a821b12c20134014897f10b6041433f898700120114460404f80ae245403a897f009a216c4a781050cfe33ac4c3898300122304413892f00d6228410d802912c20224022c1cb03b2) (ReplayFast.packedGroup 6 0x214440823b0c6e10fc1dd800500fa00bc06f8b31010d005e0148889003221ac010888500aa165414188750ffe22340bd863b0b9221cc2fa80750f7e22040268845002e155c0278d2d00210086010805910f1008601480190042147c1e3820c80430064435805503aa00a4444828310ea1ffc10c8879009a2114029802b043a317440b81ef10e60bdc027830f177e00bc010888c805700644358029111201543878799052605ca00cc0a704361564442802911120064438802b0126157c43c802911121644036887f15021e5c4ed8a9b13a5024e2ac8885005222242af8879003221c4446866506a6024c059806d110221fc015859102e9029e4398047111a03940268844802f0bdc00b8054814b07542cc813c80f3029c456402980ea02bc0268687015e01342ae8847005232ac42e80bd01f2192407b81f51a420eec21f863710a21fec1d1850700f204744258ad1029a053c09c80a50ee21e5c25f84e502bd02be2f280af025a03c407b80bd0c6e03e432485e5015e04b402685550aba07d431d80fd114e01d40be898f063e0ae421f83bb110a32dc26180c3006a2adc3b8868101762ed450840fd81ee0e8c0fa855d017a03e432485e5015e04b402a80750b322a043cf875903b603f418f886a81fb014c1ea83bb063e220207cc0f7017a1794057812d009a00a44348555135218d4036816b074615740fa88af0a0e014c02a807503aa05244cb40f78ab601d407b40f180da03c207bc5e5015e04b418f887912a200a405e895d0c92013442a85e5015e04b4036816b01ee15544aa40f7817a025c02a40f590ce265445688eb018629d43b8877d18da086a05ec0f50bca02bc096806d02d6013405e809d813a219a07ac5e5015e04b41908b16817b0c841aa40af805205ea002c145000900a62ad802881372154000894e806704dc10840298bca00cc096855d00aa013404d80af0aaa07d403680bd19d601d4014859907460004540884710ba1e5c09f843f02ea057407940af815e01342f28033025a032e0408866815f01342f28033025a020404e409b809a1794019812d10aa0206000807b80da0022019c03300f6191c32c86650aba00bc02a85550ab607d44aa889b12b618442838a2b138a092c040807500da0abc4a880f1087e189a040c07b0cc61984019855b068e2364065835704ce026c07c407b80f60a8c04080f701aa1a7a03dc03300f6156c2ae889a80f7156c2aa80f503f600cc5f7812301fa2364109817900ea141c057832d06a601ec01740f5806604cc514869d0d3600bc196835b0102156c46c80cf0aaa15740fa81790a0e01ee01982af00da03c41908611009a01ec082895a806707d42aa80550aba0f1c07a86470cb2049c026806d00ea00cc07880fd063e060c0bf88a683070f1c0be808503b6029a0bec98f03162182093c0f50cc2196402a85550bfa18143018127081a03e607c869902020e2207ac05503ea15542ae83c701ea17f43028a2902f20c7c03a804d00da03c4190817c81eb060c34e835b01ee020407a860683072fbc300804d00ea0c7c2aa8179064201540fa855d078e01b405780f106ae05f60c1817f193605f4129418380aa211442a809d02fa219a0bfc32100aa22b444d886b02fb04140ed4179809a21840be855d114e07d42ad895502fe05e4472417f977e0114057417d82fa1574453417d809a07d41ab88e510c2156c4aa817995ea01d44c74015801e0b1400a416f803e22aa0b1c443017e11820aec647029d03ce46988df0002212a05ec15d1305029e475817910cd021643c8253108900f601e87c680ab01b40748055028600240798873018602f401780a71242193c096807500b2058c48b890f0b1a00d41fa891b0eee17bc02085590e0a322c029889480ab0154004804d017a00bc07980a701d200040428867108a18b43238637098601d402c885d10aa10fc0be823d027221840b78555059e034405c86ab082904e61dd843f0746141c22e87710efa276c0a786bd15a2083c16b884a810b00240008867108a18dc261807500b2217442a817d027221842aa855901a2211c3558067010a212a09cc43f0a0e0e8c09c89e282fb002400088670c6e07d402080d102ba1aac0134179932a2bd44ad40ef885e065203cc3a303f20b0c1dd86cf091e1e94077811d0b2e01e44dd87990096057a0aec15d1235058e0008917045621ca03dc85512a2226c17b843f07c90156074805502f6248c0968143014e24843248b8d00ea01b4439891700f60022037c559112901560bd80e91246058c020816f025a1794053892119c602f4017805500ea01b4037891680ab04b42ac8c17112a05e402a406f801205ec21f80e9025a050c053806f0bca24844398ce3154e02f4017407b8d4a163403d417b80da013406041798162050a021c63b008501ce121807280570c44015417784862742009c243002505a612182a68253090c5d94127848616f2079c323005503a618e802a81a300dc4d8408585fa193c19583f503d2021201bc98701e6034448f8001006d03464748637003e22ac03a804d00b2264c4328959087e03a417b8053021e26941d18c2901860342079c0f3130e007c02682b910ca01d40008993123e04145df8be1063e0c740228889005601cc11580ff159e003c108804081e7261c4d981690c9201d44c98d13087e))) (q (q (ReplayFast.packedGroup 6 0x54031c00903b6254202fc0f7005e0cb403680090c9e025c070804e8087040403440278002007402a8033009a01b42af885b10aa009c00a403590ba044c034401d80da0074019802900aa002400d804d00ea03440ea859100b200c41aa809c806318e4013885512a2025c01a861b16c5007600a800180da000c004801d006601540268001013a1664042821b0abe0a1c355809b00ea2a040ad87a100621b3c13a874710960b6416a837a80733024339403180020274042858d0abe026c10d83a3150202343cb8043005d009e26181db0c3a009a016c27505aa1b3a00ec01b00da000c00e80330012000402680850002027402a859104fe075431c84c3014a1aac0ab87c1185e00e43f587e50e4a1e6c589824902e2162414988d704b210c412785d6804f16641d187010c3602f200ec01b005a000c17c801d009a027200ec003005a015413f82f900660754026808510a201b4355885b00b201d40e0885502b61f041d180270156304c25f83a3006210bc2e288f3003a192c0928064805b006c0268003020a032c026800300aa020401980850d5600b201ec0d7007900b60ea827f00be1e843f5802c80bf1d1c047838280bb03c402681210246081451282e915c20b14008807301fd010e16080e700860ba406f81ef0055008e00c80f107120a8401180d501fa03ec31680e304b6070a02dc4c100c60e7c201842d0eea1022024c0d301f900ce0368049134e00cc48d830f1202193c00a802900aa2b3c4c18ceb098619cc3f287750092269c03a804d131e00d44304049806624d2021c0e705d500ce040804d10c100960cc80490cae0c12010c07301f9005e0008008802703b4048401181e203f2002c0930009000e03d8011002e04b448d80550006086c44a80290042004c0128591028604bc149805305221e84057871700ea0ae460b821d02ee07bc1164025817204b402a891b0006086c0098219121e00c4587401780b2243a008c041000701640014007868a0262001c011000601ba002c017011203f2001c213002200144878143025e115c0018025174e01d40198917021e001c4694003800a084c008890f028601540978457025a24842ca804300ea00cc48b810f11a6017c0ef805b0005010e02a812d1242165431b8011000a050c32380e301ca2c2402d80030ce601d425b81cb07f60014487814300a601540148021002204b44858917048e10fc1dd80c10e3a1d4412683d70a6e14e402e8b808067084c0a18075122e043c46982b9182e07ac0ef8533016e18cc60680b514020bb407c80328023050c4878055025a246c587800f8b222a043cf875907460eec56e80dd020e0f52002c005121e015400785591235003e096859115021e5c4ed8a9b161d001644a80770572243c0978457025a00a403a8917000a1a94490820d174e0044167800780be003c00380a88023009415c853703d6077c299867d016e18cc08f80b514020bb41368032800b0eec0a1805300aa00a4010863b025a172448588130ca2010c008839d07460e7c1d2870d0f7e246c2fa857f0b2a161449080250cfa01ac03880050a2602b40e5816d033101de487814311a62bd4587405b8aae050c02a87e50eea1fac38b87df13b61df431b812d0052243c2ac88950042056409a8075122e091c21f83bb027611f406c816502120252001c0ef0c6e115c109802902d20084081812d1216328c2ab890f00a6010409a80af0572305c03a8917048e017c5ac843f001e001c104805b015201dc0938129023a193c33984bf01821d44645842b0142000c06a807e81830eec3be89db01b20302077c637020604b4386870f0e2a1df44ed87e10eb2328c2ab890f00a6010409981370b8204e400b864701a619b447785e904820f641d280ee8273137c0398367122d03be096870d13b6040c48585570082243c0998053026e172c58787150eb21c3464580ef005504de03a8917048e320209ac05302062c3411081cb008204ce0f781f911a60ae42bd82ed182e01d45ab40dd8b2209d2054c13501b90016054800481af035c002412982a20012093c14b000904760a98004820b0c9c00240cd819a001200bc69b002d03f634f801681f71a8400b40d581aa005a07cc361002d03de1a9801681e30d5c00b40e786ba005a072c663002d038e330801681a7199400b40cf8c8204e2060c64101cd02565c88094802318f400840bd8c7216aa05dc58301f502ce31d81468057190401540278c72009a056c0e30159003631b800c803f007c0f140b18c6e07c2057c33b0161029e014801e8127034c00b40858052219203ec315000901ce067801680c308dc11c819880670b9401940458136243a01fc15b122d008613f8129123d006e010801a80570eec01f4021805201540b78045115a18dc2ca802b112a0c7c1878075000a00bc45184c30c9e19cc3f28775006a0082022c321112a00ae0008021809a211a00cc0610009005e54181030032248c036898b0642005c4da401980da030200bc055005226cc2ca830f009a01d40178869132e193c1158015863e0016002888b00da013443f8845000229ea002c021110a0104010888500aa006443580291112001435586a510e6223403a8073009a01b42ab808500fa2efc1ab80ff008a0052002c021110a015400c886b0052222400b804d00da155c03a887f10f2) (ReplayFast.packedGroup 5 0xa0c0fc80090c6e130c00588510ff6215442e83bb002610fc06380bf061e00bc157864f004619cc01c87df073e098c4ed8241005600940b082d30092003a005c03b098607e432182f70186003400587290e1e0b842738a04800b00ec1fb8004804f01340288027064223aa013c03b004e014402581f9013a015417b82830086139c38689d5022a036a02bc03b00b201d403c4027804e014601d804b00a2016402b88d900aa01d42ca828311c20eec05940578096014402a803b02160d1406d4051809a007e01d8059005201d400f404b806a006a024c03b00a210bc0aa8afb191501063be80570081004e01d843f07761654261800d00b62aa455b877f0c9619340098ad08083010463e40478c9e18dc26185950ce61f943ba87eb0e2e1bf43ef82830186014c5e080c515522c445cd821d00c218840e6819f0b8e1b6a020c13115a100f60cc80c9016100b61d2802c80030434000403b8082000201ac559000100ce0f580008063077c000402d80960f52007c0eb0235001e023800280030154019802d0b220004023800300b2001c0ea800f00ea0134036800900620052007c02d0066001c14181d50426003c03a804d013a01b4004804900a60a4c3d08717043a07bc01a88eb05722d641168177182d00d600080470642000a007c001008e000c0168007050600cc0ea80590b22013404e806d05ee0024148803c800f00040238003005a00cc00d800f0c6a1924352821b0a0e18ec01a89db140e00ec5ad809f170e04640b3830f005e27e4670800703a20a2408b400f80da00cc016801b0002011c001821b009a027403a80090092003c19089948093000402380030087016401ec32112b500d6019802d000218d42c887df194500b6014802d00da00da016c001008e04b4013c321005226c2011c1410f4e036200ec4df00910066066803c802300a4474400180220c8400040118066000400e8011014e01b42af898900ea256c4ca80190046013410d8ca510cd006603a855f12b601b44c48213009a03d400a4011803a0004019802700520064078805d0022086c07d838901c6096a00cc075014e16342af806d005200b407d80fd0c8e038c10d804d04b608541c48083003200d4021822b0011010e4bf808b12a100d631a803510b6215426180ce805b01d407b802f0c9e010c0328075009a157c053858d00da217442d8855109600b410d404381ee00bc32780750abe01b4021801500aa017c031404381ee00bc327855f00da00540048055009a130c3808854804f009c00e800101aa010a013c02700e60074000803301ee00bc327806580aa01940368009012e0052032c06d0abe)) (q (ReplayFast.packedGroup 4 0x71c000884d0c9e021c60e87df085a0102000c00f001a0334001801900ea001c036802901a600040028454801f002c01d806d0006005c02c804500ea00fc1dd8009087e08f404e8637010a015414386ab006a02ec42387fb10a2130c09581570fbe1fac3f2842d085e1df44ed87170eaa1dd423c8161005a058c22e84e3079e271c0e6816c801b002c01d806d0006005c02c804500ea00fc1dd8009013a18dc0428055050e1aac01a80bb108e1fec428800d182e01f40188033109a1f1c3278087014630743ef87e5085a09043aa8775005a00f2006c00b007601b40018017010a00d4423809d01e6019c03e802e8007002c0014007800e002e026800b013a01b4004832100160d5400a400b809a00ec00582b901d2016400680f105d60ba4187801501be07bc014800f006a01b4017801b006e002432785950c6e130c33987df0fd61f94363877517620044015885d1056014c061811108be06041cf8046802321541158950801f00ec039802101f6038c1378214801b00ec074802900da00d401b8009003618dc0ac400b809a00ec01380590016013c00888d91096015419088eb0b2a01d4036874911c200241dd822b0c6e130c0618c4f156e03dc00e400b801600d41908056801700ec013864300b2005402a801f006a01d400d806d0b2a) (ReplayFast.packedGroup 1 0x26800b0076001c001805500da002400b8851010a027414386ab0c6e016401a8045108e02ec03a803f047a0eec007800d0172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478472 : (runProg 6 (evenMask 217) (s2478472,get4 s2478472 0) p2478472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h48 h90 h92 h94 h123 h124 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478472 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,(R u37 Z1908 37),(R u116 Z2892 116)⟩,⟨⟨(R u71 Z328 71),Z3972,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,(R u108 Z2197 108),Z3219⟩,⟨⟨Z545,Z4059,Z545,Z545⟩,Z1461,(R u108 Z2474 108),Z3469⟩,⟨⟨Z769,(R Z4133 u48 48),Z769,Z769⟩,Z1631,Z2754,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3918,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z995 u52 52),(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z386,Z3990,Z386,Z386⟩,Z1226,(R u108 Z2271 108),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z593 u92 92),Z4077,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 (R u90 Z1539 90) 94),Z2559,Z3530⟩,⟨⟨Z805,(R Z4152 u48 48),Z805,Z805⟩,Z1724,Z2781,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3936,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),(R u57 Z2070 57),(R u57 Z3013 57)⟩,⟨⟨Z451,Z4008,Z451,Z451⟩,(R u121 Z1274 121),Z2347,Z3335⟩,⟨⟨(R Z673 u30 30),Z4094,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1564,(R Z2616 u52 52),Z3616⟩,⟨(R u65 Z845 65),Z1791,Z2806,Z3827⟩⟩,⟨⟨⟨Z264,Z3954,Z264,Z264⟩,(R u71 Z1161 71),(R Z2140 u44 44),(R u121 Z3142 121)⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,Z1365,Z2394,Z3417⟩,⟨⟨(R u7 Z720 7),Z4115,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1597,(R u116 Z2696 116),Z3665⟩,⟨(R u90 Z901 90),(R u37 Z1880 37),Z2850,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,Z1931,(R u57 Z2914 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3976,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1198,(R u124 (R u108 Z2252 108) 124),Z3231⟩,⟨⟨Z549,Z4064,Z549,Z549⟩,(R u94 Z1475 94),(R u57 Z2493 57),Z3495⟩,⟨⟨(R Z780 u48 48),Z4138,(R Z780 u48 48),(R Z780 u48 48)⟩,(R (R Z1657 u92 92) u128 128),Z2760,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3922,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 Z1000 116),(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),Z3994,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1231,(R u37 Z2291 37),Z3273⟩,⟨⟨Z609,Z4082,Z609,Z609⟩,(R u94 Z1546 94),(R Z2564 u52 52),Z3574⟩,⟨⟨Z810,Z4157,Z810,Z810⟩,Z1732,Z2788,Z3789⟩⟩,⟨⟨⟨Z156,Z3941,Z156,Z156⟩,(R Z1098 u30 30),(R u57 Z2083 57),(R u57 Z3106 57)⟩,⟨⟨(R Z461 u26 26),Z4012,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u94 (R u90 Z1319 90) 94),Z2359,Z3372⟩,⟨⟨(R u94 Z688 94),Z4101,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1569,(R u116 Z2627 116),Z3620⟩,⟨Z859,Z1819,Z2811,Z3832⟩⟩,⟨⟨⟨Z288,Z3959,Z288,Z288⟩,(R u71 Z1169 71),(R u108 Z2144 108),Z3158⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,(R (R Z1389 u92 92) u123 123),(R Z2406 u48 48),Z3433⟩,⟨⟨Z728,(R Z4119 u48 48),Z728,Z728⟩,Z1606,(R u37 Z2710 37),Z3674⟩,⟨(R u90 Z908 90),(R u101 Z1890 101),Z2867,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z966,(R u101 Z1937 101),(R u57 Z2918 57)⟩,⟨⟨(R u7 Z340 7),Z3982,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1202,(R u124 (R u108 Z2257 108) 124),Z3235⟩,⟨⟨(R Z568 u44 44),Z4068,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u94 Z1528 94),(R u121 Z2516 121),Z3510⟩,⟨⟨Z794,Z4142,Z794,Z794⟩,(R u37 (R u1 Z1677 1) 37),Z2766,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3926 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 Z1012 116),(R Z2033 u48 48),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z422 65),Z4000,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1250 57),(R u101 Z2316 101),Z3321⟩,⟨⟨(R Z647 u69 69),Z4086,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1555,(R u116 Z2568 116),Z3579⟩,⟨⟨(R u1 Z821 1),Z4163,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1755,Z2793,Z3805⟩⟩,⟨⟨⟨Z160,Z3946,Z160,Z160⟩,(R u94 Z1119 94),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨(R u90 Z478 90),Z4034,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1341,Z2368,Z3384⟩,⟨⟨(R u94 Z695 94),Z4106,(R u94 Z695 94),(R u94 Z695 94)⟩,Z1579,(R u124 (R u116 Z2681 116) 124),Z3652⟩,⟨Z871,(R (R Z1839 u44 44) u52 52),Z2819,Z3839⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3964,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),(R Z2168 u122 122),(R Z3182 u30 30)⟩,⟨⟨Z522,Z4051,Z522,Z522⟩,(R Z1393 u123 123),Z2420,Z3439⟩,⟨⟨(R u71 Z742 71),Z4123,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1614,(R u101 Z2729 101),Z3707⟩,⟨Z919,(R u101 Z1896 101),Z2879,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3913,(R u1 Z36 1),(R u1 Z36 1)⟩,Z991,Z1958,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z362 71),Z3986,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1219,(R u124 (R u108 Z2265 108) 124),Z3253⟩,⟨⟨(R Z572 u44 44),(R Z4072 u48 48),(R Z572 u44 44),(R Z572 u44 44)⟩,(R u94 Z1535 94),(R u121 Z2529 121),Z3524⟩,⟨⟨Z799,(R Z4147 u48 48),Z799,Z799⟩,(R u101 (R u65 Z1703 65) 101),Z2771,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z2057,(R u57 Z2954 57)⟩,⟨⟨Z440,Z4004,Z440,Z440⟩,(R u121 (R u90 Z1265 90) 121),Z2335,Z3325⟩,⟨⟨Z663,(R Z4090 u48 48),Z663,Z663⟩,Z1559,(R u116 Z2583 116),Z3610⟩,⟨(R u1 Z830 1),Z1761,Z2799,Z3821⟩⟩,⟨⟨⟨Z190,Z3950,Z190,Z190⟩,(R u7 Z1145 7),Z2126,(R u121 Z3132 121)⟩,⟨⟨(R u90 Z485 90),Z4038,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1358,Z2373,Z3390⟩,⟨⟨(R u7 Z707 7),Z4110,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1588,(R u124 (R u116 Z2688 116) 124),Z3658⟩,⟨Z883,(R (R Z1844 u44 44) u52 52),Z2834,Z3861⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3968,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,(R Z2191 u44 44),(R u94 Z3194 94)⟩,⟨⟨Z535,Z4055,Z535,Z535⟩,Z1411,Z2463,Z3452⟩,⟨⟨Z758,Z4129,Z758,Z758⟩,(R Z1627 u30 30),(R u101 Z2742 101),Z3713⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R Z2884 u52 52),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u37 Z1910 37),(R u116 Z2897 116)⟩,⟨⟨(R u71 Z330 71),(R Z3973 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1195,(R u108 Z2200 108),Z3220⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,(R Z1469 u30 30),(R Z2485 u128 128),Z3477⟩,⟨⟨Z770,Z4134,Z770,Z770⟩,(R Z1632 u30 30),Z2755,Z3721⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3919,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z996 u52 52),(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z387,Z3991,Z387,Z387⟩,Z1228,Z2276,(R Z3263 u123 123)⟩,⟨⟨Z599,Z4078,Z599,Z599⟩,(R u94 (R u90 Z1543 90) 94),Z2560,Z3531⟩,⟨⟨Z806,Z4153,Z806,Z806⟩,Z1726,Z2783,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3937,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,(R u57 Z2074 57),(R u57 Z3014 57)⟩,⟨⟨Z453,Z4009,Z453,Z453⟩,(R u121 Z1276 121),Z2348,Z3337⟩,⟨⟨(R Z675 u30 30),Z4095,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1565,(R Z2618 u52 52),Z3617⟩,⟨(R u65 Z847 65),Z1813,Z2807,Z3828⟩⟩,⟨⟨⟨Z267,Z3955,Z267,Z267⟩,(R u71 Z1163 71),(R Z2141 u44 44),(R u121 Z3143 121)⟩,⟨⟨Z497,(R Z4043 u48 48),Z497,Z497⟩,Z1366,Z2395,Z3424⟩,⟨⟨(R u7 Z722 7),Z4116,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1598,Z2700,Z3666⟩,⟨(R u90 Z904 90),(R u37 Z1885 37),Z2855,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,Z958,(R u101 Z1932 101),(R u57 Z2915 57)⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,Z1199,(R u108 Z2254 108),Z3232⟩,⟨⟨Z552,Z4065,Z552,Z552⟩,(R u94 Z1476 94),(R u57 Z2497 57),Z3501⟩,⟨⟨(R Z782 u48 48),Z4139,(R Z782 u48 48),(R Z782 u48 48)⟩,Z1659,Z2762,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3923,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 Z1003 116),Z2011,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z405 1),Z3995,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1234,(R u37 Z2294 37),Z3279⟩,⟨⟨(R Z621 u5 5),Z4083,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1550 94),(R Z2565 u52 52),Z3575⟩,⟨⟨Z811,Z4158,Z811,Z811⟩,Z1734,Z2790,Z3791⟩⟩,⟨⟨⟨Z157,Z3943,Z157,Z157⟩,(R Z1100 u30 30),(R u121 Z2093 121),(R u57 Z3110 57)⟩,⟨⟨(R u90 Z469 90),Z4013,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u94 (R u90 Z1320 90) 94),Z2361,Z3373⟩,⟨⟨(R u94 Z690 94),Z4103,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1571,(R Z2646 u123 123),Z3635⟩,⟨Z864,Z1822,Z2813,Z3833⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3960,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1171 71),(R u108 Z2145 108),Z3179⟩,⟨⟨Z509,Z4048,Z509,Z509⟩,(R (R Z1390 u92 92) u123 123),Z2411,Z3434⟩,⟨⟨(R u71 Z736 71),Z4120,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1611,(R u37 Z2712 37),Z3689⟩,⟨(R u90 Z910 90),(R u101 Z1891 101),Z2868,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3909,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,(R u101 Z1938 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z341 7),Z3983,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1212,(R u124 (R u108 Z2259 108) 124),Z3236⟩,⟨⟨(R Z569 u44 44),Z4069,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u94 (R u90 Z1531 90) 94),(R u121 Z2519 121),Z3512⟩,⟨⟨Z795,Z4143,Z795,Z795⟩,(R u37 (R u1 Z1678 1) 37),Z2767,Z3757⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,(R Z1017 u92 92),(R Z2035 u48 48),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z424 65),Z4001,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),(R u101 Z2317 101),Z3322⟩,⟨⟨(R Z651 u69 69),Z4087,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1556,(R u116 Z2571 116),Z3582⟩,⟨⟨(R u1 Z825 1),Z4164,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1757,Z2795,Z3816⟩⟩,⟨⟨⟨Z161,Z3947,Z161,Z161⟩,(R u94 Z1122 94),(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨⟨(R u90 Z480 90),Z4035,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1347,Z2369,Z3385⟩,⟨⟨(R u94 Z697 94),(R Z4107 u48 48),(R u94 Z697 94),(R u94 Z697 94)⟩,Z1583,(R u124 (R u116 Z2682 116) 124),Z3653⟩,⟨Z876,(R Z1840 u44 44),Z2824,Z3840⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3965,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,Z2170,(R Z3183 u30 30)⟩,⟨⟨Z523,Z4052,Z523,Z523⟩,Z1399,Z2430,Z3443⟩,⟨⟨(R u71 Z746 71),Z4124,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1615,(R u101 Z2732 101),Z3708⟩,⟨Z921,(R u101 Z1898 101),(R Z2880 u52 52),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3914,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z992 u52 52),(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z368 71),Z3987,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1223,(R u124 (R u108 Z2266 108) 124),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u108 Z576 108),Z4073,(R u108 Z576 108),(R u108 Z576 108)⟩,(R u94 Z1536 94),(R u121 Z2532 121),Z3525⟩,⟨⟨Z800,(R Z4148 u48 48),Z800,Z800⟩,(R u101 (R u65 Z1704 65) 101),Z2772,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1046 u5 5),Z2060,(R u57 Z3010 57)⟩,⟨⟨Z441,Z4005,Z441,Z441⟩,(R u121 (R u90 Z1268 90) 121),Z2336,Z3327⟩,⟨⟨Z665,Z4091,Z665,Z665⟩,Z1560,(R Z2592 u122 122),Z3613⟩,⟨Z833,Z1773,Z2801,Z3823⟩⟩,⟨⟨⟨Z191,Z3951,Z191,Z191⟩,(R u7 Z1146 7),Z2135,(R u121 Z3136 121)⟩,⟨⟨(R u90 Z486 90),Z4039,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1362,Z2377,Z3397⟩,⟨⟨(R u7 Z713 7),Z4112,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1589,(R u124 (R u116 Z2690 116) 124),Z3660⟩,⟨(R Z885 u26 26),(R u37 Z1873 37),Z2837,Z3866⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3969,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1189,(R Z2193 u44 44),(R u94 Z3204 94)⟩,⟨⟨Z538,Z4056,Z538,Z538⟩,(R (R Z1418 u26 26) u60 60),(R u108 Z2466 108),Z3454⟩,⟨⟨Z759,Z4130,Z759,Z759⟩,(R Z1628 u30 30),(R u101 Z2745 101),Z3715⟩,⟨Z932,Z1905,(R Z2885 u52 52),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,Z948,(R u37 Z1912 37),(R u116 Z2898 116)⟩,⟨⟨(R u71 Z331 71),Z3974,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1196,(R u108 Z2203 108),Z3225⟩,⟨⟨Z547,Z4061,Z547,Z547⟩,(R Z1470 u30 30),Z2488,Z3479⟩,⟨⟨Z772,Z4135,Z772,Z772⟩,(R u94 Z1634 94),Z2757,Z3722⟩⟩,⟨⟨⟨Z61,Z3920,Z61,Z61⟩,Z997,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z389 1),(R Z3992 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1229,(R u37 Z2278 37),Z3266⟩,⟨⟨Z602,Z4079,Z602,Z602⟩,(R u94 (R u90 Z1544 90) 94),(R Z2562 u52 52),Z3534⟩,⟨⟨Z807,Z4154,Z807,Z807⟩,Z1727,Z2784,Z3786⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z1089,(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨⟨Z455,(R Z4010 u48 48),Z455,Z455⟩,(R u121 Z1277 121),Z2349,Z3338⟩,⟨⟨(R Z678 u30 30),Z4099,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1566,(R Z2619 u52 52),Z3618⟩,⟨(R u65 Z849 65),Z1814,Z2808,Z3829⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3956,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1165 71),Z2142,(R u121 Z3144 121)⟩,⟨⟨Z499,Z4044,Z499,Z499⟩,Z1378,Z2401,Z3427⟩,⟨⟨(R u7 Z723 7),Z4117,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1600,(R u37 Z2703 37),Z3668⟩,⟨(R u90 Z905 90),(R u37 (R Z1888 u5 5) 37),Z2859,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u101 Z1933 101),(R u57 Z2916 57)⟩,⟨⟨(R u7 Z338 7),Z3979,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1200,(R u124 (R u108 Z2255 108) 124),Z3233⟩,⟨⟨Z557,Z4066,Z557,Z557⟩,Z1499,(R u57 Z2499 57),Z3508⟩,⟨⟨Z785,(R Z4140 u48 48),Z785,Z785⟩,(R u37 (R u1 Z1666 1) 37),Z2764,Z3753⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3924,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 Z1006 116),Z2023,(R u121 Z2941 121)⟩,⟨⟨Z410,Z3997,Z410,Z410⟩,Z1235,Z2299,Z3318⟩,⟨⟨(R Z625 u5 5),Z4084,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1553,Z2566,Z3577⟩,⟨⟨(R u1 Z814 1),Z4160,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1749,Z2791,Z3792⟩⟩,⟨⟨⟨Z158,Z3944,Z158,Z158⟩,(R Z1102 u30 30),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨(R u90 Z472 90),Z4015,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u94 (R u90 Z1331 90) 94),Z2362,Z3380⟩,⟨⟨(R u94 Z692 94),Z4104,(R u94 Z692 94),(R u94 Z692 94)⟩,Z1572,(R u124 (R u116 Z2675 116) 124),Z3644⟩,⟨Z865,Z1825,Z2815,Z3835⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3961,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),(R u108 Z2147 108),(R Z3180 u30 30)⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,(R (R Z1391 u92 92) u123 123),Z2414,Z3436⟩,⟨⟨(R u71 Z739 71),Z4121,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1612,(R u37 Z2719 37),Z3691⟩,⟨Z913,(R u101 Z1892 101),Z2869,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,(R u101 Z1939 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z343 7),Z3984,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1213,(R u124 (R u108 Z2261 108) 124),Z3251⟩,⟨⟨(R Z570 u44 44),Z4070,(R Z570 u44 44),(R Z570 u44 44)⟩,(R u94 (R u90 Z1532 90) 94),(R u121 Z2523 121),Z3514⟩,⟨⟨Z796,Z4145,Z796,Z796⟩,(R u101 (R u65 Z1692 65) 101),Z2768,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3928,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,Z2051,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z428 65),Z4002,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1253 57),Z2325,Z3323⟩,⟨⟨Z652,Z4088,Z652,Z652⟩,Z1557,Z2577,Z3589⟩,⟨⟨(R u1 Z827 1),Z4167,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1758,Z2796,Z3818⟩⟩,⟨⟨⟨Z178,Z3948,Z178,Z178⟩,(R u7 Z1137 7),Z2112,(R u57 Z3123 57)⟩,⟨⟨(R u90 Z482 90),Z4036,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1349,Z2370,Z3386⟩,⟨⟨Z700,Z4108,Z700,Z700⟩,Z1584,(R u124 (R u116 Z2684 116) 124),Z3654⟩,⟨Z877,(R (R Z1842 u44 44) u52 52),Z2829,Z3841⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3966,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,Z2183,(R Z3184 u30 30)⟩,⟨⟨Z525,Z4053,Z525,Z525⟩,Z1400,Z2434,Z3445⟩,⟨⟨(R u71 Z748 71),Z4125,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1616,(R u101 Z2738 101),Z3710⟩,⟨Z922,(R u101 Z1899 101),(R Z2881 u52 52),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3915,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z993 u52 52),(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),Z3988,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,(R u124 (R u108 Z2268 108) 124),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u108 Z579 108),Z4074,(R u108 Z579 108),(R u108 Z579 108)⟩,(R u94 (R u90 Z1537 90) 94),Z2537,Z3527⟩,⟨⟨Z803,(R Z4149 u48 48),Z803,Z803⟩,Z1712,Z2773,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3932,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1049 u5 5),Z2064,(R u57 Z3011 57)⟩,⟨⟨Z444,Z4006,Z444,Z444⟩,(R u121 (R u90 Z1270 90) 121),Z2339,Z3328⟩,⟨⟨Z667,Z4092,Z667,Z667⟩,Z1562,Z2594,Z3614⟩,⟨(R u65 Z840 65),Z1787,Z2804,Z3825⟩⟩,⟨⟨⟨Z247,Z3952,Z247,Z247⟩,(R u7 Z1148 7),(R Z2138 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z488,Z4040,Z488,Z488⟩,Z1363,Z2380,Z3401⟩,⟨⟨(R u7 Z714 7),Z4113,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1592,(R u124 (R u116 Z2691 116) 124),Z3661⟩,⟨(R u90 Z892 90),(R u37 Z1875 37),Z2841,Z3868⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3970,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1191,(R Z2194 u44 44),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z540,Z4057,Z540,Z540⟩,Z1447,(R u108 Z2468 108),Z3458⟩,⟨⟨Z761,Z4131,Z761,Z761⟩,(R Z1629 u30 30),Z2748,Z3716⟩,⟨Z935,(R u37 Z1906 37),(R u116 Z2886 116),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,(R u37 Z1915 37),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z332 71),Z3975,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1197,(R Z2222 u123 123),Z3229⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,(R Z1471 u30 30),(R u57 Z2490 57),Z3485⟩,⟨⟨Z775,Z4136,Z775,Z775⟩,(R u94 Z1635 94),Z2758,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3921,(R u65 Z64 65),(R u65 Z64 65)⟩,Z999,(R u101 (R u71 Z1999 71) 101),(R u57 Z2929 57)⟩,⟨⟨(R u1 Z392 1),Z3993,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1230,(R u37 Z2281 37),Z3268⟩,⟨⟨Z605,Z4080,Z605,Z605⟩,(R u94 (R u90 Z1545 90) 94),(R Z2563 u52 52),Z3572⟩,⟨⟨Z809,Z4156,Z809,Z809⟩,Z1728,Z2786,Z3787⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z1092,(R u57 Z2080 57),Z3105⟩,⟨⟨Z458,Z4011,Z458,Z458⟩,(R u121 Z1279 121),Z2358,Z3339⟩,⟨⟨(R u94 Z681 94),Z4100,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1568,(R u116 Z2624 116),Z3619⟩,⟨(R u65 Z853 65),Z1818,Z2810,Z3830⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3958,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1167 71),(R Z2143 u44 44),Z3155⟩,⟨⟨Z500,Z4045,Z500,Z500⟩,Z1384,(R Z2404 u48 48),Z3432⟩,⟨⟨(R u7 Z725 7),(R Z4118 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1603,(R u37 Z2706 37),Z3670⟩,⟨(R u90 Z907 90),(R u101 Z1889 101),Z2862,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,(R u101 Z1936 101),(R u57 Z2917 57)⟩,⟨⟨(R u7 Z339 7),Z3980,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1201,(R u108 Z2256 108),Z3234⟩,⟨⟨Z560,Z4067,Z560,Z560⟩,(R u94 (R u90 Z1527 90) 94),(R u57 Z2503 57),Z3509⟩,⟨⟨Z788,Z4141,Z788,Z788⟩,(R u37 (R u1 Z1672 1) 37),Z2765,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3925 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 Z1009 116),Z2030,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z415 65),Z3998,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),(R u101 Z2313 101),Z3319⟩,⟨⟨Z626,Z4085,Z626,Z626⟩,Z1554,(R Z2567 u52 52),Z3578⟩,⟨⟨(R u1 Z817 1),Z4161,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1750,Z2792,Z3801⟩⟩,⟨⟨⟨Z159,Z3945,Z159,Z159⟩,(R u94 Z1113 94),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨(R u90 Z476 90),Z4016,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2367,Z3382⟩,⟨⟨(R u94 Z694 94),Z4105,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1577,(R u124 (R u116 Z2678 116) 124),Z3645⟩,⟨Z868,Z1831,Z2817,Z3837⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3963,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),(R u108 Z2156 108),(R Z3181 u30 30)⟩,⟨⟨Z515,Z4050,Z515,Z515⟩,(R (R Z1392 u92 92) u123 123),Z2418,Z3437⟩,⟨⟨(R u71 Z740 71),Z4122,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1613,Z2722,Z3696⟩,⟨Z917,(R u101 Z1895 101),Z2873,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z3912,Z35,Z35⟩,Z973,Z1957,(R u57 Z2921 57)⟩,⟨⟨Z360,Z3985,Z360,Z360⟩,Z1217,(R u124 (R u108 Z2263 108) 124),Z3252⟩,⟨⟨(R Z571 u44 44),Z4071,(R Z571 u44 44),(R Z571 u44 44)⟩,(R u94 (R u90 Z1533 90) 94),(R u121 Z2525 121),Z3515⟩,⟨⟨Z797,Z4146,Z797,Z797⟩,(R u101 (R u65 Z1698 65) 101),Z2770,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1028,Z2053,(R u57 Z2952 57)⟩,⟨⟨Z436,Z4003,Z436,Z436⟩,(R u57 Z1254 57),Z2329,Z3324⟩,⟨⟨Z659,(R Z4089 u48 48),Z659,Z659⟩,Z1558,(R u116 Z2580 116),Z3591⟩,⟨(R u1 Z828 1),Z1760,Z2798,Z3820⟩⟩,⟨⟨⟨Z184,Z3949,Z184,Z184⟩,(R u7 Z1143 7),Z2117,(R u57 Z3124 57)⟩,⟨⟨(R u90 Z483 90),Z4037,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1355,Z2371,Z3388⟩,⟨⟨Z705,Z4109,Z705,Z705⟩,Z1586,(R u124 (R u116 Z2687 116) 124),Z3656⟩,⟨Z880,(R (R Z1843 u44 44) u52 52),Z2832,Z3854⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3967,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1186,Z2188,(R u94 Z3193 94)⟩,⟨⟨Z531,Z4054,Z531,Z531⟩,Z1402,(R u108 Z2462 108),Z3446⟩,⟨⟨(R u71 Z749 71),Z4128,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1626,(R u101 Z2740 101),Z3712⟩,⟨Z924,(R u101 Z1901 101),(R Z2882 u52 52),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3916,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z994 u52 52),(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z370 71),Z3989,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1225,(R u124 (R u108 Z2269 108) 124),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u108 Z590 108),Z4075,(R u108 Z590 108),(R u108 Z590 108)⟩,(R u94 (R u90 Z1538 90) 94),Z2541,Z3528⟩,⟨⟨Z804,(R Z4151 u48 48),Z804,Z804⟩,Z1723,Z2776,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3935,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1070 u69 69),(R u57 Z2067 57),(R u57 Z3012 57)⟩,⟨⟨Z447,Z4007,Z447,Z447⟩,(R u121 (R u90 Z1271 90) 121),Z2346,Z3330⟩,⟨⟨Z670,Z4093,Z670,Z670⟩,Z1563,(R Z2615 u52 52),Z3615⟩,⟨(R u65 Z843 65),Z1788,Z2805,Z3826⟩⟩,⟨⟨⟨Z261,(R Z3953 u48 48),Z261,Z261⟩,(R u7 Z1149 7),(R Z2139 u44 44),(R u121 Z3138 121)⟩,⟨⟨Z493,Z4041,Z493,Z493⟩,Z1364,Z2382,Z3410⟩,⟨⟨(R u7 Z719 7),Z4114,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1595,(R u124 (R u116 Z2693 116) 124),Z3663⟩,⟨(R u90 Z899 90),(R u37 Z1879 37),Z2843,Z3873⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3971,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,(R Z2195 u44 44),Z3211⟩,⟨⟨Z541,(R Z4058 u48 48),Z541,Z541⟩,Z1459,Z2470,Z3464⟩,⟨⟨Z764,Z4132,Z764,Z764⟩,(R Z1630 u30 30),Z2753,Z3718⟩,⟨Z938,(R u37 Z1907 37),(R u116 Z2891 116),Z3897⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478472 ok2478472)
