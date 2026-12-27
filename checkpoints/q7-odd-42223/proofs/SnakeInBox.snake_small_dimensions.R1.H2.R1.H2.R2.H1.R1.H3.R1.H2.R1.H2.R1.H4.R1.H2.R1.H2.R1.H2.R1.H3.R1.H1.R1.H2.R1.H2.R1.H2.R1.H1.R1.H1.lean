import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3457327) (lf 141839281831940) (lf 141839281831940)) (lf 127005338427555) (lf 7084410014100092207262) (lf 15839568068)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (lf 1062952877965025450) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (lf 1499315) (lf 122610110881991) (lf 17114783927)) (node (lf 35736342749209) (lf 105016045559963) (lf 123709890928797) (lf 3260675))) (node (node (node (lf 2751668233) (lf 3506491) (lf 2751668233) (lf 2751668233)) (lf 89464347826477860678582280) (lf 106115691389105) (lf 7584161895)) (node (node (lf 1237015) (lf 3441009) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 123709085556881) (lf 140203773485287)) (node (lf 18143888236565) (lf 12617924756) (lf 53332287332377) (lf 16980599003)) (node (lf 106113677893785) (lf 68723839311917) (lf 12913288357932669026334) (lf 3162383))) (node (node (node (lf 1302673) (lf 3244363) (lf 1302673) (lf 1302673)) (lf 10994736874783114616866) (lf 6778560517) (lf 16846250155)) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (lf 35737416605713) (lf 14430134419) (lf 1007733)) (node (lf 121508719730843) (lf 105015642841239) (lf 104576584825608357357961242) (lf 2089087)) (node (lf 6644097059) (lf 139101174472861) (lf 123710025212113) (lf 3408153))) (node (node (node (lf 14027071633) (lf 3408215) (lf 14027071633) (lf 14027071633)) (lf 1417261) (lf 12101532535097922191368) (lf 132507057873125)) (node (node (lf 84122774184073) (lf 139649252048936) (lf 84122774184073) (lf 84122774184073)) (lf 106114751766673) (lf 119311307415701) (lf 2056403)) (node (lf 6375858207) (lf 12416639145) (lf 53332555767837) (lf 9408965512754617893054)) (node (lf 30239724216359) (lf 106115691405495) (lf 6778806307) (lf 3260711)))) (node (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (lf 1035923583082487970) (lf 9371810785588483047582) (lf 108203214755541699262988326)) (node (node (lf 46730922074117) (lf 3408231) (lf 46730922074117) (lf 46730922074117)) (lf 1062952877965025420) (lf 15906611405) (lf 1957999)) (node (node (lf 102814874558611) (lf 1835104) (lf 102814874558611) (lf 102814874558611)) (lf 12550856883) (lf 9076798002144061571222) (lf 2056315)) (node (lf 35736342732817) (lf 9224227824150620029082) (lf 139103053717709) (lf 3350935))) (node (node (node (lf 11275534473) (lf 3440961) (lf 11275534473) (lf 11275534473)) (lf 101166882300070) (lf 106115288670369) (lf 62129454227497)) (node (node (lf 47830836387863) (lf 3424627) (lf 47830836387863) (lf 47830836387863)) (lf 12819226795) (lf 131955422757008) (lf 1974385)) (node (lf 51129237069837) (lf 31339772698647) (lf 119311441764505) (lf 17114816699)) (node (lf 123708011454621) (lf 106115557187757) (lf 140202833862871) (lf 3293455))) (node (node (node (lf 1187857) (lf 3440973) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 125908377247941) (lf 68726792478821)) (node (node (lf 963857191877664914) (lf 3539327) (lf 963857191877664914) (lf 963857191877664914)) (lf 62126769446953) (lf 46734814781461) (lf 974947)) (node (lf 8117288054694580748428) (lf 9076653869361651925142) (lf 14832853147) (lf 115457101795695841518534718)) (node (lf 12013854883) (lf 9298023808194401632412) (lf 123710025113761) (lf 3522841))) (node (node (node (lf 1812127763) (lf 3359067) (lf 1812127763) (lf 1812127763)) (lf 59926403964965) (lf 1794253) (lf 130307900350637)) (node (node (lf 119307280490633) (lf 123157516910646) (lf 119307280490633) (lf 119307280490633)) (lf 132504104607913) (lf 972894631594852500) (lf 8389566565)) (node (lf 12819112095) (lf 101717107875993) (lf 51132995575837) (lf 8523751521)) (node (lf 56628003266595) (lf 106115691372719) (lf 64328745918501) (lf 3424553)))) (node (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (lf 57727112241189) (lf 4362592313) (lf 135255904018630)) (node (node (lf 117108257235091) (lf 3359083) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 1712209) (lf 13503521126143666995246)) (node (node (lf 120409073901723) (lf 1966192) (lf 120409073901723) (lf 120409073901723)) (lf 12550824083) (lf 1777753) (lf 8389615675)) (node (lf 53330676293657) (lf 1548349) (lf 8265136760400524181660) (lf 3490053))) (node (node (node (lf 42334217805837) (lf 3342663) (lf 42334217805837) (lf 42334217805837)) (lf 101166882300040) (lf 869299194305052832) (lf 7315742763)) (node (node (lf 10256777031044749778962) (lf 3449251) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040583343) (lf 5704933395) (lf 132507192107185)) (node (lf 85835946946058649289785356) (lf 93694038668630720082395158) (lf 123159866687640) (lf 114852565098911132447113276)) (node (lf 123708011454609) (lf 12685107357) (lf 140202699579551) (lf 3358995))) (node (node (node (lf 3288473609) (lf 3277139) (lf 3288473609) (lf 3288473609)) (lf 129204361715875) (lf 6912925767) (lf 62129722662989)) (node (node (lf 31337759301641) (lf 1245208) (lf 31337759301641) (lf 31337759301641)) (lf 106114751783085) (lf 102762974708232082422267924) (lf 1007667)) (node (lf 1302559) (lf 1515577) (lf 14698569883) (lf 140204310388927)) (node (lf 55528357404707) (lf 35738356244511) (lf 123709622460577) (lf 3490077))) (node (node (node (lf 10403094675) (lf 3277151) (lf 10403094675) (lf 10403094675)) (lf 59926403915789) (lf 1679437) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 1490998) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8855301943827497320592) (lf 52232775720983) (lf 8523800679)) (node (lf 14966579355) (lf 106115288604825) (lf 123709890978005) (lf 8389533761)) (node (lf 10847144907794660253730) (lf 140200686117023) (lf 107598382910851810972958756) (lf 3195179)))) (node (node (node (node (lf 2751537157) (lf 3359035) (lf 2751537157) (lf 2751537157)) (lf 57727649128457) (lf 96716463925156082222497824) (lf 1108016365720617126)) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 6510223377) (lf 132507192090799)) (node (lf 981886983952629915) (lf 12685090965) (lf 6510288983) (lf 8255266875)) (node (lf 106113677910169) (lf 33539064438813) (lf 53332690001951) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 3457353) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 5704884293) (lf 16040960235)) (node (node (lf 118207768879251) (lf 3391869) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 14430150867) (lf 1085498367919390896)) (node (lf 85837127663781805736230924) (lf 93696104730989123407757334) (lf 6241869851) (lf 139105000063164)) (node (lf 8265006124671490523280) (lf 12953559213) (lf 1843297) (lf 3211543))) (node (node (node (lf 10805715081) (lf 3473749) (lf 10805715081) (lf 10805715081)) (lf 1053937981860438178) (lf 4765294601) (lf 68726792429613)) (node (node (lf 84628054252196339615170568) (lf 131951865233436) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 132504104607919) (lf 121510330785989) (lf 111830139851395718072385586)) (node (lf 2080595991) (lf 35737953443865) (lf 68725718605909) (lf 1148555360443678910)) (node (lf 55528357404677) (lf 69823350956087) (lf 1013431976446263456) (lf 3359011))) (node (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (lf 90673421238057828838834188) (lf 7315496973) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 1572928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405347) (lf 103367511405016791359471638) (lf 7986798647)) (node (lf 8191210140627843104918) (lf 94905178124558541550665770) (lf 121510733455517) (lf 1729451533659799616)) (node (lf 100617059377319) (lf 140200551866543) (lf 15839568068) (lf 3440941))))) (node (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 9371810785588751548590) (lf 1892455)) (node (node (lf 46731190509587) (lf 3506533) (lf 46731190509587) (lf 46731190509587)) (lf 1062946280693907596) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 87421711769747) (lf 131955757547606) (lf 87421711769747) (lf 87421711769747)) (lf 1532083) (lf 122609976533143) (lf 16577781975)) (node (lf 18143888220177) (lf 103916399583387) (lf 139103322218701) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 3522875) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678565896) (lf 106115691389089) (lf 62129454243881)) (node (node (lf 30238247673875) (lf 3482023) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 132505178579089) (lf 140203773452463)) (node (lf 18143888236557) (lf 12617973908) (lf 5973385241) (lf 16980598971)) (node (lf 123705863938201) (lf 68723839311901) (lf 123710025195735) (lf 3211535))) (node (node (node (lf 1433745) (lf 3260747) (lf 1433745) (lf 1433745)) (lf 96218878664867) (lf 55531042086981) (lf 1126030764565946538)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 62126769446957) (lf 14698569875) (lf 958563)) (node (lf 88521223348365) (lf 105015642742935) (lf 14967087323) (lf 8523735135)) (node (lf 6644129827) (lf 12684992669) (lf 123710025212065) (lf 3424537))) (node (node (node (lf 14027202705) (lf 3473751) (lf 14027202705) (lf 14027202705)) (lf 26941055131685) (lf 12101532535098593296392) (lf 139104396091627)) (node (node (lf 88520954929289) (lf 100067101294636) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607917) (lf 121510330671253) (lf 2056371)) (node (lf 86441664369572614550798358) (lf 12416639129) (lf 53332555702301) (lf 8523849841)) (node (lf 56628003282983) (lf 106115691405487) (lf 7181492323) (lf 3309863)))) (node (node (node (node (lf 4630618117) (lf 3408183) (lf 4630618117) (lf 4630618117)) (lf 1035927981531660455) (lf 9371806279240076607646) (lf 108203214782563847118569510)) (node (node (lf 46731190509573) (lf 3457383) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 14832738445) (lf 62129856897071)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 12282388643) (lf 9076770979996205891734) (lf 8523849851)) (node (lf 53328528777233) (lf 9224227824150619963546) (lf 139103053717661) (lf 3391749))) (node (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (lf 96768366002312) (lf 7121298999747529801888) (lf 7047258153)) (node (node (lf 47832447000599) (lf 3506547) (lf 47832447000599) (lf 47832447000599)) (lf 16040452267) (lf 1728595) (lf 62129856946257)) (node (lf 18143888187405) (lf 34638307680295) (lf 123709622509721) (lf 16846250171)) (node (lf 106113677861009) (lf 106115557187741) (lf 123710025162911) (lf 3326223))) (node (node (node (lf 1140957193) (lf 3457357) (lf 1140957193) (lf 1140957193)) (lf 129204227498147) (lf 14228750533) (lf 59930565189677)) (node (node (lf 963870386419859607) (lf 3211649) (lf 963870386419859607) (lf 963870386419859607)) (lf 91882494582086001678942224) (lf 102762974726248130400632900) (lf 974899)) (node (lf 8117414157133615939732) (lf 9076626847213796245654) (lf 14967070931) (lf 140204578824415)) (node (lf 97867944738979) (lf 1564735) (lf 123709890961617) (lf 3375389))) (node (node (node (lf 5570256915) (lf 3490139) (lf 5570256915) (lf 5570256915)) (lf 26941055082509) (lf 1925325) (lf 139104127639725)) (node (node (lf 119309428007061) (lf 125356540198966) (lf 119309428007061) (lf 119309428007061)) (lf 132503030800529) (lf 990909030104334484) (lf 8389566549)) (node (lf 14966595743) (lf 12953526441) (lf 68725718556701) (lf 8523751489)) (node (lf 56628540137507) (lf 106115691372703) (lf 59930162274341) (lf 3457321)))) (node (node (node (node (lf 1140924421) (lf 3522871) (lf 1140924421) (lf 1140924421)) (lf 57727649128487) (lf 4362592289) (lf 135255904018598)) (node (node (lf 10537312403) (lf 3506539) (lf 10537312403) (lf 10537312403)) (lf 3154468903) (lf 6510223437) (lf 13503584177088541573166)) (node (node (lf 120409073868947) (lf 138554572243056) (lf 120409073868947) (lf 120409073868947)) (lf 12685090995) (lf 53332287348821) (lf 8523833451)) (node (lf 87046200935750735069642768) (lf 35738222026797) (lf 9298167940976811278492) (lf 3514795))) (node (node (node (lf 9887797121270329483268) (lf 3375433) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1400875) (lf 869299194036617376) (lf 7449960491)) (node (node (lf 10256777044239291965458) (lf 3187075) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1450033) (lf 6107619411) (lf 132507057660081)) (node (lf 85837127663781805736280084) (lf 93696104730989123407855654) (lf 123159866671256) (lf 139105067180221)) (node (lf 7084274890716363292816) (lf 16980091067) (lf 1008928926708973726) (lf 3391763))) (node (node (node (lf 82209907429036952849055752) (lf 3375445) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167055019) (lf 179227241136199) (lf 62129722662957)) (node (node (lf 48930482233353) (lf 94568469331996) (lf 48930482233353) (lf 48930482233353)) (lf 132503030849709) (lf 102762974726246480931749908) (lf 811091)) (node (lf 2214846487) (lf 35737953558569) (lf 16846119067) (lf 140204310257855)) (node (lf 24741763391493) (lf 69823350956091) (lf 1013431976714764496) (lf 3522845))) (node (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (lf 90671650296583557193433100) (lf 6241755205) (lf 139104396091597)) (node (node (lf 7969822190145161576596) (lf 117660227125306) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8855301943827497287824) (lf 103367511432038939215151174) (lf 8523800663)) (node (lf 12819095703) (lf 864792845495894168) (lf 139103322218715) (lf 8389402689)) (node (lf 96218610196643) (lf 105015911309487) (lf 107598678058756990325784612) (lf 3309867)))) (node (node (node (node (lf 22541666230281) (lf 3391803) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678582308) (lf 106115691421881) (lf 62129454243941)) (node (node (lf 14295441557) (lf 3309935) (lf 14295441557) (lf 14295441557)) (lf 7449600047) (lf 7583965201) (lf 140203907735783)) (node (lf 981886983818403986) (lf 12617973938) (lf 53332287348761) (lf 8255135803)) (node (lf 123705863954585) (lf 68723570860077) (lf 69825364451415) (lf 3178765))) (node (node (node (lf 112160656195725) (lf 3490121) (lf 112160656195725) (lf 112160656195725)) (lf 32438747488291) (lf 6778626117) (lf 16846266603)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605737) (lf 14698586323) (lf 132507124760752)) (node (lf 88521223397525) (lf 93696104730988573316399126) (lf 8255168603) (lf 139104999932092)) (node (lf 1335331) (lf 12953559197) (lf 6510338129) (lf 3227927))) (node (node (node (lf 11879456905) (lf 3490133) (lf 11879456905) (lf 11879456905)) (lf 1053944579064430763) (lf 5436399625) (lf 59930162339885)) (node (node (lf 84628054252200188107210760) (lf 1277980) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106114751766697) (lf 121510330785941) (lf 2056439)) (node (lf 4228112411) (lf 1405158271937331224) (lf 51133398294557) (lf 1148555360443547838)) (node (lf 1368103) (lf 34638576148527) (lf 1013430876934635680) (lf 3391779))) (node (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 90673421238059478307602444) (lf 100344827939109294114897932) (lf 139104127590573)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 103367511432038939215052822) (lf 7986667575)) (node (lf 1318945) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3195139)) (node (lf 127005338443943) (lf 140200551866527) (lf 1933541) (lf 3457325))))) (node (node (node (node (node (lf 1327250) (lf 3211569) (lf 1327250) (lf 1327250)) (lf 127005875364007) (lf 9371810785588751548574) (lf 108203214782563847118798918)) (node (node (lf 15944596496389) (lf 3539301) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488486540) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 102815008792731) (lf 1753174) (lf 102815008792731) (lf 102815008792731)) (lf 1466531) (lf 9076798002144061571270) (lf 16577781943)) (node (lf 35736342732825) (lf 7010609527555859234970) (lf 123709890863261) (lf 3293443))) (node (node (node (lf 10201727113) (lf 3375425) (lf 10201727113) (lf 10201727113)) (lf 97318121824393) (lf 106115557171377) (lf 7047274537)) (node (node (lf 47830433718291) (lf 3359091) (lf 47830433718291) (lf 47830433718291)) (lf 16040468655) (lf 132506252353681) (lf 1080995317913796782)) (node (lf 51129505521691) (lf 1499191) (lf 6510288921) (lf 17114816747)) (node (lf 106113677893777) (lf 68723570745373) (lf 140202833862875) (lf 3244303))) (node (node (node (lf 1433759) (lf 3293515) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 46734412128261) (lf 1941613)) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (lf 62125695672337) (lf 981902380739747986) (lf 958547)) (node (lf 121508719763613) (lf 7010591510958326464662) (lf 14832853203) (lf 8523735103)) (node (lf 87650737709102135901454371) (lf 16980091053) (lf 123710025179345) (lf 3473689))) (node (node (node (lf 7674638256168252833928) (lf 3490135) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055131661) (lf 12101532535098593280008) (lf 132507057873069)) (node (node (lf 88520954912905) (lf 1409068) (lf 88520954912905) (lf 88520954912905)) (lf 132503030833297) (lf 990910679573217476) (lf 1728691)) (node (lf 10805829787) (lf 106115288719529) (lf 68725987057693) (lf 8523849825)) (node (lf 56628540153895) (lf 106115691405471) (lf 6913024035) (lf 3375401)))) (node (node (node (node (lf 4630683653) (lf 3424567) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652258) (lf 1581121) (lf 108203214782563297027211302)) (node (node (lf 86321931657363) (lf 3506535) (lf 86321931657363) (lf 86321931657363)) (lf 3288719403) (lf 15906480269) (lf 69826438324327)) (node (node (lf 120409073885339) (lf 1867876) (lf 120409073885339) (lf 120409073885339)) (lf 12282388627) (lf 9076798002144061472918) (lf 8389615723)) (node (lf 53330676293661) (lf 9224218816401005428890) (lf 139103053652125) (lf 3424517))) (node (node (node (lf 24740957921293) (lf 3547567) (lf 24740957921293) (lf 24740957921293)) (lf 101166412513416) (lf 869299194305118384) (lf 7584161833)) (node (node (lf 47832446984211) (lf 3539315) (lf 47832446984211) (lf 47832446984211)) (lf 12819226791) (lf 5839167571) (lf 111225344864161882050265136)) (node (lf 51129505521685) (lf 34638307680279) (lf 123709622493337) (lf 16846119099)) (node (lf 123705863905425) (lf 139101174472891) (lf 140202833862815) (lf 3440913))) (node (node (node (lf 3288473613) (lf 3178833) (lf 3288473613) (lf 3288473613)) (lf 129205167038635) (lf 15302492357) (lf 68726792478765)) (node (node (lf 963870386419851410) (lf 3244417) (lf 963870386419851410) (lf 963870386419851410)) (lf 91882494649641645491191824) (lf 102762089264516544363790356) (lf 1007715)) (node (lf 8117414157133615939724) (lf 9076653869361651826838) (lf 16846151899) (lf 140204578824383)) (node (lf 24741763391523) (lf 35738356244535) (lf 123709890961569) (lf 3391773))) (node (node (node (lf 82814444134824463330082835) (lf 3277149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926672416781) (lf 1925339) (lf 139104396091621)) (node (node (lf 119309428007049) (lf 126456051843126) (lf 119309428007049) (lf 119309428007049)) (lf 132504104607889) (lf 990910679573102740) (lf 7852564565)) (node (lf 10671579287) (lf 12953526425) (lf 68725718491165) (lf 8523620417)) (node (lf 56628540203047) (lf 140200686117047) (lf 107598678076773038304280644) (lf 3506473)))) (node (node (node (node (lf 22541666164741) (lf 3277113) (lf 22541666164741) (lf 22541666164741)) (lf 31338833174537) (lf 4362575929) (lf 130857387475110)) (node (node (lf 14295408787) (lf 3539307) (lf 14295408787) (lf 14295408787)) (lf 7449468971) (lf 7583965261) (lf 132507192090855)) (node (node (lf 837756402579759250) (lf 2064508) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416606357) (lf 5973401685) (lf 8523833435)) (node (lf 106113677910173) (lf 35738222026781) (lf 9298154428528259072156) (lf 3522821))) (node (node (node (lf 95118293082253) (lf 3408201) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 869298094524989600) (lf 7181459499)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (lf 26941189365801) (lf 5839151123) (lf 132507124990160)) (node (lf 85837127663781805736280076) (lf 93696104730989123407855638) (lf 1794139) (lf 139104127525053)) (node (lf 8264866511433774596240) (lf 103916399599773) (lf 1144037465621479582) (lf 3424531))) (node (node (node (lf 10805715085) (lf 3391829) (lf 10805715085) (lf 10805715085)) (lf 129205167022243) (lf 1753287) (lf 68727060930605)) (node (node (lf 84628054144109948558278664) (lf 100066027552796) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106114751783081) (lf 102762974726248130400518164) (lf 811059)) (node (lf 4228128799) (lf 35737953558553) (lf 9224371956933029675162) (lf 140203773386943)) (node (lf 55528357437477) (lf 35738356211759) (lf 1013431976714764448) (lf 3522847))) (node (node (node (lf 12013723795) (lf 3342687) (lf 12013723795) (lf 12013723795)) (lf 90673421238059478307651620) (lf 7315497029) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 1523770) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1466419) (lf 103366625961301253300994070) (lf 8523800631)) (node (lf 14966579351) (lf 1531963) (lf 123709890977949) (lf 7584096321)) (node (lf 100616656707747) (lf 105015911309471) (lf 107598678076771388835266596) (lf 3375405)))) (node (node (node (node (lf 1677860873) (lf 3440955) (lf 1677860873) (lf 1677860873)) (lf 89464347790445215167578120) (lf 106115691421873) (lf 7047274597)) (node (node (lf 14295474325) (lf 3342703) (lf 14295474325) (lf 14295474325)) (lf 91277957943850287122169894) (lf 12396716473473078755344) (lf 132507192058031)) (node (lf 981886983952621714) (lf 103366442500244) (lf 5973401625) (lf 17114833147)) (node (lf 123708011454623) (lf 68723570860061) (lf 69825364418591) (lf 3195149))) (node (node (node (lf 112161730035853) (lf 3539273) (lf 112161730035853) (lf 112161730035853)) (lf 58827831894059) (lf 6778691653) (lf 15906726059)) (node (node (lf 118208171548823) (lf 3441021) (lf 118208171548823) (lf 118208171548823)) (lf 26941055115281) (lf 14295916691) (lf 132506990543024)) (node (lf 103914654638235) (lf 105015777091751) (lf 6376087579) (lf 1139548160517701820)) (node (lf 2617548835) (lf 16980123837) (lf 106389051217826615441096736) (lf 3277079))) (node (node (node (lf 14026940553) (lf 3539285) (lf 14026940553) (lf 14026940553)) (lf 1053944578930204834) (lf 7047012361) (lf 68726792233005)) (node (node (lf 84628054252200188107194376) (lf 131952670539816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 97318390276241) (lf 117112149942421) (lf 2023635)) (node (lf 6375596059) (lf 1405154423445192728) (lf 68725718605853) (lf 1148555359906676926)) (node (lf 30239321546787) (lf 34638576148511) (lf 6913040483) (lf 3211559))) (node (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (lf 130303739125901) (lf 14027432133) (lf 130307497500845)) (node (node (lf 32437673631771) (lf 1736788) (lf 32437673631771) (lf 32437673631771)) (lf 3959840803) (lf 103367511432038389123694614) (lf 17114783975)) (node (lf 18144022470681) (lf 94905178115550791936065562) (lf 123709890928845) (lf 3227907)) (node (lf 127005875314855) (lf 140200551833775) (lf 15839568068) (lf 3522861))))) (node (node (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (lf 819750800968704162) (lf 9371810785588751483038) (lf 108203214782563847118798886)) (node (node (lf 46731190542357) (lf 3359079) (lf 46731190542357) (lf 46731190542357)) (lf 1062952877763674252) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 120407194837147) (lf 138552827412566) (lf 120407194837147) (lf 120407194837147)) (lf 1466515) (lf 8191327264458147414166) (lf 16577650871)) (node (lf 53328528777241) (lf 9224227824150620029098) (lf 139103322218653) (lf 3326211))) (node (node (node (lf 11275468937) (lf 3408193) (lf 11275468937) (lf 11275468937)) (lf 828759099802173576) (lf 106115557171361) (lf 7584161893)) (node (node (lf 30238650343447) (lf 3391859) (lf 30238650343447) (lf 30238650343447)) (lf 11745452199) (lf 123159329734800) (lf 1144045712696983726)) (node (lf 15944730714125) (lf 34638441930791) (lf 123709622509781) (lf 17114816731)) (node (lf 123705863938193) (lf 12953559227) (lf 123710025195679) (lf 3260687))) (node (node (node (lf 11678236816) (lf 3342667) (lf 11678236816) (lf 11678236816)) (lf 129204361732267) (lf 55531042021381) (lf 62129722712165)) (node (node (lf 819742003801809042) (lf 3408255) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737416572945) (lf 1744981) (lf 958515)) (node (lf 6936696433977169445004) (lf 9076653869361651925158) (lf 16846135515) (lf 69826438225983)) (node (lf 11476983971) (lf 16980091037) (lf 123710025179297) (lf 3490073))) (node (node (node (lf 1812111379) (lf 3539287) (lf 1812111379) (lf 1812111379)) (lf 59926672416811) (lf 181426532859980) (lf 139104127639781)) (node (node (lf 101715094446217) (lf 117659958689846) (lf 101715094446217) (lf 101715094446217)) (lf 106114751733905) (lf 990910679573217428) (lf 137455463973042)) (node (lf 10805829783) (lf 106115288719513) (lf 68725718556749) (lf 8523849793)) (node (lf 30239724199971) (lf 140200686117051) (lf 1876069) (lf 3408169)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3473719) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 4362592317) (lf 135805726941351)) (node (node (lf 10268876947) (lf 3539303) (lf 10268876947) (lf 10268876947)) (lf 3288719399) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 120407194820755) (lf 1884262) (lf 120407194820755) (lf 120407194820755)) (lf 12550824099) (lf 9076798001593970114710) (lf 8389615707)) (node (lf 35736342700049) (lf 9224227823600260169882) (lf 9298167940976811344076) (lf 3482023))) (node (node (node (lf 24740957888517) (lf 3211591) (lf 24740957888517) (lf 24740957888517)) (lf 828759099802173576) (lf 869299194305118368) (lf 1925227)) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (lf 16040452263) (lf 6107603027) (lf 132507192107217)) (node (lf 51129237020685) (lf 34638307581975) (lf 119311374647448) (lf 2072701)) (node (lf 123708011454617) (lf 12685107373) (lf 140202699612375) (lf 3490065))) (node (node (node (lf 2214731785) (lf 3211601) (lf 2214731785) (lf 2214731785)) (lf 102816082649251) (lf 1630279) (lf 68727060930661)) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 102762974726248130400632852) (lf 1007699)) (node (lf 8117414157133615890572) (lf 9076653868811560468630) (lf 14967070875) (lf 140204578693311)) (node (lf 55528088969251) (lf 35738356244527) (lf 123709890896033) (lf 3440925))) (node (node (node (lf 10134659219) (lf 3211615) (lf 10134659219) (lf 10134659219)) (lf 59927477723173) (lf 15705260236) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 131953610063926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8855234388183685070992) (lf 1761367) (lf 2023543)) (node (lf 12819095707) (lf 12416524441) (lf 105180088500219139439820828) (lf 8389533793)) (node (lf 10846928735012546469922) (lf 140200686117039) (lf 107598678076773038304280612) (lf 3522857)))) (node (node (node (node (lf 1677795333) (lf 3309881) (lf 1677795333) (lf 1677795333)) (lf 57728185999399) (lf 4362477601) (lf 135255433986214)) (node (node (lf 10537345173) (lf 3309933) (lf 10537345173) (lf 10537345173)) (lf 4228243495) (lf 7584096337) (lf 140203907735787)) (node (node (lf 981871590655615122) (lf 2080894) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685041813) (lf 48934106603545) (lf 8523833403)) (node (lf 123705863954589) (lf 68723839311931) (lf 1826911) (lf 3547567))) (node (node (node (lf 112710479126669) (lf 3424585) (lf 112710479126669) (lf 112710479126669)) (lf 32438613270563) (lf 1613893) (lf 109412288176133265261609002)) (node (node (lf 100615582834835) (lf 3375485) (lf 100615582834835) (lf 100615582834835)) (lf 35737416622125) (lf 12470404365078758055954) (lf 132507124990128)) (node (lf 85837127663780156267462668) (lf 93696104703966975552176150) (lf 6241869907) (lf 139105000063196)) (node (lf 8265006124671624773784) (lf 139100906021021) (lf 1144036915530088606) (lf 3522835))) (node (node (node (lf 11879456909) (lf 3424597) (lf 11879456909) (lf 11879456909)) (lf 837765199746654370) (lf 1884359) (lf 68726792429645)) (node (node (lf 84628054252200188107210772) (lf 123155772080156) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030849705) (lf 119311307530389) (lf 679987)) (node (lf 6375612447) (lf 31339772715033) (lf 1810525) (lf 1148555360443678942)) (node (lf 55528088969221) (lf 35738356211743) (lf 1013431976714698912) (lf 3178785))) (node (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (lf 90673421238059478307651596) (lf 5167947789) (lf 132507057627309)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959873587) (lf 103367511432038939215151126) (lf 7986798679)) (node (lf 14966841503) (lf 94902964506261946789871642) (lf 139103053766869) (lf 1729451534465237088)) (node (lf 127004935774371) (lf 140200551866551) (lf 107598678076773038304034852) (lf 3391789)))) (node (node (node (node (lf 2751602697) (lf 3473723) (lf 2751602697) (lf 2751602697)) (lf 89464347826474012186542088) (lf 106115691421857) (lf 57731273498665)) (node (node (lf 954848893111279762) (lf 3408241) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702699) (lf 132506252353741) (lf 140203907735727)) (node (lf 1286173) (lf 12349489300) (lf 6510288981) (lf 16980599019)) (node (lf 88521223381137) (lf 35738221912093) (lf 12913153249393756520478) (lf 3244301))) (node (node (node (lf 148437157003280) (lf 3195211) (lf 148437157003280) (lf 148437157003280)) (lf 58827831861283) (lf 5704818693) (lf 16040943787)) (node (node (lf 118209782161559) (lf 3473789) (lf 118209782161559) (lf 118209782161559)) (lf 62125695672361) (lf 14698602707) (lf 974965)) (node (lf 121506572230805) (lf 105015777091735) (lf 6107586587) (lf 139104060407996)) (node (lf 2886000675) (lf 139101174472877) (lf 123710025212121) (lf 3375385))) (node (node (node (lf 11879587985) (lf 3359063) (lf 11879587985) (lf 11879587985)) (lf 1053944579064422562) (lf 12101532535098593296452) (lf 110016382146554406048989228)) (node (node (lf 88520954929301) (lf 1376296) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833321) (lf 121510599237781) (lf 2023603)) (node (lf 4228112407) (lf 12953526455) (lf 68725987057749) (lf 1148553160883421374)) (node (lf 56627600613411) (lf 69823216705591) (lf 7181475939) (lf 3227943))) (node (node (node (lf 15944596496403) (lf 3424613) (lf 15944596496403) (lf 15944596496403)) (lf 846773498580123788) (lf 14832771277) (lf 139104127393965)) (node (node (lf 32437539397651) (lf 123159664394326) (lf 32437539397651) (lf 32437539397651)) (lf 3959840787) (lf 122610110882003) (lf 17114783959)) (node (lf 35736342749213) (lf 105016045559979) (lf 139103322218709) (lf 3252619)) (node (lf 100617059360931) (lf 140200551833759) (lf 1876164) (lf 3359023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x246627b86d70669 0x133626686c509a9 0x13560d38197008d 0x200a48dc3b90635) (w 0xfc16587a11166 0x247640483349007 0x1e1e00087890f0d 0x247e25282eb0d75)) (q (w 0x1ce2490c6450bf5 0x15fc39b4923877a 0x1df44578840924b 0x1002493c00108ce) (w 0x17ea494c0410086 0x22ec42a492b8cda 0xcd2497c827125b 0x162423749318142))) (q (q (w 0x1e5c41549338aee 0x220249ac4191057 0x1dfc3be49379146 0x3fc3cf877d8002) (w 0x1dfe09c81330066 0xfc3bd88b50f45 0x3fc07e879f8002 0x24e609c8133005e)) (q (w 0x1af249dc363063d 0x24f6175823100ba 0x209449fc8c51011 0x79420c83331283) (w 0x250e37c83530576 0x21ec443c8c5110d 0x7942f78607128b 0x251e37c85dd03aa)))) (q (q (q (w 0x8c24a4c3010dcd 0xdac216494b80b2 0x253e04d831e929b 0x175a4a8c30106c6) (w 0x22ec45c4953894a 0x255615986bc9173 0x1e4c42d49578832 0x256633885fa90b7)) (q (w 0x1cc2497c92f099d 0x1e243d5495b8c8a 0x1eae4188789807e 0x1b62418c09d0641) (w 0x6b4023495d914a 0x24425e84e692bf 0x258e45d87c092c3 0x181a4b2c4b90a09))) (q (q (w 0x12ec373496783ca 0x2036458880c92d3 0x25ae0b68073018d 0xc6a4b6c0950641) (w 0x1e5c409496f8602 0x25c6372831e9027 0x25ce18380950639 0xc7a4bac57f09cd)) (q (w 0x1ce24bbc095060e 0x160427349798e3a 0x25f633485fa92f7 0xd1c1a581730191) (w 0x1e8c45a883e92ff 0x1efa4c0c03f08ce 0xc6a404c809118a 0x24fc3f24983860a))))) (q (q (q (q (w 0x261e1828320930b 0x1f824c4c3cd1285 0xdbc46f47e19132 0x21fe458887e9317) (w 0x9ec2fa898d8ff2 0x264625e807a931f 0x264e25686ed0db1 0x15524cac3030635)) (q (w 0x22d43f849978b4e 0x266633d87388fe3 0x266e16d836b044d 0xc724cec8b10ff1) (w 0x2544c8499f877a 0x1fde45d87f69343 0x16a44d1c6ff0a11 0x269e25684d0934b))) (q (q (w 0x139a4d4c71f1265 0x19d439c49ab8976 0x9ec4c685f6935b 0x22ec43e498d8cb2) (w 0x26be16a804690fb 0x1f4a3fdc8a30ff5 0xfa41a247d38f2e 0x26ce0b480469363)) (q (w 0x1b7c1a649b58546 0x7e44d883e9069b 0x220445188589363 0x26e61f28046936f) (w 0x9fc140848d0075 0x7d4185834a9377 0x26fe45188be937b 0xd244e0c6db0711)))) (q (q (q (w 0x215c45887ce9387 0x25164a28608938b 0x253a4e3c3cd0831 0x1a6c3ac49c986de) (w 0x273638e87369397 0x1cda4e7c3c50635 0xd224e8c4850906 0x6ca4e9c70107fe)) (q (w 0x27562e985db02d6 0xc823e6c8bb0f99 0xb5c11749d7878a 0x276e124828093b3) (w 0xd224eec1f9008d 0xfc402349df87c2 0x1c8423749e187de 0x215a4f2c71f13c7))) (q (q (w 0xc7a4cec27b133a 0xfdc1a449e7813a 0x27ae3b9891493d3 0x26e2167c2cf008d) (w 0x9241c649b987c6 0x16a437f875a93db 0xfe41fd804693df 0x27ce380834893e3)) (q (w 0xe1a3c9c7930fa1 0xebc1c443f387e6 0x27d61e3831a8fa3 0x27de17b83cd06f5) (w 0xfca41fc83f08cd 0xfd41c443f3848a 0xfce1f98047020a 0x27e637a83df0669)))))) (q (q (q (q (q (w 0x22f442bc8b110ad 0x27f638b837893f7 0x243c2ee86f10c0d 0x13da4ffc1db03fa) (w 0x1040dc4a01895a 0x19cc4f141b7836e 0x6e639f873b0cc6 0x1dea4f1c16f0229)) (q (w 0xa940234a03916a 0xb640234a0580be 0x1c744e54a0785da 0x28260fe86129397) (w 0x22da505c2d7008d 0x2ec0234a0d927e 0x168c25f8504941f 0x284e34a86109423))) (q (q (w 0x285634b86630d69 0x1cea50bc5a90ead 0xef44bc4a19877a 0x287622484e49437) (w 0x10ca50fc3a71329 0x28860d582e706e2 0x1c60388549022d 0x279242fc8c510bd)) (q (w 0x288e0dc87390906 0x28960f28625043d 0x289e30f81e50435 0xcca514c4dd0895) (w 0x257a515c6f903ca 0x1b342f7495f8336 0x21e43e34a2d8e62 0x28be0b6811c8f8f)))) (q (q (q (w 0x28c615381c704bd 0x28ce0f083db0665 0x210a51ac1db0c11 0x1e0e43684670f06) (w 0xd1a421c1d30445 0x19e42fd486d83ea 0x38e0718226946f 0x37251cc2e90d79)) (q (w 0x28f62918a3b8042 0x28ea51fc4370999 0x2fc1a44a3b830e 0x290e21e84cc9483) (w 0x290a522c43d134d 0x1b4c2684a438a3e 0x194c2f74a478be6 0x15845214a498bba))) (q (q (w 0x28be0398a2e9497 0x293621e86270bed 0x264c42988c51149 0x177425686f709a2) (w 0x264e2458288914b 0x1f9a527c5dd0bd9 0x258c42a4a5190fa 0x1fac45187c490ab)) (q (w 0x8411180dd12c7 0x249a529c2c906b2 0x21042334a558c96 0x295e061834a9083) (w 0x279252cc71d122d 0x21c51d4a37946e 0x296e24386009477 0x1fa252ec36b0635))))) (q (q (q (q (w 0x11fc39f47e99162 0x8dc4934a5f8902 0x298e0fe834694c3 0x1faa532c29f04b5) (w 0x2ac48e478f8f1e 0x4723ccc7990df6 0x26c18e47eb82e2 0x1e8e3d1803e923b)) (q (w 0x1f0a3cbc7970f91 0x26fc44047c39162 0x220627085fe8f93 0x26fe17082d1008d) (w 0xcd2533c4510c11 0x25fa534c0ab0df6 0x27ec2674a6b83ea 0x133a4fdc6eb0e62))) (q (q (w 0x10f45274a6d8dae 0x29c051879e949f 0x29c636784ce94df 0xbdc20c894114d1) (w 0x133a4a0c355079a 0x249a539c6eb0abe 0x17b22f1c5e30bca 0x145421e84d1136e)) (q (w 0x1f242f74a75895a 0x1ba436886d50e62 0x29e636d834694ef 0x26ca53dc3bb0645) (w 0x26ce1a58349055a 0x17ba53ec5770aa9 0x177430f8a2714a2 0xc0c1d7832094ff)))) (q (q (q (w 0x211e42384669503 0x92541c36b0645 0x26c2072c05901ca 0x19cc39b49b186ca) (w 0x1a6c3084a858db6 0x28c06c4a878dfa 0x2a2e05580d89513 0x9fa546c2490395)) (q (w 0x18fc12c4a8f8492 0x2a4e34d86129523 0x1a8c3094a958dfa 0x12b427c4a9783f6) (w 0x1d7c36d875c9533 0x1d7e01180648ebb 0x2a6e1fe83ff008d 0x11a4d7c2e7135d))) (q (q (w 0xd1a54ec3eb07d2 0x2ec4ee4a9f83f2 0x27ea4eec349068e 0x12b42674aa1895a) (w 0x1b4c26485f29547 0x2a9621b85fc8993 0x1652553c3710869 0x19dc35c4595823e)) (q (w 0x151c2a483889553 0xe2c37183849557 0xe2e44c87a6870b 0x14323d3c1db0665) (w 0x16ac283c5070dba 0x1a843ac450d817a 0x2abe3818612955b 0xfc3d088b30fad))))))) (q (q (q (q (q (q (w 0x2ac626484ca8faf 0x16762ce859b1301 0x2314119881906f1 0x2ad60e486e69567) (w 0x2ade23f84890d71 0x1d6255cc5c10d71 0x2fc2834abb8d2e 0x151c2a1875a957b)) (q (w 0x1c1c0628348957f 0x1d7c245803c9583 0x101402284028ebf 0x101639583868807) (w 0x11a561c249070d 0x2572169c2e505a6 0x30c1a4495d918a 0x26d602f89b4958b))) (q (q (w 0x208a40cc8c51031 0x92c1404823905a 0x2b1e0f2821e8497 0x2564c43d08c1) (w 0x280c3dc477b8ef6 0xe2c01f4a038002 0x12b405584f68717 0x2b361f684329597)) (q (w 0x1c2567c5dd0c0d 0xaac5484071827e 0x2b4618289ce9523 0x275a4fcc2f713f1) (w 0x12ec53e49d7860a 0x2a5e37e8a9694fb 0x29324e1c3091385 0x1b142644a4d8dda)))) (q (q (q (w 0x1b1628b8aca8993 0x26224a3c61f128d 0x1bb453a49898726 0x28ee28f8a3a94eb) (w 0xfca4c6c6e91319 0x1bb452343f38612 0x294e3168a52948f 0x2772452c6ed1149)) (q (w 0xe6449c49dd86d2 0x1e063c080009273 0x3a000c7850001 0x1e4400747858f16) (w 0x1e363c6800e8f17 0xfa007c795001d 0x1e8401f47918f4a 0xfe3d4803e8f2b))) (q (q (w 0x14a3d0c7af00a5 0x1ecc03640538f5a 0x1ea63da806c8f4b 0x1b23d6c7b100d9) (w 0x1f540b1406d8f6e 0x1ebe3ed81c482c7 0xa720e2c7d90389 0x1ffc14e47b19002)) (q (w 0x119e4228466853b 0x11ea3d9c84b08f5 0x214425b447b9092 0x1ed64358540896f) (w 0x18da2a0c8690a81 0x224431b47b7912a 0x18de44986368fab 0x1b623ecc8a70db1))))) (q (q (q (q (w 0x22b436c47db9152 0x1b6645586d88fff 0x7123d6c8c50f59 0x231414e41c5918a) (w 0x15064628540853b 0x20e23eac8c50fa9 0x228c44548019146 0x1ec645187b09073)) (q (w 0x20ea3d9c8a30f65 0x21e4432483b90f2 0x1e2e43c878a908b 0x1ed23d0c8790f41) (w 0x22ec40d47b590f2 0x1e1645d87849037 0x1eba3d2c8bb0f49 0x22ec3ec47af9176))) (q (q (w 0x20de45888368fb3 0x1ea23c6c8b10f19 0x22c43ed47a99162 0x1ff641687fc8fb7) (w 0x3a3f7c82d0fdd 0x20b4036400f905a 0x58e416816280db 0x1e723cac8b30f29)) (q (w 0x22d43bd479d916a 0x20b645a883e8ef7 0x1f7a3ddc8af0f75 0x22643c047df915e) (w 0x643980008f03 0x119a01fc873007d 0x1c8453e446790e6 0x1b1637d86c4907f)))) (q (q (q (w 0xfca424c2f71311 0x44c00243f3876a 0x214637284ea9097 0xe32432c6e109d1) (w 0x4141c24869861e 0x2702435c9b9008e 0xb8443548738dbe 0x265a435c3a905a2)) (q (w 0x12ec39681110ae2 0xfdc394838690f3 0xfd41c2488b8612 0x212c1c443f5820a) (w 0x121427548918e5a 0xc3c00248938912 0x1c0c22b48958622 0x11ba44cc5070a12))) (q (q (w 0x1af2451c249080a 0x12942ed48a7894a 0x8ac07382289153 0x22ae37084e681cf) (w 0x22b60b680730199 0x88a457c6f50665 0x12643d048b183aa 0x10417747a1805a)) (q (w 0x17ec242844a9167 0x1bb452448b58bfe 0x1eac22948bb83aa 0x7740e6821e8f57) (w 0x78415a8220918b 0x10fc266498994de 0x36440489f8932f 0x29260ee8a6e9383)))))) (q (q (q (q (q (w 0x292253ec2350f3d 0x74c3c24a4983c2 0x22c017843f0032 0x2b2e33f846e8f0b) (w 0x1cec39f871f0e42 0x27e4524833295a7 0xf7c37a82f706ae 0x2b5e49f8a2a95ab)) (q (w 0x47256cc3050dcd 0x2b6e0a7814d0126 0x2b7600087f30481 0xc72564c62b1591) (w 0x1f1256fc3070126 0x194c52647c59002 0x2b8e049800495c3 0xc82572c23706f1))) (q (q (w 0x12c42674ae78dc6 0x2bae339846e95d3 0x2bb615e802d04f5 0x1eb625880a30f59) (w 0x87a577c689128d 0x17940e24af1802a 0x12fc3734af3846e 0x84316822295eb)) (q (w 0x2be633a873e95ef 0x10f45234afb877e 0x17743044afd8c56 0x2bfe37c81e50c3e) (w 0x1a92580c3c7013d 0x8542304b03854a 0x2c161568208842b 0x133a03bc0770dcd)))) (q (q (q (w 0x2c1e29080870ac2 0x235a584c85f0f7d 0x32246bc191030a 0x18e43524b0b80de) (w 0x1f405080d8961b 0x8840ed831f0696 0x7542f74b0f8602 0x1f044968a429623)) (q (w 0x2c5644285f29627 0x28ea58bc87d1069 0x2c4e04385611626 0x2bf258cc49f0d79) (w 0x2841a74afd8a46 0x3fc1be4b1b83b6 0x2c7e1e3873a963b 0x2c86022804105e5))) (q (q (w 0xc6a591c6f31209 0x2c9e1de8b2586be 0x2ca632385df0bdd 0x281a595ca510439) (w 0x1f418f4b2d87d6 0x1784264895c965f 0x2ca598c2fd039e 0x280e25684b11406)) (q (w 0x2c92599c67b0e79 0xc045934b258602 0x133c23984d0964f 0xc041b94b35905a) (w 0xc7259bc3210646 0x180259cc30106be 0x63c06e4b3b8cf6 0x73c2f74b3d8036))))) (q (q (q (q (w 0x6c0c180dc967f 0x2d0e24f85d69683 0x1cda5a2c2bd0445 0x2042684b478cda) (w 0x17ac42387870962 0xcd22f5c6510c8e 0x6f4110464787ba 0x75c11141bd8446)) (q (w 0xbf44ae4651802a 0xccc52483349693 0x210e00a88429493 0x2cb621a8b2d085d) (w 0x28fc3004b4b86be 0x2cfe2f08b3e947f 0x2d361dd83b911a5 0x15ba4f9c3ed13e5))) (q (q (w 0x12bc265456f8f06 0x197c23388968f07 0xb3640382cc8cbf 0x291a403c2f71455) (w 0x21f4496844703ae 0x2d3e1828004912f 0x2d4e18d8b51860e 0x143a3f8c7f10f45)) (q (w 0x1df25aac0a1089e 0x1d5a5abc8410bc2 0x18225acc6970e4a 0x29c3234b5b8da6) (w 0xbdc519464785ee 0x2d762ef85ec9467 0x27825afc15301b1 0x2d86217843505c2)))) (q (q (q (w 0x2c4234cc6990d71 0x10dc2ff4b638bbe 0x22f442b84ca96cb 0x22f442b84cc96cf) (w 0x130c18386e696d3 0xf741ed87908987 0x29ce2908a7287bb 0x1b4c191807d09a1)) (q (w 0x2dae42b887f0bda 0x2db607e817d0265 0x2162551c5171545 0xc0418f4b6f9002) (w 0x2dce049832096e3 0x20424d3c517134d 0xee45b04b75908a 0x21c0c28a3c96c3))) (q (q (w 0x1b4c2654b7786b2 0x10f43158b798bda 0x2df632c8b1096f7 0x2dfe17183b90869) (w 0x74c5c0c2bd14dd 0x289446283370442 0x8431286f903ca 0x11445528460944b)) (q (w 0xd5c5124aa58c4a 0xfdc3808aba944b 0x16a44b24abb8e56 0xb942518aa89707) (w 0x1f943638ad69553 0x2e160ea8a2714fe 0xbe617c82fb0ef5 0x75415f865314fd)))))))) (q (q (q (q (q (q (q (w 0x2a4052879e970f 0xc2c18680049713 0x2e3612a81ca9717 0x2e3e25984b5124d) (w 0x2e4618083630695 0x283a5b1c64b16c5 0x2a741a38349040a 0x21406e420586ce)) (q (w 0x120c4554a0f802a 0x1d40664b9390ca 0x15f424f85da80eb 0x2e5e22684e4972b) (w 0x31a5ccc839101d 0x1e743d14b9b82ce 0x4cc09c815b0066 0x277e18489de82b7))) (q (q (w 0xc0c5cec3af0635 0x1814355845e973f 0x214c42c88871002 0x1bdc2288a75134e) (w 0x10f437685dd0a46 0x269e00b879e8d57 0x962505c2eb1415 0x2dd43624ba1838e)) (q (w 0x4241c44b7594d2 0xc3c56141098622 0x2e861538ba09587 0x18ac52189b70bed) (w 0x1d625d1c6ed087a 0x2e9e1568ba5855e 0x2d1a5d4c7db1179 0x2d4418f4bab94b2)))) (q (q (q (w 0x2ebe4e8844c975b 0x2ec627384830899 0x2ece1ac82c915ed 0x84111896301b5) (w 0x20a420c49638c56 0x2ede422888c976b 0x288e3368a230bf1 0x29aa5dcc18701ad)) (q (w 0x1b9a535c30506c2 0xef452e4bbb8972 0x13dc58480d6977b 0x215642a80d69613) (w 0x2bda5dfc185099e 0x132a57bc8850fde 0x2f0e2f68bc1936e 0x20425e2c2bb1709))) (q (q (w 0x24b44304bc790b6 0x2f2625684cf09e6 0x2f2e19b880901b1 0x10d25e6c71f0e71) (w 0x26c2734bcf85ce 0x2f4e228860497a3 0x1a9a5eacba70801 0x2f5e35e86b5054a)) (q (w 0x18125ecc57709cd 0x10ec2f64bdb8da6 0x1c5638a898097bb 0x13ca5efc4b909c9) (w 0x1c4c38a4be1895a 0x1c5603780c68e27 0x2f8e285850502ea 0x18625f2cbb709f5))))) (q (q (q (q (w 0x17b25f3c6fd0d36 0x26c5d64be9886e 0x2fb62ab84e497d7 0x21625b7cb6f08c9) (w 0x76c1144bef9072 0x17b458b845e97e3 0x2fce03f877c962f 0x2fd604080890ef5)) (q (w 0x249a4bdc09d12f5 0x13e25fbc649039e 0xab41034bf98dae 0x2ff617c87a297f7) (w 0x1d6a539c4ab14e5 0x1b8426080c702e6 0x2ffe2d485050a0e 0x20e419b86d50c11))) (q (q (w 0x1be443388631026 0x300e5cc86089803 0x301636b86d3066e 0x14742288c0109f2) (w 0x142a603c6f90156 0xcdc30480a1089e 0x31a604c93f110e 0x7743cf4c0b82ea)) (q (w 0x10c012479f83c2 0x303e0bd80dc981b 0x1cc2608c5570e61 0x24b42658c138d9e) (w 0x124435d4c159172 0x79436a8606982f 0x16b40234c199456 0x306e35c875d094a)))) (q (q (q (w 0x1bf43ab81770eb1 0xdac5a94c1d8d36 0x121c2254b538722 0x308634a8612983f) (w 0x308e174836b0451 0xa2413f866504bd 0x1634339873c984b 0x20163bd8804984f)) (q (w 0x181a4e5c6fd1395 0x1412147c291051e 0x812148c5a90dfe 0x177c5ab42058e0a) (w 0x134436985ec96af 0x30ae1e188309853 0xc8418f83b906e5 0x92e332824a985b))) (q (q (w 0x296a617c39906f5 0x1bfc57a4a5b891a 0xab40e54af58e4e 0x198c2374c318552) (w 0x11ba61ac6731867 0x2e5a61bc6670cf2 0x30e625c85270afe 0x1f421a2c34d0689)) (q (w 0x21f4523434d8606 0xc3452b47d1925a 0x8a402d822c948f 0x1dcc3ba891294af) (w 0x30f62b58aa29877 0xd2a61fc02701ed 0x1d6a620c30b0406 0x25d2621c5a50e4e)))))) (q (q (q (q (q (w 0x8f43c849758a4e 0x5b4064423d9082 0x23d41e988f8988b 0xcea623c3b3077a) (w 0xc8a624c2f707be 0xf842164c4b8786 0x9661548258989b 0x139c627c0950009)) (q (w 0x314e1dd8b3898a3 0xc6a62ac5570e75 0xe2256fcadf169e 0x2d3e39183030766) (w 0x1af262bc8870c19 0x1cc6224c59890a 0x31160fe834a80e7 0x13e262dc71113f5))) (q (q (w 0x1bc2754b5b96b6 0xc2c4364c5d897a 0x18245db84f890db 0x317e37b86cd0d9e) (w 0x31860fc83fd068d 0xbc61148a5705e1 0x293a5d8cbb109d1 0x15d42aa4a4f8dda)) (q (w 0x1154280875698c7 0x2de2632ca870d36 0x1cc445e885710fe 0x2ac5f2860496f3) (w 0xcea5f2c6f908a2 0x220a601c6f91806 0x13143734c67908a 0x15ac04389fa98d3)))) (q (q (q (w 0x211436c4c6b895a 0x2222636c4f90db3 0x8dc0e886090f5e 0xbdc2ee86f903d6) (w 0x1ca41fb87588f5f 0x31c602e823098df 0x2c5a639c2af0451 0xd1a63ac61d0bba)) (q (w 0x8b263bc34b02e6 0x1bb42f94c79804a 0x11044934c7b887a 0xca43044c7d8876) (w 0x126624c846498ff 0x299e30e85dd14cd 0x320626080c30a1d 0x7d463cca5718f1))) (q (q (w 0x321622684ea9907 0x184a3eac2390fa9 0x21c5254c8783ee 0x2dbe5b784ca9913) (w 0x322e54e8ac1008d 0x32361f08309068d 0x323e22b8c810009 0x217c4438bdb09f1)) (q (w 0x3246310845117b7 0x11b444882590719 0x96608983110006 0xc462ee861d0bdd) (w 0x224647e84b91209 0x301a23ec47d0951 0x33407b4c938c4a 0x324a64ac0410046))))) (q (q (q (q (w 0xecc39d4c9383ca 0x326604d8bb0992f 0x117a64dc7c90e61 0x2ee224bc4970c42) (w 0x1ce25dcc0ab0a36 0x19842fd4c9d8cd6 0x1f163e280da993f 0x3d2650c87b0be5)) (q (w 0x1344050801100fa 0x20ec42d84f908c2 0x17cc43d888310be 0x1bb42ee861d087a) (w 0x328e28a8451095a 0x10f43048bef09a1 0x1bb425684510a2a 0x15ac5df4bef8bba))) (q (q (w 0x329640987fe977f 0x545fe4ca794d2 0x2cf61aa80d9167a 0x190a511c3bd1445) (w 0x2ff636d82a90562 0x17e2335c66b1595 0x1c1c6404acb8cda 0x291e3838a469903)) (q (w 0x285a5c6c30f1719 0x1c046304a178dfe 0x312637a8c4898c3 0x962527c61d149d) (w 0xd5c64942598e5a 0x1eb617d87ac9927 0x2df2579c2fd15e5 0xc3c4514b7d8dd2)))) (q (q (q (w 0x1e860c587a09147 0x29aa355c6210d55 0x1bac60a4a6b8006 0x2f6e37b8bda982b) (w 0x30625bdc6ed16f5 0x1bec48c4c198df2 0x30a63768c289233 0x328a5f2c51d17c9)) (q (w 0x1bb45b54ca38dee 0x2de63758b7896d7 0x323a632c6fd18c9 0x1bac5df4c8f8e0e) (w 0x29261ab8a48977f 0x17aa598c6ed1661 0x12e44ba45e98bd2 0x1eb604087ac8bd7))) (q (q (w 0xc724bac087177d 0x2efe36f809706da 0x32a652c85770e6d 0x32ae33b866508dd) (w 0x2a32458c62b1161 0x1ca447a4cad861e 0xf2c1e6875b195f 0x2ed63f48bb49963)) (q (w 0x64a404c8090669 0xd9c1a441938fae 0x72c15484068faf 0x2ca659cc77068e) (w 0x20c265ac38b0f7a 0x1ce265bc3b10606 0x18f42024cb98cc6 0x1cb40868388880b))))))) (q (q (q (q (q (q (w 0x21a639588689977 0x32f632c843d16f1 0x10d421782ed13c1 0xf8c1298386997f) (w 0xc0c19042538e56 0x330601f889a87c7 0xc82661c01b01b5 0x157c2664cc590a2)) (q (w 0x332634b86b8998f 0x143a665c02900c9 0x1b8436d8ccd88ae 0x1aec24086b6999f) (w 0x334e25584ce99a3 0x33562c38a590e75 0x225a574c08115d1 0x22544f648978112))) (q (q (w 0x27b61da810d0e5a 0x22c432c8c150fcd 0xf7c4574cd7887a 0x1ce4244873a915f) (w 0x336e32785f699b3 0x102266ec67d08dd 0x1cac0b783f31862 0x11bc4dc89f110d2)) (q (w 0xed41878039006a 0x33721f9c24913da 0x1d8c47044098cd2 0x193c48a466991ba) (w 0xb3a434c90d1222 0xb7654782cf85ba 0x228a46ec1f71959 0x27b41da803907e6)))) (q (q (q (w 0xe4435827e8073 0xa1a1f9c3b50492 0x228e1da82490072 0x238636a86c90665) (w 0x2452656c4890299 0x228e4f688a30cd6 0x23ee3b8876311f5 0xc3c12482030395)) (q (w 0x337e3b888a299bb 0x9fc0e582a105e5 0xce4365833099c3 0x199466f89108663) (w 0x21ac47c89ed08de 0xe412483b504fe 0xed41248039050e 0x1b2e150820a8673))) (q (q (w 0xe4187827f0396 0x83c435c3b50492 0x9fc169866893db 0xe14394810505ba) (w 0xed412480391586 0x32b2334c9ed1146 0x21ac16e8287020a 0xe43348a8f136a)) (q (w 0xb7619c83b50492 0x228c1f988fb1221 0xed412482dd1116 0xb4c33b82848cd3) (w 0xce416e83f50cd2 0xa161da82490072 0x53c04b83730635 0x122433b8ce100be))))) (q (q (q (q (w 0xe4187827f050e 0x237419c83b50492 0xe61428cdd07e6 0x202a142c36b1305) (w 0xce61bc82dd9036 0xed617d80a3066d 0x25ba1f9c1851281 0x251452743f586c2)) (q (w 0x2ffa334c5dd08a2 0x284287486b8dfe 0x228e04e8c529117 0xc8a457c2f7115d) (w 0x79419848dd86c6 0x25161d9831c91f7 0x29024f6c0710641 0x1c1c1a34a418e0e))) (q (q (w 0x314e1b1831a97ff 0x81a49dc3011275 0x1e7c19b4cad838e 0x25c1b68a7a99bb) (w 0x337e22884f294f7 0x2522670c025044d 0x31c2874ce38e0e 0x125e228849699cb)) (q (w 0x1ce24cac3b31329 0x1eec05943ad875a 0x236c2c5891499cf 0x1c7c64e4ce991fa) (w 0x2b4c2c1857308de 0x33b631485ee99d7 0x1b9a677ca5b0895 0x18c117454d8a9a)))) (q (q (q (w 0x2ebc272422f80ba 0x33ae67588e4975f 0x11ba678c1cb0009 0x19040e54cf39556) (w 0x302e60585048c83 0x239a26cc4d90c01 0x1bec48148e78dee 0x1bec480490391de)) (q (w 0x1be447348ed91da 0x57c06d48e791da 0x240634f804691db 0x2a6c3ad87590b62) (w 0x33de25d846e99eb 0x33e639483090dcd 0x27a24bfc20312fd 0x1a6c50b49e98612))) (q (q (w 0x33642bb846e99f7 0x1a5c2374cfd8e76 0x112433e85fc99ff 0x340633c89cc8cfb) (w 0x3402681c44908dd 0x13043734d018b06 0x341e68185fe9a0b 0xc241a74d098e4e)) (q (w 0x1c943734d0b87ee 0x241437b890e9a1b 0x34463b789109a1f 0x11ba689c66f08dd) (w 0x186268ac57b0b1a 0x1dc44884d178d42 0x346e38e87569a33 0x11ba68ec91f1535)))))) (q (q (q (q (q (w 0x18bc4c04d1f9886 0x348e0fe8c789a43 0x34965c58ac50009 0x1d72693c81913f9) (w 0x2772694c6890b2e 0x2a6c56049dd9536 0x80c30b4d2b808e 0x34be3938d029a5b)) (q (w 0x11ba698c455150d 0x18c35b4d338afa 0x260269bc6b51a6b 0x8f43be823b047e) (w 0x226a11fc4770016 0x345446d4d398002 0x34f603184a69a77 0x2b2c35a86b713a2))) (q (q (w 0x1c9c2d787569a7f 0x19bc330846e9a83 0x32ae65588e49a87 0x11a530c23914c1) (w 0x1d826a2c1ab0332 0x2ab26a3c7270b5e 0x33442374aad8e4a 0x274e05d89d29a93)) (q (w 0x11ba69fc66d1a7d 0x53a6a5c7250e4e 0x2c8c48b4d4d806e 0x25fe001897e9647) (w 0x23e43b6c76d1211 0x126a8c9171a9f 0x112c5654d53811e 0x24b45588a429aab)))) (q (q (q (w 0x3102521c43d10fa 0x121c2264c418e0a 0x35562418d54890f 0x355e0bf81890f21) (w 0x64a3f8c7f10481 0x1bb4486404f809e 0x10f45e085f28327 0x2c145c84bc18bba)) (q (w 0x8c0cf80ee960b 0x35666238914833f 0x3d407980591365 0x26ce38380bf01eb) (w 0x2df26adc7651229 0x13126aec5dd0c3e 0x31046a94d5f8aa2 0xd8c18080bf1366))) (q (q (w 0x57e0af84f69883 0x34526b0c2330395 0xedc39d8739080a 0x29163768a44876f) (w 0xc826b1c83508c1 0x64c47e4d6596a2 0x359e22385f28327 0xc8a6b4c625121d)) (q (w 0xc0c4a24d6b878e 0x23e41a988f0928b 0x35aa6b7c8df1adb 0x120c2254d6b812e) (w 0x359e0eb8d669ae3 0x22626b9c1e5115d 0x2b3a6bac4c10172 0x2f42834acf83ca))))) (q (q (q (q (w 0x35e60b781169aef 0x35ee25684b10161 0x23d26bec5771a05 0x34f435b4d7f8766) (w 0x36061d983e29a7b 0xe326c1c4850d05 0x17da6bcc3871af2 0x8aa2f8c5f10d86)) (q (w 0x354c1914d858566 0x3a45d64d879306 0x362e2268bde9b13 0xc7a5ecc4bb17b1) (w 0x31fa6c6c307011e 0x17743ec8c6d1112 0x2faa63fc4510c3a 0x7c3cf4d8f86de))) (q (q (w 0x364e04d83229b23 0x2822625c0971895 0x2aac2c84a098e0a 0x1b9c2ab8cd29b2b) (w 0x365666c8d9499a7 0x35565a38d551595 0x8aa00ac01501b9 0xa5c3034d978022)) (q (w 0x366615d88b0852f 0x29c2521c62b1485 0xd844e746c18d82 0xc0c1c34a718602) (w 0x367601c8ae29b37 0x526cfc86d1a49 0x1bb452140158112 0x23946ce88da9487)))) (q (q (q (w 0x2b8e57188da9b3b 0x23d26d0c35911a1 0x1f0c5bb4da385ee 0x8cc6934da59052) (w 0x36966d284189a4f 0x2c42531c70514c5 0x182a6d3c5dd0c3e 0x14542288a99176e)) (q (w 0x2fbe30e8bee976f 0x2af45c8844f1469 0x237a51ac707017e 0x354c18e4da98c4a) (w 0x299a6d5c3c515a2 0x14ac4828451042a 0x7fc20342158a22 0x2e441a485ab1aa6))) (q (q (w 0x26f46a94dad9366 0x14ac38380bf1366 0x15cc61a4daf8602 0x36c61d981b90e72) (w 0x36ce384871711ea 0x36d62b484430995 0x80c659c9951965 0x36de38283011aa6)) (q (w 0xc046594db9863e 0x11ac24f8bd69967 0x24443368acb0896 0x243c30e8621121a) (w 0x24142568c7e97af 0x31fa6ddc5110a56 0x17ca6dec4ad0a2a 0x27f46dfca4f04d2))))))))) (q (q (q (q (q (q (q (q (w 0x2324463882310fa 0x35ba464c43d0bba 0x3ec2aa4dc1881a 0xb5c1144dc386f6) (w 0x72c69388529b8b 0x354c18b8a4503ee 0x2eb4693c39100fa 0xd446c389050a2a)) (q (w 0x14546934dc79b82 0x39c6108a649a4f 0x354c18b81f70396 0x39e6c383c50766) (w 0x23d46e38703175a 0x37041a88d870766 0x28d44ca8dac94cb 0x328c4828707017e))) (q (q (w 0x220c443883b042a 0x64c21e85f310f6 0x75430f85dd098e 0xc046d588e5121a) (w 0x30d45e6421586a2 0x6e42c1857308de 0x237c3a08214946b 0x132a10ac92b121e)) (q (w 0x36e410a412f825e 0x85618083510e82 0x7bc44382990c09 0x29145f781bb10a6) (w 0x1454228807d1aa6 0x22d4486831f0bba 0x1d04263890f17ae 0x24141078301064a)))) (q (q (q (w 0x36dc49d41ef9b5e 0x20543f081ef179b 0x1d0410a820f06ba 0xc9448888d106a2) (w 0x1d9c48a876d081a 0x1d7c2ed41ef8ed6 0x257c5058047094a 0x2f42d58178842b)) (q (w 0x2ae21aec95f042a 0x1b843a487370d12 0x384283850b0b2e 0xd7416b81f3044e) (w 0x46e5088c350236 0x11bc16bc5830e6d 0x141c2d1835d986a 0x72c113825101c2))) (q (q (w 0x1434505821503e6 0x2324482811b0db6 0x115c5eb8dbd1b76 0xc5c495890d0326) (w 0x1054263808f1aa6 0x1dac4888db30822 0x10342018d6b0eda 0xbdc1e288e50e82)) (q (w 0xd446c383b311ea 0x1d9c48a8dc111a2 0x38648781ef11e2 0x206c43e8dbf06f1) (w 0x2eb208dc43d0bba 0x2992070c0e106a2 0xecc47a82f70822 0x243446883511b0e))))) (q (q (q (q (w 0x1d9c48a88f11256 0x7bc3b5891101c2 0x7be3838d9e81c3 0x306060810300f5) (w 0xc6a081c7671229 0xc041a5806f1602 0x7445798ca0842b 0x1a344ff434b8bba)) (q (w 0x46c3c38889108e 0x15a42ad86d70962 0x76c1a584cd09a2 0x3fc4934403887a) (w 0x9c409c81310ab6 0x293c2f9868d0cb6 0x221c3e9893713fe 0x100c429885d10b2))) (q (q (w 0x10f40ed834b0bba 0x5c0078b148697 0x1182007c02f03b2 0x217c4008a9901a2) (w 0x1144522885310b2 0xd2c10a8707120a 0x243c5eb85dd001e 0x33c1a88741098e)) (q (w 0x10f42918a7111ca 0x7f410a40d1810e 0xd4426380d10e0a 0x23d40c2831f019e) (w 0x35641e383b311b6 0x28d448681930722 0x1dac4888db31256 0xc041a8876d098e)))) (q (q (q (w 0xd5447881030e5e 0x346070835911be 0x7c2070c0210441 0x2c20dfc379037e) (w 0x1fa458742158b36 0x1f443f3434b8f86 0x18a4291843d1766 0x10562ce84f68807)) (q (w 0x134a286c57308dd 0x1c8c6d8459d8ab6 0x63c427849c8ebf 0x10645988bf50cb6) (w 0x20a457e85f708ca 0x1fa4496887d1076 0x22c43f287e70fda 0x1db42dc82bb03aa))) (q (q (w 0x18ac010852301a2 0x17de1e98717087a 0x29123c3c5151489 0x148c0c2808710aa) (w 0x23d46ce8a808fa3 0xd8c4b747e191ca 0x213e58d80da902b 0x21560c2808701ad)) (q (w 0x23261848c4718a5 0x257e2b48031026d 0x243a4b7c0c5008d 0xd8c6d549ff8e0a) (w 0xa9c6564a1191ca 0x29161dd8bbe854f 0x2a0a1d6c7230759 0xef41424a658772)))))) (q (q (q (q (q (w 0x2ae63828d2c850b 0x2ab257ec6fd1a2d 0x1c044f44aad8dfa 0x2c063808d0a93d3) (w 0x351a587c6ff1a81 0x1c0467c4b158dfe 0x2cc638e873a9637 0x299a4edc3af13b5)) (q (w 0xc340604a678dee 0x2efe3748cda8183 0x2a4a1f9c39507e5 0xc2c4bf4a938dfe) (w 0x2b3e30f8ace92ff 0x361a5f7c6ed1acd 0x1bdc6484c2186de 0x19a630e866898a7))) (q (q (w 0x3492648c70119e9 0x1bdc5db4ca18e0e 0x328e1b18dae976f 0x2f021dbc723076d) (w 0xdbc6c44bc18dda 0x336e1b78bac995b 0x329a007c441001d 0x1bdc63f4ca78df6)) (q (w 0x46e30e811a98ff 0x27724bfc70512fd 0x1be456749dd8e02 0x19a637b8668959f) (w 0x3a5e0c61d1781 0xdbc073400f810a 0x46e376811a81cf 0x234267aca7111c9)))) (q (q (q (w 0x134a67cc8df1842 0x342e2cf8443095a 0x345e257843d09a5 0x1e2443a8d0b1301) (w 0x12bc3da48759a2e 0x5fc43a87131302 0x1c5c0df88ae8e27 0x1e46af41bf85ee)) (q (w 0x30a425785e880f3 0x75c496887d09a2 0x2ddc20187c1039e 0x21c3148523087a) (w 0xd544048854839f 0xd843828c448807 0x1c161b08a628bd3 0x1ed60ac80691969))) (q (q (w 0x202647283af1029 0x234447888c90205 0xf661ec83d311ea 0x263a40ac6570bd9) (w 0x1dec4c084450cb6 0x3fc08081230f46 0xdec11a82370472 0x16744c0487593fa)) (q (w 0x220c32d864b10b6 0x111c0178bef131e 0x7543c8877d0116 0x78c347829c8b3b) (w 0x177443a429d846a 0xbf417f859c8d1f 0x187c0ea88750dae 0x624495890d0bba))))) (q (q (q (q (w 0x236c1c88db302fe 0xaec14e8819078e 0xecc47a83c511ca 0x24d43b58911146a) (w 0xaec1c8887b110a 0x244451a83c511ca 0x10f42f9429d8ed6 0x187c2ee80d1053a)) (q (w 0x2394495890d03aa 0x1dac4888a35078a 0x131c49581930eda 0x2f8214ec76b1222) (w 0x222443086050e86 0x24b459787868b3b 0x145422885dd0b3a 0x24ac4828bd7121a))) (q (q (w 0xc0414e88df1946 0x24443b68741098e 0x180c3b389150ed6 0x355c3c2877c853b) (w 0xdec11a823701fe 0x2124405881b13fa 0x236c1c88db31456 0xbdc1e288e5078e)) (q (w 0x244451a83b311ea 0x35ec4ae47438ed6 0xe2c52787bd10f6 0x99e2ee82c104ce) (w 0x355c34781d90ef9 0x3f413384190312 0x3444fe837b01fe 0x2952133c11b104e)))) (q (q (q (w 0x12bc25881d90cb6 0x21fc3ed85f3149e 0x7b40f58267103a 0x46c40589f9115e) (w 0x24342ee861d087a 0x23c417b892b0326 0x234406884c7053a 0xf1c46d83911b66)) (q (w 0xf1447283b311ea 0x1db43b58911146a 0x23c2133c767122a 0x99c4c583630e86) (w 0x2454468876d01a2 0x1e143bd42678ece 0x25744fc8d7b0f72 0xbdc4128827127e))) (q (q (w 0x10640c48874853b 0x64c15d80d1053a 0x8dc48681d5098e 0xdec07e80ff13fa) (w 0x1e146c8429d85ee 0x24fc3f488af1162 0x106441288271052 0x134a347c8e50576)) (q (w 0x1df4222865b133a 0x48409281231302 0x1b4c34781891aae 0x3fc07e8101053a) (w 0xdec11a82370472 0xbdc15d80d113fa 0x24340ea84c70326 0x13c4268412591ca))))))) (q (q (q (q (q (q (w 0x1e7c058808b088e 0x156c2cf429d9af6 0x20c056895f0e26 0x1a443a4829d01fe) (w 0x226c6bd87db0bbe 0xe2c01f87bb10e2 0x10640bf81891aae 0x231c4fc88af1466)) (q (w 0x203442b8793104a 0x207441088191036 0x131c0c9890d024a 0x1db42dc80d10ed6) (w 0x24ac17b88e50576 0x10345e6812591e2 0xe446d988d10e82 0xecc47a83c711b6))) (q (q (w 0x1dac4888a35078a 0x1e3214ec90f0eda 0xbc0ec84470026 0x1f8c3bd803f0116) (w 0x20a449f81bf0fba 0x27f411b8235104a 0x1fec407444585ee 0x196c0df81d904f6)) (q (w 0x48c4c087df0efa 0x111420c81891aae 0x8e407f80fd0202 0x27f41bd8235046e) (w 0x7043ed418985ee 0x1eec3ef8d7b03e2 0x8520e0c17f1aae 0x1df43bd88410f72)))) (q (q (q (w 0x9d4018802f0c96 0x349c05841f184e6 0x1dec65687b901e6 0x23440f881d9045a) (w 0x3ca058c0a10722 0x2414381852b01ce 0xa643a480b1015a 0x5fc0e0823503ce)) (q (w 0x106405081db02f6 0x209446389f9115e 0x206440d880d0ff6 0x3440c4881d103e) (w 0xf1c46d83911b66 0x131c0c983c511ca 0x23c417b892b121a 0x234448788df179a))) (q (q (w 0xecc47a840d0e82 0x1db43b58911146a 0x202c3e681388163 0x1df42b481bf0116) (w 0xfc3c889810fc6 0x99407f80fd0202 0x27f41bd82370472 0x2fc445740e785ee)) (q (w 0xadc073881d101a 0x2c415982c1082e 0xa7446f8bcd11e2 0x23440688741081a) (w 0xf1c46d83911b66 0xf1447283b311ea 0x1db43b58911146a 0x99c4878767122a))))) (q (q (q (q (w 0x262c1b181248163 0x236c47a82670162 0xe441e383b3078a 0x1d9c48a8db3146a) (w 0x1dac3b6891111a2 0x14ac3b640b187b2 0x2c8c48788f11882 0x2c437886f511a2)) (q (w 0x14b46a740b18e82 0x4963728bb081cf 0x6fe04d817f863e 0x237a092c1251391) (w 0x28aa0e0c09b19b6 0x120f3c5dd194a 0x22ac49241f192c2 0x8565ec857f186a))) (q (q (w 0x2e3432182af0415 0x854081422d84aa 0x1d046a8876b1222 0x23f404d840d01ce) (w 0x1fc2058c0b111a2 0x30d2073c2bb058e 0x15c469942158976 0x9ce5fc8a6884cf)) (q (w 0x2ec214cc6770d79 0x217c139429d897a 0x11a139c0ab127e 0x19bc2fc43d9923e) (w 0x1116440831e882f 0x12763ca884d0939 0x17a40fe8a5712dd 0x320c00244f186c2)))) (q (q (q (w 0x3714278459f812a 0x2c8c180890f03fa 0x1d041a880d10de2 0x2392278c76b1222) (w 0xd840f745f99856 0xd8418089e683df 0x197432688468d1f 0x1c4e1808c2a8d23)) (q (w 0xd84180859f063d 0x236c5a88c2a8b3f 0x143c4b585548e87 0xaec5da88b08e93) (w 0x1e361e28af88ecf 0x1e7e49f82f714d1 0x139418c84850e7d 0x12e42f58c390afe))) (q (q (w 0xe4e1c987668633 0xf1447a85f711c9 0x244451a875f0722 0x23f40c9876b0eda) (w 0x237c48681030162 0x17dc2bf8c968bef 0x40c39187411646 0x1ef63b589108f77)) (q (w 0x239446d81850ecd 0x841ac878d078e 0xf4c3de8a350722 0x24342bf87bb11ea) (w 0x2c8c2fb80b111be 0x17de3b681030e82 0xecc3b3ca350f79 0x11442ce47bb8206)))))) (q (q (q (q (q (w 0x17a44878bd70bba 0x2ac49688f10602 0x21c3e887870142 0x244451a83c711b6) (w 0x2c8c47e876b01a2 0x2c4482851d0e82 0x34608185f7121a 0x167646d8b511061)) (q (w 0x8dc07e8067134d 0x27f41bd80db01ae 0x2034408881d0f8e 0x250453482b70582) (w 0x23c41aa82f70156 0x239446d81850b3e 0x28d43c68391078e 0x1c5c068857f0f7a))) (q (q (w 0x33c3dd88f507a6 0x17dc05889050a3a 0x1ef2033c76d0206 0x19e08180671256) (w 0x149c62881f51965 0x1c1c47e88910afe 0xd6447888df09e2 0x1d04206835106aa)) (q (w 0x40c03384ef0162 0xe4e010839281a3 0x1ccc1e9cb1908dd 0x17d2278c71f0e42) (w 0x134409886d304d6 0x208442b887f0f26 0x23c417b837b103a 0x168c2aa80fb19c6)))) (q (q (q (w 0x1cdc3228c35097e 0x311c1c882b309e2 0xf1c46d83c511ca 0x64c1d988f50e2e) (w 0x9ae48688fd087a 0x3f40c482371405 0x5c1bd811b06f2 0x134442a80dd0dae)) (q (w 0x20a440c892d0f86 0x1c5c20c8825104e 0x10f429181850726 0xbf45724189810e) (w 0x217440c87d31272 0x9ac2ab84cd10a6 0x21c0c482b70582 0x23f40c98523087a))) (q (q (w 0x244438b839100ce 0x61448680d10ed6 0xf1447283c711b6 0x40c62383b311ea) (w 0xbac11841898162 0xc6424f80e513aa 0x149c2f58c39172a 0xe4c46f81890afe)) (q (w 0x33c206890d01a2 0xecc47a8c4700ce 0x236c0c283c511ca 0x24440588103078e) (w 0x1dac488892b0ed6 0x1d9c08140678206 0xbf43bd406780ce 0x2cc11a87b906f2))))) (q (q (q (q (w 0x19c3b640b1996a 0xec41d788d280cf 0x136026813881a3 0x237a081c0ab1209) (w 0x62616482c319ea 0x29ba135c2bb11bd 0xccc19a81ed03d6 0xc041b18a408583)) (q (w 0x13c62ac87828633 0x1c8c2cfc3b30e71 0x17cc5fb85ec8bd7 0x27f22f9c4f116ae) (w 0x2c222fbc2fd046e 0xc82399c0ab0df6 0x1ca448b476795c6 0x1dec0dd87668ed7))) (q (q (w 0xec446d476d8f46 0x1d9e18187670f07 0x28023c6c9ef1209 0x23c23c9c75b0b2e) (w 0x18fc5d047bb86aa 0x32ec0848c688f7b 0x1ccc47847d18e52 0x12b428b85971602)) (q (w 0x93c023895300e6 0x24444f7878d038e 0x4ec0678909000a 0xe1c084807d027e) (w 0xc0c1d88389020a 0x11c2c28d4c8213 0x93c12a846f09aa 0x32ec08f89090ece)))) (q (q (q (w 0xec41c48105070e 0x424190413b8606 0xf2c084c3030762 0x4cc4e28aa2827f) (w 0x2424043856b0f1a 0x3ec0e3c6eb11b6 0x2e82399c3030712 0x2ac4788b011576)) (q (w 0x145c1c789750142 0x71c3c680fb095a 0x71e46d89091222 0xf2c09f8733075e) (w 0x10443b887730606 0x19c48b8413081e 0x2b6a09fc0670ed6 0x11c2378585006e))) (q (q (w 0x1cce34f869709aa 0x1cca3b3c52f0bb5 0x1d6c3ac8c430b5a 0xdc0a447339222) (w 0x25d446d84d50b0a 0x33c05080731616 0xc6344037808e 0xd241b080738412)) (q (w 0x1a5c2378037069e 0x145c2d6869b0d3e 0x1e343ad8759095a 0xc0438089ef1886) (w 0x131c47889091222 0xf2c3b987710822 0x245c09f88f5079a 0x16b448047dd80ce)))))))) (q (q (q (q (q (q (q (w 0x22a23efc75b0eb2 0x16a464747e38a5e 0x1b8c38286db10da 0x2b8c18f47f186c2) (w 0x207e2d48cce8ff7 0x208626a858512a5 0x1d742eb869f09a9 0x1d9e0bd8766908f)) (q (w 0x1ae433bc67711c9 0x2f9a426c2b30576 0x280427a8d0f089e 0x25d43fd44f5895a) (w 0x241405084ad0a2e 0xd8443687f10692 0x56a436c6db0dc6 0x1334398800b0d22))) (q (q (w 0x1f3449688b90272 0x21544ba87c1095e 0x148c2b580870dd6 0x124410878911b6) (w 0x1a6c40f80a112de 0xf2c2d4875d0d3e 0xf441e783970e12 0x11bc23883cd11e2)) (q (w 0x21d648487270e4a 0x176c26a82a119a1 0x33c2c2849f0a5e 0x36a440c911098e) (w 0x13d443387970042 0x1d2c440834f0142 0x1b8c2c288470b2e 0x1c94237849f0db6)))) (q (q (q (w 0x145c46f89110e4e 0x40434844f5920a 0x2d04099815b0f12 0x21743cb87d3002a) (w 0x21c2b58aa313f6 0x12b428b84f511b6 0x21b446f8875120a 0x23c4484891108e2)) (q (w 0x1c2437583cb08de 0xe5c3ee87250e4e 0x23d41e683d1079e 0x10443b88773027e) (w 0x1614423413f8826 0x1d2e2d4815b893e 0x245a3eec52f0ba5 0x260209fc067027e))) (q (q (w 0x181a423c46f08e2 0x2c6a22ec60d08ba 0x1d2c237407980f2 0x1c9c488890511b6) (w 0xb9414c474b8e4a 0x1ca447b42998946 0xecc66c486d8e3a 0x1d6c2d7891508de)) (q (w 0x21d637f87590d2e 0x21b447a813f0796 0x2aac6194881827e 0xc0c5988cd90e72) (w 0x21b448388f30766 0x24441e5813f1102 0x1cec31f8cf29103 0x226e1c3875919b2))))) (q (q (q (q (w 0x1432454c5610265 0x1ce439d83870c7a 0xc0c48383b319b2 0x4fc43683cb13de) (w 0x4fc61d890a8a1b 0x226a463c50d0d52 0xf2c37f88c70766 0x2204181813f10da)) (q (w 0x21b43ba88fe90db 0x143647a88810a1a 0x2c1a436c13f1229 0x64c3e784ab10ae) (w 0x6ec2fd89390dce 0xc04263834f0412 0x2bca3e7c0870aae 0x24e40efc1cd03be))) (q (q (w 0x21543df87c10f9a 0x7bc46f87cf0142 0x155c46d88e5010e 0x1ce44e683c7078a) (w 0x12402185af186a 0x272c648875b121e 0x23c448489110322 0x19c52c89ef0dfe)) (q (w 0x1ce431c846e8f9f 0x226e3ba89089103 0x1f3c0338a5913de 0x1d6455f8cfe8f9f) (w 0x133a463cc271662 0xf3c3e748c9895e 0x21b428683cb079a 0x1f3e1e388c68a1b)))) (q (q (q (w 0x2422286c50d1209 0x296448288c793de 0x19c2868521122a 0x1f8a09fc13f0796) (w 0x2ac478450d8b0a 0x234e1e38cd48fc7 0x23641e6875f11e9 0x272c481475f91aa)) (q (w 0x21c58448d991ce 0x165c3af88e7830a 0x145c256875b11a6 0x13bc46c806714b2) (w 0x15ec61a475f8796 0xf1c59888f38e72 0x23d418187d091ef 0xf1c47b88ef079a))) (q (q (w 0x23be52c83cb098e 0x165c584808711b5 0x145c25683cb0eb6 0x23bc46b806714b2) (w 0x13bc46c80670ebe 0x3654598475f8796 0x23d41d983b7146a 0x1b7c4788911079a)) (q (w 0xf2c26387e30ebe 0x13121dbc06714b2 0x1d7e00186e70a96 0x1d6c46bcba70412) (w 0xd3c48883611396 0x236618087010692 0x343c46d859711cd 0x13bc4e587cf0eb6)))))) (q (q (q (q (q (w 0x1c0452c8517095a 0x2364050891100ce 0x13bc1e584c7076e 0x34521dbc06714b2) (w 0xf1c58f87390c72 0x220666c88808f9f 0x11bc680878711d5 0x235404387370c72)) (q (w 0x40469048e78f9e 0x4cc237802d0062 0x239c2ab85830272 0x235404387cd125a) (w 0x22041e288e30f9e 0x239e1e2899891c7 0x153c66c863f08dd 0xc0c5a783b3070e))) (q (q (w 0x23a462188e291d7 0x1f0435f892d160e 0x61404388551612 0xf441e687cf11aa) (w 0x165c47588f5079e 0x12b41e5875b0eb2 0x1f8c0338a590a2e 0x2aac31e846e8d7f)) (q (w 0xe1c66c873b0e72 0x23c41e688f50766 0x29641e586bf0dbe 0x228435646bf80ce) (w 0x24340c981ce8fc7 0x1ca0e7c4c71a02 0x310c0e7846f155a 0x1d643e788db098e)))) (q (q (q (w 0x237c0338a59174e 0x1c041a4834f06c2 0x1dc06440738602 0x1dd448485ad00e6) (w 0x296418087010eb6 0x33c1e584ef00ce 0x1b9a0e7c3b70d7e 0x1abc3ee43b78a96)) (q (w 0x18fc15586a48d7f 0x1d6c46b834e8f9f 0x73c43647dd8e02 0x12ac373413f827e) (w 0x1e603c8388839f 0x6e209fc40f027d 0x2dcc262440f91e6 0x242451a891090db))) (q (q (w 0x24241cf8cea91ab 0xc7a46bc39111b6 0x24243ad85ad1616 0x104409f48e3918e) (w 0x4e402587b4827f 0x1e5c3e988550266 0x1e5c06e8087030a 0x4fc48b4411810e)) (q (w 0x21c099413f80ce 0x12ac49747b5830a 0x23ae3b9890891d3 0x24144f788ef922a) (w 0x15d44108cfe91e7 0x16a450b84d512a6 0x1dcc3b889091222 0x245446d890513e2))))) (q (q (q (q (w 0x16145a148f787f2 0x1d5c34b846f11ff 0x23de47b88f29203 0x175a290c5211211) (w 0x23dc47a49038912 0x12fc63148f7995e 0x13540b788ff08de 0x285c34b82b10802)) (q (w 0x2414488890b8b52 0x24ae206877111b6 0x23dc1ba893591e6 0x257e3b8874a91ef) (w 0x26d435c496f91ee 0x1aea4c7c8ff093e 0x244447f849f136a 0x1d3c3b888db08de))) (q (q (w 0x1c9c392896f0e9a 0x24543b9890911ee 0x1a94410804691ef 0x1bf431f82ab08de) (w 0x32ec082875b0eba 0x18fe3948389070e 0x12944b7c52f0bb1 0x7b4004876c9333)) (q (w 0x1f448784d101b2 0x4ec37e8181031e 0x24b419887d10212 0x219c43087971026) (w 0x165c5ba84f705f6 0x13bc09f84c70c7e 0x1dc43758517095a 0x1bec3b9890911b6)))) (q (q (q (w 0x2618187290156 0xacc4b787550d75 0x4fc26380cf0832 0x2cf2084c4a509de) (w 0x237c18e81e100fa 0x23c420680cf06e6 0x1e5c4098331123e 0x1d545ba84f710ce)) (q (w 0x145c256813f0b2e 0x4ee47880ab0df6 0x604433882b0211 0x26642cb813b09ee) (w 0x12b427784c7019e 0x23c405586fb0a2e 0x241fc89f109aa 0x242447888db0606))) (q (q (w 0x263b889110ee6 0x16844378bf51669 0x57431a81c30213 0x24b41bd83790a7a) (w 0x4ee653880b1036 0x1c4417b8b7514d2 0x1dcc478800911ea 0x12b409f80670dd6)) (q (w 0x2648a88f70a2e 0x15d423787251201 0x70e26a89531042 0xbee46f836115bd) (w 0xc0439483f700f1 0x13464af89ee80f3 0x13441fe81c31535 0x236c38089050b52))))))) (q (q (q (q (q (q (w 0x1dc448887731212 0x131c277876689a3 0x18d624f8585019e 0x11bc31a84ef09e9) (w 0x310c39984f58e4a 0x244417d820f0e02 0x1e626384ef00f2 0x169446d886d0dcd)) (q (w 0xff454d81c30e9e 0x244426884ef00f2 0x236c3b987711212 0x241808701098e) (w 0x1d2c4794009922a 0x24c203cc7731212 0x1be408d850f1016 0x2434549890f08ae))) (q (q (w 0x263c26a866f055a 0x1c943a6846f11fe 0x1e448586e10e4e 0x103448286ff0b52) (w 0x1dc448882f711b6 0x1c443b9890911e2 0x42203cc13f11ea 0x8e411b853d02ba)) (q (w 0x206c496837906f6 0x145c5ba8a691016 0xbdc3b98079095a 0xf0c47a88e50e22) (w 0x19c46d88f10762 0x1e648a86eb027e 0x13bc084ca6b0ff5 0x33c46f836109a2)))) (q (q (q (w 0x1f7a08dc3010e02 0x1aa4107804309ea 0x1dcc48487011886 0x1f7401b846e82bb) (w 0x131c3ac869b0d2e 0x11ba01bc7011886 0x11c01b87250a1a 0x33c2d6815d09aa)) (q (w 0x12b4277820f098e 0xc0408d84d10a2e 0x1dcc48487011886 0x56c67f403791b6) (w 0x1c0462180370eba 0xde46d87731212 0x236c26380cf0a19 0x56e3b9890909de))) (q (q (w 0x190c262800304ad 0x335a0aec6610dce 0x14bc2ed80210aae 0x57448684c7019e) (w 0x1d3c3aa815b08de 0x13540e184a50b4a 0x131c01b83fd1536 0xaec3b989090e02)) (q (w 0x46c268851709de 0x236c1d883c311ca 0x1e448a8d190602 0x4ec5ba40098012) (w 0x12b405582f7066a 0x118201bc7110a2e 0x2e6457f40798f8a 0x1bac01b411b9456))))) (q (q (q (q (w 0x188c45d40378df6 0x7400b82c08277 0x2a6c39287de82b7 0xc7a17dc70108de) (w 0x236a262c30106c2 0x1346033800911a6 0x2442207c3c7081d 0x143648484f58eea)) (q (w 0x240338a59081e 0x103e0b484008013 0x22311c6fb04e5 0x198c286400989a2) (w 0x1ce466c857b08de 0x2446d44d1963e 0x143624084a88013 0x18d625f85af0e91))) (q (q (w 0x143231fc59716e9 0x24a468d85d70d5e 0x143637f89ef0b52 0x5a468d82b10801) (w 0x1bfc4f785a90a1a 0x16a40e18d2a8a1b 0x318438081090e02 0x237c68c88db0602)) (q (w 0x1eec1ac8351019e 0x27d2084c8eb0012 0x42448a88db0602 0x2600487bb06a2) (w 0x1b5c28780a10805 0x229a084c13f0956 0x115c08441c38c8a 0x243c37c85a90dfe)))) (q (q (q (w 0x1b4401782c08213 0x1be402481c313f6 0x1bac2678853127e 0x11720e1c56b010e) (w 0x70c40181ed11c2 0x1f4c20c80dd0272 0x24fc443882b0f2e 0x133c053885310ba)) (q (w 0x12437c810912ea 0x27c4344890f1416 0x27bc50b8cfb07f6 0x24440438185027e) (w 0x1ca4107856b0dd6 0x70e0558974814f 0x148c0538905095a 0x372053c8f10012))) (q (q (w 0x24fc3cb815b82b6 0x1be4267885310ba 0x4fc67d890f0212 0x1bac4888087030a) (w 0x23c447a82f70ad6 0x26d4481445d920a 0x1a6c668875d0d6a 0x2846664733893e)) (q (w 0x1ccc084874992ea 0x1174370872708de 0x24442d48b5911e2 0xdc29189050dfe) (w 0x4fc03380a711ea 0x245447885b90012 0x106410c80dc814f 0x221c41587971832)))))) (q (q (q (q (q (w 0x133c429885d127e 0x21c0c2813f0212 0x2e643064219921e 0x1b5462b88248e97) (w 0x1be415d89430832 0x19c4453474d83ca 0x2e723b3c11b121a 0x1d34472876705ea)) (q (w 0x21ac2ec844f136a 0x243c25282190a22 0x285c67d89f10d12 0x61409f87290f1a) (w 0x24542b586eb11e2 0x29c1b988df0012 0x16a427780cf081a 0x2f1c26742199222))) (q (q (w 0x4fc48781091456 0x21346d24109810e 0x11bc24f81090d36 0x61409f845d0e4e) (w 0x2d64277856b0dd6 0xbdc37f89110b52 0x86429188f111ea 0x29c46f89150012)) (q (w 0x12b428b81c2814f 0x2448a80a7120a 0x115c31a40a791e2 0x33ec5ac835d0ae6) (w 0x100a084c6ff0b52 0x2ac37d88f505ee 0x42448283b30a2e 0x24440538a5911aa)))) (q (q (q (w 0x4fc03380cf11e2 0x3062053c5b90012 0xb5a084c93f110e 0xe0439d41c38ce6) (w 0x8662b984bf0aaa 0x16a45ac89ef08de 0x11ba16bc1c30dfe 0x5cc22b850f097e)) (q (w 0x33ec0e182d70802 0x1bfc68d82b116b2 0x273216bc9ef0b52 0x1dc448a42f58a1a) (w 0x8641d9888088bb 0x56a10cc06714b2 0x2094414893f0f86 0xf1447282c30832))) (q (q (w 0xbdc0438185027e 0x23c422e8523121e 0x2204350890f0df2 0xbd42c1857308de) (w 0x1034478821911ea 0x27bc37f85a91a36 0x24053845d14b2 0x3154551415b80ce)) (q (w 0x1f0447a892d0766 0x100c42a86c705ee 0x241428b80ab0df6 0x2964043813f11e2) (w 0x11740ad821980ce 0x1062053c009014e 0x21744158411056e 0xa2421b88e5099a))))) (q (q (q (q (w 0x21c0c2813f091e 0x10f430e8b7882b7 0x100e322866f121a 0x13344298ab30505) (w 0x123c0ad84370792 0x254c4da80550806 0x21c08f813f081a 0x16a4277856b064a)) (q (w 0x32442528cfb121e 0x27bc1fb88f50e22 0x339c11e415b922a 0x24b42678ae9095e) (w 0x1f0c1bc8b6d10aa 0x209c41488190f9a 0x1bac043813f104a 0x255c11ec7110ad6))) (q (q (w 0x61409f815b0912 0x1242778009064a 0xfdc47a8c91094a 0x11c448a80a713de) (w 0xadc003877e82b7 0x104420c80dd0272 0x217441587970fa6 0x56c36b82fd099e)) (q (w 0x21c0c2813f08e2 0x24542b586eb064a 0x324402484ef0012 0x29c4f783f711ea) (w 0x115c640811482b7 0x12fc67d85a90aaa 0x4e423c8730891f 0x8f43e688b90a1b)))) (q (q (q (w 0x1bac0438185104e 0xde211ec7110ad6 0x230c40c8411051a 0x25543228731116e) (w 0x61409f823d0832 0x13bc2b586eb064a 0x245447a87110092 0x1d3436b87488e9b)) (q (w 0x240ad846f097e 0x1c042d48b59122a 0x12944f783f719f6 0x56e29180a71922) (w 0x1cc41468631108d 0x22e420c837916da 0x12411e88190f9a 0x1b5c25787bf0f82))) (q (q (w 0x1a7c4ba8855008e 0x207c3ae80a1018a 0xc940438185027e 0x2d64277856b0dd6) (w 0x1c9c38487010b52 0x25523a4c72911ea 0x127c384856b0806 0x16a45ac872708de)) (q (w 0x24053890f0e02 0x8f44968a6c8807 0x1242018419104e 0x61409f87491536) (w 0x15ac3758325010e 0x23d42778009122a 0x11bc39980a70e52 0x1c042d48b590e4e)))))))))) (w 0x56e0ad8523014e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222653386473476),(4,9408222319298352480281),(7,287233524912201884528908902405),(10,693273021504043192437245681669),(27,171523084062913874105412274322123570733081),(28,102815948365981),(31,222654191878160),(38,703177749821777115434740514833),(39,29015916919841163728584713),(41,126940162754778232313184264),(51,1040449),(54,130869245464505973024653331),(56,121506639339669),(57,347130055658795987286291286252409017868313),(58,963870387829194903),(59,1126035158719455379),(60,2109588497385398803688104432680968),(83,631417428827894947626388750361),(88,28683330095143517092619782516182362466080283295748),(96,7748456757111532191891),(104,103916398542876),(112,89464347826477860678582297),(113,55617081717386495095152791),(114,10805747849),(115,262462935181057464451350151198),(122,609131788111892360949530804372),(129,117651435364375),(132,1022571721747150181550805934121),(141,255046176052557030302132092969),(146,8412688192240398573716),(151,6896306493930186499712769287430157),(157,107598567373788947568500777),(159,46733606772761),(173,42374254129619422615145093547803738137),(174,22838706403026528375171563720940051874590169088172),(175,846786653651262990050518360095),(177,130869688240410236721250326),(191,1026939476591968404),(196,1139511318622511153),(201,15302557813),(207,55616823408919120069165201),(219,1008911880453062808),(220,139104395952316),(222,89464347826477860678557704),(223,1026939476591968409),(224,14295441448),(225,1139548160853287117),(226,124825206662251983023669283),(227,12806820177921657212020372441230317484598671813790646046818329),(231,137455463710803),(239,15237474508084322050083),(243,166077403523370357879341187646794332782633),(247,118210252169385),(248,990910679572824217),(258,8523265057399155925136),(266,1139543212782428371),(268,626462344124749486296293154841),(278,619041354937053045945206636707),(279,941353488532947089),(287,222850063218666273810692571149),(293,8892389092806341533859),(297,8670839012738215592111),(300,986391685037916307),(307,128657961754837),(309,92363339210797),(313,8376927346756989315111820814901273),(322,139101174309027),(327,108203214755541699262816303),(328,9408852906269715611846),(331,886400735498763035597200678959),(332,132504909881489),(334,1026939476591673491),(339,100067035119783),(352,51509978416033109481407974467386343428),(358,122105640140007374858846224),(359,97318390276254),(361,132503030833310),(363,631425893818092093568313721014),(366,2580791),(376,72542633555360055442088102),(378,5172640922157220112183269160075446),(380,216057726263300),(381,77077913344505914508894352),(392,13134604257418516668452),(396,118210252169369),(408,11437260579666835849238),(412,93998483759847569669636138),(418,855785096552431766),(421,573076383388147243197018627334410191708168),(422,1126004372998037658),(430,9335178533710732206298),(450,855787295844155546),(453,220455168622608),(457,2048684320914452984308180097171481),(470,139104060186811),(474,93696104703966974746763283),(475,1126035161739911346),(489,8892393621698025046192),(492,8892402623946054508702),(494,1783460091014864912),(497,12617998484),(505,26296534919090384597655577),(506,12617965737),(514,8744815141316982169778),(516,130307497607341),(519,7084410014100092207265),(520,39552914014340376713842525064619187032565502681113),(522,465527381835863706676182555875416408768528),(523,132506520756420),(546,1031443625975152818),(558,16912359489),(563,222658218901580),(573,126941195970631135958433804),(574,131955422699664),(579,15302434957),(583,347129557522843365350402057931105642987676),(587,99136086636484344523972676),(588,99135754568064470842744840),(590,33853465088905123471802384),(603,14757800630218742456338),(609,137455464046739),(610,12282306708),(612,107598235323379625314517013),(614,12544200349672429617172),(616,9335178524361795805249),(618,123706736386205),(620,1062975420973621459),(632,102763306875729497698246724),(634,16106922049),(643,999917878962077846),(646,517276387849280121866105240771376858767380),(656,123151275696153),(672,124826092304153396034289690),(678,1108008118578200754),(695,32040076413534074370097180),(714,9298154428528259072029),(718,14295728156),(719,139105000063163),(753,3800475185030400983044),(756,1040432131183288470),(757,16980476091),(760,13134568226422339960868),(761,32522202727456799511994850879101747558432737738756),(763,94905362591999278646140963),(764,117109935022124),(785,1022565072027804383796517068825),(794,5172633493307874108342654270357656),(795,129359564199774646644260906),(799,552147554794081967287096983577),(800,1130532711032996003),(803,93696104717478324525588505),(808,732891939054749633958316810245),(815,33853944816854227697106988),(820,3984960646214058680358),(821,139104127500461),(827,132507057627180),(830,125908377247917),(839,117110270664861),(840,1837537374759501869),(844,8892393622246639665327),(853,34155954888303855177768980),(863,4888652521455987830862715159216280),(864,12544339963460102823956),(866,12617996332616766644249),(869,1035927981732987047),(876,103669890568996971143118898),(898,1040435979809603753),(905,117110270697629),(906,819742003801809045),(921,9408924972110761935053),(929,14295605276),(933,93998336402091404224413734),(942,140203706269886),(943,75566940528418967394861219),(949,16845856894),(957,216056316706820),(958,218255339962372),(959,3166831054731258442075770483596567635896172548),(960,220454363217924),(961,12685107228),(962,15384967388183855865861),(963,1531279404482338836),(964,224853215133712),(965,129659803073003585993244677),(966,1148555359033999446),(967,3481897),(968,217706389553168),(969,56829669453298460333486516669879328790),(970,213858098855952),(971,3547417),(972,124824800887933254664339481),(974,3219725),(975,124824800887934903998930969),(976,129660873038216801711955976),(977,215507366297616),(978,126033542186047456325828627),(979,93697912764113224678694962),(980,127242468005662085500534803),(981,3763523139640452431888),(982,15237393441090730926099),(983,257522661737771761182796259363),(984,128452426897000134244384806),(985,128452353245149422426816524),(986,703177750744186392107418861593),(987,130568490019389275818967082),(989,100059920670745),(990,131403183644839),(993,3449113),(995,3514649),(996,3121509),(998,3416349),(999,131957436235947),(1001,3547421),(1002,1022575348745992497062811754541),(1003,74356059205296692592320662),(1004,126035018231867610875183154),(1005,127243944051482240049889330),(1007,77078245480487479248666768),(1008,3892674588),(1009,126941380519152061321445424),(1012,3449129),(1013,1004422576154566802),(1015,3547433),(1016,77078282279385738492960937),(1019,3416365),(1022,3547437),(1023,130568490055422470280331314),(1024,3481929),(1026,167677805084676),(1027,93695551328668561455898665),(1028,102816619372588),(1030,3449143),(1033,3547447),(1034,881451091183166767883663024196),(1036,3383611),(1037,3416379),(1041,3547451),(1045,3547457),(1046,216061149134924),(1048,117110606282909),(1051,3449161),(1052,3481959),(1053,3514697),(1055,1139532766214004890),(1056,217710416576588),(1057,732891937394506636878170759173),(1058,3514711),(1059,70730203705302985696591888),(1060,31132238197548901095252000),(1061,120409073926299),(1063,381157128566432429790713034152267753922568),(1064,990909029164671124),(1066,693273021504083733080027897878),(1067,3449173),(1069,3514709),(1071,3383639),(1074,1130522268021588116),(1076,138554573095021),(1081,1112493574183149722),(1082,77078245457955185111818364),(1084,1013430326977323167),(1086,3416421),(1087,3449189),(1088,1139548160719012028),(1091,3383655),(1093,9076798001593970114583),(1096,14160674900),(1097,1067470223769706644),(1098,1532083),(1099,1032473428561955796012945842181),(1100,999917878962176150),(1101,15033311297),(1105,117110941868189),(1106,2474709017822220544144454808125460),(1107,1085497267669303441),(1108,703179261901438377002587602964),(1109,1130524467246309524),(1110,117659959255191),(1111,11437553315291949621286),(1112,89464237146013418689732616),(1113,8855234388183685071007),(1114,1876180),(1116,3416445),(1122,732891937394538162075562434568),(1123,1148555358362910816),(1124,102762974726249779869425684),(1130,139100838297696),(1131,1139496474074685501),(1132,5172640922156814247771106031353968),(1134,103366375186580),(1136,11437427216151650689062),(1137,5172633493306767146051900686917728),(1139,139105000005805),(1140,97024082072541236917084180),(1141,15033409601),(1142,693273020692386448246155976712),(1143,16913268801),(1149,93695551328666912121233430),(1157,42374213564800215312286200091119108253),(1164,6937351635686232000508412083757078),(1165,106115221569709),(1166,959370087072415897),(1167,1085498367180873873),(1168,1876077),(1169,139105000063169),(1170,1139548160517742805),(1171,3911115109376611991556),(1172,864796144299327633),(1173,42374213525175857115731078384338870300),(1174,3416405),(1175,97020577083078641820778516),(1177,139103926198485),(1178,42374254151902342252807664371782656028),(1179,3481957),(1180,47189459978138878384724701075998933008),(1181,12282175636),(1182,1085497264917782673),(1183,3383607),(1184,215421214094099937019488895001),(1186,139100771778708),(1187,287235338559208272290812108841),(1188,137455463973047),(1189,828759099802132625),(1190,869299194305052841),(1191,117110337847449),(1192,14295687321),(1194,132506990542897),(1196,16175112365),(1197,114856697183097741340540988),(1198,124826092412252981700476978),(1200,990910679572750483),(1201,2048741264342465486450317267771414),(1202,9076798002144061595846),(1203,886400735498763035597200613417),(1204,1126035161471426738),(1205,100065961246871),(1206,117110606282899),(1208,14161477780),(1209,117110606332051),(1210,2535519103596072255525511036608534),(1211,14295695507),(1212,140204713017532),(1213,1013428677710069917),(1214,15772459181),(1215,8523359633541422145688),(1216,3911115109377417396240),(1217,12617973923),(1218,2548009),(1219,12617801876),(1220,3300651856152882949797695300215089977597427716),(1221,12416393256),(1222,2535558722512516134796365530431500),(1224,7859114700806403817619),(1225,8707858611021116997805),(1226,16980074680),(1227,12544200349672429223941),(1229,869289847181066376),(1231,1139516820946305172),(1232,959364587500781715),(1233,9408839395470833500310),(1234,9408852906269715611798),(1236,139105067049173),(1237,990912329042010260),(1238,1139548160852983981),(1239,106114751733918),(1240,869295345141883030),(1241,65289927187904619238072468),(1242,12819243169),(1243,2924885),(1244,106115691405456),(1245,6936768500368374202512),(1246,9076626847213192241302),(1247,106114751766686),(1248,2576083914944398493133443833167880),(1249,57430913249740898260172950),(1251,792301272401087145672706490400),(1252,117109935120537),(1253,1148557009375518910),(1254,140204713017564),(1255,139100570402989),(1256,139104999809221),(1257,9408668240540568117401),(1259,139099832082580),(1260,8892159402078050238600),(1261,1062952328209211555),(1262,9408663734191557648528),(1263,9076667381809868628118),(1264,140200686117008),(1265,860289793879400594),(1266,16980598988),(1267,117110337847453),(1268,1148520721666203798),(1269,16912228417),(1270,995398883688562843),(1271,1148555359034204350),(1272,140200551866512),(1273,9408708773487305965718),(1275,94905178138069340432818202),(1276,11437553315291949621270),(1277,2535603290470436162648534027829268),(1278,94905362591999278646181930),(1279,16577388646),(1282,131403519107230),(1283,132504104607902),(1284,130857387352233),(1285,132503030800542),(1286,3121463),(1287,693273020434064477219677478917),(1288,1139511322985308204),(1289,1108018015256764614),(1290,1148557009375551696),(1292,139104999932097),(1293,140204713017537),(1294,8449599696438547857613),(1295,12953542840),(1296,869299193029795985),(1297,139104396026049),(1298,6288279868767143998676470635765785),(1299,732891636823294734149783724068),(1300,116012168552597),(1301,93695551328666912121307177),(1302,63145550647122476612680803369643114532),(1303,119859250946199),(1304,128655344099495),(1305,93696104717478324525719593),(1307,16980599013),(1308,1085497266528592041),(1309,84628386424211099286216729),(1310,84627943571740694122012692),(1311,102767402561821168867385364),(1312,7932955736791659724953),(1313,1032472521720035148502118244388),(1314,135802639327385),(1315,968375087236694163),(1316,6287839149721668752245907385352196),(1317,12544240887016877957140),(1318,13134590746619500208164),(1319,1603340847884836949),(1320,2924841),(1321,279801047644788860929366499348),(1323,101166412513425),(1324,16980598910),(1325,15369609357),(1326,106115490005161),(1327,139102248345788),(1328,27203635112165480195047428),(1330,106114483298452),(1331,1612345298226176038),(1332,93694961032856553415655449),(1333,9076761955202013356184),(1335,16624427273292065200537604),(1336,139100503253161),(1337,102766479756245870720524308),(1338,32644834507279763577151508),(1339,309517654655852345188011106340),(1340,9261121310098747441318),(1341,12953297049),(1342,146090526637718666236546646020),(1343,2353026940205645760928668862193700),(1344,12550774932),(1345,106115489931412),(1346,1139546511585804493),(1347,140203907670214),(1348,693273020434127523765565939720),(1349,693273021577830176428195479560),(1350,842270998464348323),(1351,6936818041613744103564),(1352,131403183644834),(1353,1148550411634532518),(1354,140203907670182),(1355,140203236122793),(1356,103367511405016791560798230),(1357,140200551833744),(1358,106115691372688),(1359,74355948497810652570968233),(1360,2535603290470436162649633740783636),(1361,102762974726247580644352020),(1362,812160000843639428360077385736),(1363,7121289985950198530201),(1364,1085498365838729361),(1365,8154447273364238590130),(1367,130857387614374),(1368,484618585038254266976980523600410250084373),(1370,1126035160867070115),(1371,1085498366912733360),(1372,127006882062499),(1373,1148550411902738615),(1374,8191327264457341984921),(1375,1148553159742546110),(1376,7932955736791659724959),(1377,9224227824150619988131),(1378,74356870862036485904154771),(1379,732891939128536614101445804040),(1380,99135643847065982806073352),(1381,139104396026052),(1382,9408708773487305949344),(1383,13208364209366676987945),(1384,139100570362019),(1385,139102986404013),(1386,767561209928672056132652630020),(1387,124825391183743613369991209),(1388,137455463973027),(1390,32038231518424479794610180),(1392,13134590742770135441444),(1393,10872856604),(1395,16845865108),(1397,1139543212782600410),(1398,742796666782169733297973993489),(1399,591770401612141241859758727209),(1400,732891937394475107832152924165),(1402,140202431144114),(1403,107900798616994282364764185),(1405,1139543211641413805),(1406,1148547113099509926),(1409,1080995317913796785),(1410,609136019610515423686621864086),(1411,102762974748764479068282905),(1412,19608019702233996458672799008914849812),(1413,963857191877664917),(1414,1080995318115123374),(1415,140203706245335),(1416,881448370804924729788666847273),(1417,30528955996456443718115353),(1418,1148548761561784510),(1419,2353026940507877405001654595010628),(1421,140201826934967),(1422,777463219122592087540249108499),(1423,139104999932061),(1424,1080969475564830879),(1426,12953551031),(1427,16980123831),(1428,107598678099292685909925924),(1429,107900466539568310081847304),(1430,8892199941622528925856),(1432,140204712886460),(1433,9335178527112722612397),(1435,864794493823680660),(1436,106115490046100),(1437,139103590449325),(1439,107598678076773038303813667),(1440,693273020434064475570141560849),(1442,732891937394493123879929782280),(1443,1139548160853319900),(1444,1022575349041176426090307477539),(1445,1085473625686335648),(1446,106115556016156),(1447,139100973129882),(1448,179),(1449,12953395261),(1450,9076798001593969074199),(1451,3726688208735562776580),(1452,1148553161084854494),(1453,59489889687644719326815724927050891286),(1454,107598678076774687773073476),(1455,693273020434028447872634224648),(1456,1148524020201005216),(1457,107598678072269438676475945),(1458,1876037),(1459,115154464377298079441371204),(1460,14056833363716612849684),(1461,8539359964206697218887910651764804),(1462,703177749821822150881258446868),(1463,2353017033360305989219557738840072),(1464,12349530260),(1466,232759024658453856363122933785),(1467,10330559522982555000857),(1468,20771662155537440301522509057554415676),(1469,881516070650809633275095195689),(1470,107599010100150317097525289),(1471,1085473625417818272),(1472,1115653860228999157785186401443844),(1473,77078097811945552831226054),(1474,2190755283370137787889277928316969),(1475,287236245069096510587331256361),(1476,26295833830209098598187012),(1477,1499315),(1479,3911101602428839280644),(1480,1107986124788408470),(1481,1130522268021661844),(1483,8412706208291128754380),(1485,819743653069250706),(1487,12550865069),(1488,128654404575399),(1489,267425577441670136962239201300),(1490,9408965512751396282535),(1491,1148555360443162791),(1492,115154685855335948302827570),(1493,1139543212245614718),(1494,1507476),(1495,76473782489603825892761810),(1496,1026939476592181396),(1497,10920981434130827083801),(1499,33249297426088229970690070),(1500,693275741660924309344107044884),(1501,1126035161202991282),(1502,139101174382761),(1503,107599010140684363212816420),(1504,31133566511759140512743460),(1505,19275996696640531701791573239889805380),(1506,2190755283370248495375868175425577),(1508,2393611563733162676467502080901140),(1509,19607897928538539447156311339269521416),(1511,7121289990348245041297),(1512,990910679573217433),(1513,108203214782563847118798935),(1514,5172633493306840964557792976625822),(1517,1022571721747150195846537592854),(1518,107598678076773038304280653),(1519,990910679707459780),(1521,609131789255712101706524459157),(1522,272378244514564324466885058585),(1524,107601666485343975495213154),(1525,14295695513),(1526,972894631594852445),(1527,107598235323386772274356229),(1529,14646867932857311076356),(1530,1769961385082691605),(1533,860287595661549730),(1534,1112518866104737967),(1535,7932955736791659724966),(1536,849258302821425410887442022422),(1537,2109625644049131916409294293352470),(1538,2393581855891970798998655636652054),(1539,31435871731103500308103193),(1540,37727754299303043124454777736270461246021935972390),(1541,4990007617582793537179848369430674),(1542,11745296521),(1543,84630747620963331917119496),(1544,114856106887287382635020348),(1545,114852565071885135562563644),(1546,1032479775680781205898776838204),(1547,132507124498513),(1549,631422266597888873911945658542),(1550,1148555360108077215),(1551,14228693133),(1552,12617851033),(1553,132504104542374),(1554,596743925312056704696082251916),(1557,117109935153309),(1558,6715416578682980073620),(1559,777463219196379063835288641562),(1560,105015307264163),(1561,1139543212782469324),(1562,139104396091610),(1563,139104127590618),(1566,841837009925958029092501790740),(1567,65288783417701809146478736),(1568,1040450275608289433),(1569,1148553160010981566),(1572,11437553315291882373142),(1573,101166680875161),(1574,7121289991998519304368),(1575,14295515285),(1576,990910679573217442),(1577,124825760334823710412955670),(1580,1085481873164509360),(1581,2535568623313485306077280851157012),(1582,990909029164441747),(1583,304564685535939171768556896278),(1584,9408668240540568248489),(1586,1148555360108077273),(1587,2924887),(1589,2535603290470288584192343247396889),(1590,20273120547284909002700680861441212438),(1591,1148553160883134647),(1592,941353489002733713),(1593,1076461477823897769),(1594,287234733911822009894726844484),(1595,9076626847213796245663),(1596,101166412513432),(1597,13134550210374361849892),(1598,3911164656671443402770),(1599,20273079950280167372304656790570065970),(1600,999917328065290387),(1602,8412706206641659936916),(1603,1108016365720379555),(1604,12544240887016877957145),(1605,64986884076261718724296848),(1606,9076667381809868628134),(1607,1035949974515802274),(1608,9408965510004295000208),(1609,463918594066292761),(1610,4381530368342878032642343640907921),(1612,1026939476592181401),(1613,107901241636127014692552764),(1614,1139548160450330797),(1615,16175161573),(1616,968378385838825634),(1620,1139540462795399294),(1621,132507057733676),(1623,17114816570),(1624,9408947485150357741623),(1626,25993897577256564964868112),(1627,14295720093),(1628,1139548160853369020),(1630,2535603289261842402443279603302445),(1631,9408924951217557668000),(1632,201763470950416),(1633,693273020434064477219409018897),(1634,990909029164744852),(1635,102763306790159455309299732),(1636,9408924974860211978416),(1637,62870636630567371377090700),(1638,9076834034239615418518),(1640,132507124736176),(1641,6896638309618302803164300118237204),(1642,1139534413400612990),(1644,139104999809212),(1646,421969742230852648525610293257810217140228),(1647,103367511472574634463518802),(1648,6789194545579406065808),(1649,137453383598263),(1650,4990022472863264961743147561582738),(1652,121504357056540),(1654,881448370989410184924271812644),(1655,125908310073485),(1656,97867944738962),(1659,128657156366540),(1660,12616794136),(1661,9408965510005369086167),(1662,1139548160383426748),(1665,1053968221517553861),(1666,1126035161202704531),(1667,128658230165717),(1668,1148555909394112725),(1670,1148553160681996466),(1671,15436791927),(1672,16107151457),(1673,1085497818029531354),(1674,139103926198429),(1676,16107151425),(1678,77077913403056557082992809),(1679,9408947491758166081726),(1681,1040432681274646680),(1684,140200484135007),(1687,9408970009756571443397),(1688,140203907670230),(1690,1085498367919399057),(1691,132507124990097),(1692,201762665545732),(1693,139103926198300),(1694,8892402629996724232396),(1695,9335178533711000674528),(1697,132507057823962),(1698,106114550341785),(1700,1085498367785255088),(1701,17114816716),(1705,10872889493),(1706,1139548160853319892),(1709,16912474209),(1710,13134644787066249257001),(1712,97867676278827),(1713,15348159492070803275784),(1714,1540244),(1716,15435898921),(1718,105565330546729),(1719,105565331456057),(1720,14832795845),(1721,93696436957031684236566569),(1722,999917878961709203),(1723,8191327264457341788313),(1724,619035913036677177452637946002),(1726,9335106469518751998149),(1727,16980090938),(1728,16980074644),(1729,8855504637150434468012),(1730,92919873732657),(1731,12617973913),(1733,8412706208291262996684),(1734,12349284499),(1735,14295572633),(1737,117110606332057),(1739,96768366002185),(1740,89464237186550213382578184),(1741,1126004373065261226),(1744,83567246254121),(1745,12482699315),(1747,107598678076772488548032553),(1748,11275149415),(1749,1139511872741286041),(1754,841834289289466077568756719645),(1761,427436195730806680555419958227328788029490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc240e382990fbd 0x16e40c2811f07ee 0x2448a80a70e02 0xbf43bf41c79222) (w 0x27ec2f1826d12ba 0x71c47a87110202 0x25d4052885308e2 0x106402887b5095a)) (q (w 0x374003813f1056 0x1f4c09c85170f2e 0x1bac4828aa310ba 0x61448a856b010e) (w 0x24440ad8d0f0012 0xfdc68f41c7921e 0x2d2211ec7011576 0x9b423c877f0bc6))) (q (q (w 0x23d4388810113f6 0x343c48781c7047a 0x25d40528853014e 0x106402887b5095a) (w 0x374003813f1056 0x1f4c09c85170f2e 0x56c4828aa310ba 0x15ac04386eb1222)) (q (w 0x71e0048185122a 0x1c4435c864513f5 0xfdc54d88f5094a 0x1c040e3869b0eb2) (w 0xacc28b84ad014e 0x2a8c42e882b0832 0x1bac488815b120a 0x61448a856b010e)))) (q (q (q (w 0x1e520e3c13f0012 0xbf43cd8379051a 0x9b423c877f0066 0x1c2439489fb11ea) (w 0x4e40288007038e 0x1e5c3e9841901ba 0x217405488191056 0x145c551897510a6)) (q (w 0x15ac0ad8905095a 0x61409f89150dd6 0x56e4888009010e 0xffc1ae8573091d) (w 0x1c042d489ef16b2 0x1d5a0e3c1c3047a 0x15cc2d289cd0d7e 0x71c38084c7019e))) (q (q (w 0xa660c98aa2851b 0x209c180892d02ba 0x1ae415982d30832 0x10c02084a50aae) (w 0xd7417d87370d2e 0x61409f84c7186a 0x70c11e8701010e 0x19c52c81c7120a)) (q (w 0xa34004811f014e 0x19c488815b14b2 0x56e0538009023e 0x5763808a9b0fbd) (w 0x17a20e1c30d15e9 0x23a437341c78602 0x239416183010832 0x24b451f423d8e02))))) (q (q (q (q (w 0x106411e88270326 0x1cdc2ab8189078a 0x1a9423686391102 0x16a44f7875707fa) (w 0x21c0c2813f098e 0x117452c86a90e02 0x19c00480a702b6 0x2c240508072847b)) (q (w 0x21c0c2875b0b2e 0x56c22e8a590e02 0x343c0338009014e 0x1ce11e8905095a) (w 0xbee61b86ab1219 0xc2600480870b4a 0x27341848b0d0ead 0x117452c86a90e02))) (q (q (w 0x2414487806702b6 0x29c03983fd047a 0xde411d89808613 0x2c3638477124e) (w 0x1b0426680ff0202 0x2db43da81391546 0x209c40c87cd125a 0x18bc0c48419104a)) (q (w 0x155c2c1857308de 0x2a6c47a80490612 0x8f4482807307ee 0x11740438185027e) (w 0x1ce00480a702b6 0x7a611a81e90f61 0x237a039c52300e5 0x215405081c716ee)))) (q (q (q (w 0x62420c88290f86 0x29c0ad845d00e6 0x148c09f8009030a 0x278c087840080e7) (w 0x1a7c2aa875b0702 0x30d458784bf0b5e 0x29e37f873b139a 0x43e47a82f70581)) (q (w 0x4e426688750016 0x1f0449f87cd125a 0x19400880dd0f7e 0x61409f84190566) (w 0x33c0db8521010e 0x24242b0840d023e 0x19c4778a590e5e 0x43a0adc0490df2))) (q (q (w 0x4e406e800710ea 0x20a449f87cd0f86 0x1240ad8825104e 0x4fc3ac869f008e) (w 0x15842908087030a 0x23bc52c872f1212 0x23c437c86ff00ce 0xa8c1d9840082b7)) (q (w 0x122c0ad87550d72 0x30d42c8873908fe 0x29c26385af0b62 0x23bc0338a590432) (w 0x1034004811f00e6 0x12c1d9810e82b7 0x1f0c09c80dd000e 0x209c414893f0f9a)))))) (q (q (q (q (q (w 0x11fc4aa8419104a 0x61409f8cd90ce6 0x24242b08521010e 0x19c52c8219014e) (w 0x2408f807311de 0x243c47886f9081a 0x19c52c859e800f 0x3332025c07311de)) (q (w 0x19d439a8259018e 0x29c06783fb0096 0x29643ad840d023e 0x1c23784bf00ce) (w 0x1bfc487815b16b2 0x2403988ef0432 0x10040b98ccc8097 0x1a7c3ad840d0096))) (q (q (w 0x12fc0338a590eae 0x56c5ac800708de 0x23bc10c86ff121e 0x237a003c00900e6) (w 0x164455b8a0b1626 0x307469f8b0f121a 0x103405380070d36 0x2964484811f098e)) (q (w 0x1cc477821900ce 0x1cc48484f50012 0xe040e189e2800f 0x12fc2d785550eb6) (w 0x1c0439d89cd186a 0x7bc13588e48097 0x1ce455b8755078a 0x131c2d78c350b22)))) (q (q (q (w 0x29644888007023e 0x19c004807311de 0x18dc4c040c78566 0x239415b826d04ca) (w 0x3fc00583c50bc6 0x2db436084cd0202 0x1f3449688a90272 0x4406e87c10f8e)) (q (w 0x11c423f848b00ca 0x1242b08087030a 0x14cc4d140dd8566 0x43c1a08af4821f) (w 0x1ce406e846f097e 0x33c0db8521098e 0x32444878909081a 0x1a245ac811f0096))) (q (q (w 0x1d6c1fb88f50eae 0x2403988ef14b2 0x43e003870100ce 0xadc208885d1911) (w 0x19d433688e5121a 0x14840c280c7021e 0x13bc19289090ac2 0x296400389110096)) (q (w 0x2408f807311de 0xfdc5a7404b80ce 0x1e7401980b111ea 0x11dc00580b30f72) (w 0x215407d815900d2 0x22a409c86c1099a 0x20643e6892d0f86 0x106441288271052))))) (q (q (q (q (w 0x13bc64880490096 0x14840438185027e 0x23bc52c89090ac2 0xc94033800900e6) (w 0x293a019c911000e 0x24345518859126e 0x2eac322804b8326 0x21c03384c7139a)) (q (w 0x1cc47789090ac2 0x5d446c40b38012 0x131c2a185b307fe 0xc042a286e6818f) (w 0x1a2447a80dd08de 0x1d6c3ab83f71536 0x148439c80c716b2 0x103408f80cf036e))) (q (q (w 0x1cc4778a591212 0x1c38080670012 0x243c01989050166 0x19b402540b39222) (w 0x158404380b30c8a 0x244400488ef1212 0x241403984c7121e 0x29841bc404b8066)) (q (w 0xf1447a88e50202 0x19b446c873907ee 0x2c36381930142 0x133442a806908ee) (w 0x22a409c8aa30d82 0x20643e6892d0f86 0x106441288271052 0x131c01989050096)))) (q (q (q (w 0x14840438185027e 0x23bc52c89090ac2 0x1c033800900e6 0x305c2de400b9222) (w 0x2434644885710ee 0x1a6c2b084c71aaa 0x2c456582988067 0x215400a8069086e)) (q (w 0x22a45b686c1099a 0x20643e6892d0f86 0x239441288271052 0x282c169841911be) (w 0x1242cb80330566 0xfdc54d875711ea 0x2c4e5869b183a 0x61409f84c71222))) (q (q (w 0x24242b08521010e 0x2403988ef14b2 0x1c380832500ce 0x1e03989090eea) (w 0xf4a005c7f10f19 0x1c046218c1b0d2e 0x561a8830118c2 0x57418d87290791)) (q (w 0xd4400a82eb05be 0x282c45340158602 0x103400a83ff1536 0xd6446f87bb023e) (w 0x241200ac009000e 0x217c3c9400b8016 0x2a8c4fd88530e12 0x28400584ad0dee))))))) (q (q (q (q (q (q (w 0x1bac18087010692 0x2db411f84cc8017 0x1f4c42b83790272 0x1b5c25784b11032) (w 0x27ec45b88c3117a 0x23d402487110e62 0x191400583f71536 0x2454375856b002a)) (q (w 0x240438185027e 0xd6446f87bb06a2 0x33241ae400b800e 0xa3425282eb186a) (w 0x243c0058a5902ba 0x1eec004811f00ce 0x2e003835911be 0x2c34d8d1d0e09))) (q (q (w 0x1eec180835911be 0x238c1a4400b800e 0x7a200ac3010e02 0xc44c089270d16) (w 0x2db407f8101005e 0x21643e987b50272 0x21c0c2813f10ba 0x10dc30081928067)) (q (w 0x18bc01984cd19a6 0x155c2c1857308de 0x1c0404384c70e6e 0x23944888189121e) (w 0x1241fb88f514e2 0x19c52c80151536 0xc040058d19122a 0xd6446f85b90012)))) (q (q (q (w 0x1c3dd80cf06a2 0x169417d8904802b 0x5458687570b52 0x243c68c891514b2) (w 0x1c04004808700ce 0x1eec1a8830118c2 0x2c488835911be 0x31841784015800e)) (q (w 0xc040fe8a710067 0x5468c891511be 0xd641a8840d0016 0x23bc005c0070f76) (w 0x5d40f785b2802b 0x1c0455f83490eb6 0x72c647404b8602 0x14cc22b85070686))) (q (q (w 0x24f454d40738602 0x12e46f87370096 0x2c638083b70eb5 0x29d2059c701076d) (w 0x2cc03989050c3a 0x177405883f704b6 0x19b43318c35121a 0x131c067804b0c8a)) (q (w 0x243c1808c61010e 0x296427a88df14e2 0xd641a88067002a 0x1c00589090f76) (w 0x8bc35d40098012 0x2a6c27a869b1416 0x240fe870518ee 0xc04380800b1212))))) (q (q (q (q (w 0xd6446f87bb06a2 0x30f2003c523000e 0x2e22004c0870dd6 0x2e0de822103c6) (w 0x1e0338007122d 0x1f8200ac067122d 0x12e1d183a1072e 0x13d2039c007122a)) (q (w 0xe7c058c8e5135a 0x1342059c8db11ae 0x2964003839119aa 0xe44059806700e6) (w 0x19c0398a59000e 0x1ce2048600800f 0x2ce0038cb711f9 0x241444885271349))) (q (q (w 0x31e47e80a10156 0x1a5c1758d13114d 0x3763ac8c430fbe 0x211422881cf09f1) (w 0x14745438811121e 0x24ac22a86fb14d2 0x47c20680dd1216 0xbdc1e680c71a32)) (q (w 0x43e00388f111ea 0x1c9c2fd889308dd 0x206c6e1413f8dc2 0xcd4681880b0b4a) (w 0x43c36e86ef0bfe 0x346464f8b51027e 0xbdc1e68581018e 0x27447a871111e2)))) (q (q (q (w 0xf62087c00711fa 0x243c34d8c1d152e 0x15bc23985f50bba 0x1cc411c82630a72) (w 0x21f445c837906f6 0x2504534880b1036 0xbdc1e683a1126a 0x1c48488f50e22)) (q (w 0x1ba432c88f11a32 0x25544a04159922a 0x11bc482849f090a 0x1c9c39284eb0a4e) (w 0x24340ac86e11156 0xe8408f809d021e 0x242447a88fd0b02 0x23c448a8d19000e))) (q (q (w 0x43e46f88e50166 0x15520acc5271705 0x4fc42384bb0b4a 0x3ec27d853d193e) (w 0xdec2288239046a 0x206c422890f06f2 0x11544058811150e 0x13bc37d8a690a3a)) (q (w 0x60464f813f126a 0x104c06383a1031e 0x1c4447882f71a32 0x1c47e891511ea) (w 0x8e411b8c7c827f 0x17b4398806b0a6e 0x22e43ec837906f6 0xcd4405881b10fa)))))) (q (q (q (q (q (w 0xbdc37c861d0bba 0x1ae37486590e22 0xcc448281db1525 0x1b84632415b94d2) (w 0x52424384eb09da 0x202c40d837b01f6 0x2434035890f02b6 0xe8408f809d027e)) (q (w 0x23f42c0817b018e 0x1c4447882f7000e 0x104c68c80b311ea 0x43c4728909122a) (w 0x1c7458f406b93d6 0x1c08f872f19d2 0x43e38e8b468167 0x23f2035c0b300d5))) (q (q (w 0x237c03580070d1e 0x2ce2988bae80d7 0x17ec3378cf70dcd 0x2e9c106413f860a) (w 0x106400882b30456 0x188c3df882501b6 0x564482851d08a2 0x31c47e860308ae)) (q (w 0x11520acc00711e2 0x5620adca8719f6 0x327c06e813f0796 0x1c47e815b121e) (w 0xcdc36a860c81bb 0x219c43188131072 0x1d2c19b413f8df2 0x4fc27c86d70da6)))) (q (q (q (w 0x164115813f83b6 0x1a7c35780470bae 0x56650586f90d12 0x56448f89f10eb9) (w 0x29a20acc5a510f2 0xbdc388837b05ba 0x3ec0ac88f5079a 0x147422885a50aaa)) (q (w 0x17ec2ff89051a06 0x243c06e86dd0dfe 0x99c47880c702b6 0x242400388fd193e) (w 0x23f44888c9f1a12 0xe7c0c28773000e 0x236c48a877111ca 0x1c3c2d040dd80d6))) (q (q (w 0x1fc25a8c6d1612 0xe2c3c888710efa 0x2f6c69484fa82b3 0x7406d87bf10be) (w 0x301c19581eb02b2 0xf5c3c6851d08a2 0x1d040c283cb07aa 0x1be40038909018e)) (q (w 0x2244293829082b3 0x36120adc8fd120a 0x209406d84190022 0x147437c82730f7e) (w 0x187460381db08a2 0xf3465781588303 0x115c007815b0302 0x1ba41cf81850c3a))))) (q (q (q (q (w 0x180c0038909018e 0x11ba0c0c8db0bba 0x16a45878b590e66 0x34c40c4c69b0dfa) (w 0x23c44848181121e 0x239403587731222 0x1dc448a80dd121a 0x2145f940dd922a)) (q (w 0x9943bb8131119a 0x1f3440d8377046e 0xf3417b83351016 0x1bec0c2839f07e6) (w 0x16942aa80fb1afe 0xb5c61a89050976 0x235406389250afe 0x1cbc3a0840d1212))) (q (q (w 0x1c47e88f10e3a 0x16c450540c79222 0x30d434b8b590d6e 0x1bfc05385771266) (w 0x327c49940a78e3a 0x854059410f821e 0x1a5c69e40b38e6e 0x15dc4998c35142a)) (q (w 0x2ce38e80b30b12 0x2ca098ccb919f9 0x103406780a7021e 0x244446d80c70b72) (w 0x2412053c00711fa 0x23d417a80b387e6 0x15fc478871d081a 0x1cec1d9800711fa)))) (q (q (q (w 0x1c47e871d0afe 0x360447a40c78586 0x29c063889a821f 0x37403588e511b6) (w 0x13ec2cb8cb0814f 0x31e055885f0c46 0xf22053c0a711bd 0x37625c83f51636)) (q (w 0x13bc0ad818908ad 0x23f420680dc82b7 0x1c044a440dd800e 0x37438e84b90303) (w 0x29c46f800711fa 0x340c20b406b80d6 0x626627831e81bb 0x33c180836114d6))) (q (q (w 0x1ac00388fd0e02 0x23aa035c0a711be 0x1c053cd1902b6 0x365c06d415b922a) (w 0x31c60387bf03b6 0x2ac37d84510c3a 0x2a1c48740c78a3a 0x23c422a80c7031f)) (q (w 0xb7c3a18185120a 0x1ac46f800711fa 0x1ac4ac890d02b6 0x110400b8078818f) (w 0x7440282ca802f 0x35c06d841900fe 0x1bec13987bf104a 0x1e628e81850156)))))))) (q (q (q (q (q (q (q (w 0x5c03c877302b1 0x187460381ed03d6 0x1ac130851d08a2 0x6142ee86e90156) (w 0x1bf4615890f11b6 0x243406386df0db6 0x1c47e804b12b2 0x23c40ad8905122a)) (q (w 0x245200bc06b0d52 0x5e00b804b9a32 0xf1403ccc9d19f9 0x23f403580170e3a) (w 0x29c5354017800e 0xd8418f8095000a 0x1c47e80cf0602 0x5c46f89150e02))) (q (q (w 0x237c035801714e2 0x1ae1868ac4802f 0x25ea053ccc10d25 0x23b2063c4b90a4e) (w 0xd7c1a3415982aa 0x12ec08e415b8602 0xd8c29841b7897a 0x17c20dec301063e)) (q (w 0x1c9c2aa41c38f92 0x51429884e6838f 0xc044f38363013a 0x3220a2c3011062) (w 0xc0441841cf82ce 0x7a647788f883c7 0x7be451858b0b02 0x6f210ac4bd0009)))) (q (q (q (w 0x26440e380c30b4a 0x34340028d030216 0x27410a84eb09ce 0x30e0f787010602) (w 0x13ac6868d2f0dcd 0x1864155825a837b 0x80c22a81cb15fa 0x12ec68342198e02)) (q (w 0xc041e388308457 0x2a6c5d2834e845f 0x1dcc48481a709aa 0x23e43808301039e) (w 0x8bc1b189151146 0x8f654d875a8477 0x139c0a285c7034e 0x1c0404e823b097a))) (q (q (w 0x31c475414583de 0x245445188f9028a 0x228c0f440c7845e 0x6dc3734145845e) (w 0x78c1d884870292 0x1c04180809d0082 0x3462063c0c703de 0x24540a280c702ba)) (q (w 0x31e11788a311f2 0x1a6c3ac833d0c31 0x21f46ae890f1a32 0x115401088b10fce) (w 0x12e461588e50576 0x27448680c709d6 0xd440f787010602 0x2454468836111be))))) (q (q (q (q (w 0xd8c451822f11f2 0xd3a0a2c5ff018f 0x2c0ed80491536 0x13e442182210142) (w 0x20cc41e885f0fde 0x8428e845108c2 0x343c0a284371ad2 0x12e44488219121e)) (q (w 0x239415d81bd0956 0x31c3898cb70186 0x1c04180809d098e 0xd8446f835103de) (w 0xd8c46888a311f2 0x30e52885f08017 0xaec0ea86591162 0x842fc80c78c56))) (q (q (w 0x13ac0de8437121a 0x2454468800b0dc2 0xd8c11788df11f2 0xc0404e835106c2) (w 0xc7c0f787011146 0x201a005c09d0602 0x18ac5be4145879a 0x6de4db878682bb)) (q (w 0x6f6234846d0d0d 0x24e411a82b504e9 0x230c3e987fd15da 0x1ba432c87110e62) (w 0x78e0c385650732 0x1a0a0f4c7230e75 0x95a0f7c46908da 0xe1a10cc37f0552)))) (q (q (q (w 0x21c5dc422f84aa 0x8fe4dc84048477 0xccc1bc81db1ac1 0x95617b88231026) (w 0x12e4373830518a1 0x1cac37342578e06 0x9965d4873084b3 0x99e3ff8813066d)) (q (w 0x2c1a070c62501c1 0x24fc49683370d8e 0x2ac11d87bf0f82 0x2244cb423b895a) (w 0xbdc3238cdc84d7 0x9ce280845484db 0x2572146c69b18dd 0x79413342918e22))) (q (q (w 0x5c48b42678bba 0x9ec23b85f0802f 0x1bc5cd42998cb6 0x31f440a42b781be) (w 0xb2e25a84b3171e 0x57416bc6591935 0xbd60d5843485d7 0x27f407e80ff14f9)) (q (w 0x26e217dc71706f6 0xc2621a842d0356 0x4c60dc89a90261 0xb5e37482d71ab9) (w 0x249a195c54f0fd5 0x28b20e6c1cd03a6 0x17b219ec87d1172 0xd06374864f0c4e)))))) (q (q (q (q (q (w 0x32f21aec8c51311 0x2c141a443778a3e 0xd8c1808003016e 0x12ec26e80728717) (w 0xe5e1af8b7080e7 0x26ba0f1c1d503c5 0xec621a842f07d6 0x29721dbc0fd06f5)) (q (w 0x60c09c43d38606 0x6de0db8ae087ab 0x1eb21ecc1831985 0xc1c4d043f581fe) (w 0x7a61d981e88807 0x102625c852909cd 0x10d4208c2ed1371 0xefc64e4413885e))) (q (q (w 0x11ce2b5895a882f 0x52a23bc2b10d4d 0x1bfc31a4479813a 0x123e0108ac68917) (w 0x2322268c12d01b5 0x198435a44d58ab2 0x1c7c331892289bb 0x14f604d84ec8a43)) (q (w 0x1a9a22bc60308ad 0x183c48745598c06 0x15de34d890e8adf 0x243a2cfc611121d) (w 0x184c48745a18c2e 0x17a630a890e8b7b 0x8322fac619121d 0x180c352420d8c06)))) (q (q (q (w 0x82630182088bf3 0x243a105c6030415 0x1bf4487460d8e06 0x7f60fe890e8c1f) (w 0x243a308c695121d 0x1a8c48746138d42 0x185e34e890e8c2b 0x243a101c203121d)) (q (w 0x7ec48741f783ee 0x806100890e83f7 0x243a102c205121d 0x180c3654619983a) (w 0x18de55c890e8c6b 0x243a323cafd121d 0x180c687468b9a46 0x1a564bf890e8d1f))) (q (q (w 0x243a34dcc41121d 0x321c487469d9412 0x8b6301822c8d43 0x243a351ca13121d) (w 0x180c58646a5955e 0x1aae54a890e8d4f 0x243a12bc257121d 0x180c3e7428d851a)) (q (w 0xe2e301838a8d7f 0x11da363c6031605 0x1b5c4fd44778c06 0x1b0439846038da2) (w 0x1b2e1b584348d83 0x302c28546d1877a 0x1bbe0fb85e88a17 0x2d04010835d01b1))))) (q (q (q (q (w 0xbea1aec7ef0f2e 0xa8410342fb8732 0x12e430686e68dfb 0x92401c8d788e07) (w 0x17c02340398006 0xa8621782a102ce 0x1c1642f888716b5 0x1bdc54c8c67149d)) (q (w 0x26c204471388a2 0x1cce24d87aa8813 0x2cb239ac0bb0689 0x2a74219474386ce) (w 0x10b41f48d448e93 0x26e41c4474b8e86 0x1d9e18586e68e9b 0x8a217dc5f705f5))) (q (q (w 0x1844321476d83fa 0x295c4ee47778e3e 0x1e4e2bb87568f1b 0x1d2c0ccc199140d) (w 0x1e5657b8a4c8e97 0x32f23cdc1d515c1 0xd5c6b9479d8ad6 0x22f460984d28f5b)) (q (w 0x17c4441887f10b6 0x1ec6375843d0c56 0x1ed630785770eb1 0x1ee63f3887d1ab9) (w 0x1f0e310845118bd 0x32fc21681ab13c1 0xa4617b82908357 0x1f1618f841b0641)))) (q (q (q (w 0xc143e4c36b063d 0x1f460fb86aa8f9f 0xd1a3eec1f71845 0xd7c18f47df8412) (w 0x291c1f482088fc3 0xf4e1d383d28fd7 0x1fc60b381651385 0x1fee16d83b91299)) (q (w 0x35140fc80e31361 0xb8c1b681aa81c7 0xc041dc831c8357 0x124435e431d86be) (w 0x6a60d489088fff 0x24222bfc57f1211 0x16fc484452d8a5a 0x161e2c389088b7f))) (q (q (w 0x24220d3c1a71211 0x160448441a38346 0x160e2c189088b03 0x24222c2c5851211) (w 0x127c484457d8afa 0x16a62d48908893f 0x24222d2c5a51211 0x16b448445a78b4e)) (q (w 0x16ae2d589088b5b 0x24222e0c5c11211 0x172448445c38b86 0x129625289088b93) (w 0x2422250c4a11211 0x172c48445d18ba2 0x173e2e789088b97 0x24222e2c5c51211))))))) (q (q (q (q (q (q (w 0x149c484452b8a56 0x171e2e389088a4f 0x24220d7c1af1211 0x15c448445cd8b9a) (w 0x15ce2b989088ae3 0x24222bac5751211 0x67448445a38b46 0x66e0cd8908833b)) (q (w 0x24220cbc1971211 0x6b448441b18362 0x176e2ed8908835b 0x24222e9c5d31211) (w 0x175c48445d58baa 0x17662ec89088baf 0x16d22d9c5b90b65 0x16e425345b58b72))) (q (q (w 0x14c62dc8530894f 0x16422c7c5b90b1d 0x16e42c945918b72 0x6d62dc81b48b27) (w 0xec2299c5b90a65 0x5a43f843b186ca 0x1fc637b8cde8b73 0x38a3a5c3670e95)) (q (w 0xd4c5e240e386e2 0x37623480dc9007 0xcf211dc6fb0475 0x1894247433d8dd2) (w 0x39e15c80e6891f 0xbaa1c9c3590725 0x1be40f342eb8dd2 0x99e37c826683cf)))) (q (q (q (w 0x9b2160c6f90581 0xe6417d426d86ae 0xb2e37482ca900b 0x1aea2f9c6e90be5) (w 0x201e0238a070c2e 0x174c2ed816b0362 0x20862bf873a903f 0x2af2421c5a90ead)) (q (w 0x1b743ab48458b52 0x174c33686af175e 0x160c39f48478afe 0x1bfc2d48b58909b) (w 0x175403085d290ab 0x127c2be85d290c7 0x21b61af89f290d7 0x2b32437c1af01e5))) (q (q (w 0x14ac28248719296 0x1b9a282c6ff0b52 0x15322a8c5510aa6 0x1d2c3a1454b8a96) (w 0x154e02288b28a9b 0x176a3a1c1b11539 0x1454267474b893e 0x183c3c94875895a)) (q (w 0x137630884dc8f27 0x21de18089ff0dcd 0x4ca43ccb650995 0x341a440c0ff00fe) (w 0x674403489b993e 0x153c2da48078362 0x228e38882d68b6b 0x229e04d836d01e5))))) (q (q (q (q (w 0x1aea454ca371aa9 0xaa402348b39416 0x123c4c283329177 0xcce0f282f706ae) (w 0x2922464c4a50d71 0xad45c048d38796 0x123c07088c503a6 0x176246ac1e50042)) (q (w 0x28dc5a348d7894a 0x238e52c88e691b3 0x239e0ce81b1008d 0x1cea474c2d30d71) (w 0x39421a48eb8ae6 0x11a4236868091db 0xa040b488ba8d03 0x1af245dc28900aa))) (q (q (w 0xf144bc48ef894a 0x26fc4f0842c91e7 0x180247bc19d0362 0x15dc20348ff99de) (w 0x11542cf44078c2e 0x10bc0ce89ae9203 0x249a481c36b085a 0x12a2484c0ff0202)) (q (w 0x6c41d8490b88fe 0x160c39b490f953a 0x175423f85d8923f 0x249602482c088ff) (w 0x1762495c30113a5 0x11ba498c19d0b56 0x25062b989358b06 0x10c2426c3bd1099)))) (q (q (q (w 0x1e4a4a1c19507ca 0x129435d49498b4a 0x254e4dc8386929b 0x2d2c62685b9140d) (w 0x175a2dcc35f074e 0x69c02349558aae 0x255e2bf8736834f 0x2340cf80c1008d)) (q (w 0x14b45d8408d816e 0x67e182831e8183 0x17b4045808316ad 0x13240e8892692b7) (w 0x133425784b10116 0x1bb4496887d0996 0x257e0fd89d88993 0x1c1c54e8a9f1915))) (q (q (w 0x25d604a8c8492df 0xa9450582cf05e1 0x1a743b68b8b18ee 0x142a152c9ff03fa) (w 0x2bc2178c6e5060e 0x194023469d83ae 0x1db61838d048dcb 0x7546ae8a51091d)) (q (w 0x243c216497986ae 0x10ca487c36505d2 0x8d44c0497b835e 0xcb427b497f8472) (w 0xb546a2432d8dae 0x446088838485ab 0x13de296857f12c1 0x11e24c2c8070bad)))))) (q (q (q (q (q (w 0x12942eb85b7021a 0x6a44a184311372 0x41423c410d8b02 0x16040d4810d140e) (w 0x11e629785d4821b 0x250e29684a90ba5 0x2a6c4f882b1081d 0x29624c4c7570eb6)) (q (w 0x66c023498f80ce 0x18e42de4997835a 0x38c01187489333 0x24524cec369044e) (w 0x268e48b89a18ec6 0x16ca102c3010409 0xb5407149a58a86 0xd0c510804681c7))) (q (q (w 0x107439a42d58176 0xec41b4899d135e 0x7e416a43b181c6 0x8943a442d58762) (w 0xec407183690046 0xec40fa8d528e93 0xb54071874901de 0x187463d40e386d2)) (q (w 0x2a6463382d58bba 0x196c58b43b188a2 0xfac39a47498876 0x211629588448e6b) (w 0x192048c0911321 0x27a408c4991894a 0x32040b7854f0b6a 0x2fc260808d00f6)))) (q (q (q (w 0x2361b489b30a56 0x12260c3191209 0x2fc3838369137a 0x23c04645b5920a) (w 0x16d41868a4703f2 0x23648284c106d2 0x23422b81fd1721 0x23648280bf0e0e)) (q (w 0x2fe36a86cd06f5 0x7f608080fd1301 0x13061b4830b0f19 0x187c09d81d51655) (w 0xd8c49580148277 0xd8c18080f48b6b 0xc0429589b281eb 0x11542fa478d86c6))) (q (q (w 0x16942b985d6933b 0x26a66c68004934f 0x7d4260436986d2 0x38c47c8067122e) (w 0x1f8a1b4c8df06d2 0x15442aa44c18922 0x1f8e2b588da8aa3 0x237c1b483650d15)) (q (w 0x95e29382568d17 0x237c34583610549 0xd843548032854b 0x19c48b830111be) (w 0x1c0463b82cf11f2 0xd841808067122e 0x1312019c8f911be 0x13160fa82cf989e))))) (q (q (q (q (w 0x31dc0198a0b1221 0x1c041808361098a 0x19c003891711fa 0xda446888df11f2) (w 0x245c59389a08067 0xd941808c770e02 0x1c44635468b91be 0xe5c1c888f515c6)) (q (w 0x245432a8a5d143e 0x7d42628b2711fa 0x2b04482851d0d16 0xd941b488d10602) (w 0x26bc1f582db11ca 0x237c01982e91222 0x5b60b685548067 0x1c47e81f50311))) (q (q (w 0x234447c83610602 0xd8411488df06d2 0x1b9a0c4c03311be 0x165c2ec43618c82) (w 0xd940198228898b 0x31aa320c18911be 0x11da345c5170cb2 0x129435d86bd0c72)) (q (w 0x2686473843288ef 0x237c019836510e1 0x59c21948718312 0x7e418089f3008e) (w 0xfb401983650c82 0x21c6438818911be 0x21c44d9c765122d 0x26f65938914936f)))) (q (q (q (w 0x356a4dbc189136e 0x268c48849c3964e 0x2a72487cb27121e 0x19142198911127a) (w 0xeec46d8c6b0ec6 0xd9428b890f0722 0x245438582cf11fa 0x2442167c917164e)) (q (w 0xd943b1843308ee 0x25bc48b8b27122a 0xd9447382cf120a 0x1d8c48842cf8602) (w 0xda416788d088ef 0x21c40fa8033054a 0x237c32081f9136e 0x208c4fe40338312))) (q (q (w 0x62634682390f6e 0x1f6c45b85370e61 0x9920fac81d1032 0x7d41bd85390a7e) (w 0x260c6278a8283eb 0xbea132c8df06d6 0xbc01682a585ee 0x9e40948730805b)) (q (w 0x20643fe88bd06fa 0x17bc43d888510fe 0x4a61cd87110dd2 0x2692167c52d10dd) (w 0x15cc50c42fb82ee 0x14e62bf8a188a6f 0x2f7a29fc7290f69 0x12942eb45ef8a4e))))))))) (q (q (q (q (q (q (q (q (w 0x1ede0ce8a068c83 0x10b2150c2a10859 0x2ce23dbc42f0f6e 0x28dc39d486f877a) (w 0x12c440a85f290e3 0x360c27248158da6 0x208439f86e10e3e 0x24f64b58898921f)) (q (w 0x1d82086c3ab0219 0xf5c19a47618c26 0x12e429384e687af 0xb2e36982ca92d7) (w 0x16ca4b7c70f18f9 0xcda0b8c54f02e2 0xcb649f885f065a 0x153e25e84b90199))) (q (q (w 0x8ba4dbc36d17d5 0x23c2117c72b061e 0x27fc4ce430f8066 0xc1c002472b8406) (w 0x272e69a84a6938b 0x132a0cbc197034d 0x24220d3c4af0ab6 0xe6438b8c2f0bee)) (q (w 0xa5e14d82968ab7 0x30625c809b0181 0x259214dc6e1118d 0xecc41048c78a4e) (w 0x14ec3f847238e46 0x12ce42f84b312ba 0x10ba29dc3bf11c9 0x25761de836d035e)))) (q (q (q (w 0x11924b2ca9b068d 0x189c2918ac90e66 0x1ee46cc47338042 0x274e17188e48f73) (w 0x2d5a4eac4910bad 0xd0404480810ace 0x21f43c384cb09e2 0x22621e84ad125a)) (q (w 0x20521a0c8150995 0x20d4496887d112e 0x148c21e8b6f08ca 0xd024ecc0210c56) (w 0x10f4496887d112e 0x27f21a0c62b0a46 0x24624eec2f707be 0x57a0a9c15702a6))) (q (q (w 0x31c425341578b32 0x30220afc6bb19a2 0x1c47e45998df2 0x278e4ac88e49233) (w 0x24424f3c3bd1b0d 0x76c35589e98c5a 0x350c2fd49ef83ca 0x27a2316c62d1222)) (q (w 0x19c47c89151446 0x1d944f9c9ef122e 0x11ca4fac9ef122e 0x23f446d85fb0dd6) (w 0x1cc2239c09b012e 0x16843228a450fc6 0x23f422a86eb0bf6 0x23441b68473059e))))) (q (q (q (q (w 0xb3e05084ef0156 0x191435789550e61 0x239c47e85fb0dd6 0x16f428486170a4e) (w 0x241430684bf0b46 0x532167c0a1059e 0xb446d83bb0aea 0xf7c03388f90056)) (q (w 0x6a60d488da88e7 0x19c47c802d08e6 0x248413d447387be 0x11ce1bd80fb08e6) (w 0xb3c4fc880b1036 0x1fd44ac88e50736 0x84c108821703b6 0x18b40f2806711f2))) (q (q (w 0xbdc4fa89f30e16 0x12fe4f7891707be 0x19c47c839b059d 0x278c49f89f90e16) (w 0x79410b81db097e 0x245c4fa89f30c5a 0xe6c239421793de 0x20643fe895911ca)) (q (w 0xf7c10b88b71186 0x18b4109821105ee 0x27bc48b89f30e16 0xa4372421193ea) (w 0x176c2eb852d0b4e 0x185c35886af11ce 0x115408685e9007a 0x1cb423488950e06)))) (q (q (q (w 0x17ec45a810d8ae2 0x245c03388f904c2 0x27d410889e311ea 0x7944f781db041e) (w 0x1cc2108c9e90c5a 0x85e374870b0cb2 0xdea167c71f1971 0xf7c1cd89f905ba)) (q (w 0x1216ec70b05ee 0x18ac4864473951a 0x22a2108c211097f 0x18ae56588d91afa) (w 0xea617183a90861 0x442316c60d1331 0x16244e6411187ca 0x1b7c38189048b13))) (q (q (w 0x217c3f846e58db6 0x19c633888e48fc7 0x23921e2c3c511c9 0x2b4447247f19666) (w 0x225655488e48feb 0x1d2236cc6d909e5 0x19c46749218926 0xb8c4c98afa919f)) (q (w 0xb32171c67f077e 0xef46c9403f807e 0x2a0447242cd86da 0x19fe5bf88e4877f) (w 0x23924aac1af06da 0x1bc07c43b98772 0x9fc472406f81ee 0x91612288e484ff)))))) (q (q (q (q (q (w 0x25660f982510395 0x13e2485c90b0ba9 0x1fc25a806d10ce 0x2392036c2ff01fe) (w 0x12a42ec40ff8502 0x264e15885f88503 0x8c24cccb690e61 0x276c47249ef86e2)) (q (w 0x25161b5894493b7 0x1e42040c0811511 0xaf415a877d02b2 0x38446281d311f6) (w 0x794010848f11aa 0x74e48d88e482b3 0x210a00dc01b1689 0x2ac466348438dfe))) (q (q (w 0x23ee2af892d10fa 0x32344ef83a70541 0xf0c472491b87c2 0xb8617088e48787) (w 0x239216fc2df11c9 0x19ec47243af875e 0x19d633a88e48cf7 0xf22332c66511c9)) (q (w 0xa2447243c984c2 0x976130825c8513 0x2392141c28311c9 0x98412d4287850e) (w 0xbbe13082ee84b7 0x239216dc2db11c9 0x98434142498492 0x1a1e13086868d07)))) (q (q (q (w 0x2392342c2610d09 0x98401e424d849a 0xb4616888e4807b 0x2392172c2e511c9) (w 0x9f447242438486 0x91e12388e484fb 0x239201ac03511c9 0x266c47249bb9376)) (q (w 0x275e4eb88e49337 0x23924e7c9cf11c9 0x98454842d385a6 0x27ce54788e493bf) (w 0x23924facad311c9 0x2e7c47249bf937e 0x280e5b088e49403 0x2392504c2611741))) (q (q (w 0xd344724a13984a 0x92e12588e4869b 0x239233ec67d11c9 0x29944724a179586) (w 0x26b64d688e4945b 0x239251acdab11c9 0x9843de4a3f9896 0x25f64be88e48f7b)) (q (w 0x2392335c66b11c9 0x9840de407980f2 0x8661308218837b 0x2392522cb3b11c9) (w 0x1cc4724417882e 0x1fee3fd88e480e7 0x23920d5c1ab11c9 0xc7447240398072))))) (q (q (q (q (w 0x291e61688e4863b 0x23922a9c2610aa5 0x238c47248bb9176 0x23ce47988e491c7) (w 0x2392474c8e911c9 0x9840f748f791ee 0x243e130890e83df 0x2392086c2610219)) (q (w 0xea4472426188e6 0xb8e17188e48753 0x1392239c353138d 0x1cca242c4850912) (w 0x2ac4e04733887a 0x1c7c20b48e586ae 0x159c0408926882f 0x1f1c2788b3f16ba))) (q (q (w 0x24b443e8341112e 0x148c37587e70fda 0x2fb2278c43d0042 0xe743ec87310956) (w 0x12723ecc2f70e22 0x1f62054c0a90876 0x1ba42ee864f17d2 0x85224ec8b910fa)) (q (w 0xe637083af0072 0x2c4a3ecc3bf11e9 0x20c26749c186ae 0x160c4e649c78962) (w 0x600088169493 0x1f7e001830d0fbd 0x11ba40bc62517a5 0x16263a08ca90b12)))) (q (q (q (w 0xf2214ac295014d 0xc22526c31f012e 0x30fa528c42f0332 0x1ba52ac04102e6) (w 0x10441844027804e 0xf5a184c3a714a2 0xe9434540af815e 0x26e40d8841287af)) (q (w 0x10d445d842c8823 0x10f432c8c748827 0x1e24348468b8dd6 0x294612280fe8d23) (w 0x295e52c83c51041 0x1e8c01882391059 0x9ec13a83d1079e 0x1ff420c8aed14bb))) (q (q (w 0x1fc06b4a639056 0xc1c4b640d7814a 0x175c2d1852e92db 0x2042f94a658bb6) (w 0x17ce43e892d112e 0x75432c83a50679 0x23e417189e4912f 0x19d41e28739131e)) (q (w 0x19d6158899685c7 0x841ab808102b1 0x56624f88e88103 0xe24c7c2030d55) (w 0x10443db40398976 0x27960d888d68823 0x236a535c8e70751 0x75c40a4a6d94f6))))))) (q (q (q (q (q (q (w 0x24b42af88fb0996 0x260c627481590fa 0xdce190837311f7 0x125e21b8519092d) (w 0x132a2c0c58111b5 0x1e6445b4a7190ba 0x26604c88da8f33 0xe341c2817300e9)) (q (w 0x1bc64a48ad915a 0x68c46d406f8046 0x119e23387f28347 0x25923f9c949122d) (w 0x2596380804703fe 0x1f404b8a4b11b5 0x40407e869094f7 0xde41bd8731046a))) (q (q (w 0x1a46388881d117a 0x1253eca0712f5 0x63c48b4a8195b2 0x1c162288704950f) (w 0x12062eb84810d05 0x236a418c83111b5 0x19c47c409d813a 0x2a360fd85bc9513)) (q (w 0x1ad2547c6170dbe 0x198c4e686630b82 0x1c7442189049523 0x2a4634b8a909087) (w 0x2a4e468800711f1 0x132441a4a9591fa 0x177430e874908be 0x17ec0c9890d087a)))) (q (q (q (w 0x236c2ab862f05c6 0x145424889cd0b0e 0x1c0420785d908a2 0xdfc47e884317fa) (w 0x1d7439c87570c86 0x1e4c34b866312ae 0x27821bfc71d1522 0x2a443ae837f13ca)) (q (w 0x172c50a437f8d2e 0xdfe33189cd06fe 0x26244da87510d75 0xdfc4a0871d0bae) (w 0x23f425d818088bf 0x20fa0c0c71d1252 0x60447e88210702 0x1c741bf867308de))) (q (q (w 0x162447e418188be 0x24d20c0c37f0302 0x6b4264c5d7134e 0xdfc0c0800711a2) (w 0x4520c0c8f908be 0x23f408ac3b312ea 0x23442378007038e 0x265c5a38a851662)) (q (w 0x1b741bf85cd032e 0x1d6c3ae88f90d3e 0x1324020871d0302 0xdfc264419786fe) (w 0x2a142aa846e838f 0x11c0e385cd02ca 0x1d7436e869f032e 0xdfc38e81810eb6))))) (q (q (q (q (w 0x208458f81148303 0x12ec357875d02de 0x174423c8957107e 0x11bc38e85cb168e) (w 0x122c0c0849f06fe 0x172c24f837f08de 0x1c743c9818108ae 0x65e380823c822b)) (q (w 0x1d740e3c6af1399 0x1bb421e8b16847b 0x243422fc5dd0c3a 0x2734421864508a2) (w 0x1c745a387930ea2 0x11e40e3875688f3 0x454296823d11fa 0x124425285cb032e))) (q (q (w 0x456288871d0302 0x2bac08a85bf1399 0x4561bf81150b4a 0x2624421851508f1) (w 0x8f447e84910d5e 0x211c2e985d510c6 0x1c7461a85a50ae6 0x15cc4e64115822a)) (q (w 0x29241bf846f022a 0x60650d8115822a 0x28640c085731869 0x239208ac71d022a) (w 0x8e42ad41818042 0x30bc11a81fc832f 0x213423741c786f2 0x6bc55341fd986a)))) (q (q (q (w 0x239c2e78698847b 0x22c009878a86ff 0x9a432d855b038e 0x7f2009c43d0e2e) (w 0x2a2448b41fd8a42 0x7f60fe8115822a 0x1a84377860d08a9 0xadc4b580ca84d3)) (q (w 0x8e4493416782ce 0x11e63908536856f 0x117a08ac11503fa 0x7f6486890508a2) (w 0x23d222fc7271291 0x23e41e583cd0a7e 0x119a245ca89122e 0xde41bd82410202))) (q (q (w 0xdb41d3842e8483 0x13262be8a1c88cf 0x14862d1893d0aa9 0x9fa29bcc3712ad) (w 0x14fe4cd82db1462 0x236a2b9c3a70821 0x15ec46d45798af2 0x162604d83968af7)) (q (w 0x112430889cb09b9 0x454565866d0c56 0x13764f48625122a 0xd441ab894f11a1) (w 0x1d944c245cd91e2 0x724373854b0a8e 0x174625d820f040e 0x18dc00280950fc1)))))) (q (q (q (q (q (w 0x350c48b85d11716 0x167c35786170b42 0x9d4018897e8ba3 0x80447345d384f6) (w 0x1abc62885d50b7a 0x1d94100c9850a4e 0x2d44373854b0a8e 0x245c26e85d108aa)) (q (w 0x12ec312801511f2 0x26422e8c4bf1a86 0x254c503862b8362 0xe9c01e82a70222) (w 0x19c43378cb7021a 0xeec09088da821b 0x1f43e3832101b6 0x22bc47282dd1022))) (q (q (w 0x84055810d11ea 0x26dc01488d10a3a 0x19c448b820f0eca 0x4362e688f11a86) (w 0x27fc37288f10422 0x13742e886df0db6 0x12fc312801511f2 0x27fc0ed810c802b)) (q (w 0x24142cf85e90db6 0xe6c47a410d88aa 0x12fc00a85fa8223 0xe9c202401593d2) (w 0x17361b68d8c89bb 0xd7c5a587430f6d 0x1cc45068d728ba3 0x1a665a88cf08c6f)))) (q (q (q (w 0x23c200ac0151169 0x34540dc46a1964a 0xf0416746e58782 0x192c3ea42cf8dca) (w 0x236c16789148dcb 0x85a167c5610abe 0xdb418446ef8aae 0x5600a84be8613)) (q (w 0x280a0a7c14f11b5 0x1dcc3bf88f902f6 0x191432b89db11ea 0x263c2ee8a4f17de) (w 0x24ac4b282d30092 0x1f41b18765122e 0x236c2b58d530376 0xda42f384bf012e))) (q (q (w 0x284448a876f1222 0x24dc42e87d30602 0x26c47e8a7b10b2 0xe4418d43699276) (w 0x10aa38ec3630602 0x21b41f689bf01be 0xee41b183011256 0xda638e836881bf)) (q (w 0x1d0e48a898f1a31 0x115c43a88451209 0x23f403e88bd10ae 0xb4c35e47498136) (w 0x1cc468c8645094a 0x16d44b287430e92 0xd8c54488f9122e 0x26c47e856b0dd6))))) (q (q (q (q (w 0x25c6a9871d11b6 0x202447a87111276 0xda41808a11122a 0x255423b89168e3b) (w 0x24ec1b4871d01be 0x37e1808a11122a 0x284448a89e31a31 0x37c48681d311f2)) (q (w 0x1aaa06fc3630602 0xda63da861917aa 0xda230cc5051209 0x19c48b860f081a) (w 0x1d0e1e289ea8e3b 0x113e256844f0c31 0x113a0cfc19f1351 0x46e0f3811b0956))) (q (q (w 0x241442e86fb04a9 0x1764288852b099a 0x23a42d6819b087a 0x117c6a58cab093e) (w 0x46c2bb860f06d2 0xbdc1e6871113d6 0x15ac37488f111ea 0x19c48b89150746)) (q (w 0x28041b4c40d1ada 0xc144f1890d01be 0x67c04d88fd00fa 0x26a451f88db0fea) (w 0x4dc3e98884889f 0x191401580fb149e 0x1ca44ed89f3071a 0x4de18283af0492)))) (q (q (q (w 0x186621e85151149 0xa6c3a4cc310801 0x16a42828507017a 0x1dcc30c89050a56) (w 0x4dc47a82f70e22 0x237c16f87d108ae 0x19c1d18917089e 0x243406f88f1081a)) (q (w 0x15ac03e830513c6 0x236c0cf809b11fa 0x26a43fa8915147e 0x25540d589b2817b) (w 0x245405e88f90772 0x23e205ec9a90fea 0x346447c41378ee2 0xdf41ed8adc833f))) (q (q (w 0x280a0d5c2f7017e 0x1cbc3b789a311ee 0x2d4451a429b8772 0x346414d88f8889f) (w 0x113c48a829b9222 0x30c4105444f817a 0x23c1248a170d32 0xebc1df87291aa6)) (q (w 0x245c1b780df0606 0x1416227836d1512 0x18d410580431375 0x238c48a420b8d32) (w 0x8cc1bc87110a0f 0x23c46d83950416 0xbdc544836f012e 0x514405881b079a)))))))) (q (q (q (q (q (q (q (w 0x23e44c5850511ea 0xd4406f88f106da 0x259a105cd65089e 0x39c05385e50c4a) (w 0x29e37c82b9058e 0x241442a8af508dd 0x106409084d3095a 0x197c2388475014e)) (q (w 0xde4318810101fa 0x1c443988d1913ee 0x24543b9856b0ee2 0xf0c18983c511b6) (w 0x20e4412820b0722 0x24fc40d892d1172 0x5141e6880b101e 0x23c428288f505ee))) (q (q (w 0x23e44c5835101be 0x113c1b68a89122e 0xf1422e40a78bce 0x1dc428340e79222) (w 0x278c47c89111512 0x354a0a2c44f06da 0xebc1df82870492 0x1dd424185da8417)) (q (w 0x23e448880eb0896 0xbcc031805f0c02 0xdb44f18287053e 0x23fc144844f06de) (w 0x140c0784063898e 0x191c3b0845504e6 0x261c190825f0dc6 0x100402f805b00c6)))) (q (q (q (w 0xa9c590829f05e6 0xdbc06f82870512 0x2a2448b860f13c6 0x23fc105844f06da) (w 0x23e407384c7014e 0x17e4f1844f06da 0x278c02f867b0095 0x17e227836d11f2)) (q (w 0x29643f88d711489 0x17c3758915078a 0x131c227836d1512 0x245c479804a80bf) (w 0x113c1b688f91512 0xda452c89ac8097 0x354c04b831511b6 0x23e44c580df00fa))) (q (q (w 0x2434227836d1512 0x2b9c38e406380be 0x23e406f804b00c6 0x46a025c44f06da) (w 0xf3417b87110ee6 0x18c479891480c7 0x37c47888f50096 0x245c47c898b06a2)) (q (w 0x2434227836d1512 0x12e263805f0326 0x276c143805713e1 0x29e3948249142e) (w 0x12c0538d53077d 0x113c1b68a89122e 0x29e47789108097 0x12b437e825514e1))))) (q (q (q (q (w 0x14ac48286ab0df6 0x16b421e85d90a22 0x127c47486b90336 0x15dc38e872508de) (w 0x1c44031891108be 0x245422e856b079a 0xf143a188db11ea 0xe441e183af0626)) (q (w 0xd4406f88f10096 0x245c47c836f1316 0x2434227836d1512 0x12e263805f0326) (w 0x244465587270e39 0x23c41ba845d00c6 0x23e44c5835101be 0x113c1b68a89122e))) (q (q (w 0x131c02f8193121a 0x23e202fc9150096 0x113c1b6806393d6 0xdb409b891481cf) (w 0x117c65540eb889e 0xe3208dc9171222 0x3b42a4806504fa 0x6b425285d90bae)) (q (w 0x3b62d2872905ca 0x27c41a68a171095 0x244465580e701da 0xc0c1d7872901d6) (w 0x2a2448b805f11ea 0x17e025844f06da 0xf145448a590161 0x113c1b688f900be)))) (q (q (q (w 0xf1452c866b11d6 0xdb4544804b00be 0x15c4273404b889e 0x113202fc4bb0a5a) (w 0x13ac4f583c50fe2 0x245c393846911f2 0x12ec227836d1512 0x12c47e809b00be)) (q (w 0x2c449989ea8163 0x23e404d805f08da 0x12c47e844f06da 0x2d4404d83208163) (w 0xce2073c04b11fa 0x1c743218a2b0466 0xf3417b87250d2e 0x79a075c8f111ea))) (q (q (w 0x15f438e84e70956 0x32ac075846f1726 0x1ba4296845d1222 0x1c440a2890d0e86) (w 0x23d448a82f7079a 0x39c1c883af078a 0x12c47e809b0162 0xdb454488f9122e)) (q (w 0x23c422783511316 0x272c35a404b81be 0x157452e84188163 0x1fdc19e8829030a) (w 0x2c3f387e911b6 0x1c01088fd1b32 0x196415d8a89122e 0x23d206fc8f90742)))))) (q (q (q (q (q (w 0x2bb468c80df051a 0x2c3f388db0fee 0x8447e87b91b32 0x2a2448b8701000e) (w 0x2e47c83a10cb2 0xe6c2f384bf06ed 0x2c7206fc55f0e22 0x26043be823905fe)) (q (w 0x84c13a40e78f22 0x8dc17e8b3f038a 0x9fa075c1d50bc2 0x2012076c3b905b6) (w 0x51617b802d07aa 0x8f20e2c6e314f1 0x16a448b41e785d2 0x84e1e388da8417))) (q (q (w 0x372028c0510931 0x21dc5fd40dd88d6 0x226c3938b1515b2 0x15dc0c784550972) (w 0x27a431286ab0c1e 0x4e200ac015041e 0x86a0c7c087030e 0x243425f843d0186)) (q (w 0x196439c89148187 0x2a0c46f42498c8a 0x236c2b6819684ab 0xee41dd821713ba) (w 0xf7c45e881d0722 0x127c62c419785ee 0x1942d3804684bf 0x43430b86af0bae)))) (q (q (q (w 0x15c41dd896b007a 0xc84014842708be 0x26dc18f85fb1136 0x237c08a891513c6) (w 0x19612f844d16a2 0x43430685a30401 0x350c22f881f0d5e 0x19427084e30bf6)) (q (w 0x45448a8b51089a 0xd22032c25f11be 0xd7c180815b0542 0x4e40178908821b) (w 0x1c0c22a42018266 0x3142d5850884e7 0x169448b40c58e0e 0xa1e1e883b684fb))) (q (q (w 0x2f42146c56d0a19 0x14541d8429f8dba 0x33403a80768543 0x1de296853c80eb) (w 0x114428a868b0095 0x2ec2172c90d11a2 0x1eec47c42f38dc2 0x1ae383806a85fb)) (q (w 0x1cd219cc6630eed 0xc0c01c434d86ce 0x9ae291826a8073 0x22ea1b4c6eb09a9) (w 0xd7c48d4377936a 0x5e03380168763 0x1c4a1dbc357091d 0x1b7c17843bf8a2a))))) (q (q (q (q (w 0xa8637b82a085e3 0x36d21e3c6f912cd 0x5a452a43d18dda 0x2be37d80ae87ab) (w 0x14da225c6f7102d 0x1c64372444d946e 0x63e2b0818e88bb 0x290a143c395050d)) (q (w 0x7243af43958a3e 0x117e28b8c6a8393 0x4ea199c6f90665 0x294036413b857e) (w 0x2960aa815280db 0x1b020a9c6f70e09 0xe943ce41558dd6 0x11d637b84b288d3))) (q (q (w 0x2f0a241c871121d 0x1bec196448f8dda 0x126631288d4865b 0xb20c4c7190311) (w 0x1964094402d8732 0x7d638781f48253 0xd02044c5150111 0x1bb44ec43418dd2)) (q (w 0xa961cc82a48967 0x13c21aec35706b9 0x186c24e44d386ae 0x13561cd8690893b) (w 0x174a0e3c399038d 0x148c04044f18732 0x140e38089168103 0x245a282c6ff122d)))) (q (q (q (w 0x1c9c48b45078e4a 0x14de30789168a1b 0x245a1fbc3f7122d 0x1d4448b453d8eaa) (w 0x15de2bb89168b47 0x245a2d2c697122d 0x1d3c48b45a78d3e 0x16ae3a989168b53)) (q (w 0x245a1f6c3ed122d 0x185448b43e787ce 0x16c62d889168ba7 0x245a2d7c5af122d) (w 0xff448b43ff87fe 0xfbe1f7891687fb 0x245a1f8c3f1122d 0xfe448b43fb87f6))) (q (q (w 0x176e309891687f3 0x245a2d6c5ad122d 0x1d6448b45e18eba 0x179e3ad89168bcb) (w 0x16da307c757122d 0x1d042ac45b78e82 0x102e3a0840a8ab3 0x236a085c10b11b5)) (q (w 0x41c46d4105820a 0x5060a088da820f 0x236a09ec13d11b5 0x25c46d458d8b1a) (w 0x24e04988da812f 0x236a1ddc3bb11b5 0xeac46d43c18782 0x162e2c588da8757))))))) (q (q (q (q (q (w 0x236a0d0c1a111b5 0x50c46d41a5834a 0xd601a88da8287 0x236a0cac19511b5) (w 0x161446d45758aea 0x161e2c388da8b0b 0x236a1e1c3c311b5 0x52446d414b8296)) (q (w 0x5360a688da8293 0x4620a3c14711b5 0x47c08b4119823e 0xee08f803a822f) (w 0x27a01ec11f0079 0x47c0d9409f823e 0x164e08f85928367 0x6d22c8c11f0b21))) (q (q (w 0x47c1e441b5823e 0xf262e286bc823f 0x23a2309c5a70bc9 0x264c2f346158cca) (w 0x5cc44c46198c1e 0x17d410584548c37 0x28f2318c5db0c1e 0x18d6291802116be)) (q (w 0x121625c84851b15 0x191e2ab88970b01 0x13b232fc51d1515 0x1792276c0990b02) (w 0x9f430c468b87ee 0x1a5e2b889aa8d23 0x1a7e228851d08c1 0x14b404c858109cd)))) (q (q (q (w 0x1ad601a814e8d57 0x22620a6c0350299 0x1b0625c85270416 0x155c2b083c10e7d) (w 0xf042c6873e8dcb 0x8040c581c68b1b 0x12fc5b182f707be 0x354c67c88f10376)) (q (w 0xef408a80cf0a9a 0x1f41718399121a 0x216440c87d3126e 0x267c53d885310ba) (w 0x62e486811506da 0x23c40c589c111a1 0x23d451c89bd11be 0xeb43718709121a))) (q (q (w 0x297c66c86e50b1a 0x45439784710ce6 0x23f41de88a90326 0x198c058418b88de) (w 0x4540c5846b0c22 0x2a3c0b4840a8163 0x2514368899f085a 0xba41de886f06d6)) (q (w 0xdc40d084348317 0x7541248ba2875b 0x45448683bd05c6 0x11c608a88fd0ac2) (w 0x1636390857b1431 0xe641ef8aed0549 0x2dac47a881d0ff2 0xdb4184824903aa))))) (q (q (w 0xef4171843d11e2 0x21c48689bd11a2 0x147c2c684710116 0x45439784bf11fa) (w 0x2c605887211152 0x102a152c3bd19f1 0x10b40b4895f132a 0x62c1b586d101ca)) (w 0x237c01983bd05d2 0xef409840b18162 0xc421d87b28317 0x238c65b0ac6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,172075851595780),(3,5704785945),(4,12544348967910376710169),(5,31905183889311894824528530087262584857),(7,287233524912201884528908902405),(9,2629997322422980476767145902879110829503468712519396466700),(10,125908376428585),(11,35737886326809),(13,732891937394493123879929847825),(19,65288783417701809146454160),(22,777464730353653584870536093709),(25,1499176),(26,79724055724060),(27,171523084062913874105412274322123570733081),(28,117112149860396),(29,112159850864669),(30,112159648751645),(31,33852284353152725176008720),(37,1253420),(38,703177749821777115434740514833),(39,29015916919841163728584713),(40,99135754568064470843006993),(41,126940162754778232313184264),(47,986405426651365472),(49,16913006689),(50,4888588140412662560392964203135072),(51,1040449),(53,968378385838825619),(54,292180448849430019954954149907),(55,534854781291855228594036088977),(56,121506639339669),(57,1031441426817392684),(58,9224480040023068229783),(59,990909029164458080),(60,1139548158973935660),(64,51513589123186028841003061666380062745),(68,1032479775976023693817264381977),(70,100616656592982),(72,7859114700806605160595),(73,10000424988),(75,10268876828),(76,117108257234972),(78,14295408668),(79,954846693886672925),(82,846844681869239042722519851039),(83,1062946278814384224),(84,18611240702069575707419062087167696912),(87,93694961046367352297766943),(88,9335137985368415002726),(89,64679929691854860894576665),(94,132503500431404),(95,11585001168741595570202),(96,1026938926835900512),(97,564533302047461720842505076772),(98,7969961829223414095968),(99,309515537707340296901066301448),(104,103916398542876),(107,693273021577830163784080236563),(110,132506520821965),(111,37782658542155948097904681),(112,89464310932989713259479065),(113,106115154387097),(114,10805747849),(115,28683330100590361112347419116522316636333254246404),(117,562205626884212886227178048445708845260835),(118,869288197913411628),(122,9076770962400194248852),(127,1062952877965000748),(129,117651435364375),(130,102815008776220),(131,120407194820636),(132,1022571721747150181550805934121),(133,120406926319644),(134,1107991623957446839),(135,16979755066),(136,102262970490925),(138,16980516960),(139,981871590588432413),(140,981886983952621597),(141,8744324206070873194540),(143,9298023808194400591901),(146,8412688192240398573716),(148,20771297054831599083014455196343631901),(151,6896306493930186499712769287430157),(152,139104395894972),(155,12885926001),(157,279805582444976152427870076936),(158,103914654621724),(159,27750028008721291473634543965187792918),(160,121508719714332),(161,88520686411804),(162,28685136511315890893679644950787460444146681151492),(163,6936696432327499284508),(164,8117288053044910587932),(165,8117414157133414563868),(166,66497856775236931906011164),(167,8117414157133011845148),(169,124825428261896939844714518),(170,7708157486397265593743519800328212),(171,846786653761943454492775669791),(172,72846562344922716127887404),(173,1107991623957405862),(174,13134644785966536302633),(175,8892402601406200356961),(177,130869688240410236721250326),(179,66498779211523657947078752),(182,75566055071195379098968215),(184,122609909063777),(191,1026939476591968404),(192,314463369556517323109019361300),(196,21103685198273035725521273528028381229),(197,139104395894977),(199,85837312243827926678839308),(201,15302557813),(202,106113677910044),(203,8519089935515296747635390051442692),(204,1085473624947957913),(205,88521357598816),(206,106113677910112),(207,16107700349),(208,106113677860892),(209,88520954478620),(210,106113677795356),(211,102762974721744530773147677),(212,106113677393948),(213,3501383071578644302462813126386607739237449732),(214,88520954880096),(215,106113677860960),(216,106113677795424),(217,7084274890716094791709),(218,5940563244048148340765),(219,34155881038276063360483348),(220,139104395952316),(222,1135037413527871533),(223,1026939476591968409),(224,14295441448),(225,14056905430107817541668),(226,1130507972424163494),(227,52174673550995853722001449922404261904),(228,75566940528418967394771107),(230,32039854976019254292553746),(231,963858841145106578),(233,106115221569580),(239,15237474508084322050083),(241,20771236197687480270429526012243157012),(243,8892199941621522047072),(244,16980345019),(247,1080994217999425581),(248,990910679572824217),(250,20771581045707275138541529958896328754),(251,92919941062758),(253,96218610196582),(254,68916667410942801157464144),(256,386578382959300113187698798991781612724244),(257,100616522457190),(258,869295343665283174),(260,783718705347706983),(261,122609975935072),(262,819750800901554279),(264,57728051781671),(265,16980090908),(266,14295916706),(267,114852638899389978756218925),(268,860291444153532461),(277,128658230124755),(278,619041354936859388411511070823),(279,1058450378654703779),(285,240186664894139115863856619545),(286,7121289985950198472800),(287,71637525651179516816933008),(288,3501383071578177811993991674164262495066538013),(289,96218744381484),(290,102816082649132),(291,129204361715756),(292,1126003268251328557),(293,8892389092806341451820),(294,129205167022124),(297,8670839012738215592111),(298,106115489759272),(299,9224362946984592326752),(300,1108014715043799218),(301,1053944579064422445),(302,1053944578863022125),(303,1085480223360024672),(304,842270997994422316),(306,117110941909032),(307,20273079950280167150804101473730109462),(308,130853226438758),(309,1531274456545304581),(310,51509978307092269850572739081467461636),(313,1126017018187104358),(318,122610244370528),(319,846773498378551340),(320,72543740504136157959946336),(321,1062946280492335148),(322,139101174309027),(323,94905178138068790072827933),(324,1062952877964754988),(326,63144090313632827376165986556711247892),(327,108203214755541699262816303),(328,1022576255735541137062188507191),(330,38085295888491165583130640),(331,108203214755541699262930991),(332,7221280614359363798183568682098724),(333,131953744388140),(334,1026939476591673491),(335,1112510068736827545),(336,3800484190580992409622),(338,139101173252120),(339,100067035119783),(347,222852178838859613758902386692),(352,6287802011520527106848753769906180),(357,7220847335950187613460347645870084),(358,139102516682905),(359,1085473619578691669),(360,106114751782956),(361,132503030710316),(362,1603338098971418660),(363,309521885859327508242703425577),(365,106114751733804),(366,314474551087317579502536835094),(367,132503030800428),(368,106114751537196),(369,16980516908),(370,68913383867970886426034200),(373,309521885785527021148983107625),(375,8855234388183416438829),(376,7969961822626277384344),(377,1130528865292820628),(378,7121289990348714746001),(380,216057726263300),(381,1004424227301351521),(382,105565330546713),(388,132504104689817),(391,442408),(392,13134604257418516668452),(396,118210252169369),(398,106115154214956),(405,122608030015634),(406,8376867925635103585330129663213590),(408,11437260579666835849238),(409,31132127517084458569465881),(412,1139543212647858278),(414,1032479775680835256241600561188),(416,126035128835757664454909977),(418,855785096552431766),(421,573076383388147243197018627334410191708168),(422,869295344537821337),(430,71946574860351422699280907348383793156),(432,9076856545638199115939),(436,12544348970109601751060),(441,64382384290980105471459480),(443,1062954528037675052),(447,596758434229875671898508238944),(450,855787295844155546),(453,9076622335366153789543),(457,250083535267877555513474678809),(458,126034243374027727886950436),(459,12953510036),(468,8892199942722241691692),(469,106115557187612),(470,7121289985950198472732),(471,12685107244),(472,135252883759287),(474,93696104703966974746763283),(475,10920936392636995239961),(476,12953559084),(477,12953559068),(479,3984960646214058680342),(480,139101174472732),(481,12683935772),(482,16980090924),(483,108202919607636519910039593),(484,8892393615650173878368),(488,102762421305909871135793181),(489,12953542825),(490,7969853728537699410073),(491,309521885785477477703784570905),(492,693273020434064475570141577233),(494,1783460091014864912),(497,12617998484),(499,106115691405438),(502,106115691372670),(503,106115691307134),(504,106115691176062),(505,26296534919090384597655577),(506,124824727087445609443172371),(507,105015911309438),(508,105015911243902),(509,105015911112830),(510,105015642808446),(511,105015642677374),(513,117108324352147),(514,8744815141316982169778),(515,72846599040244785240850534),(516,120960709206169),(517,7047494005754975993983),(519,7084410014100092207265),(520,8892199941622730260576),(521,8707732500885433352236),(522,465527381835863706676182555875416408768528),(523,139103993077804),(546,1031443625975152818),(549,13208364209366475923497),(550,1139536614437593184),(551,12349284396),(555,1630311),(558,124825649640847370432765997),(559,309521886043731894736724926489),(563,869299194237812889),(564,309521885896220994192776994845),(568,128452095013250388629757981),(569,792301272401087145122480857120),(570,1022573535098963613294078386226),(571,16107167869),(572,139102919336032),(573,126941195970631135958433804),(574,131955422699664),(575,999917878290677856),(576,4868365159185595334671135062884397),(577,626470203545119583911759577133),(578,8744783632614144270549),(579,15302434957),(581,1085473070158176311),(583,2190757759251544686370865824809028),(587,12101951383609377824855),(588,732891635163083258418268676119),(590,567626881500474316040585500074816179724317),(591,132505178579040),(592,114912723607648),(594,132505178087520),(595,114912656490593),(601,37782658519637951370305561),(603,14757800630218742456338),(607,15301681193),(608,126944922307526112217727024),(609,137455464046739),(610,972891879459520607),(612,8449581680390569566304),(614,12544200349672429617172),(616,5679304972468208996912593476165640),(617,6024185169939201968253673016729625),(618,69787005367138436481974229327553994768),(620,1062975420973621459),(622,8744815142966383829170),(630,7969952814325564178460),(632,49848240565018580112596429178392518672),(634,16106922049),(635,1139527813981954144),(641,16577388670),(642,16577650814),(643,16846250110),(645,609131789255712101706524459154),(646,16846119038),(656,5071147160726861759037939098255456),(659,119311441764448),(661,119311441272928),(662,119311307055200),(664,119311374155873),(665,119311239938145),(667,16576921702),(668,1139548158973976672),(669,139101174472748),(670,131406606360702),(671,579414275993167908674080931884),(672,124826092304153396034289690),(677,135254897287346),(678,1085473625686335641),(679,959382731321753751),(680,75566940523918666772398258),(681,1080961228623568941),(684,1076488965479981159),(685,52174774963043871980353569658660691972),(695,135805726416998),(696,121510733455456),(697,1085473625619234912),(698,121510732496924),(699,132507191197798),(700,121510733455388),(701,139103053766684),(702,121510330736736),(703,139103053717600),(704,121510329843740),(705,139103053652064),(706,121509792972828),(707,139103052759068),(708,117110941868185),(709,139103053717532),(711,9298154428528259072097),(712,8154442781860312129565),(713,9298154428527721324573),(714,9298154428528259072029),(716,4605438757239141006398939833099897351342276646),(718,14295728156),(719,135255903748198),(720,135253219131494),(721,135805726613630),(722,132507192090750),(723,132507191599230),(724,138003676127358),(725,135804652871806),(726,122606217838688),(727,122610245099646),(728,122609976205438),(729,1004422578033639521),(730,100615985504321),(731,1004422578033639551),(732,132504104689847),(734,135255903486054),(735,122610379333728),(736,122610379268192),(737,122610378874976),(738,122610110832736),(739,122610110439520),(740,122609573568608),(741,121510599204960),(742,12953264275),(743,121510061940832),(744,1085473625686335584),(745,131403384602726),(746,999920078052130912),(747,999920077515260000),(748,999917878492004448),(749,131407411134566),(752,130856783429758),(753,3800475185030400983044),(754,1126035162746306686),(755,1126035161672564862),(756,130855172620390),(757,16980476091),(759,990910129817288800),(760,13134568226422339960868),(761,312062023249288536605319657058076001163300434451046408),(762,1108016363505762406),(763,94905362591999278646140963),(764,1080995317913337959),(769,309517654213071936775535353876),(774,16577650790),(775,1126035162746568830),(777,9224480054867012214910),(778,8892402629445894258732),(779,132507191599206),(780,75566940604991156847100007),(781,8191327264458147356831),(785,1022565072027804383796517068825),(789,72844901867707118069547104),(790,1067482318732836966),(792,75566940582435768872255584),(794,84627943571740694054903828),(795,1416267481563235001379422173137496449170726953),(799,552147554794081967287096983577),(800,8892330563602297790560),(803,8458312038600022753794833166737449),(808,732891939054749633958316810245),(815,84628017358724685071810568),(818,132507057872940),(820,3984960646214058680358),(821,139104127500332),(824,132507057823788),(826,1076465325107781728),(827,132507057627180),(829,139104127590444),(830,125908377247788),(831,1085473625417711660),(832,1135039063399366875),(833,8855504637150434525229),(834,9298240007368015970349),(835,9298226494919463764013),(837,9224480053217543512190),(839,14362271847),(840,619044377436087555242175815776),(842,7896035226495378194534),(843,986407079945338976),(844,11409866898),(845,972895729294188646),(846,732891939054749630109824786437),(847,99135754595085518851219464),(848,12953550902),(849,1108018015256494182),(850,130856313471078),(851,1080995318114664551),(853,959382179619274780),(858,66497856775233633371127836),(863,131957435752551),(864,968391027940376672),(866,12617996332616766644249),(867,1080995317913362535),(869,869298093988061344),(872,1139516820409360544),(876,20273120547284909224066116095167742002),(887,114856106896296230150176813),(894,819752450236145826),(897,1126018118638256230),(906,819742003801809045),(913,139102516633696),(917,1071974371340607590),(921,54500639992037059992199652914860638233),(932,58035486835507955630366878),(933,8892321554207039815776),(934,75564985015906321535549584),(947,1126035160867201187),(949,16845856894),(950,137455464013971),(957,216056316706820),(958,218255339962372),(959,3166831054731258442075770483596567635896172548),(960,220454363217924),(961,12685107228),(962,15384967388183855865861),(963,1531279404482338836),(964,224853215133712),(965,129659803073003585993244677),(966,968374535467466848),(967,3481897),(968,217706389553168),(970,2292179710789637544035305054830617),(971,3547417),(972,115153394331016221266690073),(973,13134590742770135441449),(975,124824800887934903998930969),(976,129660873038216801711955976),(977,215507366297616),(978,126033542186047456325828627),(979,93697912764113224678694962),(980,127242468005662085500534803),(981,3763523139640452431888),(982,93696436957031684169343001),(983,257522661737771761182796259363),(984,2535568626033715974150690267496468),(987,8892199942722308997216),(988,309516143387735213080484061192),(990,131403116503085),(993,37178638381229651450445846),(994,106115691331732),(995,3514649),(996,106114818842772),(998,3416349),(999,106114214813844),(1001,3547421),(1003,74356059205296692592320662),(1004,9932587052),(1005,127243944051482240049889330),(1006,1085473624411103334),(1007,609123930094064863661878567015),(1009,15237474527328661594194),(1012,3449129),(1013,4361195967373270410603539954032743),(1015,3547433),(1017,9224457524769951891552),(1019,3416365),(1021,106115624149036),(1022,3547437),(1023,132506990280785),(1024,3481929),(1025,267426182052032287033119842345),(1027,8892267498364174385248),(1030,3449143),(1033,3547447),(1034,69288544868722721246111340996063690793),(1036,3383611),(1037,3416379),(1039,72845898172065721652920416),(1040,1139548158973935712),(1041,3547451),(1045,3547457),(1046,216061149134924),(1048,117110606282780),(1051,3449161),(1052,3481959),(1053,3514697),(1056,217710416576588),(1060,31132238197548901095252000),(1063,381157128566432429790713034152267753922568),(1064,990909029164671124),(1067,3449173),(1069,3514709),(1071,3383639),(1073,999920078052008032),(1074,1130522268021588116),(1076,138554573095021),(1077,8892330561406831796320),(1081,1112493574183149722),(1083,137453047832678),(1084,102767143798497379040796754),(1086,3416421),(1087,3449189),(1088,703177749821822151431014260755),(1091,3383655),(1093,9076798001593970114583),(1096,14160674900),(1097,1067470223769706644),(1098,1085498365838499884),(1099,1032479775533247787902085439517),(1100,999917878962176150),(1101,132506520862933),(1105,309516143387856812470385877033),(1107,7969952812676766965910),(1109,1130524467246309524),(1110,75565759779157417605283991),(1111,11437553315291949621286),(1112,89464237146013418689732616),(1113,1085498366040023198),(1114,1876180),(1116,3416445),(1122,732891937394538162075562434568),(1123,9076798001594171441248),(1124,8892402629993502482528),(1127,105563317854232),(1129,6288019905892365892370851103375364),(1131,8892330561403274535008),(1132,139104396026076),(1134,103366375186580),(1136,11437427216151650689062),(1138,2576083923406989910909086607769608),(1139,106114550341728),(1140,8892402629995650072620),(1142,7121289990348714713225),(1149,117110606332053),(1152,135255903879270),(1153,869299194304995424),(1156,32039338390617948640468996),(1157,72543740504138906739015776),(1164,14227611673),(1166,959370087072415897),(1167,1139548160517578848),(1168,2353017036080758072280441434980397),(1169,139105000063169),(1170,6287906010875538095277028935933956),(1171,3911115109376611991556),(1172,864796144299327633),(1174,3416405),(1175,97020577083078641820778516),(1176,7969961828124573556832),(1177,139103926198485),(1179,3481957),(1180,47189459978138878384724701075998933008),(1181,12282175636),(1183,3383607),(1184,139103926198368),(1185,594278322357497915184063316064),(1187,287235338559208272290812108841),(1189,828759099802132625),(1190,1085498363892342880),(1192,14295687321),(1193,75564985015906321535680656),(1194,1085473623336812588),(1195,1139548160517644384),(1196,1058443780712374435),(1197,484581366492113012503252053119102867447829),(1198,1139516821348753504),(1200,990910679572750483),(1201,2048741264342465486450317267771414),(1204,1126035161471426738),(1205,990910129816895584),(1206,14295728275),(1207,37783470239436384728530962),(1208,14161477780),(1209,117110606332051),(1211,14295695507),(1212,37782732347130147831619609),(1213,7121298997547969486944),(1214,15772459052),(1217,12617973923),(1219,12617801876),(1221,12416393256),(1222,2535558722512516134796365530431500),(1224,72844274606351017906864224),(1226,16980074680),(1227,95668317397088),(1228,20771662175345689523848798709425340436),(1230,1108016364579504230),(1231,1139516820946305172),(1232,7121298997547969658976),(1234,1004424227301081185),(1239,106114751733918),(1240,869295345141883030),(1243,14295769241),(1244,106115691405456),(1247,106114751643692),(1248,30528955996455893962301465),(1249,106115154042977),(1250,1466530),(1251,102762974726248130400198675),(1252,117109935120537),(1255,139100570402860),(1256,139104999809221),(1257,132504104607788),(1258,999920074293510225),(1259,139099160870956),(1261,1062952328209129516),(1262,11585127268431583174698),(1263,131403116462125),(1265,16175112236),(1267,139101174431897),(1269,16912228417),(1270,995398883688562843),(1271,869291496448401544),(1274,139102986403884),(1275,94905178138069340432818202),(1276,11437553315291949621270),(1277,2535603290470436162648534027829268),(1278,94905362591999278646181930),(1279,16577388646),(1282,131403519107230),(1283,132504104607902),(1284,128654337433645),(1285,132503030800542),(1287,693273020434064477219677478917),(1289,596743925312056704695343874092),(1291,9224227824150619906092),(1292,139104999932097),(1295,12953542840),(1296,869299193029795985),(1297,139104396026049),(1298,6288279868767143998676470635765785),(1299,732891636823294734149783724068),(1300,116012168552597),(1301,93695551328666912121307177),(1302,106114214690860),(1303,119859250946199),(1305,93696104717478324525719593),(1307,16980599013),(1308,1085497266528592041),(1309,84628386424211099286216729),(1312,7932955736791659724953),(1315,6715416575933127229484),(1317,12544240887016877957140),(1318,623979815212880191309462315053),(1319,1603340847884836949),(1320,8707709982337003806764),(1321,279801047644788860929366499348),(1323,1139527812169596972),(1324,16980598910),(1325,15369609357),(1328,27203635112165480195047428),(1329,39553092423020734163631133072921799368444704194589),(1330,66499000707586370342944864),(1331,1612345298226176038),(1332,93694961032856553415655449),(1333,72844901930780604878290988),(1334,12953264156),(1335,16624427273292065200537604),(1337,102766479756245870720524308),(1338,32644834507279763577151508),(1339,309517654655852345188011106340),(1341,12544475102785877844053),(1342,72844901930778954537574496),(1343,2353026940205645760928668862193700),(1344,137455463973010),(1345,106115489931412),(1347,132504439734374),(1348,1572991),(1350,1108016361962283110),(1353,12886147157),(1354,14228652184),(1358,106115691372688),(1360,2535603290470436162649633740783636),(1362,812160000843639428360077385736),(1365,8154447273364238590130),(1370,1126035160867070115),(1371,1085498366912733360),(1374,8191327264457341984921),(1376,7932955736791659724959),(1380,99135643847065982806073352),(1383,13208364209366676987945),(1386,767561209928672056132652630020),(1387,124825391183743613369991209),(1388,137455463973027),(1393,10872856604),(1395,16845865108),(1398,742796666782169733297973993489),(1399,591770401612141241859758727209),(1411,102762974748764479068282905),(1412,19608019702233996458672799008914849812),(1413,963857191877664917),(1416,881448370804924729788666847273),(1417,30528955996456443718115353),(1419,2353026940507877405001654595010628),(1427,16980123831),(1428,107598678099292685909925924),(1435,864794493823680660),(1439,107598678076773038303813667),(1440,693273020434064475570141560849),(1446,106115556016156),(1448,179),(1449,12953395261),(1450,9076798001593969074199),(1451,3726688208735562776580),(1457,107598678072269438676475945),(1459,115154464377298079441371204),(1461,8539359964206697218887910651764804),(1462,703177749821822150881258446868),(1466,232759024658453856363122933785),(1468,20771662155537440301522509057554415676),(1469,881516070650809633275095195689),(1470,107599010100150317097525289),(1474,2190755283370137787889277928316969),(1475,287236245069096510587331256361),(1476,26295833830209098598187012),(1480,1107986124788408470),(1483,8412706208291128754380),(1494,1507476),(1496,1026939476592181396),(1497,10920981434130827083801),(1499,33249297426088229970690070),(1501,1126035161202991282),(1502,139101174382761),(1503,107599010140684363212816420),(1504,31133566511759140512743460),(1508,2393611563733162676467502080901140),(1509,19607897928538539447156311339269521416),(1511,7121289990348245041297),(1517,1022571721747150195846537592854),(1518,107598678076773038304280653),(1521,609131789255712101706524459157),(1522,272378244514564324466885058585),(1525,14295695513),(1529,14646867932857311076356),(1530,1769961385082691605),(1535,7932955736791659724966),(1536,849258302821425410887442022422),(1537,2109625644049131916409294293352470),(1538,2393581855891970798998655636652054),(1539,31435871731103500308103193),(1542,11745296521),(1543,84630747620963331917119496),(1544,114856106887287382635020348),(1546,1032479775680781205898776838204),(1551,14228693133),(1552,12617851033),(1553,132504104542374),(1559,777463219196379063835288641562),(1561,1139543212782469324),(1562,139104396091610),(1563,139104127590618),(1567,65288783417701809146478736),(1572,11437553315291882373142),(1575,14295515285),(1576,990910679573217442),(1577,124825760334823710412955670),(1581,2535568623313485306077280851157012),(1582,990909029164441747),(1592,941353489002733713),(1593,1076461477823897769),(1596,101166412513432),(1598,3911164656671443402770),(1599,20273079950280167372304656790570065970),(1604,12544240887016877957145),(1605,64986884076261718724296848),(1609,463918594066292761),(1612,1026939476592181401),(1615,16175161573),(1616,968378385838825634),(1621,132507057733676),(1626,25993897577256564964868112),(1630,2535603289261842402443279603302445),(1634,990909029164744852),(1637,62870636630567371377090700),(1640,132507124736176),(1644,139104999809212),(1648,6789194545579406065808),(1649,137453383598263),(1650,4990022472863264961743147561582738),(1652,121504357056540),(1654,881448370989410184924271812644),(1660,12616794136),(1665,1053968221517553861),(1672,16107151457),(1676,16107151425),(1691,132507124990097),(1692,201762665545732),(1693,139103926198300),(1697,132507057823962),(1698,106114550341785),(1700,1085498367785255088),(1705,10872889493),(1709,16912474209),(1710,13134644787066249257001),(1713,15348159492070803275784),(1714,1540244),(1718,105565330546729),(1719,105565331456057),(1721,93696436957031684236566569),(1722,999917878961709203),(1723,8191327264457341788313),(1733,8412706208291262996684),(1734,12349284499),(1735,14295572633),(1740,89464237186550213382578184),(1741,1126004373065261226),(1744,83567246254121),(1745,12482699315),(1747,107598678076772488548032553),(1748,11275149415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e00f82bd0f41 0x16f2058c18b0161 0x5b215eca0913be 0x128c35c416d82ea) (w 0x150c61945638ce6 0x11c2b18a191246 0x183c1f883ef140e 0x14dc52c85770bca)) (q (w 0x136c3e240b18162 0x24522b1c305156a 0x16c422a41118222 0x281c1f885e10b3e) (w 0x11ba2c6c5770a6e 0x163a308c50d0a0e 0x150c2e082070ac6 0x18442f2860f07de))) (q (q (w 0x15dc2c68ab70d76 0x20c22b1c0b10a6e 0x16362c9858f0776 0x243446f84b311a1) (w 0xdb4331c9150cb7 0x23f42ca83bb086a 0x16342e784550e06 0xc14237859f0cc2)) (q (w 0x124435b85570162 0x173c218458d8d76 0x163e2ca858f0776 0x1aec21884a70b9d) (w 0x11bc13986a28ce7 0x164c2e784330626 0xab42c786730776 0x2c42c682070086)))) (q (q (q (w 0x10c253458d8d76 0x151435d8ab5040e 0x1424480458f8b1a 0x26e4156840b02e6) (w 0x10cc18986e68a13 0x12942e585090862 0x150c2a2858f0b9e 0xc4e35d85630b1a)) (q (w 0x2414468870b08bd 0x14740c04509922a 0x60647a890511a2 0xa9c4a982ed1299) (w 0x27fc36d86df0ade 0xe3402089ec854f 0x17621c6c3a712a6 0x108c2b1c4a50a5e))) (q (q (w 0x15242b88aab0e9a 0xc0c23785430a8e 0x12241d384110612 0x15be1b6852e8823) (w 0x85c1ef82f70f31 0x23d4482811111a2 0x11bc3308915121a 0x155c08a857511e2)) (q (w 0x145c468458d8912 0x1994237458f920a 0x163624485750b1a 0x245447a839d0a11) (w 0x4542c686450ce7 0x16361b6835f06a2 0x12942db856f0bb1 0x101411f88e707ca))))) (q (q (q (q (w 0xc0c208846d04a6 0x8fe47e858d074e 0x2a82129c0970645 0x245448281110e16) (w 0x94c191858f00fa 0x155c08a81a90cfe 0x8fc2b988fd0c8a 0x104645a81bc880b)) (q (w 0x21dc381872b0429 0xc0447a871105ae 0xd5c47c88f10ae6 0x237c46883a506b2) (w 0x4542c08915121a 0x18ec33083510aae 0x174210ac6650c72 0x23e4478856f8776))) (q (q (w 0x163646f835906ae 0x11bc10a859511a2 0x179a10ac489022a 0x1aea2c7c50307da) (w 0xfa420e84a50ab2 0x1c1c37343e9953a 0x15cc180858f0ce6 0xd641ab88f911e2)) (q (w 0x15d446888df11fa 0x150c2a385450ae2 0xd443228115042a 0x5042a48594842b) (w 0x5062ec81790a5a 0x1c2c48682d70409 0x5042a185ad1a86 0x274c17686b30176)))) (q (q (q (w 0x12242ab897b14fa 0xe440d78115122a 0xb5c34d41418a9a 0x32ac6a185b7121a) (w 0xe442ab85430b7e 0xfb438583eb0a9a 0x81608a89150282 0x15d4041800106b5)) (q (w 0x343388d430bee 0x21fc5bd84cb121a 0x22dc45e881910ae 0x1bac256873113f6) (w 0x14b429588fd120a 0x23d410285d90a22 0x2a741f0870b094a 0xe440a083cb07da))) (q (q (w 0x19142ab88f10a9a 0x45448a80cf06a2 0x21e2000c1af081a 0x14442958905095a) (w 0x3608a89150dd6 0xab462481e50d49 0x28402380cd07de 0x10cc61f802707aa)) (q (w 0x176435786b3094a 0x22f449f8857001a 0x23f43758731116e 0x19142ab8571037a) (w 0x44419281af11be 0xc2447a87110096 0x153a006c115122a 0x1acc5d8843307aa)))))) (q (q (q (q (q (w 0x14b404d85d9114e 0x4540068d430b2a 0x3619281af0912 0x332013c3bb04a5) (w 0x17340ba80838182 0x16fc6a18595114e 0xc94013800d0a86 0xd4424481af0002)) (q (w 0x646f8115042a 0x24742f283f7023d 0x11bc2ca863b0c72 0x12c54485030912) (w 0xe2c00240c18602 0x151c2a287f315b2 0xb5c31841418a06 0x23d407987110686))) (q (q (w 0x179430783f70b7e 0x18e448681a3012e 0x11bc6a180c10c76 0x140c02583a10282) (w 0x447c8a891ade 0x155c08a891511be 0x610a83510912 0x3060d7817914f9)) (q (w 0x3020bcc3e90a99 0x21dc0bc8a7d0176 0x11b42a385490282 0x122408a80270b2a) (w 0x5e610780328183 0x140c30742058002 0x94e2d385e0842b 0xfb421989a10b86)))) (q (q (q (w 0x8c425280248687 0x184430740258d76 0x2a242d6853706b7 0x424482e91416) (w 0x18443f9846e8717 0x11542a2889887ab 0x24400243e188de 0x167c36f8025116a)) (q (w 0x11c0b9816f07c2 0x173c25285cb0866 0xf5435d8a890b82 0xd4411481f703f6) (w 0x122400086610716 0xe2e473867e8123 0xd4411481fb1512 0x454244868705be))) (q (q (w 0x12241ea80010122 0x17040bb88b28123 0xb7e29b860f0bca 0xf8635d82e91511) (w 0x11c22a81fb0bd1 0x23c07980b50172 0xbf4467800506a2 0x25dc2ca40b584d2)) (q (w 0x2d421a80050776 0x173c25285cb04d2 0x45416f83e10d66 0x410283510912) (w 0x246048863b08da 0x2d60cd85cf1165 0x1a620cdc2fd11a1 0x3cc07b808f044a))))) (q (q (q (q (w 0x23e1a885d902ea 0x3a40e5807b0009 0x25c077407b844a 0x5bc36f86dd00f6) (w 0x16542f0860f02e6 0x23c2df852d1512 0x122408a86bb1416 0x18f431d846d06a2)) (q (w 0x25a03dc001016a 0xc1418f89c90b2a 0x24541728904811f 0x144bb8d7511fa) (w 0x12442e085cb011e 0x2441a8811500f6 0x33c244800108da 0x6fc2ca407b8cc2))) (q (q (w 0x1aec2e5808f8776 0x45403d82e903ce 0x198423683510912 0xfbc023407b8002) (w 0x14b42ca409187e2 0x4540f383bb011e 0xba41a88024816b 0x81403d80e98336)) (q (w 0xeec21a407b8002 0x15c4237416f8352 0x1414473856282e7 0x178430783ef0122) (w 0x6fe174802482eb 0x3a610280e90001 0x15c445a86870095 0x454244807b08de)))) (q (q (q (w 0xe2c0cd407b81d2 0x1a1a074c3510096 0x11bc2b880e9116a 0x18e411482af040a) (w 0x1ac400081150912 0x22d2000c07b06a2 0xee43db407b97d6 0x3a615885a71512)) (q (w 0x7ee23785711529 0x18e424480e90716 0xee42e840bd817a 0x2a240a08a9281d3) (w 0xcc107857111fa 0xfa41578bfe8283 0x174406085590a12 0xcc10781410686))) (q (q (w 0x1ac4322830110ee 0x23f42a285470a86 0x11bc2ba83a50ae2 0x245405e84890c72) (w 0x9ac0a24141822a 0x1f4c45b881907be 0x1cc445e88571186 0xe9438880870dd6)) (q (w 0x5163228115122a 0xf2c19a84571115 0x15dc28289a10df2 0x117c48281450b4e) (w 0x22dc49f82f70d62 0x15cc47a87110e62 0x45448a86eb074a 0x1ec46841458c8a))))))) (q (q (q (q (q (q (w 0x1a1c0008557028a 0x15142a18115017a 0x11bc2b888fd0aea 0x50447884890c72) (w 0x50403d8a928283 0x1a1c237857111fa 0x18e408a8489017a 0x24b445c8154817b)) (q (w 0x18e424481fa8283 0x10e438681cc828b 0x22e460a821b0e62 0x182c44788890fde) (w 0x24145db8451015a 0x176431285110a56 0x15dc37c899703ca 0x150c2ba83a50b4e))) (q (q (w 0x23e447882bb0a6a 0x262c237804b1512 0x19142ab88fd0dd6 0x18e434480010912) (w 0x2f40a283630d5e 0x122408a8173122a 0x45448a41458c72 0x23d417b8bca82ab)) (q (w 0x179c28783e70142 0x115c29780210a0a 0x239c2ec81e50df2 0x7ee46880870b4e) (w 0x180c40587e71449 0x10c41c883b90282 0x35cc0a0880a840b 0x109c1c288f5073a)))) (q (q (q (w 0xa2c15882ab040a 0x19142ab81fb0ab2 0x1abc35886390002 0x15242a3854302aa) (w 0x237c1af88f10a8a 0xdb4468808706d6 0x15d447e80bd028a 0x23d41ce863683f7)) (q (w 0x169c155870b070a 0x1764213842311ce 0x19142ab81fb0a22 0x55437586af0002) (w 0x23c42ba85490a86 0xdac47e88df06be 0x1a620fdc0bd028a 0x2b6426182bd040e))) (q (q (w 0x11845aa80d8840b 0xd0421e87c1106a 0x81433884bf121a 0x176430685110042) (w 0x15dc30b8807047e 0x234446f808703f6 0x150c2a385450aea 0x1abc31c80010aae)) (q (w 0x5141b6836b06be 0x11bc47e8155017a 0x18e40b986390912 0x12240b940bd8912) (w 0x21dc26d831e828b 0x51431d835f0602 0x816351814483f7 0x12112c6fd0625))))) (q (q (q (q (w 0x16f422a84b9156a 0x51431d80bd040a 0x23c40c088de840b 0x2ec464c807d071a) (w 0xc7a0c0c6dd0dbe 0x137c35d8321084a 0x198405e81810b96 0x7ec0a2863d0c76)) (q (w 0x60629b860d0dbe 0x1f7400241fb840a 0x60437341fb83f6 0x18ec0fd8307097a) (w 0xc1c04a87c9028a 0x1ec012414583f6 0x173c236867f0d0e 0xba40b786bb0b2a))) (q (q (w 0x2f4244811506d6 0x10442ca4181828a 0x1acc2e7816f0cfe 0x7ee0a28489022a) (w 0x32f2102c1451169 0x237c4868111097e 0x144448a82298e16 0x1edc04881770bb2)) (q (w 0x8140de85950776 0x201c4e982ed140e 0x4542b981fb0d76 0x23f405e84890aae) (w 0x8a20fdc181028a 0x16f42888225045e 0x155c202860d1262 0x10843598a07017a)))) (q (q (q (w 0x165448a86870c76 0xd7c2128489037a 0x23f40c089d303f6 0x1792102c115028a) (w 0x1a1c31d82050a6e 0x122408a89d30842 0x198a102c1fb017a 0x45410286bb0922)) (q (w 0x51447e80bd0aae 0x8160fd836d0302 0x151c2a28ab50449 0x8fc30685bd08de) (w 0xd7c102866107aa 0x51405e848903f6 0x846b141458302 0x237c4868341087a))) (q (q (w 0x23420c0c91511a2 0xf4c46f41fb8a46 0x15d465589790222 0x13342e8808711e2) (w 0x220c5bc885b0722 0x24343858a4f087a 0x155c08a891511a2 0x8160fd81450c8a)) (q (w 0x514102861d1219 0x6fe1b581be840b 0x51431280bd11be 0x1c1c147834a844b) (w 0x2d044788cb506be 0x22f404080d90c6a 0x1f043f386d30962 0x142422f880b1112)))))) (q (q (q (q (q (w 0x21c0a089fb0e62 0x1c2c2ba8021074a 0x350c46888df0dd6 0x19c411281bf122a) (w 0x155c08a81fb040a 0x1bc405e80010c8a 0xe9417540d9828a 0x350c4868cab0bba)) (q (w 0x31f20dfc9150e16 0x17dc0fa85ed0146 0x24fc40c887f066a 0x22dc45e83df05ee) (w 0xe941d3873111ea 0x177430e862f11e2 0xcc65582650dd2 0x350c468890d08de))) (q (q (w 0x16040df81550e16 0x45406c88fd0ae2 0x424486450aae 0x6f206cc1450de2) (w 0x5ca03dc11500f6 0x1ec2ca80b50cc2 0x122408a82e902de 0x6fa03dc95506da)) (q (w 0x237c0a28557022a 0x3641b6807b004e 0x30400688f0816b 0x2d42a185450ae2) (w 0x3641b6807b004e 0x170c12988e6801b 0x2440078924816b 0x10cc46882f70796)))) (q (q (q (w 0xba403d88f1127e 0x237c01988b706d6 0x177430e82d70e62 0x432285570dd2) (w 0x45448a8711028a 0x1a1c2b888b480f7 0x30623681150912 0x5d206cc04b1525)) (q (w 0x168c06080d912aa 0x15c447e85470a86 0x150c05e85e10c1e 0x3454440bd8a8e) (w 0x2d205ec0bd0183 0x165403d8265083e 0xba42b9816f11ea 0x122408a88df06d6))) (q (q (w 0x2f46a1890d1956 0xf9c26e407b8182 0xbac03d40b58606 0x2d447a81110e22) (w 0x24542ab81450bba 0x12242378cab022a 0x30405e8d43121a 0x86c0ed863080f7)) (q (w 0x12fc0ea82bb0a6e 0x249a06cc3a105ae 0x7d419a80690876 0x27dc2f681d103b2) (w 0xc4437c82f7079a 0xb7c478861d0bba 0x406c88df0066 0x11bc31c863b0c5e))))) (q (q (q (q (w 0x206449f80c10912 0x21fc46187ef116e 0xe843888731117a 0x1ba4655807b11f2) (w 0x245405e8d43121a 0x23d43228557022a 0x366281868a80d3 0x1c43c18bb10b29)) (q (w 0xe3c1c385bf0b5a 0x1c636e83030bc2 0x35c2f6896f0e61 0x7ac3df887b116e) (w 0x147406bcc070c46 0x17644e4817b11a2 0x11442ee861d0dd2 0x23440c280d6828b))) (q (q (w 0x16040a285110a5a 0x177430e86e90aae 0x145424740d788a2 0x35c47e843d095a) (w 0x200c02388df094a 0xf2c1fd83f90b56 0x18742ee890500e2 0x19142ab85370a0a)) (q (w 0x243431e862f0002 0x1ec47c83a11a86 0xc0c08a89151956 0x30403480d911e2) (w 0x2f4237863b0c72 0x446cc40718912 0x1f9c07980f11316 0x1e0c04b8c15115a)))) (q (q (q (w 0x165421e8a930a2a 0x23e41d0855711fa 0x1e9a06bc905122a 0x225c53b86311016) (w 0xe8425f81d51006 0x1a4c03f8d38828b 0x2f9458481eb03da 0x3c28e80ab180e)) (q (w 0x18742ee88d1030a 0x51446f82df1392 0x35c2c086e70956 0x82c1e589050df6) (w 0x17942cb85c30b7e 0x36447880710c1e 0x1ec47c80690606 0x18f448686e90182))) (q (q (w 0x350c317863b0c72 0x245405e8cab08de 0x19142ab81150d52 0x231a000c0010912) (w 0x183a034c20b0a0a 0x1ee10580718a0a 0xc8205ec3df038d 0x30604e83030f06)) (q (w 0x20c206bc487029d 0x149c24241458606 0x6f606b84ec82ab 0x10ca0dfc245070d) (w 0x15dc2f241eb87da 0x10cc2e982ee83eb 0x10ca102c1f50bca 0x189c486422585da)))))))) (q (q (q (q (q (q (q (w 0x169432142299222 0x8fe10585e6845f 0xf6c1ee8bf31271 0x242438d8c2e84a7) (w 0x124c2384269924e 0xa2e2bb860e84d7 0x35da147c76b142d 0x7d2155c52b0b5a)) (q (w 0xaf629b80910c22 0xb7e1f685030bc9 0x34606881050711 0x6fa06bc0d71989) (w 0x3420dfc76b07f2 0xd1a068c76b07f6 0x1e0c19142e58f7a 0x49604d812485db))) (q (q (w 0x2420f7c1ef0b21 0x6c45e742ef85ce 0xc4e0d2804685fb 0xd0e1f685030219) (w 0x1aec66884a50579 0x414023434b8aee 0x14140b843858e9a 0x5c63b585e10bca)) (q (w 0x26fc02381a50861 0xeec18181bf01a2 0x2742c080d681a3 0x6fe18181be8717) (w 0xe1c2f386bf0a6d 0x1ae21c6c76b0bc2 0x1ae21eac4310b92 0x175a1edc5d70002)))) (q (q (q (w 0xfc450343e18a7a 0xeec0d0842f086a 0x14b40bf43e986da 0x281c17a417f8136) (w 0x51c2bd8a2e85eb 0xfae0d0814f01de 0x179a202c27d0b1d 0x244218441187ce)) (q (w 0x10961f385e48843 0x175a213c5ad137d 0xcac0a444398942 0x2640de4149890e) (w 0xd2a04cc5810a5a 0x174c4cb41bd85d2 0x163c10580c88657 0x26c41a381c5061a))) (q (q (w 0x140c0ce88e703f2 0x7161f6836501c6 0x7e63b583f90c25 0xc3615883fb008d) (w 0x3042052c5150149 0x14ac03d85d50e12 0x13c05289050416 0x29fc24585770832)) (q (w 0x23e437481a3019e 0xa8420385f4809f 0x284482845507ee 0x140c5c8878d068e) (w 0x23c418083630b6a 0x22f413a8293009e 0x24fc42f882b0ffa 0x17c443d888510fe))))) (q (q (q (q (w 0x12fc21e81db018e 0xe8432c80970186 0x237c68c82bb03aa 0x13e486804b11f2) (w 0xa742ea87830291 0x1604296809900ee 0x68c04b804f11fa 0x2663b580d8809f)) (q (w 0x29629b85070c61 0x161c061c2130e75 0x36648a80c794b2 0x1c468404f809e) (w 0x2741e18b368293 0xa4e0278a9311fa 0x1782145c5370515 0x167447e429d87fa))) (q (q (w 0x1e7a150c04f1526 0x1ee447887e50916 0x12fc010800b1162 0x23e415d890d03aa) (w 0xa843c1834b91ea 0x160404e896b120a 0x67c54988d111fa 0x31c48a8293009e)) (q (w 0x24ec6b7404f91be 0x234402780970527 0x13e47c804f06b2 0x237a150c93b1ad9) (w 0x19d42f3404f809e 0x2964105807b0baa 0x23a433b846e8787 0xb4c65583c887f3)))) (q (q (q (w 0xfe21e4c5ad04fa 0x1784286850707fe 0x225423743f9842a 0x169403d43fb8c2a) (w 0x218c0d944078a0e 0x14342b8816d0baa 0x149c435840708de 0x5b610586c10972)) (q (w 0x10f465e86cd091d 0x169c14e44718cb2 0xfdc172838e853b 0xb96281876b0132) (w 0xe3e256851508e1 0xfde486804b0ad6 0x10644788a270915 0x263403e812b0f1a))) (q (q (w 0x7541d1843d0f62 0x1dc448886590576 0x12c44b87e7104e 0x12fc1fb89050ad6) (w 0x23e402783a3121a 0x1454097412b91fa 0x10f437684ad036e 0x6de24885d8825f)) (q (w 0x1a2415886ad132e 0x82c295807b0bce 0x9ec09789050a0a 0x21fc3fe885b1142) (w 0x7543cd88851106 0x244425f812f8ca6 0xaec1cf8a59022a 0x23e4027804b122a)))))) (q (q (q (q (q (w 0x4ae095890d11fa 0x1dc448a8a59025d 0xaec47e890d0c52 0x4ac1a8844f073e) (w 0x241213dc8f9009e 0x15ac1a8844f071e 0x1a6a1fbc115122a 0x82c2958abd08ae)) (q (w 0x9ec48884bf07ee 0xd446b6844f073e 0x23e4027890d0256 0x23f400388d111fa) (w 0x15f40b9412b91f2 0xfde29b85f484f7 0x24fc43e88e116f9 0x75410d87e50fce))) (q (q (w 0x76c22a83f68437 0x29fc2bb848b0436 0x12c32c81d50dd2 0x47c08b82e48437) (w 0x140c46e80f5016e 0x26c18083630b6a 0x1024203827a816f 0xaec05b88f10436)) (q (w 0x12c25f891100be 0x13c48687710136 0x1cbc095852d11f2 0x2dc04d82a0816f) (w 0xcfc06640b78256 0x10640bd80f101f2 0x88c2d683cb0022 0x20ac3f7860f0bca)))) (q (q (q (w 0x17c423788850c72 0x1dc14f843713a2 0x15fc27b89570812 0x7541cf865314b2) (w 0x26c025891500be 0x13c48686290592 0x4ac05b852d11f2 0x3d608a891081e3)) (q (w 0x2dc078821b922a 0xd4c4a888f0816f 0x2de09588f9016e 0x3c618183af06e5) (w 0xea14fc6330d25 0x1ae414180a7093e 0xa7c56785770236 0xa1c1198789113a))) (q (q (w 0xb1c40d883906f2 0x202c40782b30572 0xbdc4828a6907e6 0x23d40b68711079a) (w 0x23441d180f11222 0x2434027812b0ee2 0x3c619288f9016e 0xcc436a821116f9)) (q (w 0x209c49f887d14d2 0x241420c80ab104a 0x29fc488816d0916 0x3c40ea82bb0cb2) (w 0x23440c283a30dd2 0x2dc486812b0ee2 0xbca078c04f11f2 0x4ac2f285e10792))))) (q (q (q (q (w 0xb4c05380468507 0x313c14183ff07fa 0x140c08d85770e56 0x2dc095891102da) (w 0x5642374283809e 0x143428385ad1956 0x24120acc5e50bc2 0x213c07042878896)) (q (w 0x1fbc14fc0210a3a 0x1a24143888f0f2e 0x23440c28b5102b2 0x24440b689050a06) (w 0xfec13e83f8850f 0xff41ff8047094a 0xa84344844a8543 0xf2c20c8825110e))) (q (q (w 0x24144688185050e 0x562143c91102da 0x118a0acc5030542 0x114434f80db0152) (w 0x1e5c41d80210a3a 0xae4163888f111a 0x1a2430f82870896 0x241414185dd02b2)) (q (w 0x2434478891102da 0x2dc46881850256 0xd2a054c04f11f2 0x2a446885770132) (w 0x5b448288f10746 0x2dc3b880f11222 0x266095804f11f2 0x23c404c861f0015)))) (q (q (q (w 0x234407880a903aa 0xe8c48680b70ee2 0x2dc6d0804f11f2 0xf1448a400b91f2) (w 0x14744b1409986e6 0x212412b89048153 0x15fc39188f507e6 0x61448a88f114b2)) (q (w 0x23445a880990576 0x4ac05b804f0016 0x295c48a409991f2 0x17941e5839281e3) (w 0x2e220acc503030a 0x2145768275046e 0x1f9c1e78a530fee 0x2ecc1c9851d0152))) (q (q (w 0xe7c15d81d5030a 0x243412b89050ca6 0x1c8c47a857f1b42 0x317406440a994b2) (w 0xac410589d1069e 0x18643418045055e 0x2a40ac86390d4e 0x140c5a8890d0d52)) (q (w 0x23d452c89570afe 0x234448a80f50e46 0x2c095809901e2 0x237c02788f9016e) (w 0xefc19486688017 0x2662d68400809f 0x1dac03d830d0bcd 0xa02054c20b0a0a))))))) (q (q (q (q (q (q (w 0x160c158840f1252 0x14ac1e1807b0bce 0x45452c85050416 0x16f41568400816f) (w 0x1cda064c5370bca 0xffc56040f18902 0x4ae0a488fc81eb 0x6b446b41498096)) (q (w 0x5b622b82aa82b3 0x2a1a0a4c14911f1 0x95e07980a1077e 0x1aea140cb670e61) (w 0x114436c42838aee 0xbdc38882830bba 0x171450582ed11ea 0xa1e37d85970b5a))) (q (q (w 0xa0430e87090515 0x12b432c86ed071e 0xd6a145c515087a 0x127c0fe85370aee) (w 0xa2c2ab85d70922 0x115428a8257050e 0x196437681a3012e 0x68e48284ad121a)) (q (w 0x15dc3518a0b1a91 0x18742d6827d0a6e 0x24141c7828b08aa 0x23c41b781a30ad6) (w 0x24341d081371222 0xcc48a88f90016 0x308209bc00b041e 0x68e371876b149a)))) (q (q (q (w 0x169c2bb816d0801 0x56403d85e70152 0x82c28287711222 0x68c277808d0a56) (w 0x2c47c891506de 0x234447e8149026e 0x23647c88fd000e 0x2d5a054c04b11a1)) (q (w 0xf442f680ad0116 0x21f419a8787034e 0x2094413893f125a 0x10f437d84ad0dda) (w 0x4b453a40ad8a2a 0x145421e84ad091e 0xc5c0e481ca825b 0x11c01180ef1aa6))) (q (q (w 0x174c2ed807504b6 0x83c01985ad0192 0x250407840ef8a6e 0x14dc077860f0bb6) (w 0x29640bd812d0bba 0x3641b7890d0ca6 0x241467c83b30e5e 0x8a410789110292)) (q (w 0x23e447e800711a2 0x3c604681150016 0x256a056c0ad0831 0x21f43c381a707a2) (w 0x10f425686ed125a 0xcac064412d8a2a 0x16b4107803301de 0x265c4a089d48193))))) (q (q (q (q (w 0x1a242e985db0d5a 0x4b444f80c90c1e 0x3c4056804f0a6e 0x24343298a590452) (w 0x3641cf836f0586 0x23d41e682f70e5e 0x5244828cf90766 0xcc47881151222)) (q (w 0x23f400388d1041e 0x13e005808d11f2 0x13c67c83b3016d 0x1c468820f0066) (w 0x2c04688f911fa 0x2c2968124809f 0x66c00b404f809e 0x2c107832511a2))) (q (q (w 0x83c187804f11f2 0xd5400b400b8016 0x11942cb81b6802f 0x22443088350d8a) (w 0x33c2978021087a 0x13e31489050a2e 0x1082044c3e701a1 0x244408d89d3014e)) (q (w 0x2ac2568267009e 0x2d340d4890d120a 0x237c1ab81930016 0x12442ab84b2809f) (w 0x332a046c5d90baa 0xa22056c0cf0b96 0x534049811d0d02 0x26fc01a80ad029e)))) (q (q (q (w 0x2d340d483f10122 0x24e354800b0112 0x1ccc2eb88370981 0x54423781e10b0a) (w 0x141c34485f90442 0xacc4df82d10a1a 0x24c21885e70bc2 0x6a401084d3011a)) (q (w 0x14142778357169a 0xbdc388804f0416 0x2c47e808911ea 0x245432786a90152) (w 0x23646f890d0c52 0x129405380010bad 0x24444e984310122 0x1c44027820b011a))) (q (q (w 0x245404488f505ee 0x2c5a681a911fa 0xd0c478404f8152 0x2c5a6804f011b) (w 0x2c0d48b4d0716 0x24e1ab8794809f 0xdc056c20b1209 0x124447a811107b6)) (q (w 0x11941e583e70aee 0xafc41d84311222 0x17c411188830566 0x10f44bc852309a6) (w 0x75400584bf0042 0xd5c48689150cb2 0x23f446f8a6d11a2 0x13c00581a90776)))))) (q (q (q (q (q (w 0xdc1dd808c806f 0x27406b40378016 0xdc027c5810776 0x104201bc00b0352) (w 0xf9c233408d8ed6 0x21fc21e85f0816f 0x1c4439880c9917a 0x6bc25f80b711ea)) (q (w 0x23440ea8659074a 0x15ac005890d0152 0x10c4213838c81a3 0xc0c0df88e714d6) (w 0x2dea06bc3b907ce 0x215c43f88fd03f6 0x33c2b58731117a 0x366388839d11fa))) (q (q (w 0x274c077c7ff0cb5 0x36432288690016 0x2c48680d711ea 0x23f406880cf0ad6) (w 0xdc46f8193122a 0x19641d287b081b3 0x34404380d903aa 0x64c48a88fd0ad6)) (q (w 0x34601b890d11be 0x82c36081670ba9 0x197c28e84d081b3 0x149c06c40f18156) (w 0x1cc42ab80f1120a 0x221443f8797117a 0x1ea208ec325019e 0x9040d5832f00fe)))) (q (q (q (w 0x1f9c40c8a33043e 0xcf445b88bd1016 0xbdc1ab86e90e62 0x1b4c3648711073a) (w 0x1f0432f41259212 0x1f448280a30f4a 0x157466285ef18fa 0x1b4c48481250aae)) (q (w 0x2ca421b843b0882 0xbdc1ab8bbf19da 0x1ba43148b3f0042 0xf6403f826c8147) (w 0x2ac37d865f0a3a 0x22dc49f802106ae 0x1ea03fc8c30f2e 0x15c423785070bb6))) (q (q (w 0x49629380d90afa 0x24fc19b81db0b41 0x1fc39880f10f7e 0x47405181d708aa) (w 0xd5c48686e90042 0xe7417b83b911be 0x14dc06b88f50e22 0x49448286fb0156)) (q (w 0x1fe00580cf064a 0x115c64980691209 0x2ac36089048147 0x28c03f40d78142) (w 0xf542f0407f91be 0x15dc08d80a70122 0x28c005891113a6 0xee446f807f0147))))) (q (q (q (q (w 0x193c051407f8016 0x2c48683b900fe 0x245446f80d1006e 0xee41a1407f8152) (w 0x2c03f88f10147 0x17c421b807680ff 0x19640ea887d0c8e 0x334105815880ef)) (q (w 0x10cc48883f10122 0x29e0d782b3057e 0x14b4283827b1155 0x24410240cd8136) (w 0x104041411b8a6e 0x20e0d7852d114e 0x33404181e50235 0x1dc3f380a7043a))) (q (q (w 0x173425f80f90022 0xc941b688a70136 0x6bc48688df03aa 0x1de468852d0016) (w 0x234403b858911e1 0x1fc48a80d10016 0x225c3e380f080ef 0x841ab87e70fda)) (q (w 0x24442bb85f48107 0x87c45881db057e 0x12fc22a80210106 0x14dc1ab890d03aa) (w 0x33c1928125120a 0xf9c6d18a68814f 0x1dac6cd40f98796 0x12f408b411b874e)))) (q (q (q (w 0x1b9c1c485ad04fa 0xe9c3b583030bce 0xbe44658778823b 0x24fc3f783370d3a) (w 0x79430f887b110a 0x29c37c8b871aba 0x2c206835701ae 0x29e48686e911be)) (q (w 0x80c096cc4f072d 0x2c1f6850302b6 0xafc010821c826f 0xbc3be41498fde) (w 0x8e4094827905fe 0x1de446688cb105a 0x15b40ef87fd0292 0xb5c43d88850aba))) (q (q (w 0x4dc2ee8d5d0c3e 0x56c47a81db0e22 0x23c428183ed0762 0x19641d28077014e) (w 0x237c48a807f03aa 0x1034486803701a2 0x176c2f2402f8016 0x71a01bc5370a0e)) (q (w 0xc2c3eb40778472 0x1fe05d834d0412 0x2342053c3bb085d 0x3464d7843306e2) (w 0x1ba094c3ed038a 0x1444468806f86e2 0x15ac1dd41378362 0x2414256843d0502))))))))) (q (q (q (q (q (q (q (q (w 0x8f4037852d11fa 0x243432c89af0dd2 0x2a41cd88d10362 0x4dc1f388f50e22) (w 0x82c2d681290122 0x2342037c00b005e 0x2c03780d1035e 0x2412037c5ad005e)) (q (w 0xee413241298a3a 0xbdc5ba88fd026f 0xbc1078905061e 0xf2c037820b0b2e) (w 0x52600583e711ea 0x5241a883b905f9 0x5260058091005e 0xdac0b7856d038d))) (q (q (w 0x22e41bc87310472 0x3e417b880b1036 0x1ba410780ad061e 0x1bc01785ad135e) (w 0x1c4404880490796 0x5241cd890d0cb2 0x2b600583e711ea 0x25c4273855709a9)) (q (w 0x7dc19d8c4f101a 0xbdc02485bd03b6 0x13ea0a6c20f061e 0x53424e845110c2) (w 0x83c18786fb0dd2 0x1f3c26b86e6829b 0x24340a68005060a 0x3f40b1414d8b2e)))) (q (q (q (w 0x219c0f687a302fa 0x1ebc27d8c030ef6 0x31fc228800f096a 0x24440de85dd0c3a) (w 0x1242cb86e9029a 0xc3c17b86fb0156 0x5bc1eb88fd041e 0x2c2d689af06a2)) (q (w 0x100c28e8711121a 0x5bc08c83d711fa 0x5240568351120a 0x14f42d488f50e22) (w 0xf2c1f380910b56 0x2c4d7827d121a 0x16b410580cb005e 0x1fec056c06f019e))) (q (q (w 0x23d20a4c00b005e 0xeec218414d87a6 0xbc2d689af0352 0x174c54641518016) (w 0x3945d841598a6e 0x76c36c82270956 0x177430e8c0708a2 0x10cc47385c702b2)) (q (w 0x1bec374851d06d6 0x23f4107830f05ee 0x1c44482815107ae 0x16b44d78149029a) (w 0x1bc05685970416 0x526486800b005e 0x12ac62881f319c1 0xd44067851d18fe))))) (q (q (q (q (w 0x23f40ac820f061e 0x23d438882f708be 0x24143fd83a70cb2 0x6c42e185c7061e) (w 0x10cc1c881a911ce 0x2b40a48351085a 0x82c48686e9041e 0xbc00585ad135e)) (q (w 0x7140f5406f80de 0x16b44d7806f06ca 0x27ba037c02f0016 0x2441f889af0046) (w 0x8e468800b005e 0x13340ec80d30f15 0x1e8c09184430ef6 0x8e411a8939038e))) (q (q (w 0xde41bd8b6d046e 0x230440c83f50fa6 0x1cc442b88b71186 0x1ba4043856b09aa) (w 0x2b632c82f70e22 0x23f403484570249 0xe440b783b9015a 0xcc187836b05fa)) (q (w 0x33c02488f5041e 0x34e07d814a815b 0x13541bc856d00ed 0x1c44405880d1036) (w 0x48e02e822680ef 0x48c2eb41498bb2 0x177430e8bdc8247 0x18bc40c81c7014a)))) (q (q (q (w 0x1cc40b9887f116e 0x48c2ab857d09aa 0x23f403b833b03b6 0x5bc1dc865907ae) (w 0x1bec1b582fd0722 0x8c05689050156 0x1240d8871105ee 0xfc404888f5135e)) (q (w 0xc3c37483cb07ce 0x83c486800b00de 0x242c4984023805e 0x10cc1748a210a56) (w 0xa02056c371035e 0x11bc23f8511087a 0x14dc01b85e70a1a 0x1cc445b82910bba))) (q (q (w 0x1bec37484ad0ad6 0x1a5c04741238e22 0x14b404d847f0baa 0x2dc47a812311fa) (w 0x196405689050776 0x10cc068839105b6 0x23441b881af085e 0x2434005806f061e)) (q (w 0x23e011802f041e 0x2b6005836b005d 0x8c00581a9014d 0x67450240a7815a) (w 0x266205bc42f085a 0x21c2b58523087a 0x15f406c40d18dd2 0x34447e40d98a4e)))))) (q (q (q (q (q (w 0xe743fd865901b2 0x143428388f508de 0x14142f387090ed6 0x2434005806f0066) (w 0x33c011802f041e 0xda06cc0a7011e 0x1cc423788b718a6 0x12a42eb85570ae2)) (q (w 0x313a091c5e10d12 0x13ac2d0815183ee 0x14dc23e85e70dc2 0x11ac2be86c70bae) (w 0xba417389110246 0x23d438883910866 0x48e2f080b7074e 0x6744738a0518e5))) (q (q (w 0x1ba422a851d0246 0xc3c48280ab0bc2 0x2c3fd8659041e 0x1c441eb88fd121a) (w 0x24143fd83a711ea 0x2b405380b701b2 0x1bc01185e1011e 0x8e017800b121a)) (q (w 0x2452017c505047d 0xdb400540238046 0x11e4335892280df 0x18fc482408f94b2) (w 0x18e429b807b0c1e 0x23c44a082f7170e 0x23f446f81931222 0x234404789231432)))) (q (q (q (w 0x45448688f500de 0x20841f383cb06a2 0x8c52c800b0836 0x45c00189de814f) (w 0x36631c8682815b 0x23e011808f0015 0xacc46f81d50f29 0x170c47e84311222)) (q (w 0x248c50c88210c8a 0xd4408a890d077a 0x2964053806f11a2 0x1be04780230016) (w 0x248c06cccd901b1 0x23c03785e1077a 0x45452c800b014e 0x36439c406f8046))) (q (q (w 0x2c1af806e811f 0x1cea037c00b06d6 0x10bc05b85e10b86 0x3dc46840a794b2) (w 0x1d42cb85bf16ea 0x28645c385370c1e 0x1d652c807b0dda 0x1d41ab812f11a1)) (q (w 0x24141cc84bf05ee 0x23d446f891111e2 0xfb41f383cb121a 0x161c41088fd07e2) (w 0x1ec02d82b31432 0x6c421a82e1011e 0x45403780a70122 0xef4005802314b2))))) (q (q (q (q (w 0x29a02dc0230016 0x16c1de82fd0122 0x2e005802300de 0x14dc373402380c6) (w 0x18e25c899c80b7 0x2a037c53703e9 0x244203ac8f90eea 0x30c39c857b186a)) (q (w 0x8c03a821314b2 0x1ce40f7873a814f 0xbec30740b799b2 0x922061c57700de) (w 0x212453f88f50766 0x209a06cc1d50576 0x3de1e58419072a 0x296447880d900de))) (q (q (w 0x36637681d50576 0xf2c03e892f0831 0x6344d285e71276 0x2c2b0890d0dda) (w 0x1cac00241178a06 0x298c44241238aee 0x30d429a81231b4e 0x7a439b88f50c8a)) (q (w 0x241428984ad022e 0x6340ea82bb14b2 0x2c48686ed073e 0x45c07b8318822f) (w 0x3642da83631b1a 0xaec47e89110ac2 0x2c0c6890d03aa 0x23e405480a7073e)))) (q (q (q (w 0x366011807511a2 0x2bb429a80af09e1 0x10243228c35120a 0xaa419c89330e6e) (w 0x5dc200893f0fee 0x1bc41288270c1e 0xbdc23985370aee 0xaec52c88f11092)) (q (w 0x4c41d988f5073e 0x26942d2860e815f 0x2ba07bca591266 0x36404d89111276) (w 0x63448680a903aa 0x234447c800b014e 0x802057c02300ea 0x1f4c3fe89370532))) (q (q (w 0x214c42e885908ba 0x354c47a84cf0376 0x24ec4ca868900fa 0x26942ee861f0c1e) (w 0x1bb40ea8a590186 0x144c2818561121a 0x30e48284ad0016 0x216c13a89c7056d)) (q (w 0x110c22381df0ffa 0x123c43d88851106 0x48c2ee861f1b4e 0x23d43228c350a6a) (w 0x12b406181e90e6e 0x75452c89050a26 0x2c2b0890d0dda 0x183c27f8ce28187))))))) (q (q (q (q (q (q (w 0x140c52c85770d36 0x12ac28f8bc081b3 0x16d406180d90dce 0x15846b785030602) (w 0xaec52c88fd1222 0x2c0c6890d03aa 0x363447c80a7073e 0x2a401180af06a2)) (q (w 0xa4a061c07511a2 0x234405780c30136 0x1e61e28078815f 0x1792061c3cd0725) (w 0x24cc07b85a507fe 0x30d206cc50314b2 0x2c06c873712d2 0x338a07bc50314b2))) (q (q (w 0x30c47880f70972 0x244409883b311ea 0x64447e807500f2 0x243447c800716a2) (w 0x2bc0118a590016 0x14c45cb400791be 0x30e1718910815f 0x129a011c02300ea)) (q (w 0x5dc505828319a2 0x15dc037860f1252 0x192c10040758a6e 0x1f4c49b826b149e) (w 0x29ec0dd885d10b2 0x2eb42b0807d1aa6 0x8c1cf818d121a 0x1d447a836f014e)))) (q (q (q (w 0x83c0198c210766 0x2c0038a591222 0x8c5f588fc8047 0x2c3ba800706de) (w 0x234400b830e8047 0x1c0118017841e 0xdf2003c00b13d6 0x11ea011c279024e)) (q (w 0x39a03ac0310926 0xa5c0e8827700a2 0xde4011812701fa 0x22c03a8a6106fa) (w 0x20643fe885b1496 0x21fc36784af0962 0x123c43d88851106 0x10f42b085dd149e))) (q (q (w 0x2c5c2208a6080a3 0x1b3c25a85bb06f2 0xca419384f909f6 0x114449082f708ea) (w 0x299c42f88190bba 0x9bc0c74075910e 0x24dc16a85ed04e2 0x10f442e88590fa6)) (q (w 0x9a2045c5dd1912 0x23e2053c5e50796 0xbbc1d64007800e 0x6841b883c1085e) (w 0x2dc4b9800481ef 0x29641de8285022f 0x48e00383710016 0x11a093c58b0e75))))) (q (q (q (q (w 0x140c6a2822500fe 0x169c03fc36707da 0xfc417a8090825f 0xe642b288a282b3) (w 0x59e28685b282c7 0x24402b801107d5 0x33a421784350276 0x1cbc1b681a1012e)) (q (w 0x23c40f28a591432 0x10ba008c3bd0686 0x15e0ac842d0332 0xdb402b812301ed) (w 0x25e46f8007077a 0x244207bc2cd000d 0x25c07b80b70022 0x122402b8683016a))) (q (q (w 0x29644918a19077a 0x1c1b6800b121a 0x36343e780048023 0x21fc52788fd0136) (w 0x19643888731117a 0xe942b288f50dd2 0xfa418488df122a 0x1dbc48a405786da)) (q (w 0x4402b80979222 0x15e486800b000e 0xfa4184816311e9 0x15c48a876f1222) (w 0x2434003800b0022 0x6e42bd8c348023 0x5ac18940578e72 0xeac0fc84310bce)))) (q (q (q (w 0x277a091c76b07ce 0xe1c0b88385049e 0x10c436f8873034a 0xf9c3b583ab0246) (w 0x2b8c4e2899e8247 0x24209dc36b050a 0xba4368842d1296 0x45c003836b077a)) (q (w 0x237c1b582850276 0x296400383bd0016 0x23c41ab8b86822f 0x15c47e86ed1222) (w 0x4ee1de8a190b16 0x8ec34480711209 0x150c1ab81e5128e 0x30d4478819311fa))) (q (q (w 0x248c3228a190316 0x4446881170276 0x1c52c83bd0686 0xcda038c90d0016) (w 0x179449f85050206 0x2e1451383cb0fca 0x75437c81e505ee 0x244415f88f106ae)) (q (w 0x23c34180b511ea 0x2434468811700e2 0x248c3228cd90022 0x1c1de834314b2) (w 0x10d40d2809080e3 0x40e1dd80b5885a 0xe9432c871101a1 0x566292800a8277)))))) (q (q (q (q (q (w 0x13bc0998101096d 0x1394275853100fa 0xcbc06d41018956 0x181c302826908b2) (w 0xbdc37c85dd08ba 0x5b630e88871032 0x5ce17b83dd0581 0x150c25b80f90bc1)) (q (w 0x1a2455b846f0a6a 0x10dc3c0810102da 0xc4413585ed03a2 0x1e5c45f861d001e) (w 0x1f4c44088bd10fe 0x4ec47e81871186 0x1cc445b8291127e 0xe942b286590e22))) (q (q (w 0x40c2ee86f90dd2 0x1c46f836b05d2 0x23440388915061e 0x5b6486800b0022) (w 0x9ac28281d1014d 0x2bc30e800f0622 0x11b431785a50b26 0xbdc0ac816d08d6)) (q (w 0x22f443f8819117e 0x230c3e988810956 0xa4409d88fd030e 0x19643888731116e) (w 0x1be437483a50aca 0xdac17481030bba 0x2454187800711be 0x2c00888d100e2)))) (q (q (q (w 0x14940b640a7921a 0x4446880a70a0e 0xc9c13440a78016 0x1be42ee845d0c0e) (w 0x2be443881905ee 0x11bc29a8075096d 0x7443c086f90522 0x3c45e887f0622)) (q (w 0x1f4c440861d0bba 0x1cc445b81871186 0x159432c86e90e22 0x1d64868915074a) (w 0x2adc03a846d0b25 0x1e0408080af0d12 0x9ac2f681d1086e 0x56430e800f0622))) (q (q (w 0xa4445e887f117e 0x1f4c44086f9116e 0x1ba438887311186 0xe942b281870cb2) (w 0x40c09d88fd014e 0x237c187836b05d2 0x444688071122a 0x243400580070bba)) (q (w 0x1d600388df029a 0x23d40ef877d02e5 0xed434e82b30246 0xd5c0f28a7f0036) (w 0xeec1a188f10df2 0x29e49f861f03aa 0xe244788aef02e1 0xf9c2dc83a70606))))) (q (q (q (q (w 0x29c0b188f50ed6 0x357443d88850fde 0x2454374865900ea 0x1c005890d11a2) (w 0x1c404b80710022 0x29042d940118016 0x1092038c6e30a1a 0x31c415e40758ed6)) (q (w 0x15dc1748cd10d76 0x1c46f836b0022 0x25e0058117012e 0x1c053c0b11221) (w 0x55c07340af8022 0x14442948541120a 0x178411a88650b2e 0x24241e5837d03ea))) (q (q (w 0x26c1358441038e 0x1b4c21b80df11fa 0x2cfc58885f10d92 0x1ff443f8aed16c6) (w 0x230c45e88bf1032 0x1c444308731116e 0x12fc47a889714ee 0xfa418483a50aca)) (q (w 0x14dc003800b0aee 0x1ba404b81d50022 0x2454488890d0cb2 0x29c48a40af815e) (w 0x23d2053c011000e 0x14dc2bb807501be 0x39e25f809681bf 0xf2c21180d306f5)))) (q (q (q (w 0x34c57381f481a7 0x207445e87310aae 0x14dc48686590dd2 0x1c1dd87110022) (w 0x1b2446940d3813a 0x115427485010bc2 0x10dc22085f500c6 0x87c2f88b1103b6)) (q (w 0x1fa4406887f0036 0x841ab81d50a6e 0x18c069832280c7 0x2741a188f105ee) (w 0x44432c86e90776 0x37c47e80e70e5e 0x23d4486800b012e 0x4429b857700ea))) (q (q (w 0x2bc46880a7000e 0xc42a08b5680c7 0x3f41bd813502c2 0x8c3be82350f22) (w 0x2c440f186d3010a 0x21fc4408aed01d6 0x22f440c87d30ffa 0x1cc453b88b71186)) (q (w 0x39c0318565030e 0x1d447a81110e22 0x14dc003800b0aee 0x234404b81d50022) (w 0x1964374872f015e 0x8e488890d014e 0x29641de80f7016d 0x1c0058a6d122a)))))))) (q (q (q (w 0x2342018c0230d52 0x194c0ea80638126 0x25c01182bf121a 0xeec1a188f10062) (w 0x29640934031800e 0xeec01888fd122a 0xef405b4031800e 0x1aa4003800b14b2)) (q (w 0xc601889150046 0x1c0c18282070c59 0x183c1f883ef134a 0x28641a186830bca) (w 0x248c1de8cd9011e 0x14dc003800b14b2 0x1aa404b820f0022 0x1dbc01889150046))) (w 0x8c0230016 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,132507057758304),(3,15302393982),(4,12544348967910376710169),(5,15301853280),(6,8892398118148678606944),(7,287233524912201884528908902405),(8,15301853229),(9,2629997322422980476767145902879110829503468712519396466700),(10,125908376428585),(11,11342643265),(13,732891937394493123879929847825),(15,15827743289148413550609),(18,72846562110719593324675168),(19,106115221364764),(22,777464730353653584870536093709),(23,1126018117094326368),(25,1499176),(26,79724055724060),(27,129205367980134),(28,117112149860396),(29,112159850864669),(30,112159648751645),(31,33852284353152725176008720),(37,1253420),(38,703177749821777115434740514833),(39,8412674670445795737628),(40,2194779064038698604812334570616816891288331705446834741277),(41,126940162754778232313184264),(43,1139548160852983836),(45,1126015367509950566),(47,986405426651365472),(49,3083206066848656155116194561859620),(50,4888588140412662560392964203135072),(51,1040449),(52,968391031161602144),(53,968378385838825619),(54,292180448849430019954954149907),(55,1126032410745487462),(56,5091436989204856213772979491815521),(57,1031441426817392684),(58,1108016363170390142),(59,51676273924559890696225772117585797136),(60,139104999874604),(61,1126030763155767392),(63,596745436358641748041161228391),(64,51513589123186028841003061666380062745),(65,49350124902237514998642388631728398361),(68,869297540875780124),(69,2353017036685331662550546864381977),(70,1108007567077367934),(72,106115691053182),(76,552179293008115110560371032160),(78,14295408668),(79,954846693886672925),(81,106115154034732),(82,1058437180353724512),(84,360472),(86,72241361272592638654390301),(88,139104395731046),(89,64679929691854860894576665),(90,7121289990348714524700),(94,427415756821848233555080683415348458004496),(95,11585001168741595570202),(96,14295719964),(97,16979460140),(98,7969961829223414095968),(99,139096677416988),(100,14056905430107817680932),(102,1130520614727041120),(104,309521886043794945131508113433),(107,7858880481733566996503),(108,626470505813458968516882317409),(110,132506520821965),(112,89464310932989713259479065),(113,106115154387097),(114,10805747849),(116,1085473625350078508),(118,869288197913411628),(119,4888645091093861000297157338300501),(120,693274532735104694714932338696),(122,7932928714643803988094),(124,767581162074955913837748346905),(127,1062952877965000748),(130,102815008776220),(131,120407194820636),(132,1022571721747150181550805934121),(133,120406926319644),(134,1107991623957446839),(135,16979755066),(136,138550947848237),(138,16980516960),(140,981886983952621597),(141,869299194237894782),(142,609130881749600573447803240477),(143,9298023808194400591901),(146,64987621937000421931139168),(148,14362026009),(149,14228324417),(150,117110941868194),(151,596759339374542730147507716199),(152,139104395894972),(155,117110940729384),(158,103914654621724),(159,27750028008721291473634543965187792918),(160,1032479775680781205898776772628),(161,88520686411804),(162,117110606356508),(163,6936696432327499284508),(164,4503229777724723835781541235138656),(165,8117414157133414563868),(167,8117414157133011845148),(168,959359640570863718),(169,124825428261896939844714518),(170,8744783632614077145184),(172,125352782012441),(173,1107991623957405862),(174,13134644785966536302633),(175,8892402601406200356961),(179,9261269945377446936673),(183,869295894964207644),(186,5071199159951130735587711211520096),(188,1499305),(191,1026937825378115680),(192,5111731771558627782677839053758534),(196,21103685198273035725521273528028381229),(197,139104395894977),(201,15302557813),(202,106113677910044),(203,8519089935515296747635390051442692),(205,105565331324985),(206,106113677910112),(207,16107700349),(210,106113677795356),(212,106113677393948),(214,88520954880096),(215,106113677860960),(217,7084274890716094791709),(218,5940563244048148340765),(220,139104395952316),(224,14295441448),(225,14056905430107817541668),(230,32039854976019254292553746),(231,963858841145106578),(233,106115221569580),(239,15237474508084322050083),(243,8892199941621522047072),(245,7121271975400449507454),(248,990910679572824217),(253,10201276501),(257,100616522457190),(260,783718705347706983),(261,122609975935072),(262,819750800901554279),(264,57728051781671),(265,16980090908),(266,1126030763625996414),(267,114852638899389978756218925),(268,860291444153532461),(269,8322416736),(276,16107995241),(277,128658230124755),(278,619041354936859388411511070823),(279,9224457534123116150910),(288,3501383071578177811993991674164262495066538013),(289,96218744381484),(290,102816082649132),(291,129204361715756),(293,8892389092806341451820),(294,129205167022124),(297,3166831052571242656612460455629318674125553668),(298,106115489759272),(300,1108014715043799218),(301,1053944579064422445),(302,1053944578863022125),(303,1085480223360024672),(304,842270997994422316),(306,117110941909032),(313,1126017018187104358),(317,128657693253728),(318,122610244370528),(319,846773498378551340),(320,20771662175345689523848798710364930108),(324,1062952877964754988),(326,63144090313632827376165986556711247892),(327,7010609527554852241452),(330,38085295888491165583130640),(333,131953744388140),(334,1085489568269328510),(335,27040902729818920201233019461042609498495115329561),(338,139101173252120),(339,5010351917538505762450545419534432),(357,7220847335950187613460347645870084),(359,1085473619578691669),(362,1603338098971418660),(363,309521885859327508242703425577),(365,106114751733804),(366,314474551087317579502536835094),(367,1126030761679839358),(373,309521885785527021148983107625),(376,7969961822626277384344),(382,7121289990348244918368),(388,132504104689817),(391,442408),(392,13134604257418516668452),(396,118210252169369),(398,106115154214956),(406,8376867925635103585330129663213590),(409,31132127517084458569465881),(414,1032479775680835256241600561188),(416,126035128835757664454909977),(417,106115490046078),(418,855785096552431766),(430,71946574860351422699280907348383793156),(432,9076856545638199115939),(436,12544348970109601751060),(443,1062954528037675052),(447,596758434229875671898508238944),(458,126034243374027727886950436),(459,12953510036),(468,8892199942722241691692),(475,10920936392636995239961),(476,12953559084),(477,12953559068),(482,16980090924),(483,108202919607636519910039593),(489,12953542825),(496,72241435226220261983371360),(497,12617998484),(499,106115691405438),(502,106115691372670),(503,106115691307134),(504,106115691176062),(513,117108324352147),(514,9224358431288323981408),(517,7047494005754975993983),(521,8707732500885433352236),(522,465527381835863706676182555875416408768528),(523,139103993077804),(528,7121289985949594419326),(540,8191345273355742879840),(546,1031443625975152818),(549,13208364209366475923497),(550,1139536614437593184),(555,1630311),(559,309521886043731894736724926489),(564,309521885896220994192776994845),(571,16107167869),(572,139102919336032),(573,126941195970631135958433804),(577,626470203545119583911759577133),(578,8744783632614144270549),(579,15302434957),(587,12101951383609377824855),(588,732891635163083258418268676119),(591,132505178579040),(594,132505178087520),(607,15301681193),(609,137455464046739),(610,972891879459520607),(612,8449581680390569566304),(617,6024185169939201968253673016729625),(620,1062975420973621459),(634,16106922049),(641,16577388670),(642,16577650814),(643,16846250110),(644,623986462939563256149717778461),(645,609131789255712101706524459154),(646,16846119038),(656,5071147160726861759037939098255456),(659,119311441764448),(661,119311441272928),(662,119311307055200),(665,119311239938145),(667,16576921702),(668,1139548158973976672),(669,139101174472748),(671,579414275993167908674080931884),(677,135254897287346),(678,1085473625686335641),(680,75566940523918666772398258),(681,1080961228623568941),(684,1076488965479981159),(685,52174774963043871980353569658660691972),(695,1085473625350078492),(696,121510733455456),(697,1085473625619234912),(699,132507191197798),(700,121510733455388),(702,121510330736736),(703,139103053717600),(704,121510329843740),(708,117110941868185),(710,8892087301045785690137),(716,4605438757239141006398939833099897351342276646),(718,14295728156),(719,135255903748198),(721,135805726613630),(722,132507192090750),(723,132507191599230),(724,138003676127358),(725,135804652871806),(726,122606217838688),(727,122610245099646),(728,122609976205438),(731,1004422578033639551),(732,132504104689847),(736,122610379268192),(739,122610110439520),(740,122609573568608),(744,1085473625686335584),(745,131403384602726),(746,999920078052130912),(747,999920077515260000),(749,131407411134566),(752,130856783429758),(753,3800475185030400983044),(754,1126035162746306686),(755,1126035161672564862),(757,16980476091),(759,990910129817288800),(760,13134568226422339960868),(761,312062023249288536605319657058076001163300434451046408),(764,1080995317913337959),(774,16577650790),(775,1126035162746568830),(776,16845996158),(780,75566940604991156847100007),(781,8191327264458147356831),(789,72844901867707118069547104),(794,84627943571740694054903828),(800,8892330563602297790560),(803,8458312038600022753794833166737449),(808,732891939054749633958316810245),(813,68914970508658498379358288),(824,132507057823788),(829,139104127590444),(830,125908377247788),(834,9298240007368015970349),(839,14362271847),(840,619044377436087555242175815776),(842,7896035226495378194534),(843,986407079945338976),(844,11409866898),(846,732891939054749630109824786437),(847,99135754595085518851219464),(848,12953550902),(851,1080995318114664551),(853,959382179619274780),(858,66497856775233633371127836),(863,131957435752551),(866,12617996332616766644249),(869,869298093988061344),(872,1139516820409360544),(887,114856106896296230150176813),(897,1126018118638256230),(906,819742003801809045),(913,139102516633696),(932,58035486835507955630366878),(933,8892321554207039815776),(947,1126035160867201187),(949,16845856894),(950,137455464013971),(958,218255339962372),(959,3166831054731258442075770483596567635896172548),(962,15384967388183855865861),(967,3481897),(971,3547417),(981,3763523139640452431888),(982,93696436957031684169343001),(993,37178638381229651450445846),(995,3514649),(998,3416349),(1001,3547421),(1004,9932587052),(1005,127243944051482240049889330),(1006,1085473624411103334),(1007,609123930094064863661878567015),(1009,15237474527328661594194),(1013,4361195967373270410603539954032743),(1015,3547433),(1021,106115624149036),(1022,3547437),(1023,132506990280785),(1024,3481929),(1030,3449143),(1033,3547447),(1034,69288544868722721246111340996063690793),(1036,3383611),(1037,3416379),(1039,72845898172065721652920416),(1041,3547451),(1045,3547457),(1048,117110606282780),(1052,3481959),(1053,3514697),(1056,217710416576588),(1060,31132238197548901095252000),(1064,990909029164671124),(1071,3383639),(1073,999920078052008032),(1076,138554573095021),(1087,3449189),(1091,3383655),(1096,14160674900),(1097,1067470223769706644),(1098,1085498365838499884),(1101,132506520862933),(1111,11437553315291949621286),(1112,89464237146013418689732616),(1114,1876180),(1116,3416445),(1122,732891937394538162075562434568),(1124,8892402629993502482528),(1132,139104396026076),(1138,2576083923406989910909086607769608),(1139,106114550341728),(1140,8892402629995650072620),(1142,7121289990348714713225),(1149,117110606332053),(1153,869299194304995424),(1156,32039338390617948640468996),(1164,14227611673),(1167,1139548160517578848),(1169,139105000063169),(1174,3416405),(1181,12282175636),(1183,3383607),(1184,139103926198368),(1185,594278322357497915184063316064),(1195,1139548160517644384),(1196,1058443780712374435),(1198,1139516821348753504),(1200,990910679572750483),(1205,990910129816895584),(1206,14295728275),(1212,37782732347130147831619609),(1214,15772459052),(1217,12617973923),(1219,12617801876),(1224,72844274606351017906864224),(1226,16980074680),(1230,1108016364579504230),(1232,7121298997547969658976),(1239,106114751733918),(1243,14295769241),(1244,106115691405456),(1248,30528955996455893962301465),(1249,106115154042977),(1251,102762974726248130400198675),(1255,139100570402860),(1257,132504104607788),(1259,139099160870956),(1261,1062952328209129516),(1262,11585127268431583174698),(1265,16175112236),(1267,139101174431897),(1274,139102986403884),(1276,11437553315291949621270),(1277,2535603290470436162648534027829268),(1278,94905362591999278646181930),(1279,16577388646),(1283,132504104607902),(1287,693273020434064477219677478917),(1289,596743925312056704695343874092),(1292,139104999932097),(1295,12953542840),(1297,139104396026049),(1298,6288279868767143998676470635765785),(1300,116012168552597),(1301,93695551328666912121307177),(1302,106114214690860),(1305,93696104717478324525719593),(1307,16980599013),(1308,1085497266528592041),(1309,84628386424211099286216729),(1315,6715416575933127229484),(1319,1603340847884836949),(1320,8707709982337003806764),(1324,16980598910),(1325,15369609357),(1330,66499000707586370342944864),(1332,93694961032856553415655449),(1334,12953264156),(1335,16624427273292065200537604),(1337,102766479756245870720524308),(1339,309517654655852345188011106340),(1344,137455463973010),(1345,106115489931412),(1348,1572991),(1358,106115691372688),(1362,812160000843639428360077385736),(1370,1126035160867070115),(1380,99135643847065982806073352),(1383,13208364209366676987945),(1386,767561209928672056132652630020),(1387,124825391183743613369991209),(1388,137455463973027),(1393,10872856604),(1395,16845865108),(1398,742796666782169733297973993489),(1411,102762974748764479068282905),(1413,963857191877664917),(1417,30528955996456443718115353),(1427,16980123831),(1440,693273020434064475570141560849),(1446,106115556016156),(1448,179),(1449,12953395261),(1461,8539359964206697218887910651764804),(1462,703177749821822150881258446868),(1494,1507476),(1501,1126035161202991282),(1502,139101174382761),(1508,2393611563733162676467502080901140),(1509,19607897928538539447156311339269521416),(1517,1022571721747150195846537592854),(1521,609131789255712101706524459157),(1525,14295695513),(1530,1769961385082691605),(1536,849258302821425410887442022422),(1537,2109625644049131916409294293352470),(1538,2393581855891970798998655636652054),(1542,11745296521),(1543,84630747620963331917119496),(1551,14228693133),(1553,132504104542374),(1563,139104127590618),(1575,14295515285),(1581,2535568623313485306077280851157012),(1596,101166412513432),(1598,3911164656671443402770),(1605,64986884076261718724296848),(1609,463918594066292761),(1615,16175161573),(1616,968378385838825634),(1621,132507057733676),(1650,4990022472863264961743147561582738),(1665,1053968221517553861),(1672,16107151457),(1691,132507124990097),(1693,139103926198300),(1697,132507057823962),(1705,10872889493),(1709,16912474209),(1710,13134644787066249257001),(1714,1540244),(1719,105565331456057),(1733,8412706208291262996684),(1735,14295572633),(1748,11275149415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2d3420b8d3b0e75 0xc62a186188047 0x237c1b58b51139d 0x23e0088007010b) (w 0x8c47889c111f9 0x2c48680790152 0x296400380110146 0x18f429f4023811e)) (q (w 0xddc02a805901da 0x1fec21a83e70122 0x16616d836b0772 0x1782011c0231229) (w 0x4bc02282df00e2 0x274c05a407180fe 0x10f440a4079969a 0x44054407f8dd2))) (q (q (w 0x4402c88de811f 0xdac46f4093800e 0x29e0ac808e812f 0xa2401a81430841) (w 0xa22057c9d30772 0x1ad205ac091006a 0x2d205bc0910846 0x1c00883b913a6)) (q (w 0x28ac03f880a81a7 0x152c307407f86ae 0x143403f85370aee 0x1e418a80af1956) (w 0xf2c04488f505ee 0x51c2a48caa80ff 0xd403f80b5016e 0x274c1dc80910846)))) (q (q (q (w 0x90c13f403580f2 0x291a03fcae30286 0x14342f280898dbe 0x124432d40b59956) (w 0x169c03f80b50d72 0x10c40ca81a5008e 0x2c486855f006a 0x23c06783b90046)) (q (w 0x24c25f89d3041e 0x29c00380a311e2 0x32aa01ac0111222 0xee406980b70af2) (w 0x274003801100f2 0x169c05a86b680f3 0x10c40ca81a5008e 0xd447e809d00f2))) (q (q (w 0x83c04780cf0772 0x244405189d30126 0x179a01ac0070022 0x11e282850d0b5e) (w 0x1e60b58ae70bcd 0xd5c0058b131219 0x1c00880a311e2 0x1fe01a8093011e)) (q (w 0x1e3c146869d0efd 0x202c40787cd1172 0xd5c37481e51456 0x29e17b8711073a) (w 0x11bc28684bb00b5 0x92c0538577112a 0x1f462781bb060a 0x3f414a40a78092))))) (q (q (q (q (w 0xde41bd8acf0c66 0x202c407881b1072 0x241205ac2f71456 0x183c49f85af01f2) (w 0x32ac398850d116e 0x14dc2bb8d370c8a 0x1241ce8711016a 0xf2c1f3809111ea)) (q (w 0x28c47883570dd2 0x242205ac5651222 0xa3434e87310c92 0x1f4c3f788b90266) (w 0xe74374888f1112 0x2ac19640b78e22 0x1cc448288b70a36 0xa242378645008e))) (q (q (w 0x6d402a80a7112a 0x1a242f0859702d6 0xe7438880b7159e 0x15941ab80cf0dd2) (w 0x6ec03e81e5030e 0x23d2053cc4f0496 0x29e62780a7051e 0x284a03cc08900f1)) (q (w 0x10c02a87d906ea 0x29c4c38079036a 0x28c478820f019e 0x1fc47e80b50862) (w 0x23c04984bf006a 0x274c486800b0046 0x1c00889110772 0x6d425188e880ab)))) (q (q (q (w 0x14340b58cab08de 0x15dc03780370bc2 0xd405a843100aa 0x2c486891113a6) (w 0x1c00883b90046 0x1dbc049808f019e 0x281a003c00b0046 0x2e2188389020a)) (q (w 0x46488813111f9 0x1c0338a6d11f1 0xb434680128047 0x20641e3805113ba) (w 0x21ec4418889106a 0xf7c28f82d5072a 0x23d4478839905ee 0x1774378861f059e))) (q (q (w 0x440ea83090a9a 0x24341de82a50162 0x33c003806711f2 0x24440038d5b0046) (w 0x15c38f8d3a8027 0x10c0da40238372 0x10b44ca81690816 0xcc1b582e90da2)) (q (w 0x23e41de802311be 0x22a01ac91500ce 0x64c01180350c3e 0xef40c580b10022) (w 0x19c47c890d122a 0x4600988d1000e 0x42009cae304a9 0x1a008c0070eca)))))) (q (q (q (q (q (w 0x4448840238eca 0xa0201ac21b0023 0x2a240034051895a 0x3cc05c800480ab) (w 0x14202bcd530a56 0x1f7402b89050a2a 0x85c45e887f149e 0x1964374843d0ad6)) (q (w 0x6bc003870b121a 0x1cbc184811106da 0x440f383bb006a 0x15e0bf88fc80a3) (w 0x1461b6801100a2 0x19642b580c9042d 0x1cbc1848111000e 0x237c25f890d03aa))) (q (q (w 0xdb40288027006a 0x154468836d00ae 0x16dc32040278022 0xdac174816e80a3) (w 0x23c404088de80af 0x15c49f87970fde 0x11a443d88850ade 0x1be32c861d149e)) (q (w 0x1eac4178bf50c69 0x14bc262407988a6 0x124403c84ef0d8a 0x1e5c41d84651592) (w 0x220c00d82b510be 0x22c4462887b110a 0x12fc01085f109a6 0x163447888df03aa)))) (q (q (q (w 0x19642b781a900ae 0x131c0fd806f087a 0x1c2c0138055019e 0x24340088035000e) (w 0x15c1d280d080af 0xd4385890d0cb2 0x14202bc027000e 0x23d400589b907ca)) (q (w 0x13ac16e86e10976 0x121c07d80ab10a2 0x53c0a58357120a 0x274478826512d6) (w 0x15bc0d483bb0b02 0x1540138035000e 0x2e02b88fd0022 0x20642f788b70ddd))) (q (q (w 0x10ec165855b120a 0xc442f681d1086e 0x65c0c4887f0fb6 0x15cc47a82f707be) (w 0x83c1b5830f04ca 0x15438586590022 0x1bc41d2805711fa 0x9c30e800f000e)) (q (w 0x243401a86e90bba 0x281c12f400f8016 0x12e42f78d8b018a 0x1a3463e40518a4e) (w 0x114434f844b00da 0x77c02889050a3a 0x16e4443883b11ea 0x21ec44185570aba))))) (q (q (q (q (w 0x846ae82d711e2 0x187400788df12f2 0x1c2c48685dd0de2 0x4402a8027000e) (w 0x2c1d2805711fa 0x313c5d6400f806a 0x1af2028c36b0fba 0x1d2c24f819d140e)) (q (w 0x1be29384851b16 0x23c41e5820302b5 0x96447a8ad50ab6 0x11042748c4f060a) (w 0x2bb42f884370876 0x22f440c87fd10fe 0x202c2ef88b71186 0xbac3988a7708de))) (q (q (w 0x155c2b8857d0c8e 0x149c25c860d00de 0x1c38586590dd2 0xd400583a5004e) (w 0x237c25f890d03aa 0x15c47e800f00a2 0xcf2008c01100aa 0x219c430879701e2)) (q (w 0x22143cb80f080f3 0x841d2815d05d6 0x70c398407f86ae 0x226374856d0876) (w 0x1b4c2ef82b50829 0x1fc458801b00f2 0x841ab80830156 0x754044851d0de6)))) (q (q (q (w 0x1964003870b074a 0x1a54096401b921a 0x23c41af80cf00f3 0x2c00889050036) (w 0x237c01a84bf004e 0x15c47e800f00a2 0x13a005c91100aa 0xa9448a400f8352)) (q (w 0xdac4c180128023 0x992009c3bb11be 0xa8c205401b877a 0xdb44ae84350aa6) (w 0x2a013c3bd035e 0x11ea01ac0070ed2 0x14a027c569092a 0x60c162801d0936))) (q (q (w 0xde411c804f017a 0x1c5c17b8399005a 0xf2c5b588f5103a 0xbf448185231372) (w 0x4c1b583bd0022 0x194c46f830f006a 0x8a4003806711f2 0x23f421e800b0d52)) (q (w 0x9a008c915121a 0xc94031836d132a 0x19c47c86530d52 0x1c3b481d5041e) (w 0x1a8400582bf121a 0x23e448a8011077a 0x1d8c47e800700ce 0x23e2008c00b000e))))))) (q (q (q (q (q (q (w 0x245400380670036 0x2c9c478401b8022 0x1f4468802111ca 0x2b9c288852d120a) (w 0x1cfc24188f502aa 0x15fc1de87231432 0x1aa448a801b006a 0x1c03388f90016)) (q (w 0x2c00387630022 0x23a2008c04b0017 0x5dc2e0840b0562 0x23e200dc00b000e) (w 0x15fc4fa401d826e 0x19c005801c804f 0xee41f1401d800e 0x14ec013402d8016))) (q (q (w 0x132013c00b122a 0xd65b6803f0306 0x23ea01fc763000d 0x1361dc831d06be) (w 0x98439682a71569 0x24144ed8c931956 0xb40378095189e 0x274c054801d041e)) (q (w 0x134478803f1222 0xc0c01c80270772 0x93407f402d8016 0x15c42be800d08de) (w 0x24444e98007005a 0x2c01383b9007e 0xdec09080da805b 0x202c408881b0f8e)))) (q (q (q (w 0x147405588e514d2 0xf7c17b83570042 0x102c00d861a8073 0x3fc1bf82470862) (w 0x15c42be800d08de 0x2414448852700de 0xb447a839d0072 0x23c401f891113a6)) (q (w 0x2a41dc800f009a 0x1c2c00e84c70016 0xea2007c007004e 0x3c544401b9372) (w 0xddc21a400f800e 0xb6c1b583b90ff6 0x2c0428914803b 0x9e003806711f2))) (q (q (w 0x23e400586450039 0x34400ec00700ce 0x243400580a911be 0x9c1ce80070e2e) (w 0x105c4a089f4804f 0x2c016c3b9122a 0xfe003806711f2 0x28cc45781dd0481)) (q (w 0x1c5c005893f1032 0xbdc00383df0dea 0x277411980fe809b 0xee42e888f113a6) (w 0xe74003806711f2 0x2d04537404f8016 0x8440ee81fb0ca2 0x28cc4fc88af006a))))) (q (q (q (q (w 0x1f94027881d101a 0x1bd402687bf0f96 0x195c43485d111e2 0x2434322864f0c92) (w 0xe742b5872f004e 0x23e41dc88f5007e 0x2a4043800700ce 0x2c05480d10016)) (q (w 0xe740038717121a 0xa6a013c8f5007e 0x2c46f836b0ae6 0xd6003806711f2) (w 0x1a013c03f004e 0x15ac077404d88ee 0x274c013820f007e 0x1c03388f90016))) (q (q (w 0x303a027c03f009a 0x116c1a08a650f82 0x7ec25f81810922 0x15ac397890d0cb6) (w 0x40078087041e 0x9c468804d1956 0x9e027800b007e 0x2d3446f82db0d95)) (q (w 0x23e401381a90016 0xfa027c00700ce 0x1e5c2f9404d809a 0x11942b3883d106a) (w 0x10f425f820f0cb6 0x1464688021121a 0x13c01f81fb0ffe 0x19c47c800b13a6)))) (q (q (q (w 0x12440284053800e 0x9c0d481fb14ca 0x1c007806711f2 0x32ac000804f007e) (w 0x9e026800b00a6 0x2c074835f0535 0xfc003806711f2 0x2c025802711e2)) (q (w 0x23c4074829a804f 0x19c47c800b06ae 0x44468802706a2 0xd440b74011800e) (w 0x1c03388f905b6 0x4446f800b004e 0x104205842a807f 0x4e401d817b0086))) (q (q (w 0x3b407f802b091a 0x20643e989dd0466 0xe7439888b71186 0xfc01a856b11ea) (w 0xee400e8a2d00fa 0xc3c46f803305b6 0x23e4005870b0022 0x2434376800700ce)) (q (w 0x2c016802706a2 0x23f4003806711f2 0x46011800f801e 0x2a7464581ff02b5) (w 0x30a00ec7070602 0x1c00589150ed2 0x1182003c00f0022 0x278c003400b8032)))))) (q (q (q (q (q (w 0x461f3811c801f 0x2d4418f815118f1 0x6606788df06d6 0x183c22a85af1135) (w 0x14dc2bb86110b3e 0x1672011c00701ba 0x1acc40f40278776 0x15c425d84e100ca)) (q (w 0x244444d85fb0bfe 0x3594015c763000e 0x2442016c20f0eca 0x1a5c3b180071136) (w 0xe4482802b0a4e 0xe441d388f50eca 0x23c4107870b005a 0x19f4308402b804e))) (q (q (w 0x313c039830500b6 0x96a016c0071aca 0x2944ce81cb0ba6 0x313c5e5830503b6) (w 0xb46b2803580fa 0x241417b851d0df6 0x4409288f50042 0xd5c067876f01ae)) (q (w 0x8c488853711e2 0x340c44986008023 0x1c02d850d0c22 0xc7c20d80370456) (w 0x1bec01a800716a2 0x49401089050a3a 0x23d417b876f01ae 0x244400883b9074e)))) (q (q (q (w 0x9c01585370046 0x33c00c88f106ae 0x15dc2ed86848023 0x17ec2ff859f0892) (w 0x2a0200cc0070a6e 0x1434015c4bb0986 0x14dc33e897d08de 0x1c0a016ca89000e)) (q (w 0x17fc22a84490c22 0x167a00cc0070032 0x15dc06e861104e6 0x2a245a88018806b) (w 0x1a008c011005a 0x12ec2a84019993e 0xb6286827d0ae2 0xd600385370069))) (q (q (w 0x1a008c0111229 0xe632280378bf6 0x4600889b711a1 0x8c0cf403b9512) (w 0x4648a80110076 0x1a011c50d0809 0x19c4003403b8cda 0x1062fe8006807f)) (q (w 0x1a026c449000d 0x19bc003404f8cf2 0x14e2ff800680a3 0x1a02ac667000d) (w 0x2a94003405791b2 0x18e61b800680b7 0x1a032ca5b000d 0x136400340679a06))))) (q (q (q (q (w 0x1ce45a800680df 0x1a03fc89b000d 0x28dc00340839446 0x22633d8006810b) (w 0x1a045cd43000d 0x54003408f888a 0x24e2268006802b 0x96a003c4c9000d)) (q (w 0xd8400e8a1f0086 0x12e409682030396 0xc041af81d313fe 0x442c4835f00f2) (w 0x2a2401a819e8087 0x4402189150602 0x1427189d68023 0x2141e2896d0e7a))) (q (q (w 0xd604480410112 0x10e25d85270a41 0x244203cc0850a71 0x4454480b10ed2) (w 0x1e60088a8900f2 0x14c02a802b00cd 0x4429b8085006e 0x15c42ea401180f2)) (q (w 0x156049802b84fa 0x102008c01100e5 0x10fc0054079886e 0x214027891e8017) (w 0x11e40318922809f 0xeec18d4089810a 0x14a051c30106be 0x16c405640a5886e)))) (q (q (q (w 0x1d408d8389008e 0xe9c1f3876b011a 0x156203ac5050606 0x10a452840a7855e) (w 0x195462d40ad91ce 0xf4c02c88f5074a 0x1fac65040b18ad6 0x11b401840b58022)) (q (w 0x38c03840318022 0x1c600883ed06ce 0x2de04580670081 0x28e435d800107c1) (w 0x2e61748091094a 0x152028c0510d71 0x59c2f040558a5a 0xdb45f58072817b))) (q (q (w 0x32660f80408187 0x1e3c4ee826301c1 0x202c40783331036 0x23d408887ad07be) (w 0x33e008835703ca 0x202c3e087e70101 0x42040c0110c4a 0x308c1748025014e)) (q (w 0x244446f836b0032 0x9606187630eca 0x29e1dc859d0191 0x93400d85591191) (w 0x3fc20980ad048a 0x441dc803f13a6 0x202c40d89dc8037 0x6c47a87ad073a)))))))) (q (q (q (q (q (q (q (w 0x3fc1448233014e 0xee4488803f13a6 0x514039401b8022 0x138c02140a78776) (w 0x1b6c020822d00ce 0xc8404a85270a16 0x115c25c83a70606 0x148404540438022)) (q (w 0x142c36d80430002 0x149c25c8c4f012a 0x94107876508ae 0x441d383030642) (w 0x1d1456b87e48003 0x178c36b83c7076e 0xda4267888f039a 0xd7432e864d138e))) (q (q (w 0x2043c28141125a 0x23f429186eb0ad6 0x1894190807d0002 0x324c482891106ae) (w 0x29c1d283a70606 0x234400d872f019e 0x443b2802511e2 0x2442000c7630186)) (q (w 0x1da400089150106 0x6c04489148037 0x23b454140018002 0x107c05c401b86d6) (w 0xba41b582310036 0x6c60689a08037 0x6e1b582e90462 0x1a7a012c06900e5)))) (q (q (q (w 0x1e434f4043814a 0x1f1c24c80da80f3 0x8440788110f1e 0xbf404840a58022) (w 0x143a053c36b1206 0x1b841f8831f0e2a 0x115c03d85e10dc6 0x4400085050416)) (q (w 0x17e4022871480f7 0x1b84283831f0a1e 0x428284570dc6 0x168c21940458022) (w 0x12ec5d680e515b2 0x8c400c80b70a1a 0xba40af85a7041a 0x1cc0088c230002))) (q (q (w 0x237c04b876f1222 0xc842708040812f 0xfc4b6850b16a2 0x428284570772) (w 0x283c12940ad8022 0x77c3e687c7003e 0x28943f287e70fda 0x23d417b8a331456)) (q (w 0x224405680a500ea 0x15942638001120a 0x1be404b83571926 0x9c46881870a4a) (w 0x7e3b789110022 0xeec01f80af0641 0x1f45398be2804f 0x9c040892d0642))))) (q (q (q (q (w 0x14cc48282f10a0a 0x115c48888d11926 0x7c47e80970002 0x9e3b780110776) (w 0x12ac36b86d30b31 0x1f04282892d160e 0x28ec29989050f7e 0x234431283571926)) (q (w 0x1bac04b81e50002 0x44013801f11fa 0x18c36f8030803f 0x20c4918a19177a) (w 0x9e0008915010a 0x241403185050061 0x21404189231432 0x446889151926))) (q (q (w 0x9e008802711be 0x94482401f803e 0x422b88d11926 0x4e008801f0026) (w 0x214c34483cb0211 0x1b842678175005e 0x2f2c050850f0956 0x148c2b588f505ee)) (q (w 0x23f404686eb010e 0x2414034820b0a0a 0x7941ab80211926 0x115c00d88df1b52) (w 0x4c000801f0df2 0x3392012c01111a2 0x2c41f884ab0eda 0x1140438523005e)))) (q (q (q (w 0x82c282807b11fa 0xdac000845700d2 0xabc34c40318022 0x464219840311ce) (w 0x16b435f89af0196 0x42f385e504fa 0xfe008836b07a6 0x141c286806700a5)) (q (w 0x1a4201fc001007e 0xc7a022c01108da 0x1045a886e71452 0x183c30c86a708d6) (w 0x1a6203ac0110002 0xcec1bc81db0466 0x13ec43388131046 0x46420180750b2e))) (q (q (w 0xdac00086f9008a 0x11441e988f505ee 0x15f421c40758022 0x32c03a86110b52) (w 0xfc404883ef083e 0x7c053803f0796 0x2414055851d0002 0x1a9c01b403f91a2)) (q (w 0x4435f869903e6 0x2564003846e80eb 0x26bc21988e70b8e 0x1d42f0827d0b5a) (w 0x313c04a86dd0002 0x1d61b586df063e 0x1da03dc5710aa9 0x1be419d8c030d86)))))) (q (q (q (q (q (w 0x175a03bc01105ee 0x52411384df00ba 0x16ac024807703b6 0xf2c048841d083e) (w 0xfc36f831f00ea 0x1144055845f11fa 0x19543888031120a 0x16405388f516a6)) (q (w 0x400f83d306d6 0x244431088d10026 0x27ea012c011004a 0x28428784ab0072) (w 0xbdc388839d1796 0x21c291856b11ea 0x82c28288fd011a 0x84649890500d2))) (q (q (w 0x9446f81e506ae 0x7c37c845711a2 0x9c00880130002 0x241a000c0c311e2) (w 0x1792009c36d13ce 0x28c000401f817a 0x9e032803c804b 0x27a018c9c30001)) (q (w 0x16942378041009a 0x10cc0da80610d72 0x11c1cb8a070116 0x24441f680f500d6) (w 0x28c180835f0ede 0xe5a01cc0310002 0x54c3df80d500fa 0x61c0108039120a)))) (q (q (q (w 0xc3c46886250a4a 0x56c0ed83250146 0xd7c1f683490142 0x401885030602) (w 0xef41a140398022 0xc40008039122a 0xc40388d108073 0x10201fc0010072)) (q (w 0xabc48986a7092e 0x20cc1a1801f077a 0xfc009851902a6 0xc6405d88df0c4a) (w 0x28401c80e300e2 0x140c0ad834903b6 0xc041af803107da 0x18aa009c0110002))) (q (q (w 0x740148a07007a 0x149c62780c5000e 0xc041af81d30972 0xc94187820f0026) (w 0x2d200ec001072e 0x83c1af809f0006 0x41cb8325061e 0x107420f8990803f)) (q (w 0x4c00085d1153a 0x9400e801e8063 0xd7c04785d4803f 0xe600980010602) (w 0xe400684e30081 0x140ff839711ce 0x3ec11984030d32 0x165c3a380bf13fa))))) (q (q (q (q (w 0x28436a86d309e6 0x221c0a986090c16 0x1894378881910be 0x15cc47a8325061e) (w 0x1144009800106be 0xe5c000400d8022 0xf641980428073 0x23440108625001a)) (q (w 0x4192830f120a 0x9c0e9400d8022 0x9e000830106be 0x13e43a386d713f9) (w 0xd140508bdb09f6 0x72c11980270062 0x206442f8039189e 0x15cc47a86f10602))) (q (q (w 0x44009800106be 0xa400681db007a 0x23440108625041e 0x11440008325061e) (w 0x1df2006c011120a 0x21040ef88010016 0x193442988590b36 0x15ac0048bc90cba)) (q (w 0x23f43758509010e 0x2414228806d001a 0x4c2b988f5003e 0x941d286f10e5e) (w 0x2344180835f03a6 0x4192830f0c4a 0x7448240098022 0x24291851d11fa)))) (q (q (q (w 0x2601288d108ee 0x4c000802300fd 0x1724028846e8017 0x7ac16f85e10a0e) (w 0x4c01182d90b4e 0x36000835f07da 0x343ef809f072d 0xeec1af801b0016)) (q (w 0x428183ed021a 0x7aa005c0110026 0x25458581cf0aa6 0xfb41a481d30072) (w 0x4281830106be 0x4c22b80690016 0x2400081790022 0x141c15785f8801b))) (q (q (w 0x44105802f0bc2 0x148c3e1845e8037 0x23f432a88d1120a 0xe440e9800d1222) (w 0xd24050810d0776 0xd1c005801b03b6 0xfb41af83010a06 0x4400980090002)) (q (w 0x4c04489150186 0x2610988308003 0x852005c0011511 0x23e2006c5a50a0e) (w 0x6e3b980138002 0x1fbc20c83cb053d 0x445a8882b0f2e 0x7e41e8078803b))))))) (q (q (q (q (q (w 0x1c011c6110dcd 0x9600585050972 0x24543b8800f1221 0x2a40098919006a) (w 0xd64019819a801f 0x4a013c0010026 0x2eec06c4017802e 0x23d442488f10a06)) (q (w 0x2c01d80570bd6 0x4c0c88b51001e 0x245427a8011010a 0x4c00b88df0036) (w 0x5e009812b11a2 0xdc3a486af0bc1 0x41c09e80050bae 0x1ec01980c10216))) (q (q (w 0xc84005850d04fa 0x2dc25d80170ae2 0xa600089110032 0x178434c8689027d) (w 0x47c1c081130706 0xc3c00783210052 0x2c286827d00f6 0x6405b84bb002e)) (q (w 0xa600080111222 0xac43181650365 0xa404e805309c2 0x12ec13e857100f6) (w 0x6406b80b70a1a 0x24440138b51061e 0x6600080170016 0x97408582090d31)))) (q (q (q (w 0x9f43b3807b053a 0x3c236850d0976 0x4400b800b0a06 0x13ac02680228053) (w 0x165c3f140238016 0x19c230800d1066 0x8c2558041086e 0x160406080290116)) (q (w 0x140c2288b51002e 0x13aa006c0110016 0x8e00b84bb0ae2 0x10dc011808b00b5) (w 0x61400e883d0d3e 0x244401383a1001a 0x3c15d8015041e 0x23c428180210026))) (q (q (w 0x1a3c22880191926 0x115c03489050e5e 0x36008800b002e 0xb400e808b003d) (w 0x140c006809d030a 0xaec0108c9311e2 0x1cbc4888019002a 0x4c5a8800f0742)) (q (w 0x2414228868f004e 0x2c00b845700d2 0x234400987710022 0x14440128128801b) (w 0x234400b8b51001a 0x141405988f0801b 0x18c16180450a06 0x31c4ab891111ea))))) (q (q (q (q (w 0x245404281150e46 0x234400780130016 0x4c0958017001a 0x2a006c1c10017) (w 0x2d44004400f9276 0x2452004c01b122a 0x212408740138036 0x634006800f11e2)) (q (w 0x24009803511f2 0x2c00080110136 0x9f40d689428013 0x15fc08a809300aa) (w 0x4e027800b0012 0x4a00bcd8f0015 0x4e0008a890012 0x14116811f0641))) (q (q (w 0x1aac003846f16a2 0x2a24066804b0a5a 0x5c007800900be 0x4400080130136) (w 0x94404c40058016 0x8bc11685e50c1e 0x1040f880670b4a 0x14b400286dd00de)) (q (w 0x2a2400b800f019a 0x26c02f89110116 0x2c00880010012 0x300460284fc800b) (w 0x178420185970142 0x12c08f82190706 0x79437c80151ade 0x3400b800f11e2)))) (q (q (w 0x115c034890508a2 0x8bc2d286ab0006 0x1425e896104f6 0x17c04580cd0a5a) (w 0x244400480130136 0x2c00080111512 0x26c00283070642 0x4c48a87710016)) (w 0x39800111f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h64 h66 h82 h90 h100 h113 h116 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3540,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z956,Z1600,(R (R (R Z2592 u82 82) u113 113) u122 122)⟩,⟨⟨Z444,Z3780,Z444,Z444⟩,(R Z1124 u82 82),(R u101 Z1934 101),Z2800⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,(R u121 (R u90 Z1265 90) 121),Z2201,(R u121 Z3038 121)⟩,⟨Z764,Z1476,Z2368,Z3323⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3595,(R u36 Z161 36),(R u36 Z161 36)⟩,Z995,Z1637,(R u36 Z2653 36)⟩,⟨⟨Z493,Z3828,Z493,Z493⟩,(R u71 Z1161 71),Z2052,Z2843⟩,⟨Z653,(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2236,(R u121 Z3137 121)⟩,⟨Z796,Z1515,(R Z2406 u39 39),Z3382⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3665,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1046 u5 5),(R u36 Z1728 36),(R u101 Z2746 101)⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,Z1196,(R u121 Z2106 121),(R u57 Z2915 57)⟩,⟨Z688,Z1379,Z2299,Z3211⟩,⟨(R u1 Z827 1),Z1542,Z2463,Z3433⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3718,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1076,(R u36 Z1842 36),Z2780⟩,⟨⟨Z574,Z3998,Z574,Z574⟩,Z1222,Z2158,(R u121 Z2940 121)⟩,⟨(R u7 Z725 7),(R u90 Z1422 90),Z2342,Z3263⟩,⟨Z922,Z1580,(R u57 Z2497 57),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z966 u67 67),Z1604,Z2618⟩,⟨⟨Z455,Z3786,Z455,Z455⟩,(R Z1128 u82 82),(R u101 Z1939 101),Z2806⟩,⟨⟨Z631,(R (R Z4150 u60 60) u124 124),Z631,Z631⟩,(R u121 Z1274 121),Z2219,Z3105⟩,⟨Z772,Z1496,Z2372,Z3328⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3616,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,(R (R Z1018 u82 82) u116 116),Z1649,Z2660⟩,⟨⟨Z500,Z3837,Z500,Z500⟩,(R u71 Z1169 71),(R (R Z2060 u100 100) u103 103),Z2859⟩,⟨Z661,Z1349,Z2253,(R u121 Z3144 121)⟩,⟨Z800,Z1528,Z2414,Z3388⟩⟩,⟨⟨⟨Z334,Z3674,Z334,Z334⟩,Z1054,Z1755,Z2758⟩,⟨⟨(R Z541 u67 67),Z3886,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1200,Z2126,(R u57 Z2920 57)⟩,⟨Z700,Z1390,(R u101 Z2311 101),Z3237⟩,⟨(R u65 Z851 65),Z1550,Z2470,Z3439⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3733,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1083,(R u101 Z1891 101),Z2786⟩,⟨⟨Z587,Z4043,Z587,Z587⟩,Z1226,(R Z2167 u122 122),(R u57 Z2951 57)⟩,⟨(R u71 Z739 71),Z1428,Z2347,(R u64 Z3272 64)⟩,⟨Z930,Z1584,Z2559,Z3510⟩⟩⟩,⟨⟨⟨⟨Z141,Z3578,Z141,Z141⟩,Z974,(R u64 Z1613 64),(R (R Z2641 u113 113) u116 116)⟩,⟨⟨Z470,Z3801,Z470,Z470⟩,(R u7 Z1139 7),Z2011,(R Z2829 u39 39)⟩,⟨⟨Z641,(R (R Z4162 u60 60) u124 124),Z641,Z641⟩,(R u121 Z1280 121),Z2223,(R u57 Z3112 57)⟩,⟨Z777,Z1500,Z2377,Z3336⟩⟩,⟨⟨⟨Z267,Z3651,Z267,Z267⟩,(R (R Z1022 u82 82) u116 116),(R Z1656 u128 128),(R u37 Z2710 37)⟩,⟨⟨(R Z515 u3 3),Z3861,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1175 71),(R u57 Z2074 57),Z2889⟩,⟨Z673,Z1362,(R (R Z2274 u100 100) u124 124),Z3183⟩,⟨Z804,(R u90 Z1532 90),Z2427,Z3401⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3703,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1062,(R u36 Z1773 36),Z2765⟩,⟨⟨Z554,(R (R Z3957 u60 60) u124 124),Z554,Z554⟩,Z1210,Z2141,(R u57 Z2925 57)⟩,⟨Z705,Z1394,(R u101 Z2320 101),Z3255⟩,⟨Z871,Z1556,Z2479,Z3456⟩⟩,⟨⟨⟨(R u65 Z418 65),Z3754,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1095,Z1905,Z2792⟩,⟨⟨Z594,(R (R Z4047 u60 60) u124 124),Z594,Z594⟩,Z1232,Z2177,(R u57 Z3010 57)⟩,⟨(R u71 Z746 71),Z1437,Z2356,(R u64 Z3279 64)⟩,⟨(R Z940 u3 3),Z1589,Z2564,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u36 Z157 36),Z3589,(R u36 Z157 36),(R u36 Z157 36)⟩,Z989,Z1627,(R Z2646 u113 113)⟩,⟨⟨Z479,Z3823,Z479,Z479⟩,(R u7 Z1148 7),(R u36 Z2029 36),Z2836⟩,⟨(R Z649 u69 69),(R u90 Z1326 90),(R u36 Z2228 36),(R u57 Z3123 57)⟩,⟨Z790,Z1508,Z2389,Z3341⟩⟩,⟨⟨⟨Z293,Z3656,Z293,Z293⟩,Z1032,(R u36 Z1723 36),(R u101 Z2729 101)⟩,⟨⟨Z523,Z3874,Z523,Z523⟩,Z1187,(R u121 Z2093 121),(R Z2909 u128 128)⟩,⟨Z678,Z1366,(R u37 Z2285 37),(R (R Z3206 u122 122) u128 128)⟩,⟨Z810,(R u90 Z1537 90),Z2435,Z3424⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3712,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1072 u69 69),(R u36 Z1822 36),Z2771⟩,⟨⟨Z570,Z3976,Z570,Z570⟩,Z1217,Z2148,(R u57 Z2929 57)⟩,⟨(R u7 Z716 7),Z1411,Z2335,(R Z3259 u128 128)⟩,⟨Z883,Z1560,(R Z2486 u128 128),Z3477⟩⟩,⟨⟨⟨(R u65 Z431 65),Z3763,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1101,(R u37 Z1915 37),Z2796⟩,⟨⟨Z598,(R (R Z4076 u60 60) u124 124),Z598,Z598⟩,(R u57 Z1250 57),Z2194,(R u57 Z3014 57)⟩,⟨Z754,Z1469,Z2362,(R u64 (R Z3289 u60 60) 64)⟩,⟨Z948,Z1594,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,Z1601,Z2594⟩,⟨⟨Z447,Z3782,Z447,Z447⟩,(R Z1125 u82 82),(R u101 Z1936 101),Z2802⟩,⟨⟨Z626,Z4143,Z626,Z626⟩,(R u121 (R u90 Z1268 90) 121),Z2214,(R u121 Z3039 121)⟩,⟨Z769,Z1481,Z2369,Z3324⟩⟩,⟨⟨⟨Z184,Z3596,Z184,Z184⟩,Z996,Z1638,Z2654⟩,⟨⟨Z496,Z3830,Z496,Z496⟩,(R u71 Z1163 71),Z2053,Z2850⟩,⟨Z654,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R u36 Z2238 36),(R u121 Z3138 121)⟩,⟨Z797,Z1516,Z2409,Z3384⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3666,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1050,Z1729,(R Z2748 u113 113)⟩,⟨⟨Z535,Z3879,Z535,Z535⟩,Z1197,(R u121 Z2109 121),(R u57 Z2916 57)⟩,⟨Z689,Z1384,(R u101 Z2304 101),(R u64 Z3219 64)⟩,⟨(R u1 Z830 1),(R u90 Z1543 90),Z2465,Z3434⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3721,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1077,(R u36 Z1843 36),Z2781⟩,⟨⟨Z577,Z4000,Z577,Z577⟩,Z1223,Z2161,(R u121 Z2941 121)⟩,⟨Z728,(R u90 Z1423 90),Z2344,(R u64 Z3266 64)⟩,⟨Z924,Z1581,(R u57 Z2499 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3574,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z968 u67 67),Z1605,Z2619⟩,⟨⟨Z458,Z3789,Z458,Z458⟩,Z1129,(R u101 Z1940 101),Z2813⟩,⟨⟨Z632,Z4151,Z632,Z632⟩,(R u121 Z1276 121),Z2220,(R u57 Z3106 57)⟩,⟨Z773,Z1497,Z2374,Z3330⟩⟩,⟨⟨⟨Z247,Z3619,Z247,Z247⟩,(R (R Z1019 u82 82) u116 116),Z1653,(R u36 Z2663 36)⟩,⟨⟨Z503,Z3840,Z503,Z503⟩,(R u71 Z1171 71),Z2064,Z2862⟩,⟨Z663,Z1352,Z2256,(R u121 Z3149 121)⟩,⟨Z801,Z1529,Z2415,Z3390⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3675,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1056,(R (R (R Z1760 u66 66) u97 97) u100 100),Z2760⟩,⟨⟨(R Z544 u67 67),Z3888,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1205,Z2138,(R u57 Z2922 57)⟩,⟨Z701,Z1391,(R u101 Z2313 101),Z3251⟩,⟨(R (R Z859 u82 82) u113 113),Z1553,Z2472,Z3451⟩⟩,⟨⟨⟨(R u1 Z405 1),Z3739,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1088,(R u101 Z1892 101),Z2788⟩,⟨⟨Z588,Z4044,Z588,Z588⟩,Z1227,(R Z2168 u122 122),(R u57 Z2952 57)⟩,⟨(R u71 Z740 71),(R u90 Z1431 90),Z2348,(R u64 Z3273 64)⟩,⟨Z932,Z1585,Z2560,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u36 Z154 36),Z3579,(R u36 Z154 36),(R u36 Z154 36)⟩,Z977,(R u64 Z1616 64),(R (R Z2642 u113 113) u116 116)⟩,⟨⟨(R u90 Z472 90),Z3808,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u7 Z1141 7),(R u36 Z2022 36),(R Z2830 u39 39)⟩,⟨⟨Z644,Z4163,Z644,Z644⟩,(R u90 Z1315 90),Z2224,(R u57 Z3116 57)⟩,⟨Z780,Z1502,Z2379,Z3337⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3652,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1023,(R Z1657 u128 128),(R u37 Z2716 37)⟩,⟨⟨(R Z519 u3 3),Z3866,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1182,(R u57 Z2076 57),Z2901⟩,⟨Z675,Z1363,(R (R Z2275 u100 100) u124 124),Z3193⟩,⟨Z805,(R u90 Z1533 90),(R Z2430 u103 103),Z3403⟩⟩,⟨⟨⟨Z360,Z3707,Z360,Z360⟩,Z1064,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2766⟩,⟨⟨Z564,Z3961,Z564,Z564⟩,Z1212,Z2142,(R u57 Z2926 57)⟩,⟨(R u7 Z710 7),Z1399,(R u101 Z2322 101),Z3256⟩,⟨Z876,Z1557,(R Z2482 u128 128),Z3458⟩⟩,⟨⟨⟨(R u65 Z424 65),Z3756,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1097,(R u37 Z1910 37),Z2793⟩,⟨⟨Z595,Z4057,Z595,Z595⟩,Z1233,Z2191,(R u57 Z3011 57)⟩,⟨(R u71 Z748 71),(R Z1445 u124 124),Z2358,(R u64 Z3280 64)⟩,⟨Z944,Z1590,Z2565,Z3524⟩⟩⟩,⟨⟨⟨⟨Z158,Z3591,Z158,Z158⟩,Z992,Z1633,Z2648⟩,⟨⟨(R u90 Z482 90),Z3824,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u7 Z1149 7),(R u36 Z2030 36),Z2837⟩,⟨(R Z650 u69 69),(R (R u90 (R Z1336 u82 82) 90) u122 122),Z2230,(R u57 Z3124 57)⟩,⟨Z791,Z1509,Z2394,Z3372⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3658,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1034,(R u36 Z1724 36),(R u101 Z2734 101)⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,Z1193,(R u121 Z2096 121),(R (R Z2910 u116 116) u128 128)⟩,⟨Z679,Z1367,(R u37 Z2290 37),(R (R Z3207 u122 122) u128 128)⟩,⟨Z811,(R u90 Z1538 90),(R u64 Z2443 64),Z3425⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3713,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1073 u69 69),(R u36 Z1825 36),Z2772⟩,⟨⟨Z571,(R (R Z3977 u60 60) u124 124),Z571,Z571⟩,Z1219,Z2150,(R u121 Z2935 121)⟩,⟨(R u7 Z719 7),(R (R Z1417 u26 26) u60 60),Z2336,(R Z3260 u128 128)⟩,⟨Z917,Z1564,(R Z2487 u128 128),Z3479⟩⟩,⟨⟨⟨Z436,Z3775,Z436,Z436⟩,Z1102,Z1931,Z2797⟩,⟨⟨Z599,Z4078,Z599,Z599⟩,(R u57 Z1251 57),Z2195,(R u57 Z3015 57)⟩,⟨Z758,Z1470,Z2365,Z3319⟩,⟨Z950,Z1595,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3546,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z961,Z1602,Z2615⟩,⟨⟨Z451,Z3783,Z451,Z451⟩,Z1126,(R u101 Z1937 101),Z2803⟩,⟨⟨Z628,(R (R Z4144 u60 60) u124 124),Z628,Z628⟩,(R u121 (R u90 Z1270 90) 121),Z2217,(R u121 Z3040 121)⟩,⟨Z770,Z1494,Z2370,Z3325⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3614,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,Z1002,Z1643,(R u36 Z2657 36)⟩,⟨⟨Z497,Z3833,Z497,Z497⟩,(R u71 Z1165 71),Z2057,(R Z2855 u103 103)⟩,⟨Z656,Z1341,(R u36 Z2241 36),(R u121 Z3142 121)⟩,⟨Z798,Z1520,Z2411,Z3385⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3668,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,Z1730,Z2753⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,Z1198,(R Z2112 u97 97),(R u57 Z2917 57)⟩,⟨Z694,Z1388,(R u101 Z2307 101),(R u64 Z3220 64)⟩,⟨Z833,(R u90 Z1544 90),Z2466,Z3436⟩⟩,⟨⟨⟨Z386,Z3722,Z386,Z386⟩,Z1079,(R u36 Z1844 36),Z2783⟩,⟨⟨Z583,(R (R Z4014 u60 60) u124 124),Z583,Z583⟩,Z1224,(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨(R u71 Z733 71),Z1425,Z2345,(R u64 Z3267 64)⟩,⟨Z926,Z1582,(R u57 Z2503 57),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3575,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z969 u67 67),Z1606,Z2620⟩,⟨⟨Z467,Z3791,Z467,Z467⟩,(R u7 Z1132 7),(R u101 Z1941 101),Z2817⟩,⟨⟨Z635,(R (R Z4155 u60 60) u124 124),Z635,Z635⟩,(R u121 Z1277 121),Z2221,(R u57 Z3110 57)⟩,⟨Z774,Z1498,Z2375,Z3332⟩⟩,⟨⟨⟨Z261,Z3620,Z261,Z261⟩,(R (R Z1020 u82 82) u116 116),(R Z1654 u128 128),(R u36 Z2666 36)⟩,⟨⟨Z509,Z3841,Z509,Z509⟩,(R u71 Z1172 71),(R u57 Z2067 57),Z2882⟩,⟨Z665,Z1353,Z2262,(R u121 Z3150 121)⟩,⟨Z802,Z1530,Z2418,Z3394⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3689,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1058,(R (R (R Z1761 u66 66) u97 97) u100 100),Z2762⟩,⟨⟨(R Z545 u67 67),Z3889,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1206,Z2139,(R u57 Z2923 57)⟩,⟨Z702,Z1392,(R u101 Z2316 101),Z3252⟩,⟨Z865,Z1554,Z2474,Z3452⟩⟩,⟨⟨⟨Z410,Z3746,Z410,Z410⟩,Z1092,(R u101 Z1901 101),Z2790⟩,⟨⟨Z592,Z4045,Z592,Z592⟩,Z1228,(R Z2169 u122 122),(R u57 Z2954 57)⟩,⟨(R u71 Z742 71),(R u90 Z1432 90),Z2349,(R u64 Z3274 64)⟩,⟨Z935,Z1586,Z2562,Z3514⟩⟩⟩,⟨⟨⟨⟨Z155,Z3585,Z155,Z155⟩,Z978,(R u64 Z1619 64),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u90 Z476 90),Z3809,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u7 Z1145 7),(R u36 Z2023 36),Z2833⟩,⟨⟨(R Z646 u69 69),(R (R Z4165 u60 60) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u90 Z1317 90),(R u36 Z2225 36),(R u57 Z3117 57)⟩,⟨Z787,Z1503,Z2380,Z3338⟩⟩,⟨⟨⟨Z287,Z3653,Z287,Z287⟩,Z1025,(R Z1658 u128 128),(R u37 Z2719 37)⟩,⟨⟨Z520,Z3868,Z520,Z520⟩,Z1183,(R u57 Z2080 57),(R (R Z2906 u116 116) u128 128)⟩,⟨Z676,Z1364,Z2276,Z3204⟩,⟨Z806,Z1534,(R Z2432 u103 103),Z3405⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3708,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1067,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2768⟩,⟨⟨Z568,Z3963,Z568,Z568⟩,Z1213,Z2143,(R u57 Z2927 57)⟩,⟨(R u7 Z713 7),Z1400,Z2325,Z3257⟩,⟨Z877,Z1558,(R Z2484 u128 128),Z3467⟩⟩,⟨⟨⟨(R u65 Z427 65),Z3757,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1098,(R u37 Z1911 37),Z2794⟩,⟨⟨Z596,(R (R Z4062 u60 60) u124 124),Z596,Z596⟩,Z1235,Z2192,(R u57 Z3012 57)⟩,⟨(R u71 Z749 71),Z1447,Z2359,(R u64 Z3284 64)⟩,⟨Z945,Z1591,Z2566,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),Z3593,(R u36 Z159 36),(R u36 Z159 36)⟩,Z993,Z1634,(R u36 Z2650 36)⟩,⟨⟨(R u90 Z485 90),Z3825,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1151,(R Z2035 u39 39),Z2839⟩,⟨(R Z651 u69 69),(R (R u90 Z1337 90) u122 122),(R u36 Z2232 36),(R u121 Z3132 121)⟩,⟨Z794,Z1510,Z2401,Z3373⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3660,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1038,(R u36 Z1726 36),(R u101 Z2736 101)⟩,⟨⟨Z526,Z3876,Z526,Z526⟩,Z1194,(R u121 Z2100 121),(R (R Z2911 u116 116) u128 128)⟩,⟨Z681,Z1372,(R u37 Z2291 37),(R Z3209 u122 122)⟩,⟨(R u1 Z814 1),(R u90 Z1539 90),Z2457,Z3427⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3715,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1074 u69 69),(R u36 Z1828 36),Z2773⟩,⟨⟨Z572,Z3995,Z572,Z572⟩,Z1220,Z2152,(R u121 Z2937 121)⟩,⟨(R u7 Z720 7),(R (R Z1418 u26 26) u60 60),Z2339,(R Z3261 u128 128)⟩,⟨Z919,Z1565,(R u57 Z2490 57),Z3500⟩⟩,⟨⟨⟨Z440,Z3776,Z440,Z440⟩,Z1112,(R u101 Z1932 101),Z2798⟩,⟨⟨Z602,(R (R Z4137 u60 60) u124 124),Z602,Z602⟩,(R u57 Z1253 57),Z2196,(R u121 Z3036 121)⟩,⟨Z759,Z1472,Z2366,Z3321⟩,⟨Z952,Z1597,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z964 u67 67),Z1603,Z2616⟩,⟨⟨Z453,Z3784,Z453,Z453⟩,(R Z1127 u82 82),(R u101 Z1938 101),Z2804⟩,⟨⟨Z629,Z4145,Z629,Z629⟩,(R u121 (R u90 Z1271 90) 121),Z2218,(R u121 Z3041 121)⟩,⟨Z771,Z1495,Z2371,Z3327⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3615,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,(R Z1017 u82 82),Z1644,(R u36 Z2659 36)⟩,⟨⟨Z499,Z3835,Z499,Z499⟩,(R u71 Z1167 71),(R (R Z2059 u100 100) u103 103),(R Z2858 u103 103)⟩,⟨Z657,Z1346,Z2250,(R u121 Z3143 121)⟩,⟨Z799,(R u90 Z1527 90),Z2412,Z3386⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3670,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1053,Z1732,Z2754⟩,⟨⟨(R Z540 u67 67),Z3882,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1199,Z2117,(R u57 Z2918 57)⟩,⟨Z699,Z1389,(R u101 Z2310 101),Z3231⟩,⟨(R u65 Z849 65),(R u90 Z1545 90),Z2468,Z3437⟩⟩,⟨⟨⟨(R u1 Z392 1),Z3724,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1080,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2784⟩,⟨⟨Z586,Z4042,Z586,Z586⟩,Z1225,(R Z2166 u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨(R u71 Z736 71),Z1426,Z2346,(R u64 Z3268 64)⟩,⟨Z928,Z1583,Z2541,Z3509⟩⟩⟩,⟨⟨⟨⟨Z61,Z3577,Z61,Z61⟩,Z970,(R u64 Z1610 64),Z2638⟩,⟨⟨(R u90 Z469 90),Z3792,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u7 Z1135 7),Z1957,Z2824⟩,⟨⟨Z638,(R (R Z4159 u60 60) u124 124),Z638,Z638⟩,(R u121 Z1279 121),Z2222,(R u57 Z3111 57)⟩,⟨Z775,Z1499,Z2376,Z3335⟩⟩,⟨⟨⟨Z264,Z3644,Z264,Z264⟩,(R Z1021 u116 116),(R Z1655 u128 128),Z2700⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,(R u71 Z1174 71),(R u57 Z2070 57),Z2888⟩,⟨Z670,Z1358,(R (R Z2273 u100 100) u124 124),Z3158⟩,⟨Z803,(R u90 Z1531 90),Z2420,Z3397⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3690,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1060,Z1765,Z2764⟩,⟨⟨Z546,Z3945,Z546,Z546⟩,Z1209,Z2140,(R u57 Z2924 57)⟩,⟨Z704,Z1393,(R u101 Z2317 101),Z3253⟩,⟨Z868,Z1555,Z2476,Z3454⟩⟩,⟨⟨⟨(R u65 Z415 65),Z3752,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1094,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2791⟩,⟨⟨Z593,Z4046,Z593,Z593⟩,Z1231,Z2170,Z2999⟩,⟨(R u71 Z745 71),(R u90 Z1434 90),Z2351,(R u64 Z3278 64)⟩,⟨(R Z938 u3 3),Z1588,Z2563,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u36 Z156 36),Z3586,(R u36 Z156 36),(R u36 Z156 36)⟩,Z979,(R u64 Z1626 64),(R (R Z2644 u113 113) u116 116)⟩,⟨⟨(R u90 Z478 90),Z3816,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u7 Z1146 7),(R u36 Z2028 36),Z2834⟩,⟨⟨(R Z647 u69 69),(R (R Z4166 u60 60) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 Z1320 90),Z2227,(R u57 Z3118 57)⟩,⟨Z788,Z1504,Z2382,Z3339⟩⟩,⟨⟨⟨Z288,Z3654,Z288,Z288⟩,Z1028,Z1712,Z2722⟩,⟨⟨Z522,Z3873,Z522,Z522⟩,Z1184,(R Z2086 u33 33),(R (R Z2907 u116 116) u128 128)⟩,⟨Z677,Z1365,(R u37 Z2281 37),(R (R Z3205 u122 122) u128 128)⟩,⟨Z807,Z1536,(R Z2434 u103 103),Z3410⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3710,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1070 u69 69),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2770⟩,⟨⟨Z569,Z3973,Z569,Z569⟩,Z1215,Z2147,(R u57 Z2928 57)⟩,⟨(R u7 Z714 7),Z1402,Z2329,(R Z3258 u128 128)⟩,⟨Z880,Z1559,(R Z2485 u128 128),Z3469⟩⟩,⟨⟨⟨(R u65 Z428 65),Z3760,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1100,(R u37 Z1912 37),Z2795⟩,⟨⟨Z597,Z4063,Z597,Z597⟩,(R u57 Z1248 57),Z2193,(R u57 Z3013 57)⟩,⟨(R u71 Z751 71),Z1468,Z2361,(R u64 (R Z3285 u60 60) 64)⟩,⟨Z947,Z1592,Z2567,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u36 Z160 36),Z3594,(R u36 Z160 36),(R u36 Z160 36)⟩,Z994,Z1635,Z2651⟩,⟨⟨(R Z488 u66 66),Z3827,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u71 Z1158 71),Z2051,Z2841⟩,⟨Z652,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u36 Z2234 36),(R u121 Z3136 121)⟩,⟨Z795,Z1514,(R Z2404 u39 39),Z3375⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3663,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1041,(R u36 Z1727 36),(R u101 Z2742 101)⟩,⟨⟨Z529,Z3877,Z529,Z529⟩,Z1195,(R u121 Z2102 121),(R u57 Z2914 57)⟩,⟨Z685,Z1373,(R u37 Z2294 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u1 Z823 1),Z1541,Z2462,Z3432⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3716,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1075 u69 69),(R u36 Z1839 36),Z2776⟩,⟨⟨Z573,(R (R Z3996 u60 60) u124 124),Z573,Z573⟩,Z1221,Z2156,(R u121 Z2938 121)⟩,⟨(R u7 Z722 7),(R u90 Z1421 90),Z2341,(R Z3262 u128 128)⟩,⟨Z921,Z1566,(R u57 Z2493 57),Z3501⟩⟩,⟨⟨⟨Z441,Z3778,Z441,Z441⟩,(R Z1123 u82 82),(R u101 Z1933 101),Z2799⟩,⟨⟨Z605,Z4140,Z605,Z605⟩,(R u57 Z1254 57),Z2197,(R u121 Z3037 121)⟩,⟨Z761,Z1475,Z2367,Z3322⟩,⟨Z954,Z1598,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
