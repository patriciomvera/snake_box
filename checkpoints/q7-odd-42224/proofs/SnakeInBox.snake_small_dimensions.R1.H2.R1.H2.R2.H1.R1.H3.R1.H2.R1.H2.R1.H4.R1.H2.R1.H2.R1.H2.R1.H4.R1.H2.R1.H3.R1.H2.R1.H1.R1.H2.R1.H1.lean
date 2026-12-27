import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2483201 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 1761367) (lf 1957999)) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (lf 91880723694654925561987088) (lf 105181121517887267174711324) (lf 2056439)) (node (lf 102815008776339) (lf 12148121757) (lf 9445746397715736690848) (lf 16980599021)) (node (lf 123708011454621) (lf 1925339) (lf 7584161893) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (lf 1053937981860438178) (lf 5973401685) (lf 140203773485231)) (node (node (lf 15944596496389) (lf 138548666662936) (lf 15944596496389) (lf 15944596496389)) (lf 8855301943827497320592) (lf 9298167940976811278492) (lf 8389566549)) (node (lf 10478164982626875817996) (lf 140200686117051) (lf 57731139264581) (lf 140204310388927)) (node (lf 15235080355) (lf 8707854109071898083468) (lf 7315742763) (lf 3490065))) (node (node (node (lf 83572548509828) (lf 3309933) (lf 83572548509828) (lf 83572548509828)) (lf 15906250925) (lf 123709622493337) (lf 141303419363565)) (node (node (lf 117110136316053) (lf 125355869110316) (lf 117110136316053) (lf 117110136316053)) (lf 12148056213) (lf 123710025195679) (lf 974953)) (node (lf 6375596055) (lf 1153027620231053472) (lf 1062977070778040484) (lf 8658083905)) (node (lf 125906229436579) (lf 5839167571) (lf 68727060930667) (lf 3178801))) (node (node (node (lf 11678236816) (lf 3252619) (lf 11678236816) (lf 11678236816)) (lf 12819243183) (lf 14698569883) (lf 9445818463007429755056)) (node (node (lf 119307280507017) (lf 1966192) (lf 119307280507017) (lf 119307280507017)) (lf 11585104749883086422042) (lf 106390194929469984315408416) (lf 16980599003)) (node (lf 35736342732817) (lf 179227241136199) (lf 9076870068535266394278) (lf 141304358904001)) (node (lf 127005338443943) (lf 102762974726248130400632852) (lf 132507057873069) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 119311441748167) (lf 62129856897071)) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 139103053766869) (lf 2056419)) (node (lf 837756402579759250) (lf 1135012671697289372) (lf 7181475939) (lf 16980484317)) (node (lf 123708011454609) (lf 6241755205) (lf 7047258153) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (lf 26941055131685) (lf 5973401625) (lf 1144046262788341934)) (node (node (lf 46732801187861) (lf 1376296) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 53332690034775) (lf 7852433461)) (node (lf 14832345243) (lf 140200551866527) (lf 107598678076773038304280612) (lf 9445881521099734106302)) (node (lf 29140078338083) (lf 62128917192781) (lf 109412288176133265261609002) (lf 3440925))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (lf 8707655931444491223180) (lf 6376104027) (lf 132507191877809)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 3557105689) (lf 140202699612375) (lf 2056315)) (node (lf 12819112095) (lf 6778691653) (lf 1062977070777794724) (lf 8658067553)) (node (lf 99517145063557) (lf 5839151123) (lf 68726792478765) (lf 3522869))) (node (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452267) (lf 68725987057755) (lf 958547)) (node (node (lf 972865490711134356) (lf 125356808634426) (lf 972865490711134356) (lf 972865490711134356)) (lf 12953542829) (lf 123710025179345) (lf 17114816699)) (node (lf 87045020344130017658339344) (lf 4765294601) (lf 9076870067985174806694) (lf 141304224555201)) (node (lf 2751782949) (lf 119311307530389) (lf 132507057823949) (lf 3457353)))) (node (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (lf 58827831877675) (lf 9076798002144061571270) (lf 13503584177088541573166)) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (lf 132503030833321) (lf 123709890928797) (lf 1859763)) (node (lf 1286173) (lf 69823350956091) (lf 15504023779) (lf 69826438225983)) (node (lf 2886000675) (lf 14832771277) (lf 132506789404901) (lf 3293449))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 59926403915789) (lf 5973385241) (lf 62129856946225)) (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 69825498701855) (lf 974935)) (node (lf 121506572181645) (lf 1144019321196232862) (lf 107598678076773038304034852) (lf 9408965512754617893054)) (node (lf 55528357437477) (lf 12396716473473078755344) (lf 15906726059) (lf 3522851))) (node (node (node (lf 774704907479523460) (lf 3408241) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449485359) (lf 6376087579) (lf 141303419347153)) (node (node (lf 118207768879251) (lf 138550545711156) (lf 118207768879251) (lf 118207768879251)) (lf 532505) (lf 1008928926708973726) (lf 8389615675)) (node (lf 14966579355) (lf 11953940565911115702276) (lf 108203214782563847118798886) (lf 8657969249)) (node (lf 125906229436549) (lf 14295916691) (lf 68727060930605) (lf 3522875))) (node (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (lf 8781505959783715651750) (lf 68725987057749) (lf 974899)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 12550840477) (lf 141302345474265) (lf 70926889492573)) (node (lf 106113677910169) (lf 12101532535098593296452) (lf 7047274597) (lf 3227907)) (node (lf 128104984289447) (lf 121510599237781) (lf 132507057627309) (lf 3260747)))) (node (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (lf 129205167038635) (lf 9076798002144061472918) (lf 132507192058031)) (node (node (lf 15944596496403) (lf 105563317338136) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607913) (lf 139103053717709) (lf 958565)) (node (lf 18143888187405) (lf 69823216705567) (lf 15504007331) (lf 115457138711704186097745982)) (node (lf 11208532131) (lf 13758931085) (lf 131957033582820) (lf 3244303))) (node (node (node (lf 84122371432581) (lf 3424615) (lf 84122371432581) (lf 84122371432581)) (lf 11068532857727317475340) (lf 729113) (lf 111225898279995991999184944)) (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 3557187605) (lf 12913288357932669026334) (lf 17114783975)) (node (lf 2214846491) (lf 8657575985) (lf 130307766132901) (lf 70927023841377)) (node (lf 55528894275589) (lf 131956429430988) (lf 15772442795) (lf 3326247))) (node (node (node (lf 148437157003280) (lf 3506545) (lf 148437157003280) (lf 148437157003280)) (lf 7449468967) (lf 16846135515) (lf 9445818464107210014896)) (node (node (lf 117658348609682) (lf 1753174) (lf 117658348609682) (lf 117658348609682)) (lf 11584834533905444192282) (lf 53332689952801) (lf 8255266875)) (node (lf 8191210140627843104918) (lf 116561924366468) (lf 128108608643239) (lf 141304359002353)) (node (lf 56628003266595) (lf 1744981) (lf 68726792233005) (lf 3440961))) (node (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (lf 62125695672361) (lf 68725987057693) (lf 811091)) (node (node (lf 50029725442067) (lf 131956697071716) (lf 50029725442067) (lf 50029725442067)) (lf 16980123829) (lf 9445746397716005191888) (lf 14020102025499227553884)) (node (lf 106113677893785) (lf 876635) (lf 860263) (lf 3326211)) (node (lf 128104447385737) (lf 990910679573217428) (lf 9298240007368016167084) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 286725) (lf 286725)) (lf 1044928033423917192) (lf 103367511432038939215151174) (lf 62129856929895)) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (lf 97318524526761) (lf 123709890978005) (lf 2023651)) (node (lf 120407194820755) (lf 16980025517) (lf 9445746396616225063072) (lf 16980599005)) (node (lf 106113677861009) (lf 15705260236) (lf 62129454227497) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430763) (lf 6510288983) (lf 140203773452463)) (node (node (lf 46731190542357) (lf 1277980) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 9298154428528259072156) (lf 8389566517)) (node (lf 10478164980977407000588) (lf 140200686117039) (lf 57731139018789) (lf 140204310257855)) (node (lf 12013887651) (lf 1712209) (lf 7449960547) (lf 3522835))) (node (node (node (lf 92368641532036) (lf 3162479) (lf 92368641532036) (lf 92368641532036)) (lf 11611185293) (lf 123159866687700) (lf 132507192107217)) (node (node (lf 117110136283269) (lf 1474612) (lf 117110136283269) (lf 117110136283269)) (lf 99517749035156) (lf 140202833862871) (lf 974937)) (node (lf 6375858207) (lf 1613893) (lf 8707908163813707907236) (lf 70927023743073)) (node (lf 99517413531813) (lf 6107603027) (lf 62129722712109) (lf 3424565))) (node (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 9224371956933029675162) (lf 974965)) (node (node (lf 88520954912905) (lf 2064508) (lf 88520954912905) (lf 88520954912905)) (lf 12819325099) (lf 123710025212121) (lf 16980598971)) (node (lf 53328528777233) (lf 1753287) (lf 8781695141208057757862) (lf 141304358772929)) (node (lf 95668787273890) (lf 102762974708232082422267924) (lf 139104127639781) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 122610110881991) (lf 69826572574767)) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (lf 132504104607919) (lf 121510733455517) (lf 2056403)) (node (lf 981886983952629915) (lf 1135009372759752860) (lf 6778806307) (lf 1153060609606910172)) (node (lf 7084274890716363292816) (lf 7315497029) (lf 925801) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (lf 26941055082509) (lf 6510288981) (lf 1144045712696983726)) (node (node (lf 83418980840614172431630340) (lf 102265856147496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12550840499) (lf 69825498701915) (lf 2023543)) (node (lf 10805813397) (lf 864796144299262110) (lf 107598382910851810972958756) (lf 9445881521099733975230)) (node (lf 55528357404707) (lf 7584096337) (lf 16040960235) (lf 3522845))) (node (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (lf 3288719403) (lf 6241869907) (lf 141303419347177)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 434217) (lf 122610245099679) (lf 8523849851)) (node (lf 14966595743) (lf 5704818693) (lf 1892455) (lf 8658067521)) (node (lf 125906229469349) (lf 12470404365078758055954) (lf 68727060930661) (lf 3309881))) (node (node (node (lf 9731940489) (lf 3473785) (lf 9731940489) (lf 9731940489)) (lf 12819226791) (lf 53332555816989) (lf 1007735)) (node (node (lf 972861642219094152) (lf 116561118134336) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953542813) (lf 123710025179297) (lf 16846250171)) (node (lf 88521357631641) (lf 5973352519) (lf 1908841) (lf 141303419248833)) (node (lf 3288670247) (lf 121510330785941) (lf 132507057823917) (lf 3490121)))) (node (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (lf 10994736874783114616866) (lf 8191327264458147414166) (lf 132507192090855)) (node (node (lf 12013756563) (lf 98966247473176) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 139103322218701) (lf 1728691)) (node (lf 18143888236565) (lf 69823350956079) (lf 15772459235) (lf 115457138711704186634747998)) (node (lf 3422871587) (lf 15906513101) (lf 128108608659625) (lf 3326217))) (node (node (node (lf 1677795333) (lf 3539301) (lf 1677795333) (lf 1677795333)) (lf 11068262641749675245580) (lf 794713) (lf 62129856913489)) (node (node (lf 117108525670547) (lf 125355600674856) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 69825364451415) (lf 8523800679)) (node (lf 14832345237) (lf 1581121) (lf 128108474425509) (lf 2105473)) (node (lf 29140078338053) (lf 132506252353741) (lf 16040943843) (lf 3211559))) (node (node (node (lf 918820095555379332) (lf 3441009) (lf 918820095555379332) (lf 918820095555379332)) (lf 3154468903) (lf 104576584825608357357961242) (lf 141303419347121)) (node (node (lf 118208171548823) (lf 1523770) (lf 118208171548823) (lf 118208171548823)) (lf 335897) (lf 1144037465621479582) (lf 8523833451)) (node (lf 12819095703) (lf 125908377247941) (lf 108203214755541699262988326) (lf 8657969217)) (node (lf 6641602578041397330052) (lf 14698602707) (lf 62129722466349) (lf 3277119))) (node (node (node (lf 14026940553) (lf 3219847) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 53332555767837) (lf 1007715)) (node (node (lf 17044376608787) (lf 117661971955796) (lf 17044376608787) (lf 17044376608787)) (lf 16980074677) (lf 123709890961569) (lf 114852675792889672658419804)) (node (lf 123705863954585) (lf 12101532535097922191368) (lf 7584161895) (lf 3252619)) (node (lf 128104447402121) (lf 119311307415701) (lf 139104127590605) (lf 3293515)))) (node (node (node (node (lf 4630814725) (lf 3277151) (lf 4630814725) (lf 4630814725)) (lf 129204361715875) (lf 1777753) (lf 140203907735727)) (node (node (lf 29139004465171) (lf 116558433779736) (lf 29139004465171) (lf 29139004465171)) (lf 132503030800529) (lf 139103053717661) (lf 958549)) (node (lf 51129237020685) (lf 11732417495893935505438) (lf 15772442787) (lf 115457138711701987074490430)) (node (lf 11476967587) (lf 15906611405) (lf 128108541542568) (lf 3260687))) (node (node (node (lf 92918464454789) (lf 3457383) (lf 92918464454789) (lf 92918464454789)) (lf 11068532859376786243596) (lf 123709622509781) (lf 111225898279995991730552880)) (node (node (lf 117108525703317) (lf 98967589650476) (lf 117108525703317) (lf 117108525703317)) (lf 3557072917) (lf 12913288357382577635358) (lf 17114783959)) (node (lf 4228128799) (lf 11806492703664705503264) (lf 128108474179749) (lf 70927023841345)) (node (lf 95119098552483) (lf 123159329734800) (lf 9224444023324234498218) (lf 3309867))) (node (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 14832853147) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 1835104) (lf 1253401) (lf 1253401)) (lf 11585104751532957909034) (lf 106390194929471084095537232) (lf 8255135803)) (node (lf 1318945) (lf 125358017388676) (lf 131407277777063) (lf 141304359002337)) (node (lf 1324083581899038754) (lf 46734814781461) (lf 110016382146554406048989228) (lf 3506497))) (node (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 51132995575837) (lf 811059)) (node (node (lf 50031738724379) (lf 138553766936676) (lf 50031738724379) (lf 50031738724379)) (lf 12953428125) (lf 8302034753247350751392) (lf 14020088513050675347548)) (node (lf 123705863938201) (lf 181426532859980) (lf 7047274537) (lf 3350935)) (node (lf 128104984289417) (lf 972894631594852500) (lf 9298240007368015970476) (lf 3195219))))) (node (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (lf 1044931881915957384) (lf 103367511405016791359471638) (lf 69826572574827)) (node (node (lf 3422773267) (lf 3383707) (lf 3422773267) (lf 3422773267)) (lf 132503030849709) (lf 139103322218715) (lf 2023635)) (node (lf 120409073901723) (lf 16980025501) (lf 1859683) (lf 17249050861)) (node (lf 123705863905425) (lf 1679437) (lf 860261) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (lf 1053944579064422562) (lf 6510288983) (lf 1080995317913796782)) (node (node (lf 29139004465157) (lf 105563585773596) (lf 29139004465157) (lf 29139004465157)) (lf 3959857203) (lf 9298167940976408625308) (lf 7852564565)) (node (lf 10478164982626875768844) (lf 140200686117023) (lf 59930162274341) (lf 140203773386943)) (node (lf 8338730055520019054755) (lf 6510223437) (lf 8255299691) (lf 3227925))) (node (node (node (lf 24740957921293) (lf 3211631) (lf 24740957921293) (lf 24740957921293)) (lf 15906218149) (lf 119311374647448) (lf 132507192107185)) (node (node (lf 6641530511650192507012) (lf 102266661453876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362510361) (lf 123710025162911) (lf 1056857)) (node (lf 10805829787) (lf 5704884293) (lf 1044961022799544484) (lf 70927023611969)) (node (lf 95119098552453) (lf 5704933395) (lf 68726792478821) (lf 3473717))) (node (node (node (lf 5435957257) (lf 3408249) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 1810525) (lf 1007733)) (node (node (lf 119307280490633) (lf 2080894) (lf 119307280490633) (lf 119307280490633)) (lf 9224227823600260169882) (lf 123710025212113) (lf 17114816747)) (node (lf 53330676293661) (lf 1884359) (lf 9076843046387410583718) (lf 141304224686305)) (node (lf 126455515504802) (lf 102762974726248130400518164) (lf 130307900350637) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (lf 32438613270563) (lf 122610110881943) (lf 69826438324327)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 123709890928845) (lf 2056371)) (node (lf 981886983818403986) (lf 1564735) (lf 7181492323) (lf 2089087)) (node (lf 8265006124671624773776) (lf 7315628109) (lf 7584161833) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (lf 59926672416805) (lf 6510288981) (lf 1974385)) (node (node (lf 86321931657363) (lf 105564391079976) (lf 86321931657363) (lf 86321931657363)) (lf 12148170915) (lf 53332690034719) (lf 1040503)) (node (lf 14832378013) (lf 1144019871287689390) (lf 107598678058756990325784612) (lf 9445881521099197104318)) (node (lf 55528894275619) (lf 6510223377) (lf 15906726115) (lf 3178785))) (node (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 8255152219) (lf 132507057856721)) (node (node (lf 1252017190694215698) (lf 125356405981236) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 434201) (lf 140202699612319) (lf 8389615723)) (node (lf 10671579287) (lf 6778560517) (lf 61029942616103) (lf 70926889525345)) (node (lf 125905424130181) (lf 14430150867) (lf 62129722662957) (lf 3359035))) (node (node (node (lf 14026940557) (lf 3506553) (lf 14026940557) (lf 14026940557)) (lf 16040452263) (lf 51133398294557) (lf 974947)) (node (node (lf 972865490711134344) (lf 117660629778496) (lf 972865490711134344) (lf 972865490711134344)) (lf 16980123835) (lf 123710025113761) (lf 16846119099)) (node (lf 106113677910173) (lf 7047094343) (lf 62129454243941) (lf 3162371)) (node (lf 92919941079177) (lf 117112149942421) (lf 139104396091597) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (lf 96218878664867) (lf 9076798002144061571222) (lf 140203907735787)) (node (node (lf 7748434236364146507923) (lf 1245208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 123709890863261) (lf 1126035161941164210)) (node (lf 15944730714125) (lf 69823350956063) (lf 15369789603) (lf 115457138711704186634747966)) (node (lf 3422904355) (lf 14832738501) (lf 132506789404841) (lf 3162383))) (node (node (node (lf 2751537157) (lf 3359079) (lf 2751537157) (lf 2751537157)) (lf 11068532859376786292772) (lf 6510288921) (lf 70926084202577)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 837768498751226002) (lf 69825364418591) (lf 8523800663)) (node (lf 14832345229) (lf 4362592305) (lf 130307497681093) (lf 8658083965)) (node (lf 55528894341157) (lf 132505178579089) (lf 16846282987) (lf 3227943))) (node (node (node (lf 918828891648401540) (lf 3457393) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468971) (lf 14967087323) (lf 132507057660081)) (node (node (lf 86871620378770) (lf 1572928) (lf 86871620378770) (lf 86871620378770)) (lf 1405158271601672216) (lf 1144036915530088606) (lf 8523833435)) (node (lf 14966579351) (lf 117111747289221) (lf 108203214782563847118569510) (lf 8657838145)) (node (lf 8412526040113556504708) (lf 14430134419) (lf 68726792429613) (lf 3350935))) (node (node (node (lf 11879587985) (lf 3375485) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 68725987057741) (lf 1007699)) (node (node (lf 32437673631771) (lf 125358553464916) (lf 32437673631771) (lf 32437673631771)) (lf 12953493677) (lf 123709890896033) (lf 14020102025499227619436)) (node (lf 123708011454623) (lf 12101532535098593296392) (lf 7584161895) (lf 3285391)) (node (lf 97318121808009) (lf 121510330671253) (lf 139104127590573) (lf 3342667)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3318163) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129205167055019) (lf 53332287348821) (lf 140203773485287)) (node (node (lf 46731190509587) (lf 117657945423896) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607889) (lf 9298167940976811344076) (lf 958517)) (node (lf 10477894764999764770828) (lf 106115691405487) (lf 1053968771944571042) (lf 140204578824383)) (node (lf 11476983971) (lf 14832738445) (lf 1925227) (lf 3293455))) (node (node (node (lf 92919001325701) (lf 3506535) (lf 92919001325701) (lf 92919001325701)) (lf 11879686315) (lf 119311441764505) (lf 111225898279994892218925104)) (node (node (lf 99516071190661) (lf 1409068) (lf 99516071190661) (lf 99516071190661)) (lf 11363716796102272647188) (lf 123710025195735) (lf 16577781975)) (node (lf 6375612447) (lf 12953575601) (lf 130307497435301) (lf 8658083953)) (node (lf 99517145063587) (lf 131955422757008) (lf 1941613) (lf 3457325))) (node (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 14967070931) (lf 9445818464107209818288)) (node (node (lf 88520954929301) (lf 1867876) (lf 88520954929301) (lf 88520954929301)) (lf 11585104751532957909018) (lf 106390194929471084095537184) (lf 17114833147)) (node (lf 53328528793629) (lf 1630279) (lf 128108608413863) (lf 141304359002305)) (node (lf 96218610196643) (lf 102762974726248130400632900) (lf 132507057873125) (lf 3522881))) (node (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 68725718556701) (lf 679987)) (node (node (lf 87421711769747) (lf 139653412798566) (lf 87421711769747) (lf 87421711769747)) (lf 16980123821) (lf 9445746397716005191840) (lf 14020102025498824900700)) (node (lf 106113677893777) (lf 1794253) (lf 7047274537) (lf 3391749)) (node (lf 792726454291169416) (lf 990909030104334484) (lf 9298226494919463764140) (lf 3277139))))) (node (node (node (node (node (lf 141839281831940) (lf 3490133) (lf 141839281831940) (lf 141839281831940)) (lf 1044931881915941000) (lf 103367511432038939215052822) (lf 69826572574823)) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 123709890977949) (lf 2023603)) (node (lf 120409073868947) (lf 864793395117523100) (lf 6913040483) (lf 17249050845)) (node (lf 123708011454617) (lf 7315529805) (lf 7047258153) (lf 3522821))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 729175) (lf 1144046262788374702)) (node (node (lf 46731190509573) (lf 98967321215016) (lf 46731190509573) (lf 46731190509573)) (lf 3959840803) (lf 1826911) (lf 7852564533)) (node (lf 10805813403) (lf 140200551866543) (lf 107598678076773038304280644) (lf 9445881521099734106334)) (node (lf 1351717) (lf 7583965261) (lf 7449960491) (lf 3227927))) (node (node (node (lf 24740957888517) (lf 3244399) (lf 24740957888517) (lf 24740957888517)) (lf 15906218125) (lf 1794139) (lf 132507192074417)) (node (node (lf 7822230220957683957892) (lf 105565196386356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 532533) (lf 140202833862815) (lf 13872528069060857757784)) (node (lf 10805829783) (lf 6778626117) (lf 1062975421309026468) (lf 8658067569)) (node (lf 125905692598437) (lf 6107619411) (lf 59930565189677) (lf 3506485))) (node (node (node (lf 5436219409) (lf 3424633) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 53332555817045) (lf 958563)) (node (node (lf 720660063086346376) (lf 105565599039546) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953542837) (lf 123710025212065) (lf 17114816731)) (node (lf 53330676293649) (lf 5436399685) (lf 9076870068535266164902) (lf 141304224686273)) (node (lf 1384489) (lf 121510599237843) (lf 139104396091621) (lf 3424585)))) (node (node (node (node (lf 10872832132) (lf 3473751) (lf 10872832132) (lf 10872832132)) (lf 58826892337187) (lf 119311441649815) (lf 69826438291503)) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (lf 97318390276241) (lf 139103322218709) (lf 1859795)) (node (lf 981886983952621714) (lf 35738356244511) (lf 6913024035) (lf 69827243663423)) (node (lf 1335331) (lf 14027432133) (lf 860201) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (lf 59926672416781) (lf 729173) (lf 62129856946257)) (node (node (lf 99516071190675) (lf 116559507521576) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 69825498701911) (lf 974951)) (node (lf 10537312397) (lf 1144019871287689374) (lf 107598678076771388835266596) (lf 9445881518900173848766)) (node (lf 24741763391493) (lf 62128917192721) (lf 16846266603) (lf 3326241))) (node (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 8255168603) (lf 132507057856689)) (node (node (lf 87421443301523) (lf 131953475846196) (lf 87421443301523) (lf 87421443301523)) (lf 532521) (lf 140202699579551) (lf 8389615707)) (node (lf 12819095707) (lf 55531042086981) (lf 108203214782563847118798918) (lf 70926889394241)) (node (lf 125906229502117) (lf 14698586323) (lf 68727060930637) (lf 3440955))) (node (node (node (lf 10805715081) (lf 3539321) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 68725718605853) (lf 974931)) (node (node (lf 972865490711117960) (lf 125357211287616) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550840493) (lf 123709890961617) (lf 2072701)) (node (lf 123705863954589) (lf 5973352517) (lf 7047274597) (lf 3195139)) (node (lf 97318121824393) (lf 121510599237829) (lf 139104396091565) (lf 3244363)))) (node (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (lf 129204227498147) (lf 9076770979996205891734) (lf 140203907735783)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 139103322218653) (lf 1024117)) (node (lf 51129237069845) (lf 69823216705583) (lf 15772475619) (lf 115457138711704186634616894)) (node (lf 87650737709102135901454371) (lf 15906480325) (lf 132506789388457) (lf 3211535))) (node (node (node (lf 9740061028098951421956) (lf 3408231) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 11068532859376786292748) (lf 6510288921) (lf 111225898279995991999184976)) (node (node (lf 86321931657349) (lf 131952670539816) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 12913153249393756520478) (lf 7986798679)) (node (lf 8117288054694580748428) (lf 4362592289) (lf 130307766132933) (lf 70927023841393)) (node (lf 55528357404677) (lf 132506252353681) (lf 16040943787) (lf 3309863))) (node (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 14832853203) (lf 9445818464107210014928)) (node (node (lf 117658348617879) (lf 1736788) (lf 117658348617879) (lf 117658348617879)) (lf 1531963) (lf 1843297) (lf 8523833403)) (node (lf 14966841503) (lf 125908377182341) (lf 128108608643271) (lf 70926084087873)) (node (lf 1368103) (lf 14698569875) (lf 59930162339885) (lf 3375425))) (node (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (lf 62125695688749) (lf 53332555702301) (lf 1007667)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (lf 12953493661) (lf 141302345474209) (lf 14020102025499227619420)) (node (lf 88521223381137) (lf 12101532535098593280008) (lf 62129454243881) (lf 3293443)) (node (lf 128104984289445) (lf 990910679573217476) (lf 130307497500845) (lf 3178833)))) (node (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (lf 837765199746654370) (lf 5973401685) (lf 131407411994799)) (node (node (lf 46732801122323) (lf 123155503644696) (lf 46732801122323) (lf 46732801122323)) (lf 7084346957107568115856) (lf 9298167940976811344028) (lf 8389566565)) (node (lf 10478164982626875818004) (lf 106115691405471) (lf 1876069) (lf 140204578693311)) (node (lf 12013854883) (lf 15906480269) (lf 7449976939) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3441003) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 123709622509721) (lf 132507192107241)) (node (node (lf 117108257235077) (lf 102266124582956) (lf 117108257235077) (lf 117108257235077)) (lf 12148170917) (lf 140202833862875) (lf 139654554501334)) (node (lf 6375596059) (lf 12953575585) (lf 1062977070778040516) (lf 8658083937)) (node (lf 125905424130211) (lf 1728595) (lf 62129722712165) (lf 3522861))) (node (node (node (lf 1433759) (lf 3424627) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 14967070875) (lf 9445818464106941382832)) (node (node (lf 84122774184073) (lf 1884262) (lf 84122774184073) (lf 84122774184073)) (lf 11585104751532957843482) (lf 106390194929471083827036192) (lf 16980599019)) (node (lf 53328528777241) (lf 6912925767) (lf 9076870068535266394310) (lf 141304358904033)) (node (lf 127004935774371) (lf 102762089264516544363790356) (lf 139104396091627) (lf 3547567))) (node (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (lf 62125695672337) (lf 68725718491165) (lf 111830139851395718072385586)) (node (lf 120407060603027) (lf 16980123805) (lf 9445746397716005126304) (lf 17249050875)) (node (lf 123705863938193) (lf 1925325) (lf 7584161893) (lf 3416479)) (node (lf 1044931881915957412) (lf 990910679573102740) (lf 9298240007367613317292) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p2483201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c403852f0cf214841ee452f8d461e0429748078ec222a414c83410642234a3c0c6a3054a1b4449683db0cfd1b0633686c10a510aee46a82cd05762252252c57f0a5219b436342bb8dde0f641138a1708ca236c2528781085a0b2c3a486a314321e040d3854906861d2421686a3057623841f285d1100e25d437e480190ce2194434887910f6200437b867507b91e0621687490d461e0437e88ff11f321ec434880310ee21e443286c7057619bc1f044a591b610b41ec8a1b094920ae1e084048f0317542e888f8894b119416587490d46238447f88dd0ba21e044fb86fd10560af443d8879012e21a4432882d0949286e23288db085a1bbc1ec849f05961d2435188e11152174437e887710f621e44348865105a28742888a1b037e073400780ad0b1612963a48a1d0d72152c50486c70cda129250ec90311be1abc3634a1b88ca10b437783d9044e285c16587490d46150450cc56b11c222a42e885930dfa237c43b86af0efd285e1cd85fb07021272252c6ef093e05e447088df11b222a42e8852911ba164c2888a111426018419280d30252129250ac3ab0c79284e0f086230ac1284614b803f01ce081c42780d1039a003a507c0610c3619741c883ba894b056407484cf0885127e252837d093d283614c83408b6f16dc1104a0b854a0af2254c3c70952100a504c6b10e921b1a3b6c8710eda001a3f0c8610fc1281e358857f0d8d2816433886910a5280e16588c68f1f21843c74a018d72185c2af49ff8d02038e2f6870a80df01bc00f80e3008124f649e83e093fb11e437b47f58fea0dea4fdc48908c527e6161869307f527de34f86770cf61bec4fac82f0a5127ce1e0841f06920f8c4bb852693e31434287891693df19d41f049df8692277a4f6c9a707c127ae37a894d0c791f061af855285030a043e0805892fb149c417c97d105d27a634f85cb0de91e5e3cb805892430e3c330415192420af2087c151021d279e06880948447097411149e58d8e24244d849e38b2215024f0c3ab09c11fbe3f7837a93bf141c29349dd86921604298414d811a05324edc473123710ac48d49678692259a48dc34907bd23f635788fc8fe3164c2a047c5853219823e1c6dd11c91dd61bd87750fe10896132819d044905360a6810e8f071a24289891b0e151e063e187c50f021e0c43d882f0df619cc29449bb8a22164c4dd49d9939207344ebc20313ab15042a2839700460d624e9c59303fd0fb61f6835890571a7c4158877139714a433986f493031a7c4c048498912272a405c88510151f4e0c1829706811e6e3cd88490fa527462bf85cb0d8e273e48586f4939b0d4c1fb49cb879e0ff24e4c1cd06ae15124e3c4c5138b034c20a49c38dba144430e85e30ac21ca42dd854103be078419081c7043d270630a85df0cad26fe30985170abd24fe49f87cc937b0f3c1fb49bb837e15024dcc28900c126de2ee85130a7d26d605f83fa93670a74145806093631a642838528935f0ebc31e49ad8d961bd2496c2a5057a24b437a471b8b3e168c293406586e601941b847198e3619ac38c49ab8dae0b6a4d4c6710cee1c5a4d3c87b134b21a440141bb851a06ea4d1c1810ed60d024d0c26b0409267e30386368fdb1fb41bd42ef85de22f24cec3270652018218fc945057906ee0dd81fc863b0c7418f499b895e1c5a4ccc2c711851e2e3c588830e2d05ee0bd88da932f252c43a499586460c94030484f840a06641034835909e20d24c9c291038e081a4c8c93d0579263e288853e8beb17d42a0498d8bce15024c5c1c30522081a4c4c397072a1c2a4c3c6dd0e15261635c872a8eff1dfc4c1c8650d8d260636585d50de9249e493855292ff1b4437b493384ca24ca3dec23b0f7a1bd24bec85710f925ee283856f0a5925e6490852c863f0c7c0304977905e215c4024975904e21fa3d5c261029201823c4c7890f551ef643e88570f792426484882a92e70a1c030497190a225be43c882a92db081c102819903a925ae1e783f892d310844b3c3c107c52596239842d07c9258e05a895c92c32474432495f8162003a4aec3d10129256e434882c92b30a6432c482192962082427c885109d255e02c837b0f2e21cc3f649558d0e0b0a4a9c7db104b209c412495189ba208e43b88791045253e1e68416929b24ac428483990d220e24a5c885110525264348866928f14442c98560901b2224434880c928b1e243e44943879a10424a0c67f0dee216c49fc88510e924f63c287c6927702c41e883f8927311f437b493790b619fa3f1c29902e20d023cfc7e30ef701643bd879e926b05c40c18060926706740f2493182ea06240304913864a0a64030803f122524be1a183e2839f17ac0e78540925b244443d47858f0a201a495c87910ed248e0e5892292530f5c34a49279052249644288349247165c14d820700e619823b9c125023e011c07b80f5000e01643b788730f2d1dc600387730ee124863e2891f90ae20ba3eec7890fb9247643c88009237121424983829233016c02e832a922f001c1bd877110c21fba48ac3810945244e102820703320792488c7810f85243e36886f4921b0edc14d865e921721dc484c87910c91f063ca88710f81241e0e181cf0b35241637286e707050f7e1ef866907c90ea61d4847709c1240e46f857311c1240646c842511b523fe46e857f11c1) (ReplayFast.packedGroup 6 0xd2c01a81af0eed21c640d84b68f3f09e431e43618f3e0d82434c27d0c7921862a28541072e0d62034c045075a01a242fc68b07f1217621c889490af109c21c889c90ab104c20a86bd06c9210e2898694907f0acc158800e907702c44f34827807601ea1e5c4ab095e1fd43ba83cb0ef2142c49b481d85660f44067881582020252408c6fd0dea11bc23f86cd0fdd1ff607780e7087a03622b3c69307f9158e2b186830acd1fee3a389d08fe7164c4e147ed8d2e281a3eac6e113610fb601683ec8ef31f543bc47b98faa1ee23d7c7d50f5d1e4e3ea879286f720741bd4059903a0162003c81d000d1e4640e87908f6b21843da47a790c21e9a3d2c8610f491e5643987948fd721cc3f6476f90e61dba3c3c8710f0d1f7e4388842832f1f7c0cb40878fbe021a00ec7df00391efe3ef87be8cff21a433f47e790d21f9a3ccc8790f311dde43c877680d3209c03447e9904e20423d8c8270fd51e8e42b88548f43215c41d479d90ae1fa2229c88508a519fe42f867e8f33217433f45a9907e16a2229c81508a50f2e3fe83ca8f2b1fec1e5437b8fe60dea0cbc7b1032d021e3d1808680d31e8403440598f3a01623c3c79500b11df63cc8058803b1e1c00e47778efa0072003c777000d1de63bc800692e7108c4b944a58d3212924e8c69f13a1270e35c89c290031a8440049f38d4a27ca1edc66907b5281e2128a0893bb1a944ee49fb8d32281a4b2c69b12c927be3518a0a93831ae450942b98b260ae24d8c3cf13f5268e351897e93271d644e0497b8ade26c24b4c69b12d1200e2cb89928b6f1a644bd426984d216da3cdc3a30c750f964d1879b085e228c23e80a907c91f264f786f687cb1a8c469897f110221ec3ef88690f92200c1f28a0a9437162c4704a198ec6130c27e479b85d2235218dc79b0635285e341854694230784138476f8ede001a507c03b03f9280601f81ba8fa31f7c3e847cd910a1f323d5c0750f5527de344856093db19ec2944937910a24da197c295050a0182196c32f00be0cb24c2c94b10c5241601f852f01de0e740128056916b186c32e489f93da1bda399c2cd1209156e347868b0b75148e48586f282db1abc2b986c6809705b445e889f07b21bbc29187330e8e1cd446a88e111ca22d414986c112260d044ca8323076e14bc01f804b0486091c0fe845708b2081c32e855b03ca1c8447cc1a1033f067c34a452388ca1a8c46a842f05d2234c152897f110221ec3ef88690f92200c17d88a301520af41f2c3e5034e23e429183430ad6162c4c288dc93470bec46a49858a9217ac47049758ec2185c32c497389b60d9c20147ad80b205a43ca88710f5924c635e8946883317ac0e385488827104c3428418925b1b2c37b489f82da22f444f88d48f371e6c02c489f8dde0f6417d849e886310b4218889e922b1ac446c45f18be21972251c6cb0e2d012e03d839d0096128a489c2cd1129240e0e2820691fb044425148b589ce062449889950c36148242dc0cf01d10f6e33c83db0a59150e06884148573071c288854282db0b340b6885b11aa244c47282b90d81220e1e083e090ef008c2a242b9885e1a8c23286cb0dee21ec434880305721ab443b887910ca1b1c2b5829911021f7c3e483d90dde15e42c2889511ba237c45a8883040a213c10381e1034e073415e800f012e02a407780e71146033c068806108860edc3b5848711f9220e28882990d46119436586f711021f7c3e48875110a220c1ec803d12061af448a836311b2069c0f68563057a180405487130e2a228c257830d1346236a481c03d0a221bbc1ec88b50d46119436586f711021f7c3e48875110a220c48181ed122b15042a2839b06b1240e01e803f0a220a640ff85650ac2069c0df83630c02186415e800f01a21c4c38a80610152129c186890311450ae633e82b907c11dfe3bf887692271cd4472490585962242481c12902b123f632f8661073616ac1c148b582f2061c24f485b91c205b4232842f10b6219e35688e490b71a8c3a3882d8ba21bf4403c87710f221942c586c68f03115c22a84108e5b1ab447e416d82da1b0616588a885d70bac451449d8b1e15e445a417d852e25ca0b6c16d02fa1d8c46a417d893a05b4166817d112a235411386ef056e13bc27a82bb007e1f4c077832102660c2a15dc391077905f61668895093a05b411388d5030e0aec14b82870e5a1b04271843f044e0f6437782b7132a0184290817d092a121c09487810c4a16d439586ab100e03240ac48078d46238446f88d912061d1c1af83c10d8e101440588628f031484397c61d070505f6290830b02fa1ba44c286248e5b106c360c501098e018215dc6ef056e0aea24ec16d059a089c37782b70ebe235414c849d112a0aee0c3834106420c2c09a82bb0a5f00fc03d45218e5e1a04396449d85321d7c1db84f5057726541a0417d86fe24520b6c2cd0576148446a86ef07b20b2c24f816d112a22a409987610532165c1a08325064601844898a110a220d8c500416d8ec2127c0be816d02f2224414c8061141e0c8c30d85e9093a241422a872c8a430aec46d82cd11aa22543b0846505961d2437783d9093e1a8c0bc852110ce21a443d897f0dfa175445988e905320c841a045218dde0f6424f817908ca237421682cb0e921a8c0da85d50dfa21d443d888510d2216c401882d0d82)) (q (ReplayFast.packedGroup 6 0x297a31ac5750c691416333850494cf1a9457048358d6e20d239bc69f14cd1b6e39b8a6a88a71b6c2294a658d3e2992566c59115992a6e0058a9a953f199c54f4aab8daa2aaa034c16300d12c0e3518b0294471a7c51147f38eba1fca0e2c28f03892c463228b108b8b1a7c2e249df8ae2277a565c6bb1595278e28889e2944b1d14512483b87aa20ea56ac5e715a9271e21f89c6903b02c440e4b298d021a0c133826f0b752ac628386a507820d7c20f83490aa62ac41f1493d815211cc49e82bc964f02f40e482c2964b2b5c06c4b238b8e1842590c74d0df12c7e1d5857506e12c7641786fa9637016c01f80d901d92c661c783bc962f141c2b88528951b15d41af880b124a2a342024b158d061502507c297141d2c4e1a483e2838b07145074a7b92561bca45dc8bb11a124be2c98a7a8a0b141433c892f0a8922ee17e88ba88231a4c2084af18d4e06d42e68af080770a5c01d82068d9b0b3446142c98d9a0b24454480d8aea181c3a1880c962309042d585fa961f14640ef856093a315c44e84167875a059c2704b0d875a137a3e0c5710a0e1f02585c347069a245a162c2c511292c260168358960f1b2c39c8712960b196432f839300ee0eea2d4c603042216a221ac02303f905462e681b502a22bc20afc43507561d340af4a5f8df621ec4d2895b14bd0bee45182fb11792c0e0da82bc93bf1a944ef463586921a9428389df105228b449286350a9d2c061e88aff0d260b0a57fc1bd0392003a579c3fb07f20d0c2328527105e1be2411c3fb07f20e541ad415f82be11e427088230df12b9e0ff8ae7054129962e58a6515e52bf60ff8021040916ce2d986948dfb0a3c01d89028df31bf433286f88f931f2444f4afb8ba226b23ccc2a30f312be60e68206931b072c4c6489f8d42227a3e4c67d0d521f2415e4af78cfa0af257ac3f9016a003a579c69f0b962bc6283856d0a512bbe232815b09b9294e3508a52858b235416288c295db145c309856895d7010c076401f81d2007c0764ae98aba0d924f6c997094524464f682bc8f931f1c488878510f61f22573c1ff00e2080a572c47912a12b8e36589fc907307340df800e901b0d7c35a8423095e20e4339867910191b3616988a68b8b1b342e286f495c30f8c33c852695bf0eac26d48418a1221024fac9f513012b6635c8ad8956f11bc55b4add88d612ac26d4adb921214a256cc62306461ca256bc0ef028e03aa126c251049a154256ac591131d29662c88a5895a70a640ff4ad18c26145c2b04acf819e039a566c5110bd6071c2a04015802a0d42557caaf0de92b2e261875f0e4d2b2630b86b90e4e055c3944ac780de0b0a562c2910cb12b0e36685c90de923a60ad8340917f22fc2ea88e89583130c20884130d160f5406a81530e55208638b882109b92afe05d83fe945b149c5168370957b075c0d381fe9577144428a81e4957311a455bc6cf0ded2ad648e83dc9567055406c4ab18f422012557c6730a4d2ab639b89ac95570f1c25986b50c0e0d7c4064aa986260c544ab4aa78b821b3437a4aa58c1618144ab495192a21bda4cfc3ab0aea267a551c92b135920d62ba835f0c1220d2550c57506be0dd254fc66d0ce6148e29186c6953b03044fc4a9b8a2a15142a085f306b12a661d584de95232774339854e950b2a1429f46d38da62a4254bc3c108052a561e683f69527181c4ee87190da626c2548c6d512ad2a3e1ae803106e92a3633c854e951712241fc4a898daa1c4a543c6610cae098c3154a85805e0d62541c35f0a9d20d641a863a94c712bc26d4835906a153a41cc54f107a20e43f48889080619d4531499f8e86267a540c52714ff25dc1ee4a7d8296135250fc473075610ac3ab816509c2287c31e49b9858627e415782ad137129ee288856494f31a4c1fc4a778b2e26324dcc357001d088646986d111c50676132819d04410a6e14d89b894eb051c06a49c78d261a1c4e34a7387ee29c61fc8a6f805a0d6a2f8c08f01b10a5614a83b50be11a3e34783fa94db18843944a6b935a29a64a6863894cf288c2ea8a65923e21f437a4a638d6a12bc3894a618dea253431b446788560f7c233834512ad288e2ea8a2294bf149c33c83dc839f14540e74a5d8ba209e44f545a38b4624da52dc3d7055e1a5252cc511039d295e1e283e294ab0aa41e2879894a71b4449c413982720b72528c5090a4d293e30a86e50e4d21063f7850b0ee1176e2ed837b10812936157800e9497290c4544a49894e1c5a399c7331125291e2f3870a948b17b41c14a4385a62252520c6df0dc20e0a51fc16309c1229617c8305114928f625684dc87130f841c483e29477168c3894453878603ec2368453078611241f0413d827604f438b4a398dae0c5c3058714946f129c51ac6070d661c4a2dfc5bf0a1214a2233c3c308ce0f82519c313062a1df2518c3b10ef21fe2517c3730a5a28b64b787e49457201448f852c945320cc2964a278be6178c1c14a258dae0c444cd4a23836214a2510c5ab0c4925c64b88638943f209442c409181221a5250ec6d71335284e4cd88d8901b1c4c40684029413098c3124a07875a0e944d849e786ba0dc24cdc6b51335277635986070e29274628385529387053c0ab8462936312ac2588956910b17344ee4879855a003a439c41507a60e0a3bbc0070f76084a0d7c0a7008e) (q (ReplayFast.packedGroup 6 0xbcc18888d30dae208425288dd0b0a0d24363886310de2194436894b0fba25bc412871506761c6c2708275140d1296298816503962e5419d87d90fb6252441286c713c215e447084a511bd2e560e5827304fa23842cb8a77040e1a4407282c28a630c14451452b8a56199c2984559895e108c2ac4b938d2e238a5c8c48916e52e3e15b89c0971b10ac4f04b8b81a6104a494c2b312512e2616788a888231a1c2084117822e0f725c1c02906b52e064548b7b859e23525b6c1a70a592d66402867316b12dae0e881c1001d0c4618888d296bf0d242db4b2b8d36235a586c823005e0fea582c03d01820b0c0de81cb16a2208a579c79d10d523d634d869911e92b9606082c3164e06f400749678d4a259a56fc1cb0b2e0b0c05e886093d727ac3634ad98a2616ea564c69b0d3a2322547c77f0ded29fe422861094331dbc3d981da93ef15bc3bf49eb904a21b247dc6970d3223ea4e2c0bd058525d601e80b712ea039c0b5806093831a5c34e88d08cd315e41af866892eb00fc0bb80e692a3141c1a48a7f0a5919a644688890fd2252420186690d8d24f634c85870d8d24360b28ae4910711cc05488828e5f058c5864663872a198a347c86312962892331cad50bce0d6401789e28ad3008402145598e862b7a2abc6cb08f21a8c4a844a58bce278a1aec2c30392208a089c6af11be0b3415b86ab10ce0b2c0898915112a22a4261843f16560d743f983330ec6061c50c850107220ef402e87d316fe0c8425288d700961cbc47144a58266123c05f830b001e077c500435d887e130c30b85950ebe2db44fb890d0a421a2c13589c500c1044e1658867059a0adc3558915112a22a43f9835d022623843b08617053216544ba8b43160a197c5c0838306820eec03986e50a2e1784191820712da2e0c0158b7e82271aac48a82cd112a0b2c454835d11ba16143f988db0866044c47187490cda19ac3318b5f0b960eac21e83cd0dea29844f5887b10fa180413987e712b625243d18527094a0d0c0d381b5117a24f42b485590aae1a3c0fe80df082d15a64e08ac90ad22a3c0fe4ac9879a10f40f0855d126a105c5bf80d1017e003a4e0c1df03762a3c2b4493d887a2dec10381df03c200f449a800f01622dfa1aec7f3059622a448a88670d56164c1ae88e10ec2185c14c897516862e04579435d90ce0b3444a82cb1152044c47187f30b2614444e0893511b6245421987490756162c49e88d708e2164c28886ab0cde19ac33186f7113e21ec04b87e7134a2e241ee834306ba157c3008a610b7a174415c88bc86bb0d7420783750062039a49ec6ab10ce24541668895059622a42c588db07561fcc2c98511138224d408988e30e9219ac331843d079a26d45bf80b1001e077c4dd8b6b128d1fce16388d48ce30dcc032803682270b2c43386ab122a22a446d8ac911c21d443558867122a0b3444a82cb1152236c56488e10756162c21986dd0dde19b433586710cc60b1c46a875d15b22e2c1868325064226540be88d3007e0bf417f88bd11461fcc46e85cd036a14a4414883310621f344a2882505ba0af408b811309c11fce16588a90d56219c48a84330cde19c433185930fe6081c46b81a712792e2e3e98b8b0e552b2636e86170b2a1d64564829b16862e045968658936b0d5c4da4b8b899e01825c4c5110b2627045bf4b5f91ba2d7c46b4b8787f62e16011882297071c9c205855e958b16545624b818dce132439345f5838e17d25bfc0e901de034c01f806096eb068c2dd472f89862dd424284930e5d2afe24d8abe80f301e432c484390862dca5afc42b16bd29a653486f496fb19bc331834908560f725bac6dd0eb61c9a4fbc6170b2a27da565c09707fd27de4fb8aca96e3178c2a347f3879a164c28889c911c61d7436e82ff0fe62dc434a838309921f5441f872b029e2dd25bdc66d0cc618f431b852904e618040d38563151e08025bccb730a892dde1ea869496eb024c0844b7386a60e0a5b8c4990be6261a5b7c5150d292db630b8aca818b022406249e18eae27825b5c6010b7a29825b4c09308c52d9e0cc81e29583236c46f8ac116cb1adc46c4b63903e12ea4fec66b0cc61d3c4fe4b618a2215025afc66f0cd611c44d349d39072274a5aec02306b52d6e1fb802d07f129be1fb83f9131229ba5acc91f0a4d2c7e03980790409086628b86eb0431160e2c18528947f0d7c58f43af875e28fa578c43d15e12d5e1af840296ab173c23f86f896a7174437a4b5187a2003a4d3c6a10692172c1ee89a70de52d3e0e58a7695831aec56049278a0e0d7c49389de95e303044dc49718b2e072c569456d8b9a2bc42b68970969b012c4754b4b91522d2616588c2940722a41678a0293371b2c4cd4a139426236a5a3c5cb0a612d16331866b0de9159e1ab85669687197c1c98658968311c42168522967f177430a865c967b0d242178a66967711c41ef4b398d3e17540d887bc949b0ab45264b378e2e096c389484b80b2212a52fc5d50692297a59ac547072a0d62599c5dd0a812cc602588d6965f1b3444a4b2d8bbe0e0a595c4c30a870f542a14af38bba0e0a10cc2190bc2184c2dd4ae18f8625ce244870a8d6b00fc07345ff88e21a8439c86cb0dee21d420e880b07821ad4257887b134a0f7443f882512e517e62fc837f0bfd2a4e34f8af294d71d0c5494a5f8d42) (ReplayFast.packedGroup 6 0x144c59945758c0e15d42a74889805e003a441c94b166d21362f68b2c8fb3063409b47a9807a208a39cc7b9109900ce356803282c30bcc46140a18b26058200ec0a10039155e39c85568f0715c43d446b58d421e0a318c6b70d6916a62e185a8883b1074318401d869a00723e0c7570fb11ea635289508e5b2b0439647838e922d023b8c69f13951cee39e87708dfb1acc37e46b58ae2249a354c6b7151916a636c85a8882b1a6420a43158d360c52318c6a9110517d639c8ae2832b1adc0ca451d8d3e2d1a230c69b14490c4e35b831288631adc3e043618e76260219bc73913350cb60c186b4841f135c21841c583ce12720c6c3991705058628885f4822f16b428e410d883e259a078c6790aa100ce1688084803b011c0db8033003a28a2042c741010a083c44a8999171206341ec80f111c2165408681cb0a22254c4f18adf10c217a4343803d040e2c4414d855f138e0d8a086c8dd171203c4470859507b22cac199818d0e1a10bc2c283490d8e218c43287cd129624744b7892b02c2238c3b282f30a620cb446981110dae1c5438b81170c02129c3c185bd0cb2236414d843f0d7a150c0b980d302b22154230810c82c31b2c4c0833681e30f645958b890a9606342c5831510c621943e6894b12561ea447182f30a62234c36b8717094e058446e81cb0b2614440e2854110c20e5c2f18b2707060a8c3468693090a0b74078846282c3162c18a886312961b5c38b8715147221b43d8886512de247443787dd0f9a10bc1a48783022e18c4317833b06e204f40b08360822f149c533867b0cf2045c16e4783923a0f044b4878309660f74053809d08f621023d4c6cb15f60cde19b8799917a0c04451420f810a2e2444a88df133222243cc818d11c2072c10788e30b2e1ea2107c765041d1ea636586a10af20c54432892b066e1bd445185bd01721ea23ccc3651272238c0c683d911ba2cac17985310af210bc18a85070692234c43188650dae29544a5891d12de1c5438b8b5f13be183425381a70f06236421f841106060b0c45e8097035606dc2eb8453122d1e0e4b7891d07821e643c149398d961a8446e8579062a24e443288bd12560c0419b88a2911325042ba86a10d96277444489490629250647183d916560bcc21788d30dae1dc249cc9810baa21ec4ad89de8f7b00fc07747838d360f044b483dd012e029c04e847b08da0b0c4208b6c8ee327744c2816c869f11ec1a783dc8db71a0c2dd43378d4224e218ac42f0d8d0c4e1e0841f16ad083e2f3878314ed06562b88ab0810b02144cc40f98ba2181c36d4085810a0c4417988e2810b284c19a86a10d9622541888a57115202140d381cb15fe237403e89810baa22043de87bf046a03e408fc2f1114503e636586a1062a0c4c23e80470092011451987710a16083c0ca895707862502042c31105560cdc16186cb0d420c54189818d09ae025c05c80bd015e228c007847d031e1bdc43a888110f6252c3c489a5024a047c512804700920114519877b0ee2207c1e280f9010a255c25b8a3b1281295e1998b7a944b0f0421083e094270bbc188402980520d620c6c70d06660632503c5eb0cc127661688894831b0b440c68894931b095c2a8490d8c02196a3c9c7930ff108be117811c8cc7291c3318ad49203144c2a046d58daa12ac38b4431886e10c444d418d831a23923edc7b106e91ea62a087458d220b0a37ec607124a252c5484669855e02bc161455d8a262dc20c6c8db031a2352252c3cf151510562c2871a838b164c2a2418d894a2e043d48999031a24043a288e31726236436584af121a228c17883111426221c44486691256252446f89ad0fda16f42b5858511ba072c5b0418d818210f41e683fb07f21f6c1ca812d094211543eb8ae50d0e0aac1568411082a0c2400780d3031a0d940e2855d0df920860608ae507a20d723d4c2c7094a2e044ec87a913310d7616181cb06b91f6e06080ef01d200f458280d110f11ea63ed89010f511f6e06083cd07f2126423283fb05e6234c36b853102ca044418887450866208425387d715fe2bc41ad803d131a1f6a4eccb81094a0b1c20d843d0f531d1446188d905e612bc29888d302ca289444688890cd220944a488df153223844a988dd0d321ea24a9c59512a52036470880d11b125d65388a94894b235c2528b8111aa10b44ba498d81de2b5c03a818c92eb238c2ff88d90e7e0b1c47186a108e224b443d894911861b1c2b585850b1615e446e88e111be072c2888a5910c22b7c01e89d90556081c0f083090536034c4ba48698b0217341d5886892a714444c647d984fa27844a9833a813f1aa404f8a568c67071c58a44a591aa235c5c08b2b094a1fcc46186330ee70c0c45e463385e60c4421687450a62059423988d30dae208425788d9094e18cc46e877306761f6448dc9490f53161436347738fae2bfc239816504e609d413d87db149a003c161818f012e1dcc3d489a512351f6e01e8b27040e07f457484108faf0f5406888548c670bcc18887450a62059446986d7104212bc46c84a70396281c19d87d70fb21f6c4a58949104a1c5436384e10ad618cc47085e714ee2c5434885150a862c9c0074a0784e609f447085e70b2e29dc58a8549040e14542a18023001d129625288bd0fe60c0c46144a5885a23543a28b810fe6230c298816508e6)))) (q (q (ReplayFast.packedGroup 6 0x1b0436f86e116e61a245e28547039a06fc381889512bf1b7c3708b730d16257c1fe4bc58be629020e7c597039d2f0e34b86d11475182630482770c751f6e3ed883c978326cc19284c70a412efe0e5866895e72bcc3634bbd8cbe07bc2b14bbb830e03a25dcc45508ba0fda4bac3cd12e92ede1d9848d09f12ed61db8994976713f403b84f8975b1d4c0b64b59891e13e42f3864314de1a143934b5789861c9a49fc6d1127d095636b825494af1b5c52b45898d3e16221f2c33307c919963328bac92a30df44a848698d6e2d5a3abc75710d115d63598574934f060c5ac48db8ec2269a20cc5970831135e37789c08887135c22144a189ae12821ddc4d707750ee626b83b889a7135c26944d189ae134224fc4d7093d140628088da89f713ec46d44ff89fe236a27ec4fd11b513e627c88da8a07140c46d4185830a236a0c4c18911b505be0b788da82e705cc46d417582ea236a25ec4bd11b5121e24388da890b121446d44f789ee236a241c48311b513ce27988da830f061c46d44eb89d6236a21dc43b11b510fe21f88da89d313a446d44f589ea236a277c4ef11b50ede1db88da89db13b446d44e789ce236a272c4e511b5131626288da898f131c46d44c18982236a25fc4bf11b5130e26188da87670ecc46d448d891a236a24ac49511b5124e24988da8ebf1d7c46d44918922236a0bfc17f11b5125e24b88da89c7138c46d476b8ed6236a278c4f111b5110622088da891f123c46d47658eca236a3adc75b11b51d8e3b188da8303060446d47698ed2236a5d8c751086605b2147c42716ad0a0e147828300c12b4e0de81df0b2a2b4a5d7c2ad037a0b0a5d6c66b0ce62b6c3634b538da21a5c3a38b531757242c50447bd83061ef25d4c58506292e9e21e8820974b24f43f8886493eb1cd42b7850712a51a8e35189f49747096c308492d8e6a24b25d0c515001d2e7e2888694973b11f452f4b9b87e60b0a5ccc6170e4d2e5e36f85170c2616ea5cac5950ece0a642ef86130cb11c1e383834081c71d9c0714b8381921aa2282c67b10ca24744378945057a069c2824b7181822c5a5b6c6a30be92d8603a806096b30a5c29745f9844e17e2599c3cd0d7a1a52595c1df0ac529c6258813d09b9269e30d83230a411606238874d0d4216041a485cb134e19d433c8a7094131d1c599454b8a962caa46fc54b1411117e22f88de9443152c51049899312237a498c93111bd26fe4df88de961f2c3c46f41178a96045a050c0a111bd198e33188de838b152c0e24947928e237a396c54b0e592b1656288de93a7274c46f42198432237a497c92f11bd2bb657688de950f152c5434acd959a237a568cad111bd2b5656a88de9423284446f449d8a96127215cc2b911bd26ee4dd88de83c3078446f41df83be237a30cc61911bd188e31188de8c3b187446f46138c26237a30fc61f11bd146628c88de8d731ae446f46bd8d7a237a2cac59511bd164e2c988de8b37152c2cd49338a9624ca312c54b0c4907962a581e48ac7158c46f45618ac2237a2b2c56511bd157e2af88de8c2f185c46f46298a9618a228bc51711bd144628888de8c57152c31545998a9616621b2c54b06c916462c888de920f152c48346bf8a961afa4d3c3490d4a10ac3a68471134e2d641ee4b478532165c3304b4188fa2a3a59bc2d101092cce2c58314965b1b445a94b2b84de18aa592c5d115592a961f783f501dd11de238897e849f0eac56e8559095e11dc26f872f02ba2a94127863a80370d4400c801b05790cde3518336963b00ac0734af9807a2be258bc3cd160b10f41fc4af18eb2261a4b1c2af12c51b3e36784690de51e7e2e8879e8da71b4c4424aeb816a0b0a557c5d5155d2ba62de83430a55266e18c899a927f0b7449f86f491071d1c4f446f78d9624b444188748bb31bdc2ec86f48fe324ac4b781b10ee1117e28887f0821f117c0874ae382260a9436b89368077073401d441787aa034420b4adf88f21d342ed4ac186ae07443a285469563007c57545898b12175458e4a6790460fec0048a66866f0cdc443892b0be92a4600581c116690d7615780b506b916ce37285b30e5129d606e808914e929b63728a6c951b276446a4a8b88fa1bcc43f80a30f0a0f7a205c40b06c52a163688a5e945728ac08649798d4e25e415e4a7192fa1bca533c02301d529661e68a928bb7174437c459f8dea1bdc1c6859f0bb5295e18c82dd027e1c5a4a0ca050d8d180e30189408f170c343c54a558afe1472511c2e304ce087a12ac31705b6095438a49778e6a23c238cc37d070217f2369c9770219093e3898719049e1b4a2c4c589144528ee23c8749151d281e2cb8a069183002401280d906591dc62ea877081d72c9407545c58b8a2b0c46048bf8dee1be436888be9473276445682d3113128a60e58597040d212e4258610942717a433049018bca24024a8cb7312a127d62ea81b5162d278e15288d2931f052419544b9828212e24c4c9890be6263a4e5c5730aa10e66153820d135500a61cc8028938f2a142a0490d921a1c4a042c08511ad26a634c8585084e1b1a042c6ad0109266e36b80f5096226a416e49678566003a2ecc4690b9317642e487f492a706d449c49518bd214fa2cfc59f128314342a74795896e1e5440c40b387f22d6c059800e880711241e3840292731a7c2ea89f4924f) (ReplayFast.packedGroup 6 0x230c17888a2889b1144270444b89562a221b0c2c70459064e21987550d5e161434c86c710da20940b383790a0e218c492847b0f6a0d8442587110e1e137426f844b06ce24dc4e8819318090d86357858508661a643aa86c710da209443189250a0e12b41b084dd09be11342258367126e064c4e8447b908e28cc308416782ce0eb4228c44909bd0d860a184df06ce301212dc77b16c508c6113851f0baa0d8436785c514fd0166357835f0a9e09646028a190f6e0f2402c840502820a3a03fc5070b0a1abc21986990eaa1b1c432896f0a5a149c0da85d500fe0594116c6ff11c5058e12d898c80ff141c2c286af08661a643aa86c710ca25bc29385d70b8e1754296822d035606c4431892510da209443787dd104e0cec47182310f662114433807f08e604943ba881704ae15445d18aa90e220eb40b1425784ae076a118c6af0b0a10cc34c87550d8e21944b785070a4e175447185d70b8e1fac433812588d601fa090cc050ce21e443db407f8eaa10cc35785850d321b1c436882502ce218c492886512de21bc3c4882702ca138426e85d70b8e141c2c286af0d3211b41b3852d036e08c4090812508a201fc23d446d8a0e27442a78259136218444258845095a1faa1edc5d70b8e16141a483da87bf1aec46c43998dae0b741cc8bdc87870f0c23683dc82470d2421783df101220143c4891f16be277c0db81ab0bae08c45ee812280f301e41dd491190de21944a2896f1221300617f88d4935f09fc4d74abf8afe3032383c30d0e0d1f6605d849b180205ec2208bf7021e1f6455f4c0f83c207f2606c1b50a55302e1e883cd01b130261e6843b07f1168e2d285a28a8f18542dd82e30e5114de53c8ae48563145415886948a6b14442a285470b2217ea18fc5bd0a6e14d418f8636850318e41408636980f163c18a4b9f813e2e7a140c0670501236e3b088db17ae13fa602c54f0aa609640ed4b8d82ca2e32537c4890dc20f3c53749bd891226f2601c48f14dd2eee2208bba980305ec220849109f92ec63b58bd7068110d627884f3068103165ad80c507f100be017843482a31a9c0a84905897e121427f4131830a00fc03d80ef120a04c428142d985b219dc16f415b82b62a62481c0b112b9209e34c8bb1140a1d5a3e4c03d1205009e0138826854b1b2c3e44151854a0542482c9050a0528761a385d7145926160c3844101dd1b4e363898514390e2e05486d2870f0e2c1c38370978b06140b98060933b1aec21f8bc50e4e2ecc4ce84fc860f089c1834bff8256062a5fec7270e5626764ce826f131d2ba6574870a94a30ef427f454d83ae15ac300854d0d7a29425fdc3b706392fe626a84fe97ef1104247893a97eb14442b1855f16ce2c525f9c28b0b2a07840ff49eb83be003a240c5110a81058e26d84df02c6120245bc5930b2222da2acc4250e7e162c4f5855897e30bcc17c88e697df1d9c5e94bed8422082c4ab4beb8ed6061c1a040b5816a030c00748718eea21c240dc77510352fa646182f785ee228a50ac4330d8d1d363a68a1492b31dac4ac4b778b2606240ba80610c3207842b1893106c52b6e1578b76927b1abc2bb86990a0e06c42e68adb1279294628885608e371d242198585151d18be1af850706921a94431886510da202c492896f0f620c4c41584310a9e277c03283710282096438d862f109511ee2eb85c717d1005e217858506921a942938b3d0a56294433c850b002e02741ee877908da11ec3fa43db8d4a24744b783dd07be0f0c1e280a707b62fa60d589169083149c053809d108129fe3f58a7e97cf003c28a88608407072c005803d15f2080c14481e496c3123c385425f8a22164c0e58545004600b457c89d701de2b5c12f8b60959f14fc1c7865694db12fc52746db80862b3a102c84f03ca0812130c26104ba1b6c5364be589fa0e442804be389261c2a5f0c1b7069a14b25efc2c1040d2f7607b80fb122d2f6e1b1855e97b31cd438a432f865e19725ebc175031201825eac9850e252f4e04f8a4697a3039c077843f01b1275e28881cb0b26275a5e4c6b113512f1e1db8500978b1aec261872a97330a6c32f4b85890a08662498382835314443098927136e177437585bb043206a40cd888896f3030407449f981822c340778b8513f100e605e803901cd29de4938b78949f1ae45cc49218fc21fba178c2f111a5219e16386ff8a62230a355c6ab10ce2454261875f149d1b2624683e389060e0a18fc6010abd027e04f8bc483a70174315865c813f0be45a4809e839b0ecc281409f813e22a20d4c009001a074a04fc2f91482073456486ff0352027c46141a98e021a242cb8299124214fa04fc2ff013e069c0e687c30dc6286c4f186ad11c21cf446b831510de2f3418f409f978e230c37086df07062f140e6809f01e30bfc5e6409f8dc6278c34485f30a8e0b2c5e88bc90a8215ac1a181cd178e2b243e186ad0dc61b2436088d311ae22f453b845f11c21cf40b6873b0c0e218c4378865062e24944a2891d057a027c1f181b3035228640784bd1839a2f3e21788d6979b228c5e5c0a911ad2f2617e8bc4978f0be45e2c1cd0f86257e59b88d4839b1b8436f868916e6257c36f86e116e61a2c520849907fa0b045a586df0dc22dcc34481cd12bf1c042a341cd839a06fc0e58bc512be12645204bc5978a1b344494bc5859a)) (q (ReplayFast.packedGroup 6 0x284a2d2c2eb13c50fde2d283f68b931dec2e445e1973615122d2cb5b06b60df41d98bb714fa140a0cac5710a0e065455e85a48b8b09ac1a045a98012010c044457d8afa2a0a2d3c51b042e16ea16ac597124d001e05480a3014e027416a80070f950f161e2809d07c1169635283491455168e1cb839b07ed08de11b88bc844f1f2445e4069844e01a2098c227026114d61138534865f0cbc45e41cf839e22f2141c28311790ae615c88bc8b432b1445e4551844e288a2a7c2270e3114b611388be8a4f281c45e4525920222f220cc4191179028605088bc8a1b2b3445e44dd844e2b9a0cec227033909a611382688963280445e4223844e088a0ddc1bb117912b640188bc8957262c45e447b844e25b210ac215117908fe11f88bc847b08f445e4285850a22f202bc22700ad085e10b88bc88d7089c2fd4247848e22f2120c241117911462f288bc889f089c2fe428d851a22f2028c22700a101561138054853f089c14f42a1844e0a8210fc227043d092612488bc809f013c45e444d8bee22f20eac22703a90c2611383088617089c18544158bc222f21f2c5ef1179091612288bc8793241c45e4243848622f2148c2911179070e0e188bc86030c0445e43c78d762d5a1d2c42f0b0a0d24400831486f30ef42804369960227e21b3c1cb13710d4621388f6869b10fc27e433b96222f6a19cc1e5141d0cd6137862485530f9445e409983960aac1614087855203dc04c83c9010e204c20242bb8a020aec27e421b81a203a20eec51b03ba086c0d2430f80be05c45bf41b9887a0f3449d8b5b001d06b60d681b90eed0c0e2cc81fe85fb0bb447142f58d5a181c2b9824a85e303041e683fb030e2de44dc80d103822222174c0c118110226076808901dd0b7e17a88bc85b32f140e6425d8a261d943e186150b760bcc1818a91043e288c12e852109ca2cfa14ac3a514390a4e2bf888512120c5213dc597138d09d62f48ace84cb0a5445e425b8bd622f2128c63d04a218da12cc4c31339092e5ea86c6846f165c3194233887e061c1e689f8802b0dd400a83708463106c27e422f95aa2f4c5c8811c84572b4430986bd06c6158a07cc27901f1071e0e388bc8453197c5a181db87762c7c02e8073109e07920ecc5d10f3e253437c41b78b1a1d1c2ed894d03271d1c2e88638832314342d441678e6a1ab44fb898082c71d442c5813f140a1d3209fc58b142904962c288cc8243092c109411d813e198a079c4710d421bca071c293117902ae24c80e281070ba445e406984d2087c132856080cb0bf445e405992420d42008c80b078e24dc227886880070d7c21385070d5e1a642c28059000606dc0348083145e20a4419896f006a004449287bf10ca3014218854f0d8e2eb43da82590e82211c119823b0b42184202cc35f084e141c35786990b0a0164041852d105220cc418896f059e0b4449287bf0f62219409086710862153c3638bad03221e340ec8741046a1f7c591405986be109c28386af0b0a06c40d5806500b2203c3ce82d1024101961af8427000a141c34c8585106e20f4492896f0f62218c293837100ca2eb42eb82d107621e4c3384059835606c41af84270a0e1abc34c85850862153c12c805900ca1f943d8896f10da10543638bad0e82184439c8c0480b310c42c28507035606c421380588107141c35786990b0a14b44b7833910ca26a2040ca4116c101fe21d894280d31a642c28be0800b1abc34c8585104e10cc3aa86c710c62194436892512de209403f834705e20594167806904ea09ec002808101060de4226836708d9020e28385850d5e1df43da877b103e255c2e3897b0356076c21885510c1a12ea040c5070b0a1abc21986990d8e218c492877d0f6a0d1c436882510ca25bc26e84df08d60d9c4ab8c050b8e06ac4bd400585e20594357858508661a643aa86c710da2094002846b14790016357858508661a643aa86c710de0bc404182d1058e01a413a8165059e01fc1a68347069221b4412886512de1e2443189250f9a141c040854f0aa20d9c27084df08f204fc00285c712f608a416c8450800b1fac3f787b30f4a076c00281ab015608bc4bd40818d5e161421986990eaa1b1c178808300d209d40b2807f068e21b441288651256218c3e68827046202041b384df096204fc53f82c70b4a169c16f845081031a6441387550d5e161421986c710ca24ac03f834700d209d4118886f05e20b1c0b282cf069a25bc3c48863129624943e689d1023a171c4bd81ab010203cc50c411d8fd62114308899b08a1020e19a8068810306ac11581db143204743d980810106168c3f5406985e21d540b286af0b0a10cc34c86c710de1f74167807f0a0e218c492886d104a209c19d8163024a2744218855106ce0da40c984df00d2050c388825a824b1614357850708661a643aa86c710c62494178816510de1f7419d8163059e01fc1a3886d104a219449587bf024a14940d581db0f6a1ee4408830f0efa01140348167046e0da43fa85a70a9d0c3e163830f08a3238c1b0c16111a504962c286af0a0e10cc34c87550d8e218c49282f102ca21bc3ee833b02c60b3c03f834710da2094432896f0f7e209c4bd85c7024a1fac3d9884504ae0644119804512ae2aa40a18ba309be0d9c2a742f186c21d54357858508661a643638865125625bc35185d5121e) (q (ReplayFast.packedGroup 6 0x14ac41988310f7e1e144b4834f07ba029c04e811b047202061068211122d01d6001877f016a036c3b28025090a01d41be80810caa13fc260829b147102d63b28025090a2f4c370889505160f3c2208c0280eb01d400188e5004a014418280b5031605140a587d512bd02d65e282891701014600188e5058a036c0288441010a1d3447540518eca00942428bd314de0a2a012c765024602d4426812b091e02045b083b30d121a2c37181f105b201d40628147050a009418282c4804b01d41bf81270316017c0a2802507fa25741aa800f059e0c1c111829f037a077c0d2402587e60e8411f802500a10a1627c885f02962ffa062c2d903e2048c426876502562d84371848f018a11043ec8bc510be0a14060830685b3048c42687650256123c04083b30a06110454642cf8ee60b1213dc2d111a907c63b28123109a04ac2478081076602d4330865d0b2a18640f88a38828f051c53a8c0901ad07c622082d883a710bc48e896f07b504ae091828a81bb2c3c59586bd06c502d605a80c582461d9400188e517a6123c4af40b58006048c3b28365059e0e0c5c285ed13fe09ec46b8b610d1602d406283f70882225406e82d1180103763b283650246000c1678383170a27fc2f6827b11ae2d8434580b5018a1b8c1d98a870b360c1c148865d0c56017402f81f0818b10ec604894f039a04ac06e80c4816b048c00182cf070617b43b2827b11ae2d84371868b0d120ecc543859b170a049c3b98305016a1974315805d00be07c45b8843b03a507c609180030eca0fdc220818b17f102d60fb81f104460b0c0d280b484f7048c13d41d3876617b40018b850eca073427c814b0536074c0c542cf8eca0dfc2ef80810517235c13dc0030e9909865e2843f16fd097659b88ee84b30be4366423d85f22d2a091c12305fe01942ef86df0d9e228c17c88d711862f34165842f05f2230c454823d05fa237211ec5df06fe144c13d42198a12171c294412382460be45a4419b84e623a2091c2f9148a000c3b283830766048c45382990cc219742ca854b17d62cba093c68d0e15048e1c18a4507661b043b280030532198432e85950a9618ac02f82cd04162252001c123000612fc42640038336000c3b288db176a049a0cdc7090247048c12c8003047a061c0918765120a08643b28003033608f436e8a4711b6131c4d980610cba198430b87250fa6166a11ec0030dba17f43b2825d03362f5c11e825d0eca000c0cd8bd7120a048c10c425d824609661d98af1090a0e0a11ec8db0a06130c222419b851622d2001c0030336124c578419b82460e0c001848515e1000e2f685e70006048c36e8765047a0e0c25f848514de13e427e8bb3024e235c1d1819a847b17b4091823d097e0e0a11ec00302461b743b28b5908722254213842f170a0964479419b83362ff2001c123000612fc522800309c62bc2001c41b0dba1d9400183a309de2a34220812711ae066c393864315e1066e3b286dd148e293c3908987059e16f41af88dd0293141c2b886a5069228b2093c5210c86261a001c7650246049c00187650a42235430d8bc513b1000e3b2812300062e1427f81851519049e27f89050431000e09186dd0eca000c46b848f0bfa110427f85ed0292062c09387d50705000e0918b850dba1d9452788d5148e13fc5fe87ab0e421974167800307c9048e36e87650c2a177c2fe819b130e08f4277812311ad08f630a87650336148411e86ff132908f62ef86dd0bfa235c46a89990c2a1b743b2819b059e177c4c38a4f0bfa1c343b9825d000723741a480028337177c36e8615033616ec3b2823d0cba131c130829b0d221a0c2ad85b313660f7c195419b85c6131c3b286150bbe08f432e89b305361b74130832f0bfa264c1e385b90d72066c10f83df85e6280a0cdc00b03362cd42cd42e38b72131c3b286150bbe08f432e89b30dba09841718728878f177c57842e38a8e0caa11ec5df09ca2bc2091c6dd0eca177c32e82610b3a0f6452787270a421a0c3438bc10b76261c171823d043e119424b800b0336228c1838b35056e0b0c04b836102462372167c3df097e131c3b286dd078e1e941c185ed07660b3a3d2c5df15e2177c3b286dd078e131c27282cf8cba0a6c4d988b1059e23b21efc7650dba0f7c393479d81de039c2068ab28f271a4401088768f23231c5a688f08f13044c461477f92be23923bec99911a90bc62198427087222c444882f104651dee60589f88b931a5c3a388071659082e4d98bea81eb1b443e7887b05b60b7437d820b01f603d42e44777885625bc48e8773060a228c23983db87b6005a369c4250da51dd65b582c28cef29b447242fd836a16143ba867713c62e7417e477586921a9c15e89790f8e19e43c28b128e9b23941ec895e8e730dec3dd417b82f6228a38cc03f01122c6a05dc0bb114502ce4518b5101651c462e7847516410806136820089231244451470f87560762211c423147d0e9e1d3863a8303060445146ff83122f1a379c7490c210c7e1a1886b0f4621b43d889e7063d068e0d185508d9f1da45b046a3855a2dba331c587174918ce2c28a148c231abc34b85d50ade1dfc487460d875610cc1bb45fd8eb62d822fdc0bd007a03ba2fbc6ad0d96180430c8bd9061a2ec22f7c26f1789160e34f85cb13d220bc2c145eb8c3207844a345e58766) (ReplayFast.packedGroup 6 0x1dac2de846500060b2c5a588e317d22e4c17382210df621d44a5845b08ee029c20d86c50d86050428083b7156216a421780d911ae08cc2ee86c882830c3447181870736129c22a84a3070623f42be818b0aee16b40488b78814f2e042328a4b05962fa40018b4b08b611dc0c3876b0736029c095850108aa0e0c47e85dd0ef62de2095c00311c60edc030845d0645029e2328a4b17020b2c5f4800311c62d2c16f845b08ee16f45c9876b05ce088437d887b134a22043df8875124a202c469839b088210fc46b88fd122a236423083c5088e11642c783c1014e0a7c1ee867706460d14189835f00c227c42a9840500c607a40f58141025511de00188e3030e016c19281531562163c20d829e88b7000c471876b073611945f5820b0c8a195422d841b09c6148422ec58f053d116e0c3850108aa05545bc88fc853f1ab439a86cb07a108be34b81e388ee260a094c50102b21104094845b11f9074e22782de833f130425f838280f301e42ca823c80f303c426187670f8615642f6833f05f2019419289b30646018403c85fd0cb22d0c32f85df00e60e0c22e84c906c6158c0cf81e308f6081c004802b0f3a2cba034c069053d06760ce82690ac1067e28c819e81e303c408ec2f9118503c603282cb01e204743b3807903a622ca03cc003013e08bc2f385911312184c03c41d38ece2e5411788dc823b000c34e873f02261d9c2c2834f036a21bc432894512de0bb44698a0b012e22a45ca81d3015604741c141d3972a1d9c34586e10e061c041fe8629071e0e0a08ec48915d22122078c00303a61cfc0898767023a0bfc07888d70c5e2372319c1b5015226444ed462f93b625841a741d38ece235c08e88f503a60be409241d385fe000c21584730d5a1cfc363886505f223340e980648c5702a417f46298b2a1f121aac47305fd006622080bb09220fe2009c01900260d52313c0bb162d0c9e19381e28c4716f42e881c70a811886241896a8c3b08d419a44d3817612441ff44a5894a134a30dc601094e17f219ac5fd066a17c20b7c4fd176605bc030417f82fe121c27f432f882a0cba184c57100c1093e3a1824e8223044418444a182221282185c1110615031e08880c6893f044424f40578222015a029c11100a5042e088810a821304440844137826e228a0b7c16f114505fe0bf88a2892b12544514487890e228a0b5c16b114504d609a88a2825b04b445140b7816e228a097c12f114504ce09988a282ef05dc451417982f2228a24dc49b11450bfe17f88a2815b02b445140b98172228a026c04d114504a609488a281fb03f445140ff81fe228a198c70d0661186638686be89a71c3426946178e1a18a230ac70d0c551846386862689ab1c3426a460d8e6223922fec72711c917c639588e48bdb1ca447245218a422392263c4c711c9171e3b188e48b73187447244cd899a23922d9c62111c90c9e19388e486530ca44724325864a2392191c32311c9132626488e4899f133c472459b8c462392190c32111c915f639188e48aef1c7c47245718c3623922adc61511c9156630b88e48a971c8447245478e4a2392295c71d11c9149e3b088e48a0b1d6447244f98eba2392261c6b911c9130637388e4897f1b9447244978d762392245c6e911c911b62b8846c88ef24ac37c44298d6e18ba1fbc6670a090fce34f8aae87cb1a94540424b8d5a092a0d6c1b50359004635b801087bf1a6438d43db8d422a2a1e8c697151d06de34b8a3a81f315dc07c40b58d6202d2065c279036d021e065808682c71a5c0b141678d2e059a1e3c6a712210ece3588558835316440d443a18b2a2ef21b8c6af1395031604f80c486bb1adc2be43558b1618321a7c6990c650d36350847686571a941a7413f8ea204fa183c47317190c162e68abe8407165c10143018d962f62147c6b1051d0bf61e8835c85d31bb449442e38d2e24b216cc0c315810b3e1488526858b2d4457a42858dbe0a1211bc25b046d0a7e2ef8b96847f23ac14f86ad114608fc180429f8e6a1ab414ec47d074908fe14e873f0e7a1cd411f88f0853b1614475831510ca24744b7892b130223c43bb823f114a173400b414991e223b447783c10af210841a4835f0c5e05241b889a90fca1bc455a428b91c6237446c88d30e96109c30842858bc62b62048c0d90be2024211fc00311c108d625f88e484471d6c472421386fe2542108c933049108361488595044d07c65df8be683571d7c472418b898623920a5c9b3053a1b6a03cc0790cad051e1e7844109060fe20a2c61904d6158a095c23b046a01245f64127818211044dc41238916228a08dc69b0e8e1b445a040c5944e2d8205ac73f0da5027624689cc810b10a446c407585b60b7410980fb0e71014625e834c804b2cf4466400781520bf2001c765004a12145e9800300ca0be400382ff1186228c46b88dd179a10bc17e40078eca00942428bd3000e11045374007912a0964001c05104f61d94012848517a6000c44a8007079e110417483f6800f225401286e10eca121438585bd060a228c179877300ea000c4728bd304ba021446b8b8103ce02d4476809d034e06ac3348585000e165410381ff007a27aa003c507000e27ca05ac4bd07a610fc3eb846309fa0514084409d8eca009424286e117e21c2c2de830511461dcc22388ed0b0a0f0434c8349085e))))) (q (q (q (ReplayFast.packedGroup 6 0x9403d800b003e017c148864f05361954227815704062efc280844117cd017e01380030736029c012801f0b7a1194057856b0c9a165c02f81d70d5e238c36488fb0706030c46b845508b217f428084970836078c3a588ef0c6223b2057c01f0016029c001839b004a01ec1b280270cbe07fc10384e5076e13bc135803d00c207940a981a1070603a42098483012e235c43088d9032a237203dc1cb089e070a02fc0270016009400f80a7073616f423280030ad619342cb844f079207f435786c901860e0c22a84590a0217f40728954804f002c012801f014e0e6c2de84650006139c0bd8187004e2f142b5864f0b2e113c1e486af0d92030c47e852108b209ac2fe81fd0d0e2b1a005c025003e029c1cd8003151a1dac14c800b09ea197c2cb81d280170a643b5800306820b7c2278597039625c423d826b00160792012c01f014e0e6c00183810b5e10542d6802500be2cbc546876b05320bdc02b88fd015e13cc277843508760fc41f3865f175e003c15782c30d2a07e430c807b01d502be053805f151a0a643b58b2f004a16c42d684150736124417e8057001e0ab40de847b034a077432681f317622f5c03d850102ae018202fc39b014e0e042ee801f082a017c2b5864b0c9e193406a80af004a0d6c00181350d5603b408fc0c116022c3454e40ed91f60e6c2de846511ae23f408f842f01d904d62b5839b0b7a119420d8441087e235c47a88fd16ca047c076c8e303c61d2c4698a8511dd02be001818705ee02bc22088fc81ab029c1cd85bd08ca000c3be8beb030e035420d8441087e23f45b281350a5e08fc075c3250646018206ac30d030e140409884a702ae018419186b311c61cd4230405f814e177420a8381003e0e6c001805f0ed60a645f581870cbe0edc277831d015e0c2c09980e902a60184191826b03fe069c2bc88e311ba1cd418940af85ee23f4060836880bf029c2ee8025003e16f423280030efa017c32981ab09e213dc3598579015e030c05bc0c10741017e2ee84150efa0e6c01280a70702007c2de84650006017c1d184e509de02dc00782fd0fae23f408f8b6511ea235c2bc80c305160522061c1eb11ad02de15681bd0586208447e80b8815f0224427800e80bf029c01380250b6216b42d785dd07020e6c2de80030cbe0a6c02f84e30882050447e85210bfa054c0a786870d0a02bc07380b90a4502be0f781f501ca069404a800e80bf14040aa80e901da02bc0f781f5001e0694156877c804b05cc32580090bba0e0400f80a7073616f4001836500be2a3401e80c3004a138c220843f028223f429080b701ce054c06c4025804a2a32061ca8d007a0024273817b09e623f405f80eb08222b943be405f803e0d940b9864f0c9615ac00485af0702029c1cd85bd08ca000c02f817509ce0604279818701aa23f4209872d165e030c0e482c30d0e17f442b823e80bf002c053834100be079412e803d03d207f40a98b1c84bb002c0f285dd0702029c1cd85bd08ca000c59782f7039223f40fe8a0f01862c040308b87064a106c359823e80bf17741c080a7073616f4232800300be0c8c13586b303d22cbc17b81c911fa07f40618b01170e106c11fc47711c507a6004803d03fa00ac5e841738016007c05381730ed60a6432f8afd09ea17140f241738bba0e04053839b0b7a000c546803d02e613cc27784e309e211040a0865f0a4223f414d80b702a6039a0b9c27b03d1009e0b9802683d3000c44a802502e613dc013c4f51731009601e85fb01de02fc0f4401f814e000c2ca801f0ed6194432984f109ee09ec44a8289004a00fc0138206804b09ec44a80dd0512003c01f8088803f009420a85af0702128c0538595073616f4001823f04ba195427a83b709de03741448341063a007c0078535165e07541858bf3015a216c030453585ee0bf447e401f95fa07840308153003e2cbc17b81c911fa081c06183a196022e1a144c0dd04f62254144800f007a03bc0158206851302bc07480cf01a201841b181e10ac502be05780b103d109762ca80030cbe0a64144829b04f622545e281410a02055426280ed06c60e820a0c27b112a1ab4232841b0882235c12e8b37028223c42c2822e8a472cbc22081e8847f165426185fd0bda13940ab8b98804b0e6c2a980a70946000c1cd844f0522165412281ff03c208fc199876b01062f5c5d8865f06620b7c2778153165e03a404b85bd11c61b2423282e310f62cc44ad89a5024a009446b423f87c61b2412e8b37047e23c21f1c3e303d1128e05385950736000c12d85dd0946072c3be876b05322ddc1a0865f076e0c7418584870705128e1cd80a70b2a17742a9825b0006148c10381ff03be128c3b5827b0a6a008c00783830906235c0f480330cd22262251c59503fe077c0f082070a22154c001865f0946139427a83b709de0d040308153029e16a42af86870a6a008c23d88611206003a2d4c38306c6115c42a45538356067c33b83828a47177412d80a707360a6414d86530946131c2618519833e17f2251c27b0706000c241848711ae07a401988990a6a04441ac82ab138911de34b847688f7197c10383b7008111de36587350a4511864f682e288b715e414f44058ae21482189c507127107ae34d814100660c5447888650d9629ea0f4c9990f2105060198976814f22a45258b81030e) (ReplayFast.packedGroup 6 0x7400b80eb0312011c192817d06460c842e3808711c20edc0fc84ff02fe156c24a8382810f073417b8b2f009b10fc130813302dd007600b80eb0312018c023832502fa0c8c19088dd0d3e171c0c582350afa151c2bb8915009a042c0fa830b010a23841338049076e19742838129083608bc06b844512c6225446c88d315fe0d7c00e8087055e0b0c08b83e90d29045e46e850703ce045c28d81a1031e0e0c0fe876d0ede0e1401887f70f660ec43ed8c04855f0ab419c8a4c845f05f429788c1073e015a042c915045e088404287fa845f175448a8189045e235c13c889710ae172213cc18904f108be2bf8747122a0ca423e889d04ca08ba0fac04d002e011c2a3823503160b7c36681f484df06240be81ef088a0edc09441f5802e03ac16f8189064223740fa88e103de09bc449827988821c62137c91511a61b443fd891304cb106c38c41f5864a03ac2e383b704ca0cbc1c141ef922a238447f8747025e232c46288d7084e046a097c2a911ad013600b82f70d9a005c07585c7008e0c940be85770a8e15f40c581890642073447083b70cba04a402684411129013617d817d088a14bc026812f089e0cb42d68090839b0bec17b891503122cbc38c844102c3235c5a988d2809315ac2b781f4808f22a416988e3112a22a400b81cd11ba161c023804902c223841378beb041607ec263864903dd05860d885870baa171c165874704f21fc4428879f0c720e8c300852103161d1c0c385c71186236413782e7055e140c11088d70d9229941224049802e0b2c5f4404791ba07340d885870baa1a6400b830d0642234c1108b4b05ee09bc0b088e10e8e09e42c18b390cf61424285804700922f7449f426f88361104135c2fd11ad058619289b302c1091626184bf0b7217b20e6c017032b0b7c5a54185891a07320b0c1870b8e0c9407583b7030a062c094410d8182110425f86c910bd005e5c088d5002e04344ec82c7091e2fdc22088c3018214da086c8d505a2225446a8999002e11045c080c116021ea41fc80ef0d922f1427b84e7097e16cc29085fd0f5609ac59481fd032a091200bc8d505a2005c44a82c702c2005c00188e111ba15fc1bc88d5058e1d4c2e688d70dde236421089fb10ca08b420f834907821a9448e896f021a0f0c195884082c30584137437991aa005c189c2c70ee6230a00bc01711ae238c46e88d505131d2c2ea86a50b0a0d24144866d12fa2d12144c74b0b0a0d241448314815f15642ca865e802f23745c088d511c6235c3a580af035623842e5837908fa1be443d89a512b6005a057c74b11ae0e2c470837908fa161421783a50d5e02bc2de8312830b06145e3438b8e96235c2bf85cb085e0de423e80af07490de63cc899886d310bc2bf869906be10a431a86c6851706d41c5426f8006088c3e18497031610fc14580a70be2124c137898f12320de2194c57f055d09a60c584970916029c13485f085fb11f45ce867505f908961128248862715642d043118cda296448a42af88fa0aba17ec5d50692297c33983e4855f108435887470b9608ba145c2230f86062c05384fd0bde17c2144c86512de24ac1f9426984de0ca40304267853216540fac5c703e9043e046810f09f5097619085ec848f12140c38050847f1b844b9423185be0b9c296407180e215a2094c1290a05087e2a384fe83f7149c29084c7041507e627f800b0cb907d62ac865f16860edc0de412d8bf604b453c40e1887e03820f9c6c708ca08c20f8c9590b7a26b20f7c1870ed614020f5c5c7030e00fc0758341053205f414381fb03ea131c2908a210c4a2c5425f85f083d30e8c26c890c83a71cfc2128a62837b130c075819f0281069621f84c71715065600585f882eb062c2f84173855a0aac3468687043e09a413385ec82ab15642f641538a22130c240846b0b7212fc0a4c55f014e0d8a0a0c5590a4e17b209ac03f063901a64cc88e3166e2e24298877305e60b4444a814108ca123c24c848902ca0e0c09a88210d221a1c156831111ba10cc3e0800511c216540344135966e0bcc0a0848f05a2225421e813482832e2459b82d1112a03045808b7107f2110409ac74111a6236446e868f179104c61fa8b088253002c280865d08aa13542a340ed8006238a070c18b0a0103565f5830b063a0edc09840c38616015c18e83b7134d017e5eb832300bd02be336866f11ae0d241f240a78316125c2fe407b8316125c03f405f8ed6139c2028bd68017002c31f8645014e000c1cd85ab00be01ec0ff826d040e190432180af089e0b7c546803f00c22f1436485bd0f3223f422a845908ae14040a080e10ab204a40f2854b055a068434a40af840e07fc3648abb13a9017e00586450b5618fc30080a7073611940018b2f07c62fac18680250ab2009e3c488e30602265c171402584de1854102801f807e03aa005c00b165e029c001839b004a0f8c14c8beb003e119447186c90706121c013873505c6242c35788d70af20c52013c003064203ac18583b7048e269a005c025003e000c005876b015e06aa005c0030736029c012807b0016017c01382df089e165c0938af903e1009e001839b004a007c01380af0a4211541c140af8b7a119435986c911ae15e40f5405f80060e6c053802500f6002c00f82910c9e113c1018bbf174215140938358804f009c001839b014e)) (q (ReplayFast.packedGroup 6 0x3bc0be8c0f1269007602280050022149c2ac859505322d0c32f81bd00ee01cc5ef801c810f001417b804481030554022c0451185013e26185270ab20c2c245825c808b011446e8017086606d408985850102238a022c0450022001403c87c309f223fc46e81b502261a6400884c3002e23842e6875108661b1c437886510da21ac1e387bf12de20943d180a5013614a44d7850b0ede021c0ae81190f2e09dc11d404585fe001200ec0110986001400b85270b2a156414c80af168619641a083bb033e153c192832d0f7a17f420684d08013002405f87fc8023237406b80450022001400b86af0ade0bdc00e8437009d007617b86af0ade2284219801c81af001417c8044810b0b344504045965e004600286af11ba15bc0228011002e0bdc219804e808b001417c8011800a005c46e8011008902062ea8749022d0116357856f08660114027c01d11c5011621982eb11a61bcc47140118d5e23742b78005002e13e43e180110c5a173404287510b320d3c21983ab10c621ac49e812d124a1e8c45381a70c7a09cc0ff820703ae00fc21880eb0266232a008cb49118622a446e8017000a238417f804f0f8613e414c88d7015600442de823f0e160e0c2ad865d077601cc02d81830fa601140b2816a808b02c405f83f107d6003c094851b092e2dd434a4011800a238417689e311ba005c2b782ff11a6013c21988d7036a1abc34c85070a5220a441987cd101624944a287bf057a025c052809b02d6125c46c835f00220a54040823901ae011433a86d908da0a3a0b5c005053205ac19280eb06460cfc01f87fd001200340ea81e503f905ae3e184f90fc61f4c18485ec809f06d435384730c6619f402741658d061ff42dd800d0aa1055617c80048267125c470800511ba141c2f685f10c02133c1b8817d03ae0c0a094c1830e31045624b87c309f20a5c0be80eb0251007634c801c800b001446a40d78472045417040858ea217340da8433025900762ea874908f2078a002c0d7010a2e0400b88dd13320014546827d0afe173434c816508661d5c50f885310b2235c4a48825018204fc4f08b01122a1194582400591c22a3400b88dd133202145c080050266237400b8b81010a035c4cc80050eaa1a6400e88d701822c044718585086611e454f81e3152610f448a401d91ba005c5c0808501ae2664002842d11c6161417e40058f86141400284c30b2a156400e85fd05e6055c14d80af168624641dd415196022a4a099c5d511c504b634c856f0d5e2792094c4cf0be1042e4d0820481af23544338a8d11c62e0446e8017010a042c47088d5133202e414488d7160217543aa80d70b0a10cc00288d906c6130c2ca85590d62157c08b81a70e89047643d8949069d045e34c86c70cca273a085ca8d002e021446e85cd17022354163827d1186042c47180b91602035c46c86b102c5042e471828911ad035e05c843d174e04b4411408591aa0c4c04240a782ee05ac030408787562a6430d8636810b238c46a8b81002e23740428585010e23844cc8433151a0bbc0e1879901820b0c1108a4d036e1abc106408791ae2664238874f074a2df44d2887b13fa1e62042c8d5002e2374546857f0b961d3c34f82c711861e6423c8b2110f625243f688d90b02235c060843d062204fa02fc6d107bd013e2158782803b130c0aa4017802e007412c805f003a000c3e180170b8e22540c3804f08821b3c2478503072613f40c587190779013e00b805f003a225417c88dd0f12000c2e382ed05fe234c470818700ca17343e1804f008e0d040be84c70be2130c04288d706d2232a042cbcb02a1013e00b88dd003a017c027811c8093061c38c84ef09c60122027c3230b8e225417682ff11a6061c032800311c21f0c0428247031610fc13080a717ca025c0278382810b236414588d680bf007411e8016809f05442dc401d803a238a024c189134e13fc460839d00ad011e24b8174803b007402380170b8e237402788e1053201245d88beb068215c40c0805f0a42062c27584ed10ae197404282fd11ae035c342808681af168c53940878d1617b2042c2df165d013e00e8047002e171c46e804f010a021c06b818717ae045c290859b10ba1abc0854117830e062c48a885d021708843fd40d791ba172c2bf8747003a1a7c02380170b8e0d04139817d0616131c2908601032629a442888530cd624ac4a481f30461021e14682df010d02162e382e701060214043c341030e2cba042c48b0b8e0b9c2bf874704e60a5c0be8269098e14842f886010986064c2b68853119625245e4404f8b9615fc3a3869f0b8e013c139828d02fa131c29082eb0c02064c42882f712de24ac4878771036a2312027c1810681007646e8047002e171c19280eb02fa062400e8087009e02144708049076e07e428084ff0ab6106c364826a810b021c02788dd0baa007400b80eb03120c8402385c70e8e15fc042810b083610ec1354085810a2372027c087003a005c0758189008e0c940be83230642171c06b8267076e07e428084ff0a56152c2ad82df0d92045c0be826f031200fc297804f04860e0c0fe845711f2079206bc087003a005c07581890642011c2e388dd11c21d1c2bf85cb01ae0b7c0858117887e2cba085c49717662f94280846507461be443e87a30c6e180428c40d785be07bc13c8b2e810f) (q (ReplayFast.packedGroup 6 0x1a616f85d102bd011600288b711c2036c2888b2f115227240e58ad3149a2bac00740178a3e0012003c94b104a1e8c1274005808a0014003801700d211e4040404580ee0adc3be8045021d01de03b88d4808b001c022801681031b2c35683df11b900d601a8372800f021c3f980070f32230a017c0db1485005e0028017166e2354043802f002e235a017c02f000a001c04087350041020600286ad11ba02041d28007004200ba040c02f000e11f4010402f800a005c4af401d8d5a0c5c3078300802f005c5bd8007002e079c0ca4017915202043168007000a2374057844111fe005c39e801d0b961df4060811f016e2c040778ad710462a4c5e28283005e141c0f04017815e110405288c3010202bc46e862d11fe021c22080a5021e172c00286cb0e7a1e24003828d06660f6444187fb10ea21f421387cd12961e8c46c811713c6234c52b825505021804303860501e20c3400b89851776098401e80d1142208540074017879a0a3422080b1017e003c0ef80170962037c42a84c500c2085450840f191ba0014365888310ea252c39e87cd04aa21ec4ad87fb084e172c34c893f01e226ac07b80fb0a1606b45858a54822f001c041410f800e0082057cb2f151a001c16f4081810222a2043c00705f502060438441000e23841488081133203040e1811f016e2c041fc818d095607f4005824912661652040c08111a9021e546808191c20204043876b000e11040c38185021e08341ad8007015e06143648383177213f2087c8dd0ade141c3b58007010601dc4f180050e6a0a440c38341061a0bec16f88d30f121104365810f11b2109c5e483d110c611944a58a4909f9043e0028735061a1dac0c286cb11ba1a7c1ec8401021d02be20a80ae821f03c443a82e308ca25d2078c7cd129624dc52b82dd0e2e03dc07d8794815f184c2d04087922601de00382df1185008603288e2802f077c0dd4007800a237400386ad0e7a008400b8663000a001c31688dd11fe008400b81b10d961cf434c888314ba21ec1b7895b0a39005e00280210d96001c35688dd00ee005c04387fb083610bc17888ae810f001401086cb000e1ab446e87fb002e021c03b841b08662174052c821046603043498a66802f2d2c00280210d96001c35688dd0ff62cbc03b80a511ba001401086cb000e220c43d895b1102251431688ff010e106c21980af084e1bbc39e830b118623644a983050cf60d0c58180970f7a09841ff831d002e1b22057c187092202ec26987bd1776063458c82eb021e04da052c8dd000a00844fa88c2810f001401086cb000e1ab446e8bcf0ff501de00280210d96001c35688dd115201dc44a84390ff501de043807700421bbc08b877c810f257c002407780ee008605288c30596244c01088dd000e001439e86ad036a0a4c00e88d70882061c31688ff0b9a22a44718769091e140c04388d904f22f2458c8acb078d021e54a838f12e9008646e8007000a1cf435681b500d218b447f86990b9a10cc1a783ab0cca218c432886d10d6252c4b788250f460c142df89af04a20d1c16683ab13622a6409e87ad15ba255a00bc28703c2087430f8270800f238446e80af0baa1a7c00280070d5a1cd421c89ad123621ea003c895015e001439a801701e21dac003818705ee046446b8441018208cc4fc8185130a18841b186930d0a021c161838315da00840cc8b508233001435688dd015e1cd414e40f1912a2e0405786ef002e001c07888d7022f1104060882116020aac088801881e302bc00287350d5a23742ea869f0b0a0c5406bcaa310c9005e00b8045015d035602e8330815f001c052c01d01370be4471401780ee005a043c8dd0ade141c00286cb0baa1cdc0b388a90836054200bc00705ee001403480070a6223c2003c017000e021c4678b2f11ba001400188d10e6a260443d89490d5a1a6409286c71332106c4638b4b0ed6000c14c80d4810f2cbc00b88dd000e001404386ef0e6a27d44c082cb10ea23844a5877d0ed622a414c8595061617dc5f58bfb0cbd021e003808181da2382022c8dd000a1ab402240079186001400b86ad11ba001c022c6cb08f20f7a003c01711c200143be804511ba06d400286ad0d3210cc39f877d01021b1c432896f0b6e0d0c09685d70a0e0864436882510de251443187cd11c62d2c3b382ed0532234c4f186d714162b8c0038097014a026c1df88d707320f2c18683fd15de0d02040c00511ba15bc022c0f111c5005e02288e101022cbc46e80050e6a260443d89490d5a05ec3be876b1752005c46b4081808a01de00286ad0e6a237408e898080bf1ab41e0831515c6218a022c01d05fe238a00ec00500d2235200bc491165e110405d818507fe2d740774011892e130426485f0800b001400882df008a004400280170106234a00bc01d11ba005c3c4847900bd011600882fb00090076471801100ca0012008c005002e237402282b7002201dc00e8be880ef0204471401d8e92161c2ea81b10866199423c8a9f0b11004645488dd0102004447085cd010e005c00e88e302be2252008c045000a0044261852715a615642ca82990cb22d0c32f844f037a067c03989bf0a2e081c1b181c915b6003a00ec087000a004402288dd0d32020400b801d11c2238c56f887b1292160446b80c1160201dc48a813e80ef10f458687a9061e) (ReplayFast.packedGroup 6 0x26bc12787ac80d308c406b808100f2027c10686bd166601a415a815100d9001e03b869d00f2238411886ad041a085410282ff022e222403488d90866162c09f886310da001c435406981ae02c421e86bd00d101de06b8081118501b658781df0c22098c0ff40698a860c3c252404f85da0062022c0190ee6005c5a5401980320222017c1e1043100660228019005e01b415b86c101ae0c2c03b4019805e01b400c82b700d2013c3604045808a02263f9802e809f122c261820d046205d4027808902a22d444b3869480d3122c26180d7041a15640f7855f0ac2013c08183cf03d604d4193840b0c19013e106855f02ea2c3c08f8362808b238c03680190986050401782b7009e1b04089869711c204e4470823101ae044c10680bb02f201141b181f30abe02240f680ef08361724469404f8986035c106855903de01a42af8363009e01120a0c06d0032130c2458321028200bc089869711c20bac09ccadf10f6252409f406d805e0adc00c806d0ef904d61e782e903d606b4007406d80da1b02091c235090613f208fc967166501b626180d7041a08c40ba80a1051a01b410381ff079e130401f81e103be1a540758061126a003c049808f099a0562081c20d03de084c0d4838281af035c14440e98462083412f40d7965e0be454640bf817e2382045c4c90bf9006601782b70efa006447140898462083410a815f0b56047c235401980320a240178b8f0226083439a86c111c208c414b858b011a11040c389ad10f62524363842711b202240de80b10435022622083cd013a061c106823102ea0854044846b0b5616bc06e821d1666003c0f0808b16fd023639a8b8f0226035c09f4089841a08c4146806d03fe120c0ef81b880db057c0e481a0803307bc144802f171e0adc10686c102ea078c074815116a201b400c8441011101b601786c1056e03a40de80b1041a07bc0ba815116a2078c14c873504261b2c1998113086601b42fa847910ea21fc4a5882514e20234250838108aa040c46c8337095e1cbc37b811d86160b5c18d4103887a1af40688872811b11e421987350d96044c0dc83fd11b2047425781d303d2155a036c433037a02c40f1820d03de05d4109811302f2169402282eb11b2234c046806d02460e0c119822b03da2a92036c17902a22d441fe8137023a01b2046c1bd03de023407f80e7070607b4115406d895e0a6439a86cb01b60ccc02a8063065a01b4064865b0c021c4c125888f110e22343e8892b0fd220942ec84070f5e0db426f8169063204e2074c29903c608340f78175042609440af81ff040e2fcc0ef803f126a003c02a80610162033c40e810301d20fbc18581368113061c14c81bd17d6022409a830a8513244c017425f842a0a240af41eb8dda097a002c1eb00090a5e3118004852b2e84002429397de00120a9c1530009049e09380048427084c002409d813a0012062c0c500090a463c98004850b0a14002428f8ace0012145cb4700090a2618f800485070b54002427b8eea001213ac5eb000909c62f2800484df1784002426b8d4600120e3c367000902860e38004802f02840024015802e0052134c2b9000908de11b800481330264002425f8562001212ecb9f0009016600b805884b71534002425984be001204fc09f0009095613a80048407080c002425194ee0012121cbbf000906a60d48004847f275c00241cf839e001211dcaf9000908e61fb8004846726dc00242318b26001210ec931000908664a38004842b117c002420d8a220012102c9bb000907d64c480048037005c00d41f3925e00120f7c5910009078e286800483af0b6400241d5802e167a0e8ca29000907361678004807700ec00241cb908600120e4c5250009070e49180048383106400241bf938e00120dec839000906ee5b58004836b218400241b18aba00120d6c9b5000906865b980048333274c0024195966a00120c6cb15000906165a7800482ff2a6c002417b944e00120bbca17000905d64e4800482df12b4002416b8bba00120b3c451000905962f1800482bf151400241558a7200120a8c1bf000905360e88004827b070400241338bd20012096c44d000904962f98004823f0d4c002411d8a7a001208cc3570009045e29f8004821f150400240fb8a92001207bc533000903c628a800481bf144c00240cb84b6001205fc597000902de2f38004815f072c00240a588ca25fa017c8e3118600bc546808781022e02017c005118600bc2888087098622540408069014a049c08681d103822d4415f8694814b0b7c3a482f708f222a4470858f0e1d021e00288c3005e0b7c44a80c10102021c0938441028e26145dd81d103820b140218b5105ce22a415f84650d9201741fd814d001e2d9c29e853b107608ac1b18bf50c02163c0658351053d021e461802f112a02045f488a908f210cc22e4081800a0304288859313922efc5d7800e80ef0014288859313920064022868516a20d8c0ef892e808b001421e80bb02f20c3c0748b7f02fa03440f089d2803f00142c981c7051a081c00f8340805f238c13d802f008901a600285110b22084c26185590a4e06f40cf85610abe17f402e8b6706c6132453b4045808a18b45f4807700d2171c36682df115200142888593039615141a9815280d301a446140778e8e1a5c35686cd08720b7c2e888071559)))) (q (q (ReplayFast.packedGroup 6 0x28240708914805b292c00fc0230986005c0088007041a08c40578057005e057c1cb8051047e090c0ef800f005a007a028c011002e008c546805704620834057815f072e01142e3815305bd008e47180510e6a008c356800711ae22a423e82e310f625246034051802e001c17b895e8047238c00b86ad000e2cdc46b88d505ce008c46982df16a62382011c0af041a08c40af8007053206d401181d0803f098419d823a802f2d2c028801711c6001c3c48011165e1df40c385c704ce235c00f88e108fa1d1c5d585da80a32d2c4718007166e235439a88c3002e08c40038011165e235c217847d05520a7c50d804d8ed60a641388beb0476030a00bc017169501160f78044806b0d2c01a4017802e1df2022c045041a15640d58255033d0116261820d0ab206ac0a440178022005c003878905d6099c47082fb02c2238a00bc77d000e2b2400882eb165e230c4718051000e011400b88e0808b0ccc026804b00a20604118876b05320d04138823b008a0d8c0a2833100b6055c0a7805509fa04dc05680e5037a081a026c00711ad011635e82750662055c02640178e7a1e2436585d10dea21ec4a48a0911ad00460308b7b115201ac0308069151a0bcc0228007041a005c1188185015e015c01784dd048604940b281df001e0e0c12c823b08860a843828919002101ae0308b8100d2018402284c3005e2a3411880af00ae001c11f824303be003c12c803d0476110c0358b2705560444120406b841a057c1cb80b9014e039c588840f0abd01a63be806180d20be40348045000e01ac03688d711c622a423987490b1e0b7c030870f11c101862618007041a15640f785270abe09541b18061037d01b617b806880d701a4003820d04620b9c057805700da057c2de820f06860bdc46b88e3044222543a483da80d301140038ac900d22d2c03c88e10ea2230c219800711ae1e24261813f0b160eac437886501d20bfc4a2891d034e11cc0548af707c101a65a5800715921e2402284c3041a08c446b88e3118610cc2388749055201a41b1806a80d3230c00388d705522b243c480690462130c2ac852705322d0c32c8061833e0182035c55f0ab201a641688e080c3022c030402f8986166c0174045808a001c4af4045808a0be40228079000e2b245a588e111ae230c03488d906aa0eca034c433000e235c03c88e10e7e1ab435e858b027e0eac43780e9128a069c0de83d504ba0a8c31582bc808b001c4af88e3000e011403588d700d216f435686cb0d6a15ac036858f115101b6003823f048607840ef8935001e17ec05e823b007a110c0be80d301cd01ae03485bd000e292c46b88e304620834057815f0686001c107873f0d9603cc43d89a516760bdc051889480d3001c02b88d7085a22a4471847108b9015e0578214808b001c04080450d5a015c2de88e30d960184470808d000e23242c586b480c304cc0b5838280af1af402b83330e7e1ab40038b2f1696238c118806b1186235c469804b069a2d4c440887b11c225144d2829904ea08ec0348061015201b44f7406181a224d411880ad065a0184003820d01fa04dc014811680d72d2c11888e30e7e001c035843311ae11c4171887b134a0bac05482a500db25940d3834301f501ae47186cb169608c40228b2f000e2b24356820d119210b423882eb0bea06dc43a888110f6162c4a589a511c20f14035806d012e25941a1811680db1af413a8935053208c411d883f00da00fc196884f01a2003a036c6bd04ea2dfc118823b000e2b242fa887512960184069806d0c022c1c2538159020201a2036c2310d7a08342af80dd001e102440a406b96960a6411d842d0d5a1b2c0db84710e7e0c3418e83010daa00fc300825b109e081c32d800f034e0ed40688383065a167437585bb012e082444f89650cfa19e41a58345032e245a02bc04500ae04b40b3838280af2cbc0418b4b000e08c4050828d04d2015c0ff802906fe0892022c00715920df41c08b2f00ee021c235808103de0ccc39f86ad000e1af41e98b4b11c60a6413a806b047624d4068806d1186235c025830b06fa02b407f8045012901b600382b305d6127c036406b853201aa043cb2f16960146118828d04760142040c8d711c617fc46c407786fa001c1068b4b046206fa036c6cb04621bb41e986bd07020834036817d00d6003408382eb033a118c2fa82e5094e1e2c43a406d8dda0f4c4e1817101a6132c082815880d708c411d806993d6066202bc00704620a34134823b06b10146003820d046202840da40458126023c09b80e700d6015200cc49b0c4d001e00380d7010e00640038a028033035c00380810ef9001e00c80d7000e13e40228441030e013e09180c4808b006417c8007009e2d2c00c84f9098601e4022809f01ae0834118817505fe0d8c0fa856500ae157c1dc826d134e16e40758061070613342f8404f8032001c27c809f01ae083421e8b33009e014409281650706122426480111276189c3ea8325021101460228019013e08343858ae109320e0c2dc8245034616ea003c01900f2035c003848f08821da417c8187018a140c02889bd16321c645a54007803208f439f804f0d5a006403c8333008a035c06d88e100ee1a7400385bd02ca01a446c843311a612bc36b83ab0b1604fc12580b510c621b4435860b0632252c41287a309be) (q (ReplayFast.packedGroup 6 0x19c400080cc802701944e088e10026009c45c800711c2009c1af8427093a1abc36587350d8e020c43188651156202c492892b1346100c0ea4027800e038c065876b017e073417d80a1044e09c41db81ff00a60842009c4270025005600381190506010410086148027001c470806513821abc45388d10af200dc39a8af2802300244618011165e236400a8007004e10fc00981870d3a238c04f8769048e235c01d82ed070610bc46981650dae00bc385873b04e61c1a013c43f0026238c3b482470189004e00381870e7a15cc303869d0d5e0ccc37786cb0ba20114592801314d2019c43a804b04ee252c46b8301146a12440a1811c802b00845a58015000e0a3405082fb0d96019421f81870e7a15cc316869d079a02740d68029004e020c4698317063200fc51a888712562adc5538aad16aa02944ab85bd0372018c1de805309f6092425e8217070500fe0038333087e0f340d6809d0142181c3168365094e104c208807f01a21a04007803f10fa1e8c14085bd0b82173c43884470706169c0ee8616807f2adc5538b5510e1009e00386cb0e7a15cc303869d0d5e2774013888f110e222c232846f08fe1f4449587a10f4606e4553818f06f61eec04188d313c60b6c03a812104a618ec1b585548053001c365873d0ae6181c35786c704961cec14f8865028611bc23f892b096e2a9c40d40158e7a04ba009c0070c0e1b2c2e88045155a0e8c43a84fb129628da008c8c30012004459788d911c2004c00a8b4a804b10bc23e829e802b000c05f804c802723845a581870ed602fc14c801501da1cd45e780070ed615e400386af0d3a1b1c432892b10c6252c36583d1135a2b0c1c685bd0cb2180412587150892050c4384011800e0024470876b0196038c0088187004a22c405f80a10cb2004c1a04025830e23843b5843f1696001c07180cb06ca02fc11b80a10cb208ec20b8029068207fc012800f079a16d447c4011800e238407180090ed60d94008843910ae224421780bf046e028444d827100fe0a0c25e83828023230c004803f0e6a004201fc8e100060212008c0070012238434e86af0af21b1c43687b1002200de3b581c1039a0d0c1d18377006205ba00cc60103e1005621d83cd09222d6c27e80b3097a03c40a8825080270a0c01240099696001c00c805500ca027c02885730ea21abc461869d165e0bfc1768433075604fc432886d10d6252448e88250f4618244698191002a0c940758063007e060c0048473015213840ae84668013001c469801302fa1abc34e813f129206442b98751075621ac3d1860903ce036c431886d104a1ec4405843306ca235c004805711b20d7c21180371541015e24b843d079a105c0de8059001d004e00386af0d3a04fc43687b110de251400981b31415005600384330d5e1a7409f886d104a219448e8863101613e43a8805711b210741af801500b612a44904015800e21b441287b1075610cc27c85730ea2015c46c835f00b6005202cc8f903f900de254803700b21e341d4815d0f0d016e003886b0f4621b441287b1075610cc2b98751070e0ea40cd863c80af13e404f8497022a17c41a084a702b501560288019000e1abc219805505f6238c2e482eb11a5015600384330d5e270409f886d104a21944958863124a0eac2b9875111c611e43888aa7157206dc1d784e109b61fac339815d1032255c25d824d106901464708019165e2d2c0038527017e0a6402882290ae224d2028c0070a4e02fc14c83410452156c012401d837e0e5408b4019800e007400c869b0e7e10b4028857302da218c436886b129620943d18065000e1acc303844b0756267c31d86090ba6170c13f8a6b12ae26c409d8a9880a300740288b4a803b006447180070af20072014c00711c202fc14c80a10382032c0ff8029042100762168471053d006600e8b2f11862d2c00c88d680a3001c47080bf0ece02dc14982990cc20e440ed4019800e1a7439f86b300a2181c2b98065003210cc50a83ab10c621b4435894b104a1e8c22580548033001c028862d00322032028c007013e238405f8767016e014202ac99f0c7618242e985c304fe26c44ab815d1531014614c80ab03b60a2a00ec8d7003a230c5c788e3000e1cfc3598b6d10f625242bc8a14803b2cbc4618b8f000e1694359873f11c610cc2bc82eb11a60bec50a886310ca21b414f87cd129624ac3d8846508d211d452b801d1586189c3f7895711b21f841d6835f002901162e88a60805700ac063402f800e15cc36b873d0c0e0bd40b684a710d614043d1879a804703e416f401f85ce088200bc4b9105500461648732800f005c00f82f91702004400b801f05f2000c04f8057024a059400384c3044600bc1798383090a08d42f88919131e2942003c017003e001c17c895e803f1df40088017003e008c5a5403b813e04945f140238446130c04f8007041a08c40fa804501d6008c0df81650706121411a803b001e0f5c5b4825c808b088c261809f0be20914016c2350705007e003801f12bd008e0a8817e803f2d2c008801705fe1da40038ac90f12000c04f820d046223840fa873d165e0bb40df816511ae230c1c188d3015210bc2c58315048e08e402f88d8802f238c00b80110046007c0168b81000e011447087470b8e061c16f88d71152163417b847d0bb6076443d83a31292) (ReplayFast.packedGroup 6 0x1d1c00a801111c6004c00680010046002404c803911a5005600a801d105900460068001015e00fc47080bf00820a540084013801a1dcc00988e1003200343cc82ef0046238c469801d0091004e0068001007e073c020800e800b0014009400180022e02004c0b90011001e19a80068093046c009404784c20022022c3070025010e5e28008808300241018006807f090c004403d975a001a01ccb53002500ce0198012806f0c540094011802206d201ac6a9000d00c60c88006805f114c009402d8712004a015c69b002500a61e08012804f10b400940258842004a011c6af000d008601e8008803f02f4004401d885e004a00dc0e7001100662b98006802f0d7c003401588fa004e46b8011800200345c080090182004422081c6802300240058011001a03045c4824304f629340eb8709051d0046471801100022dea008c009000e00442b987490d2e1abc00680c1002611e400a8017105a2e2420d81c6802f001c009800d002215cc35786ef05de088400c40158012001c00086af018222b404c84331786239a009c00700221abc00680130f32174413e81628027001c00480010d5e030445680990f3210cc2e488e6802300045bd8009001a030447080131712001c004801111c1004e0038009000222b4008c243040621e413d400d9332002e00088d4801300045464003800e0e0430e40018002026c003800d002a171c00080030022079c00b88d7030e0b9c16f857b0d5e0adc1b286ef0d2e2fa44698221001211f42178b5311b223841af83c1003605340dd82c100fa052c1a0830d064a03ac0958063002618042ad854b0a56151c27f800b0cc203dc52d80910706039c1c28031003a03d43f3867f06ea00d42878a30803b001c1af867b054e0d7441b883d035e1ec43bc83750ff20ec200dc007001a000c00880150b8e00040f3801711ae1abc16f818705ce234c5a988e1085e0adc5f4847d06ca1bbc004866900360c94075812b01b2004c2a384ff001600e414a81948037171c5f581fb0416191432384c7021e063434485f0802f171c0c38001021a03040938441130a051c09e814d00e2010c0398b51057e0d0428083fb0afa072a00ac0010136001c008857b00021abc15b86ef17d2007c00c4011802e238c0088014802f0be40004015800e00342e38001000622a4057812711ae1a6c1b282f705f2061c00482df002e1abc3a3801b08fa03ac132882c8023001c00180170ea2000417b86af0d2e11e4219882d0021000e000809b1486000a009c00d0a4e0c9407589b3031219740fc813302d600b2001c0070af2217437786af001a000415b8be911520b9c4698221036e0b7c2e488e10a4e000405780bf053207440018bb106820174037804105220b0a001c33f00050036006809b000100360038001001a005434b8022801b001c009801503ce00740068001038a2384173802511ae03040938bbb130a05340dd80cf00860354105401d948600560038001002a004c45480af024e0b9c00b86b302c20b7a00ac007002a1acc000885d05ce234c2e482de802b001c00988e10ed6003436586b300021cd434b885d115215e405782e7017e0a6436388d310ca24ac37a8a530b7a235c0e18659002a03ea00cc433036d005e00380011152090c05788e1017e080c14a81b5001e03040e382ad04dd004e00684790866116c003401185be0002006c2f7000100260c58497087e13f45f2878111f9001600b8a9680032d2c003800900022cbc00880130c5a061c2e38005003a009c190832501d60c8c0be810b11c6008417f809f0076006409480490e1605941178a2102aa0e0c274800c804f001c34e8005002618b40c385c706ca1f4c1a0817d050e131c0d285210576180446f8a210836110406f837f097e0ef42f884ff08ca06fc0fb81771612039c06488e305fe236446b86a901521ffc512401d801200045978011002618b40c385c711a222ec013801d159211040274027800e0bfc04f85c705da00140c3832501d60c8c19e801902160124385817b1442055411a800d8bfa07f434281e508c60034084401d800e171c01d809f000a18b40c387d3008e0d041de88cb02fa0a1c21384c70a4217c415d84ff0c022884341844108ca007446481f7078205dc1a18b0907ba039c5c187fe8033001c01d809f06ca01ec0c58497087e2dfc5d98335082e00ac09881b080230024597800109ae230c0098b4b000e1d1c35783650032006c19080eb0022058200dc0070e8e15cc31681870b8e1abc3e9834104e605f426385210576180420d89410325006600381870b8e0d94154828d068203ac00888d680272d2c0c385c7017e23840018a0c802301ec13c40038532171c07583b70516197c005821e80032d240048011165e000400188c3084e001c34e873d0ae6181c0c386af02da218c43589250f46238c3b4835f155615d437e86030aaa143c186825706821ecc13983a70fd500060048011165e135c0018001000e1cf4213816d10ca24ac57d400391c2000c47188e11152000c4e080bf0026109c00387350d5e15e43634013800e0a645f5830d0e6a1abc4318865129624ac00c8300800301944e080131186008421380070e7a0aa436585730c0e036c0b682f510c621bc432886d096612d44a2892b0f620bec0418aa716aa278c3f787e10f1e1e9c00d835f0d52))) (q (ReplayFast.packedGroup 2 0x1d4c00c809f015e004c01182c30d0e29340b9800300420e0c14286010b66007401b80470086218c46c801b019200d200ac009001a0adc00586ef045a000400888e10056009c01e886d104a0112003c2230076004404f80af0316125c003826b07da06c2008c03f00820a540c24009802600ac01188e30022) (q (ReplayFast.packedGroup 1 0xc04b801f001e001c46c8029004a00f443188651292202c48e8031005e00b43f58819002e0012001c009002a0034000801111c2002c01982230076) (ReplayFast.packedGroup 0 0x4c00682b70056008c000803f00121bbc00888e1001600cc1168361002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483201 : (runProg 6 (evenMask 217) (s2483201,get4 s2483201 0) p2483201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h27 h28 h60 h91 h94 h100 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u36 := (R (R (R Z4038 u27 27) u91 91) u100 100)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have good : Claims4 f s2483201 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1019,Z2170,Z2806⟩,⟨⟨(R u1 Z395 1),Z3879,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1203,Z2354,(R u121 Z2935 121)⟩,⟨Z637,(R u94 Z1543 94),Z2486,(R u94 Z3193 94)⟩,⟨Z800,(R u101 Z1901 101),(R u36 Z2659 36),Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1072 u69 69),(R u60 Z2226 60),Z2847⟩,⟨⟨Z451,Z3958,Z451,Z451⟩,Z1232,Z2379,(R u57 Z2952 57)⟩,⟨(R Z676 u30 30),Z1583,Z2544,Z3255⟩,⟨(R u65 Z853 65),Z1957,(R u37 Z2710 37),Z3397⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3816,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u94 Z1117 94),Z2262,Z2887⟩,⟨⟨Z482,Z4011,Z482,Z482⟩,(R u94 Z1331 94),Z2412,(R u60 (R u28 Z3061 28) 60)⟩,⟨(R u7 Z723 7),(R Z1657 u92 92),(R Z2589 u122 122),(R u60 Z3271 60)⟩,⟨Z899,(R u57 Z2067 57),Z2755,Z3545⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3854,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u71 Z1163 71),(R u101 Z2320 101),Z2911⟩,⟨⟨Z581,(R (R Z4046 u27 27) u91 91),Z581,Z581⟩,(R Z1472 u30 30),Z2461,(R u121 Z3137 121)⟩,⟨Z772,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2642,Z3299⟩,⟨Z950,Z2140,Z2783,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z2198,Z2813⟩,⟨⟨(R u65 Z415 65),Z3883,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1215,Z2361,(R u121 Z2939 121)⟩,⟨(R Z646 u69 69),(R u94 Z1550 94),(R u57 Z2493 57),(R u94 Z3204 94)⟩,⟨Z804,(R u37 Z1910 37),(R u36 Z2663 36),Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1077,(R u60 Z2233 60),(R Z2857 u103 103)⟩,⟨⟨Z459,(R (R Z3982 u27 27) u91 91),Z459,Z459⟩,(R u57 Z1254 57),Z2383,(R u57 Z2956 57)⟩,⟨(R u94 Z688 94),Z1595,Z2563,Z3259⟩,⟨Z869,Z2025,Z2722,Z3454⟩⟩,⟨⟨⟨Z267,Z3823,Z267,Z267⟩,Z1125,(R u37 Z2278 37),Z2895⟩,⟨⟨Z493,Z4025,Z493,Z493⟩,(R u28 Z1408 28),Z2420,Z3105⟩,⟨(R u71 Z739 71),(R u36 Z1726 36),(R Z2593 u122 122),(R u60 Z3276 60)⟩,⟨Z904,(R u57 Z2080 57),Z2762,Z3570⟩⟩,⟨⟨⟨Z360,Z3861,Z360,Z360⟩,(R u71 Z1171 71),Z2332,(R u57 Z2917 57)⟩,⟨⟨(R Z595 u92 92),Z4059,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u94 Z1528 94),Z2466,(R u121 Z3144 121)⟩,⟨Z779,(R u36 Z1822 36),Z2646,Z3306⟩,⟨(R u28 Z972 28),Z2147,Z2791,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1032,Z2217,(R Z2830 u39 39)⟩,⟨⟨(R u65 Z428 65),Z3940,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1221,Z2368,(R u121 Z2943 121)⟩,⟨Z652,Z1557,(R u121 Z2516 121),Z3231⟩,⟨(R u1 Z823 1),(R u101 Z1933 101),Z2674,Z3357⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,Z1095,(R u60 Z2239 60),Z2863⟩,⟨⟨Z470,Z3991,Z470,Z470⟩,(R u121 Z1279 121),Z2392,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z696,(R Z1605 u91 91),Z2567,Z3263⟩,⟨Z877,(R Z2035 u39 39),(R u101 Z2736 101),Z3486⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3827,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u7 Z1139 7),(R u37 Z2291 37),Z2899⟩,⟨⟨Z523,Z4032,Z523,Z523⟩,(R u60 (R u28 Z1413 28) 60),(R Z2430 u103 103),(R u57 Z3112 57)⟩,⟨(R u71 Z746 71),(R Z1737 u33 33),Z2616,(R u60 Z3281 60)⟩,⟨Z910,(R u121 Z2100 121),Z2768,Z3596⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3866,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1177,Z2341,(R u57 Z2922 57)⟩,⟨⟨Z599,Z4077,Z599,Z599⟩,(R u94 Z1532 94),Z2473,Z3172⟩,⟨Z790,(R u36 Z1839 36),(R u36 Z2650 36),Z3321⟩,⟨Z1003,Z2156,Z2795,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1058,Z2221,Z2839⟩,⟨⟨Z441,Z3945,Z441,Z441⟩,Z1226,Z2372,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z663,Z1569,(R u121 Z2529 121),Z3235⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),(R (R Z2694 u100 100) u124 124),Z3385⟩⟩,⟨⟨⟨Z178,Z3787,Z178,Z178⟩,(R Z1101 u30 30),(R u60 (R u36 Z2243 36) 60),Z2881⟩,⟨⟨Z478,Z3997,Z478,Z478⟩,(R u28 Z1291 28),(R Z2406 u39 39),(R u121 Z3036 121)⟩,⟨(R u7 Z707 7),(R u28 Z1624 28),Z2580,Z3267⟩,⟨Z884,(R (R Z2058 u100 100) u103 103),(R u101 Z2745 101),Z3506⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3831,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u7 Z1148 7),(R u101 Z2310 101),Z2907⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R Z4042 u27 27) u91 91),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,(R Z1468 u30 30),Z2444,(R u57 Z3123 57)⟩,⟨Z754,(R (R Z1760 u97 97) u100 100),Z2624,Z3292⟩,⟨Z930,Z2117,Z2773,Z3616⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1195,Z2345,(R u57 Z2926 57)⟩,⟨⟨Z606,Z4154,Z606,Z606⟩,(R u94 Z1539 94),Z2482,(R Z3182 u30 30)⟩,⟨Z796,(R u37 Z1885 37),(R u60 (R u36 Z2655 36) 60),Z3327⟩,⟨Z1012,(R Z2166 u122 122),Z2801,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1020 u92 92),Z2191,Z2807⟩,⟨⟨(R u1 Z396 1),Z3880,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1209,Z2356,(R u121 Z2936 121)⟩,⟨Z638,(R u94 Z1544 94),Z2487,(R u94 Z3194 94)⟩,⟨Z801,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2660,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1073 u69 69),(R u36 Z2228 36),Z2850⟩,⟨⟨Z453,(R (R Z3963 u27 27) u91 91),Z453,Z453⟩,Z1235,Z2380,(R u57 Z2953 57)⟩,⟨(R Z677 u30 30),Z1588,Z2557,Z3256⟩,⟨(R u65 Z854 65),Z2011,(R u37 Z2712 37),Z3410⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3818,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R u94 Z1119 94),(R (R Z2270 u100 100) u124 124),Z2888⟩,⟨⟨Z486,(R (R Z4017 u27 27) u91 91),Z486,Z486⟩,(R (R Z1338 u92 92) u122 122),Z2414,(R u60 (R u28 Z3062 28) 60)⟩,⟨(R u7 Z725 7),Z1712,Z2590,Z3272⟩,⟨Z901,(R u57 Z2070 57),Z2757,Z3566⟩⟩,⟨⟨⟨Z334,Z3858,Z334,Z334⟩,(R u71 Z1165 71),Z2325,(R u57 Z2914 57)⟩,⟨⟨Z583,(R (R Z4048 u27 27) u91 91),Z583,Z583⟩,(R u94 Z1475 94),Z2462,(R u121 Z3138 121)⟩,⟨Z773,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2643,Z3300⟩,⟨(R (R Z964 u67 67) u91 91),Z2141,Z2784,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,Z2201,Z2815⟩,⟨⟨(R u65 Z421 65),Z3884,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1217,Z2362,(R u121 Z2940 121)⟩,⟨(R Z649 u69 69),(R u94 Z1551 94),(R u57 Z2497 57),(R Z3205 u122 122)⟩,⟨Z805,(R u37 Z1911 37),(R u60 (R u36 Z2664 36) 60),Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1088,(R u36 Z2234 36),(R Z2858 u103 103)⟩,⟨⟨Z464,Z3983,Z464,Z464⟩,(R u121 Z1268 121),Z2385,Z2999⟩,⟨(R u94 Z690 94),(R Z1600 u91 91),Z2564,Z3260⟩,⟨Z871,(R u36 Z2028 36),(R u101 Z2729 101),Z3458⟩⟩,⟨⟨⟨Z287,Z3824,Z287,Z287⟩,(R u7 Z1132 7),(R u37 Z2281 37),Z2896⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,(R u60 (R u28 Z1409 28) 60),Z2421,(R u57 Z3106 57)⟩,⟨(R u71 Z740 71),(R u36 Z1727 36),Z2594,(R u60 Z3277 60)⟩,⟨Z905,(R Z2086 u33 33),Z2764,Z3586⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3862,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1172 71),Z2333,(R u57 Z2919 57)⟩,⟨⟨(R Z596 u92 92),Z4070,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u94 Z1529 94),Z2468,(R u121 Z3149 121)⟩,⟨Z785,(R u36 Z1823 36),Z2647,Z3310⟩,⟨(R u28 Z975 28),Z2150,Z2792,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1046 u5 5),Z2218,Z2833⟩,⟨⟨(R u65 Z430 65),Z3942,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1223,Z2369,(R u121 Z2944 121)⟩,⟨Z653,Z1562,(R u121 Z2519 121),Z3232⟩,⟨(R u1 Z825 1),(R u101 Z1934 101),Z2677,Z3359⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3783,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1097 u30 30),(R u60 (R u36 Z2240 36) 60),Z2865⟩,⟨⟨Z473,Z3993,Z473,Z473⟩,(R u121 Z1280 121),Z2394,(R u57 Z3010 57)⟩,⟨(R u94 Z697 94),Z1606,Z2571,Z3264⟩,⟨Z881,Z2051,(R u101 Z2738 101),Z3500⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3828,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1141 7),Z2299,Z2900⟩,⟨⟨Z526,(R (R Z4034 u27 27) u91 91),Z526,Z526⟩,(R u60 (R u28 Z1414 28) 60),(R Z2432 u103 103),(R u57 Z3116 57)⟩,⟨(R u71 Z748 71),Z1755,Z2618,(R u60 Z3282 60)⟩,⟨Z911,(R u121 Z2102 121),Z2769,Z3610⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3868,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,Z2342,(R u57 Z2923 57)⟩,⟨⟨Z600,Z4132,Z600,Z600⟩,(R u94 Z1533 94),Z2474,Z3179⟩,⟨Z791,(R u36 Z1842 36),(R u60 Z2652 60),Z3322⟩,⟨Z1006,Z2158,Z2796,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3754,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1062,Z2223,Z2841⟩,⟨⟨Z446,Z3951,Z446,Z446⟩,Z1227,Z2374,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z670,(R Z1574 u27 27),(R u121 Z2532 121),Z3236⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),(R (R Z2697 u100 100) u124 124),Z3386⟩⟩,⟨⟨⟨Z179,Z3789,Z179,Z179⟩,(R Z1102 u30 30),Z2250,Z2884⟩,⟨⟨Z479,Z3999,Z479,Z479⟩,(R u28 Z1302 28),(R Z2408 u39 39),(R u121 Z3037 121)⟩,⟨(R u7 Z713 7),(R Z1630 u30 30),Z2583,Z3268⟩,⟨Z891,(R (R Z2059 u100 100) u103 103),Z2748,Z3524⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R u101 Z2311 101),Z2908⟩,⟨⟨Z546,(R (R Z4043 u27 27) u91 91),Z546,Z546⟩,(R Z1469 u30 30),Z2456,(R u57 Z3124 57)⟩,⟨Z758,(R (R Z1761 u97 97) u100 100),Z2627,Z3293⟩,⟨(R (R Z938 u3 3) u27 27),Z2126,Z2776,Z3618⟩⟩,⟨⟨⟨Z386,Z3876,Z386,Z386⟩,Z1196,Z2347,(R u57 Z2927 57)⟩,⟨⟨Z609,Z4156,Z609,Z609⟩,(R u94 Z1540 94),Z2483,(R Z3183 u30 30)⟩,⟨Z797,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2656 60),Z3328⟩,⟨Z1015,(R Z2167 u122 122),Z2803,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1021 u92 92),Z2194,Z2808⟩,⟨⟨(R u1 Z404 1),Z3881,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1212,Z2358,(R u121 Z2937 121)⟩,⟨Z641,(R u94 Z1545 94),Z2488,(R u94 Z3199 94)⟩,⟨Z802,Z1905,(R u60 (R u36 Z2661 36) 60),Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1075 u69 69),(R u60 Z2229 60),(R Z2855 u103 103)⟩,⟨⟨Z457,Z3965,Z457,Z457⟩,(R u57 Z1242 57),Z2381,(R u57 Z2954 57)⟩,⟨(R Z678 u30 30),Z1589,Z2560,Z3257⟩,⟨Z859,(R u36 Z2022 36),(R u37 Z2714 37),Z3415⟩⟩,⟨⟨⟨Z261,Z3820,Z261,Z261⟩,(R u94 Z1120 94),(R (R Z2273 u100 100) u124 124),Z2889⟩,⟨⟨Z487,Z4018,Z487,Z487⟩,(R u28 Z1406 28),Z2415,(R u60 (R u28 Z3071 28) 60)⟩,⟨(R u71 Z733 71),(R u36 Z1723 36),(R Z2591 u122 122),Z3274⟩,⟨Z902,(R u57 Z2074 57),Z2758,Z3568⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3859,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),Z2329,(R u57 Z2915 57)⟩,⟨⟨Z587,(R (R Z4049 u27 27) u91 91),Z587,Z587⟩,Z1499,Z2463,(R u121 Z3142 121)⟩,⟨Z774,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2644,Z3304⟩,⟨(R (R Z969 u67 67) u91 91),Z2143,Z2786,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,Z2203,Z2817⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1219,Z2366,(R u121 Z2941 121)⟩,⟨(R Z650 u69 69),Z1553,(R u57 Z2499 57),Z3211⟩,⟨Z808,(R u37 Z1913 37),(R u60 Z2665 60),Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1089,(R u60 Z2235 60),Z2859⟩,⟨⟨Z467,Z3984,Z467,Z467⟩,(R u121 Z1270 121),Z2386,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u94 Z694 94),(R Z1601 u91 91),Z2565,Z3261⟩,⟨Z873,(R u36 Z2029 36),(R u101 Z2732 101),Z3469⟩⟩,⟨⟨⟨Z288,Z3825,Z288,Z288⟩,(R u7 Z1135 7),(R u37 Z2284 37),Z2897⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4028,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R u60 (R u28 Z1410 28) 60),Z2424,(R u57 Z3110 57)⟩,⟨(R u71 Z742 71),(R u36 Z1728 36),Z2601,Z3278⟩,⟨Z906,(R u121 Z2093 121),Z2766,Z3589⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3863,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1174 71),Z2336,(R u57 Z2920 57)⟩,⟨⟨(R Z597 u92 92),Z4071,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u94 Z1530 94),Z2470,(R u121 Z3150 121)⟩,⟨Z787,(R u36 Z1824 36),Z2648,Z3317⟩,⟨Z999,Z2152,Z2793,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1050,Z2219,Z2834⟩,⟨⟨Z436,(R (R Z3943 u27 27) u91 91),Z436,Z436⟩,Z1224,Z2370,(R (R u121 Z2945 121) u122 122)⟩,⟨Z657,Z1563,(R u121 Z2523 121),Z3233⟩,⟨(R u1 Z828 1),(R u101 Z1936 101),Z2680,Z3382⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3784,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1098 u30 30),(R u36 Z2241 36),Z2867⟩,⟨⟨Z476,Z3994,Z476,Z476⟩,(R Z1282 u91 91),Z2401,(R u57 Z3011 57)⟩,⟨(R u94 Z698 94),(R u28 Z1611 28),Z2573,(R u60 Z3265 60)⟩,⟨Z882,Z2053,(R u101 Z2740 101),Z3501⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3829,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1145 7),(R u101 Z2304 101),Z2901⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z4035 u27 27) u91 91),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R u28 (R Z1415 u27 27) 28),(R Z2434 u103 103),(R u57 Z3117 57)⟩,⟨(R u71 Z749 71),Z1756,Z2619,(R u60 Z3283 60)⟩,⟨Z915,(R u121 Z2106 121),Z2771,Z3613⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3873,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,Z2343,(R u57 Z2924 57)⟩,⟨⟨Z602,Z4134,Z602,Z602⟩,(R u94 Z1537 94),Z2476,(R Z3180 u30 30)⟩,⟨Z794,(R u36 Z1843 36),(R u36 Z2653 36),Z3324⟩,⟨Z1008,Z2161,Z2797,Z3670⟩⟩⟩,⟨⟨⟨⟨Z61,Z3756,Z61,Z61⟩,Z1064,Z2224,Z2843⟩,⟨⟨Z447,Z3952,Z447,Z447⟩,Z1228,Z2376,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R Z673 u30 30),Z1581,(R Z2537 u97 97),Z3252⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),Z2700,Z3388⟩⟩,⟨⟨⟨Z181,Z3791,Z181,Z181⟩,(R u94 Z1104 94),Z2253,Z2885⟩,⟨⟨Z480,(R (R Z4000 u27 27) u91 91),Z480,Z480⟩,(R Z1313 u30 30),Z2409,(R u121 Z3039 121)⟩,⟨(R u7 Z714 7),(R u94 Z1634 94),Z2586,(R u60 Z3269 60)⟩,⟨Z892,(R (R Z2060 u100 100) u103 103),Z2753,Z3531⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),(R u101 Z2313 101),Z2909⟩,⟨⟨Z573,(R (R Z4044 u27 27) u91 91),Z573,Z573⟩,(R Z1470 u30 30),Z2458,(R u121 Z3132 121)⟩,⟨Z762,Z1765,Z2630,Z3294⟩,⟨Z944,Z2138,Z2780,Z3619⟩⟩,⟨⟨⟨Z387,Z3877,Z387,Z387⟩,Z1197,Z2348,(R u57 Z2928 57)⟩,⟨⟨Z626,Z4161,Z626,Z626⟩,(R u94 Z1541 94),Z2484,(R Z3184 u30 30)⟩,⟨Z798,(R u101 Z1891 101),(R u36 Z2657 36),Z3330⟩,⟨(R Z1017 u92 92),(R Z2168 u122 122),Z2804,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3713,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z1022 u92 92),Z2195,Z2811⟩,⟨⟨Z410,Z3882,Z410,Z410⟩,Z1213,Z2359,(R u121 Z2938 121)⟩,⟨Z644,(R u94 Z1547 94),(R u57 Z2490 57),(R u94 Z3200 94)⟩,⟨Z803,(R u37 Z1908 37),(R u60 Z2662 60),Z3338⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u60 (R u36 Z2231 36) 60),(R Z2856 u103 103)⟩,⟨⟨Z458,Z3981,Z458,Z458⟩,(R u57 Z1253 57),Z2382,(R u57 Z2955 57)⟩,⟨(R u94 Z681 94),Z1594,Z2562,Z3258⟩,⟨Z864,(R u36 Z2023 36),(R u37 Z2716 37),Z3425⟩⟩,⟨⟨⟨Z264,Z3821,Z264,Z264⟩,(R u94 Z1122 94),Z2276,Z2892⟩,⟨⟨Z491,Z4019,Z491,Z491⟩,(R u60 (R u28 Z1407 28) 60),Z2418,(R u60 Z3073 60)⟩,⟨(R u71 Z736 71),(R u36 Z1724 36),(R Z2592 u122 122),(R u60 Z3275 60)⟩,⟨Z903,(R u57 Z2076 57),Z2760,Z3569⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3860,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),Z2330,(R u57 Z2916 57)⟩,⟨⟨(R Z593 u92 92),Z4050,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 Z1527 94),Z2465,(R u121 Z3143 121)⟩,⟨Z778,(R u36 Z1819 36),Z2645,Z3305⟩,⟨Z970,Z2144,Z2790,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3721,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1030,Z2205,Z2824⟩,⟨⟨(R u65 Z427 65),Z3886,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1220,Z2367,(R u121 Z2942 121)⟩,⟨(R Z651 u69 69),Z1556,(R u57 Z2503 57),Z3226⟩,⟨Z811,(R u101 Z1932 101),(R u60 (R u36 Z2667 36) 60),Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1092,(R u60 (R u36 Z2237 36) 60),Z2862⟩,⟨⟨Z469,Z3990,Z469,Z469⟩,(R u121 Z1271 121),Z2388,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u94 Z695 94),(R Z1602 u91 91),Z2566,Z3262⟩,⟨Z876,Z2031,(R u101 Z2734 101),Z3475⟩⟩,⟨⟨⟨Z289,Z3826,Z289,Z289⟩,(R u7 Z1137 7),(R u37 Z2290 37),Z2898⟩,⟨⟨Z520,Z4030,Z520,Z520⟩,(R u60 (R u28 Z1412 28) 60),Z2427,(R u57 Z3111 57)⟩,⟨(R u71 Z745 71),Z1729,Z2615,Z3280⟩,⟨Z908,(R u121 Z2096 121),Z2767,Z3593⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3864,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),Z2339,(R u57 Z2921 57)⟩,⟨⟨(R Z598 u92 92),Z4073,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1531 94),Z2472,Z3158⟩,⟨Z788,(R u36 Z1829 36),(R u60 Z2649 60),Z3319⟩,⟨Z1002,Z2154,Z2794,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1056,Z2220,Z2837⟩,⟨⟨Z440,Z3944,Z440,Z440⟩,Z1225,Z2371,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z659,Z1568,(R u121 Z2525 121),Z3234⟩,⟨Z833,(R u101 Z1937 101),Z2686,Z3384⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3786,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z1100 u30 30),(R u60 Z2242 60),Z2880⟩,⟨⟨Z477,Z3995,Z477,Z477⟩,Z1288,(R Z2404 u39 39),(R u57 Z3013 57)⟩,⟨Z700,(R u28 Z1612 28),Z2579,Z3266⟩,⟨Z883,Z2057,(R u101 Z2742 101),Z3505⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1146 7),(R u101 Z2307 101),Z2906⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z4041 u27 27) u91 91),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,Z1447,Z2435,(R u57 Z3118 57)⟩,⟨(R u71 Z751 71),Z1758,Z2623,Z3284⟩,⟨Z917,(R u121 Z2109 121),Z2772,Z3614⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3874,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1186,Z2344,(R u57 Z2925 57)⟩,⟨⟨Z605,Z4143,Z605,Z605⟩,(R u94 Z1538 94),Z2477,(R Z3181 u30 30)⟩,⟨Z795,(R u36 Z1844 36),Z2654,Z3325⟩,⟨Z1009,(R Z2164 u122 122),Z2798,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1070 u69 69),(R u36 Z2225 36),Z2845⟩,⟨⟨Z450,Z3953,Z450,Z450⟩,Z1229,Z2378,(R u57 Z2951 57)⟩,⟨(R Z675 u30 30),Z1582,Z2541,Z3253⟩,⟨(R u65 Z851 65),(R u101 Z1941 101),(R u37 Z2703 37),Z3390⟩⟩,⟨⟨⟨Z184,Z3805,Z184,Z184⟩,(R u94 Z1116 94),Z2256,Z2886⟩,⟨⟨Z481,Z4001,Z481,Z481⟩,(R u94 Z1319 94),Z2411,(R (R Z3050 u91 91) u124 124)⟩,⟨(R u7 Z720 7),(R u94 Z1635 94),(R Z2588 u122 122),(R u60 Z3270 60)⟩,⟨Z894,Z2064,Z2754,Z3534⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3837,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1161 71),(R u101 Z2317 101),Z2910⟩,⟨⟨Z574,(R (R Z4045 u27 27) u91 91),Z574,Z574⟩,(R Z1471 u30 30),Z2460,(R u121 Z3136 121)⟩,⟨Z771,(R u36 Z1773 36),Z2641,Z3298⟩,⟨Z947,Z2139,Z2781,Z3620⟩⟩,⟨⟨⟨(R u1 Z392 1),Z3878,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1198,Z2349,(R u57 Z2929 57)⟩,⟨Z632,(R u94 Z1542 94),Z2485,(R u94 Z3188 94)⟩,⟨Z799,(R u101 Z1892 101),(R u60 Z2658 60),Z3331⟩,⟨(R Z1018 u92 92),(R Z2169 u122 122),Z2805,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483201 ok2483201)
