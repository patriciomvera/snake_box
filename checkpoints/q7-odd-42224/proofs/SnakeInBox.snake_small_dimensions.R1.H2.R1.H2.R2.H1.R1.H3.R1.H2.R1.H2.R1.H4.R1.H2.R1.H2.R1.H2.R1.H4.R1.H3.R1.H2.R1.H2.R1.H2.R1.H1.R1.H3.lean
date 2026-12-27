import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157382692916) (lf 57349) (lf 57349)) (lf 58827831877675) (lf 53332287348761) (lf 141304224751841)) (node (node (lf 1302673) (lf 16644694136) (lf 1302673) (lf 1302673)) (lf 434217) (lf 9298167940976811278492) (lf 3375425)) (node (lf 100615985504407) (lf 1613893) (lf 66527500755017) (lf 3424627)) (node (lf 123705863954585) (lf 15906513101) (lf 958563) (lf 13087473688))) (node (node (node (lf 4630585349) (lf 136351656640566) (lf 4630585349) (lf 4630585349)) (lf 7449468971) (lf 136903762043033) (lf 3482023)) (node (node (lf 10805715085) (lf 136354475212896) (lf 10805715085) (lf 10805715085)) (lf 68723570860085) (lf 12986944728738332016672) (lf 3490121)) (node (lf 972861642219094152) (lf 125908377182341) (lf 136904835670185) (lf 3441021)) (node (lf 29140078370853) (lf 53331750363153) (lf 7852564565) (lf 13087506460))) (node (node (node (lf 1122439) (lf 14227767363) (lf 1122439) (lf 1122439)) (lf 401425) (lf 104576584825608357357961242) (lf 3277079)) (node (lf 46731190542357) (lf 103915996946589) (lf 107598678076773038304280644) (lf 3359067)) (node (lf 88521223348365) (lf 48933703852101) (lf 7315693645) (lf 11543085063)) (node (lf 99517145063557) (lf 102762974708232082422267924) (lf 17181909224) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 11363716799950764670996) (lf 68725718556749) (lf 3440941)) (node (lf 117108257235077) (lf 4228309023) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 12819112095) (lf 12175328519692063703106) (lf 909359) (lf 15033171975)) (node (lf 127004935774371) (lf 103367511405016791359471638) (lf 14020088513050138345532) (lf 116559775957036)))) (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 66526963769429) (lf 3187075)) (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (lf 335897) (lf 6510338135) (lf 3506497)) (node (lf 6715326495144419672198) (lf 46734143692805) (lf 66527500738633) (lf 3375481)) (node (lf 1008894837821505680) (lf 647239) (lf 974931) (lf 116558433779736))) (node (node (node (lf 11074084997) (lf 109963645616186) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 136903762026697) (lf 3211529)) (node (node (lf 14027071633) (lf 138553766936676) (lf 14027071633) (lf 14027071633)) (lf 4094074909) (lf 141302345490593) (lf 3342667)) (node (lf 32437673631771) (lf 8412670172895966150788) (lf 7315742763) (lf 3359103)) (node (lf 55528894341157) (lf 123709085524113) (lf 8121147495) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 1499317) (lf 122060556427418) (lf 3440925)) (node (lf 46732801122309) (lf 851282596235411612) (lf 107598678076771388835266596) (lf 3408225)) (node (lf 8117414157133615939732) (lf 99135754527523827993837576) (lf 7315497005) (lf 12214255623)) (node (lf 125906229502117) (lf 119311307415701) (lf 1024123) (lf 117659019165736))) (node (node (node (lf 24740957888517) (lf 136352864600136) (lf 24740957888517) (lf 24740957888517)) (lf 1499191) (lf 123709890978005) (lf 3473717)) (node (lf 117110136283269) (lf 516145) (lf 130857454854342) (lf 3506535)) (node (lf 14966841503) (lf 1925325) (lf 131407344681134) (lf 15435874311)) (node (lf 127005875298467) (lf 122060287959238) (lf 141304224653501) (lf 126455380754476)))) (node (node (node (node (lf 1335431) (lf 109963377180726) (lf 1335431) (lf 1335431)) (lf 6936768500368374268044) (lf 66526963769417) (lf 3252619)) (node (node (lf 3288473613) (lf 138552693194836) (lf 3288473613) (lf 3288473613)) (lf 1531963) (lf 1008928926708908190) (lf 3227973)) (node (lf 13745439023113) (lf 97926090784102505085681668) (lf 136904835916005) (lf 3473785)) (node (lf 6644129827) (lf 1695943) (lf 13651140118578578866258) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 117660227125306) (lf 13221666949) (lf 13221666949)) (lf 3288719405) (lf 123709622395033) (lf 3211535)) (node (lf 1812127763) (lf 8389107741) (lf 9445746397716005191888) (lf 3424597)) (node (lf 10404368998033204142098) (lf 98531217785703672605851654) (lf 16040960235) (lf 3473791)) (node (lf 95119098552483) (lf 5704933395) (lf 974935) (lf 136349911810076))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 1532087) (lf 53332555816989) (lf 3211553)) (node (lf 117108257235091) (lf 516155) (lf 129757943210148) (lf 3514795)) (node (lf 2214846491) (lf 119310502125705) (lf 139104127590605) (lf 1597447)) (node (lf 1368103) (lf 120960574849172) (lf 1007723) (lf 136350717116456))) (node (node (node (lf 918828891648401540) (lf 14362001487) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819292327) (lf 123709890928845) (lf 3408183)) (node (lf 47832447000599) (lf 401441) (lf 130857387475110) (lf 3408241)) (node (lf 53328528777241) (lf 1679437) (lf 7449747505) (lf 16912539772)) (node (lf 97318121808009) (lf 122060220711062) (lf 140754468831420) (lf 102266661453876)))) (node (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (lf 3288719403) (lf 136904298930391) (lf 3326211)) (node (node (lf 5436088337) (lf 136353804124246) (lf 5436088337) (lf 5436088337)) (lf 4094124085) (lf 53332690018337) (lf 3375433)) (node (lf 119307280507017) (lf 117111478853765) (lf 128108608430249) (lf 3219847)) (node (lf 1351717) (lf 53331750395977) (lf 8121131061) (lf 94568469331996))) (node (node (node (lf 73735) (lf 136351925076026) (lf 73735) (lf 73735)) (lf 401453) (lf 8265118743802991411352) (lf 3490065)) (node (lf 1220629) (lf 139100906021045) (lf 6778806307) (lf 3359063)) (node (lf 51129237069845) (lf 8486430125394151096454) (lf 8389501035) (lf 10201653272)) (node (lf 125906229436579) (lf 46734814781461) (lf 2039929) (lf 100066832859176))) (node (node (node (lf 110511187370117) (lf 16912449603) (lf 110511187370117) (lf 110511187370117)) (lf 1532051) (lf 53332555767837) (lf 3260711)) (node (lf 86321931657349) (lf 4228341815) (lf 1892455) (lf 3424613)) (node (lf 6375596059) (lf 8560226109437932765320) (lf 1957999) (lf 14227767303)) (node (lf 88858040197222780681601030) (lf 52232775721031) (lf 2072701) (lf 102266124582956))) (node (node (node (lf 647185) (lf 15302516836) (lf 647185) (lf 647185)) (lf 3691421721) (lf 139103053717709) (lf 3391803)) (node (lf 84023517438318590189256710) (lf 680003) (lf 57731273498697) (lf 3506545)) (node (lf 6509830169) (lf 7315497029) (lf 1657385142991847472) (lf 98966247473176)) (node (lf 1044931881915957384) (lf 66526426882133) (lf 1720442135784570942) (lf 12080242740))))) (node (node (node (node (node (lf 155653) (lf 125356405981236) (lf 155653) (lf 155653)) (lf 58827831861283) (lf 66526426882121) (lf 17249042680)) (node (node (lf 1433745) (lf 16912449615) (lf 1433745) (lf 1433745)) (lf 434201) (lf 1826911) (lf 3408193)) (node (lf 118208171548823) (lf 46734412161093) (lf 8121032805) (lf 3473779)) (node (lf 88521223381137) (lf 14832738501) (lf 958547) (lf 109961363914776))) (node (node (node (lf 2483200005) (lf 138550679928886) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 123709622493385) (lf 3514795)) (node (node (lf 11879456905) (lf 138553498501216) (lf 11879456905) (lf 11879456905)) (lf 33539064438813) (lf 12986944727638820388896) (lf 3162443)) (node (lf 972865490711134344) (lf 8412670172896167502018) (lf 1049465172316979368) (lf 3473789)) (node (lf 55528357437477) (lf 5436416017) (lf 7852564533) (lf 109961632350236))) (node (node (node (lf 1237127) (lf 14228676692) (lf 1237127) (lf 1237127)) (lf 97318524526761) (lf 14967087323) (lf 3195163)) (node (lf 46732801155093) (lf 139100905971885) (lf 107598678076773038304280612) (lf 3195229)) (node (lf 121508719763613) (lf 57729796874309) (lf 7315693613) (lf 11543830572)) (node (lf 125906229469349) (lf 102762974726246480931749908) (lf 17181909208) (lf 11274936360))) (node (node (node (lf 7379382255801213173892) (lf 123158724870216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685058197) (lf 51132995575837) (lf 3457325)) (node (lf 117110136316053) (lf 105015911309487) (lf 108203214782563847118569510) (lf 3408231)) (node (lf 14966595743) (lf 1695949) (lf 7449960551) (lf 15033491552)) (node (lf 100617059377319) (lf 103367511432038939215052822) (lf 114852565098911132447113276) (lf 117659287601196)))) (node (node (node (node (lf 1106053) (lf 102266795671606) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 53332287332377) (lf 3195139)) (node (node (lf 1695919) (lf 125358553464916) (lf 1695919) (lf 1695919)) (lf 991273) (lf 6510338079) (lf 3522881)) (node (lf 7895918115861830975622) (lf 55530236715013) (lf 57731139051561) (lf 3408249)) (node (lf 1335331) (lf 778319) (lf 1007715) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 12482895930) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 119311307448473) (lf 3227913)) (node (node (lf 14027202705) (lf 136354877866086) (lf 14027202705) (lf 14027202705)) (lf 8389107765) (lf 141302345474265) (lf 3244369)) (node (lf 32437539397651) (lf 1630279) (lf 7449960547) (lf 3383707)) (node (lf 55528357404677) (lf 1008921229322190992) (lf 8121147479) (lf 123155772080156))) (node (node (node (lf 13745036271621) (lf 15033983072) (lf 13745036271621) (lf 13745036271621)) (lf 1532085) (lf 1810525) (lf 3522845)) (node (lf 83417800140907063963435012) (lf 1135011022429913260) (lf 107598678076773038304034852) (lf 3440993)) (node (lf 8117414155484147122316) (lf 99135754527527676485877768) (lf 68726792429613) (lf 12214919222)) (node (lf 125905692565637) (lf 120960776315076) (lf 8389615723) (lf 123156577386536))) (node (node (node (lf 42334217805837) (lf 138551887888456) (lf 42334217805837) (lf 42334217805837)) (lf 4228309015) (lf 139103322218715) (lf 3506485)) (node (lf 7822230220957683957892) (lf 516129) (lf 130857454854310) (lf 3539303)) (node (lf 1318945) (lf 1794243) (lf 7449976913) (lf 15436144742)) (node (lf 6715398561535624495238) (lf 999917878962077846) (lf 141304224522429) (lf 136350985551916)))) (node (node (node (node (lf 1597587) (lf 12214460470) (lf 1597587) (lf 1597587)) (lf 8707709974640019669132) (lf 53332287234073) (lf 3260675)) (node (node (lf 2214731785) (lf 123159664394326) (lf 2214731785) (lf 2214731785)) (lf 11585104751533025091626) (lf 1843297) (lf 3227975)) (node (lf 1677910037) (lf 97926681079912863791333380) (lf 128108608659625) (lf 3506553)) (node (lf 11208532131) (lf 1827023) (lf 8389599349) (lf 136349643374616))) (node (node (node (lf 13221798021) (lf 123157785346106) (lf 13221798021) (lf 13221798021)) (lf 401455) (lf 136904298930329) (lf 3244303)) (node (lf 10134659219) (lf 68723570745373) (lf 9445746397715736690848) (lf 3473749)) (node (lf 102814874558611) (lf 98531217821735768159698950) (lf 16040943787) (lf 3506559)) (node (lf 99517145063587) (lf 6107619411) (lf 974903) (lf 138548935098396))) (node (node (node (lf 79790579942186610048679940) (lf 15436636262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1499299) (lf 68725718605909) (lf 3309861)) (node (lf 99516339626131) (lf 516151) (lf 127558718357668) (lf 3539297)) (node (lf 4228128799) (lf 119310502109321) (lf 139104127590573) (lf 1597575)) (node (lf 56628003282983) (lf 990910679573102740) (lf 1007707) (lf 138549740404776))) (node (node (node (lf 918828892453732493) (lf 14362992726) (lf 918828892453732493) (lf 918828892453732493)) (lf 12282290327) (lf 139103322218709) (lf 3522871)) (node (lf 47832446984211) (lf 1441185969645944864) (lf 1908841) (lf 3441009)) (node (lf 2214830097) (lf 5436448837) (lf 7315529777) (lf 85772107743256)) (node (lf 792726454291169416) (lf 1777753) (lf 140754468700348) (lf 12080144436)))) (node (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (lf 3288719399) (lf 123709622509721) (lf 3350935)) (node (node (lf 5436219409) (lf 138552827412566) (lf 5436219409) (lf 5436219409)) (lf 4094124077) (lf 12986944728738600517712) (lf 3408201)) (node (lf 119307280490633) (lf 125907571875973) (lf 136904835899593) (lf 3375485)) (node (lf 55528088969251) (lf 5436448841) (lf 8389566565) (lf 98966515908636))) (node (node (node (lf 188423) (lf 138550948364346) (lf 188423) (lf 188423)) (lf 3288702993) (lf 6241869851) (lf 3277077)) (node (lf 46730922074131) (lf 103916399599773) (lf 7181492323) (lf 3424599)) (node (lf 51129505521685) (lf 8486466157489704943750) (lf 7315742765) (lf 10470088732)) (node (lf 99517413531813) (lf 102762974726248130400632900) (lf 13872496543863466164312) (lf 102265856147496))) (node (node (node (lf 110512261111941) (lf 16913031292) (lf 110512261111941) (lf 110512261111941)) (lf 1482805) (lf 68725987057741) (lf 3195179)) (node (lf 99516339658901) (lf 4228341807) (lf 61029942616135) (lf 3457381)) (node (lf 4228112407) (lf 8560262138234951729288) (lf 909419) (lf 14228185172)) (node (lf 88859811084653856798556166) (lf 48934106488855) (lf 14020088513050675347548) (lf 11543273516))) (node (node (node (lf 385055) (lf 15435874383) (lf 385055) (lf 385055)) (lf 450601) (lf 139103053717661) (lf 3473723)) (node (lf 87421443301523) (lf 811075) (lf 8121032807) (lf 3539313)) (node (lf 6509830161) (lf 7315628109) (lf 1657384043480219696) (lf 100065759117336)) (node (lf 1044931881915941000) (lf 48934106603545) (lf 1720442135784439870) (lf 13893009460))))) (node (node (node (node (node (lf 286725) (lf 126455917625396) (lf 286725) (lf 286725)) (lf 10994736874783114616866) (lf 48934106505241) (lf 17249042656)) (node (node (lf 1302663) (lf 16913129596) (lf 1302663) (lf 1302663)) (lf 991285) (lf 53332690034775) (lf 3440961)) (node (lf 118209782161559) (lf 55530505183301) (lf 7047258185) (lf 3506547)) (node (lf 123705863938201) (lf 15906480325) (lf 1007735) (lf 10201194520))) (node (node (node (lf 9463472261) (lf 12482797626) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 136904298930389) (lf 3547567)) (node (node (lf 14026940553) (lf 126459138850916) (lf 14026940553) (lf 14026940553)) (lf 68723570860061) (lf 141302345490653) (lf 3195211)) (node (lf 972865490711117960) (lf 7822338331541218279556) (lf 1925227) (lf 3506557)) (node (lf 55528894308389) (lf 6510223377) (lf 7852433461) (lf 13892812828))) (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (lf 97318390276241) (lf 14832853147) (lf 3326235)) (node (lf 46731190509573) (lf 139100905971869) (lf 107598382910851810972958756) (lf 3318163)) (node (lf 6936696433977169445004) (lf 99135754527527676485877828) (lf 8389501005) (lf 12080021511)) (node (lf 125905424130181) (lf 102762974726248130400518164) (lf 16712007896) (lf 13892911144))) (node (node (node (lf 1155085) (lf 125357748158536) (lf 1155085) (lf 1155085)) (lf 103915996881045) (lf 68725718556701) (lf 3375413)) (node (lf 99516339626117) (lf 105015844126878) (lf 108203214782563297027211302) (lf 3424615)) (node (lf 14966579355) (lf 1679555) (lf 7449927727) (lf 15301640199)) (node (lf 127005338443943) (lf 103367511432038389123694614) (lf 14020088509751603462204) (lf 123156845821996)))) (node (node (node (node (lf 1335429) (lf 12214362166) (lf 1335429) (lf 1335429)) (lf 90673421238059478307602444) (lf 66526426865737) (lf 3219847)) (node (node (lf 927837191354318982) (lf 126458065109076) (lf 927837191354318982) (lf 927837191354318982)) (lf 991257) (lf 6376087639) (lf 3547567)) (node (lf 7896026205551422750854) (lf 55531042086981) (lf 8121032777) (lf 3424633)) (node (lf 2617548835) (lf 909391) (lf 1007699) (lf 123155503644696))) (node (node (node (lf 11074117765) (lf 13893058618) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 136903762026649) (lf 3326217)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 4094009373) (lf 141302345474209) (lf 3375445)) (node (lf 50031738724379) (lf 56630687899719) (lf 7449960491) (lf 3408255)) (node (lf 55528894275589) (lf 5839167571) (lf 8121147447) (lf 125354795368476))) (node (node (node (lf 22541129293829) (lf 15301640259) (lf 22541129293829) (lf 22541129293829)) (lf 1482915) (lf 53332555817045) (lf 3490079)) (node (lf 86321931657363) (lf 1135011022429847708) (lf 128108474179749) (lf 3473761)) (node (lf 8117414157133615890572) (lf 99135754527527676485861384) (lf 139104127639781) (lf 12482723847)) (node (lf 125906229436549) (lf 120960776315028) (lf 8389615707) (lf 125355600674856))) (node (node (node (lf 86321394720901) (lf 14227767375) (lf 86321394720901) (lf 86321394720901)) (lf 3691307031) (lf 139103053766869) (lf 3522869)) (node (lf 1237015) (lf 499761) (lf 127558852591782) (lf 3285391)) (node (lf 2214846493) (lf 1925315) (lf 7449976881) (lf 16643981319)) (node (lf 8486322024707295297670) (lf 122060287959190) (lf 139104127525053) (lf 138550008840236)))) (node (node (node (node (lf 1597603) (lf 13893025846) (lf 1597603) (lf 1597603)) (lf 8707709976289488437388) (lf 136903762043093) (lf 3285391)) (node (node (lf 3288473609) (lf 125358687682646) (lf 3288473609) (lf 3288473609)) (lf 11585104751533025091610) (lf 53332690051105) (lf 3260743)) (node (lf 1677893641) (lf 117111747322053) (lf 136904835915977) (lf 3539321)) (node (lf 1351843) (lf 1958095) (lf 8121131109) (lf 138548666662936))) (node (node (node (lf 7231862348606289805445) (lf 125356808634426) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703017) (lf 136903761928345) (lf 3260687)) (node (lf 1220755) (lf 103916399665325) (lf 6913040483) (lf 3490133)) (node (lf 120409073885339) (lf 127008023060679) (lf 1941613) (lf 3539327)) (node (lf 125905424130211) (lf 5839151123) (lf 7986798679) (lf 94569274638376))) (node (node (node (lf 92918464454789) (lf 16643981379) (lf 92918464454789) (lf 92918464454789)) (lf 1499283) (lf 53332555767885) (lf 3211559)) (node (lf 117108525670547) (lf 516143) (lf 129757741613220) (lf 3375461)) (node (lf 6375612447) (lf 8560262142083443769540) (lf 139104127393965) (lf 13422878792)) (node (lf 56628540137507) (lf 1761367) (lf 1007675) (lf 98967589650476))) (node (node (node (lf 253969) (lf 15034081376) (lf 253969) (lf 253969)) (lf 104465886920854) (lf 123709890928797) (lf 3178809)) (node (lf 47832447049751) (lf 565315) (lf 7047274597) (lf 3457393)) (node (lf 53328528777233) (lf 6241787981) (lf 1657385143260479568) (lf 92369177608216)) (node (lf 1044931881915957412) (lf 53332287348821) (lf 139104060407996) (lf 13087703092)))) (node (node (node (node (lf 1409359877) (lf 125356540198966) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 136903762043081) (lf 3416479)) (node (node (lf 82209907429036952849055752) (lf 125359358771296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094124061) (lf 12986944728738600517664) (lf 3424585)) (node (lf 720660063086346376) (lf 125908377247941) (lf 136904835899561) (lf 3391869)) (node (lf 55528357404707) (lf 6510223437) (lf 8389566549) (lf 100066027552796))) (node (node (node (lf 319495) (lf 13423370312) (lf 319495) (lf 319495)) (lf 401449) (lf 6376087579) (lf 3162391)) (node (lf 46731190509587) (lf 139100906021037) (lf 6913024035) (lf 3473751)) (node (lf 85835946946058649289785356) (lf 1646665) (lf 68726792478765) (lf 11274616839)) (node (lf 95119098552453) (lf 102762089264516544363790356) (lf 141303956185305) (lf 11274838056))) (node (node (node (lf 92919001391241) (lf 13893173320) (lf 92919001391241) (lf 92919001391241)) (lf 4094074901) (lf 53332555702301) (lf 3326251)) (node (lf 117108525703317) (lf 4228341791) (lf 108203214782563847118798918) (lf 3506533)) (node (lf 86441664369572614550798358) (lf 8560262142083443769480) (lf 909415) (lf 14362001415)) (node (lf 96218610196643) (lf 103367511432038939215151174) (lf 14020088513050675347516) (lf 13087637548))) (node (node (node (lf 9961593105864873607174) (lf 15436734566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 450585) (lf 139103053652125) (lf 3522875)) (node (lf 100615582834835) (lf 1614019) (lf 7047274569) (lf 3359091)) (node (lf 87046200935750735069642768) (lf 7315496973) (lf 974965) (lf 102264782405656)) (node (lf 32438747504683) (lf 53332287348809) (lf 1720442135247568958) (lf 116560312827956))))) (node (node (node (node (node (lf 548869) (lf 136351522422836) (lf 548869) (lf 548869)) (lf 129205167038635) (lf 53332287332425) (lf 17249009888)) (node (node (lf 1433735) (lf 117661971955796) (lf 1433735) (lf 1433735)) (lf 3557105689) (lf 6510338139) (lf 3473729)) (node (lf 118209782210711) (lf 55531042054213) (lf 7047258153) (lf 3252619)) (node (lf 123705863905425) (lf 663631) (lf 974947) (lf 13892780056))) (node (node (node (lf 10000343173) (lf 13087752250) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 123709622493337) (lf 3383707)) (node (node (lf 11879587985) (lf 136354743648356) (lf 11879587985) (lf 11879587985)) (lf 4094074925) (lf 123710025113761) (lf 3244363)) (node (lf 1269787) (lf 8412634141899923931268) (lf 7449976939) (lf 3539325)) (node (lf 55528088969221) (lf 101553310987325458780586000) (lf 991351) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 14362894422) (lf 1630343) (lf 1630343)) (lf 97318457409680) (lf 14967070875) (lf 3391773)) (node (lf 46732801187861) (lf 139100905906333) (lf 107598678058756990325784612) (lf 3375457)) (node (lf 8117288054694580748428) (lf 99135754491495030974873608) (lf 8389500973) (lf 12080701492)) (node (lf 99517413499013) (lf 121510599237829) (lf 140754200363224) (lf 116559507521576))) (node (node (node (lf 24740957921293) (lf 126457259802696) (lf 24740957921293) (lf 24740957921293)) (lf 103366241058964) (lf 105181121517887267174711324) (lf 3424565)) (node (lf 117110136348821) (lf 516157) (lf 128108608413863) (lf 3457383)) (node (lf 14966579351) (lf 1794253) (lf 131407411994799) (lf 15301927012)) (node (lf 127005875314855) (lf 119311441649815) (lf 141304224653533) (lf 125355869110316)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (lf 130304812916909) (lf 48933972287513) (lf 3227907)) (node (node (lf 1187857) (lf 136353669906516) (lf 1187857) (lf 1187857)) (lf 11511308763640348606488) (lf 6376054815) (lf 3178821)) (node (lf 1253401) (lf 55531042021381) (lf 7047028777) (lf 3449251)) (node (lf 2886000675) (lf 1712335) (lf 811091) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 116560715481146) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 136904298930377) (lf 3162383)) (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (lf 8389107757) (lf 141302345375905) (lf 3391829)) (node (lf 10404224882845128286226) (lf 98530627489893313900199942) (lf 7181459499) (lf 3441023)) (node (lf 88253503491431971867082756) (lf 6107603027) (lf 974951) (lf 126454307012636))) (node (node (node (lf 40133315338245) (lf 15302418532) (lf 40133315338245) (lf 40133315338245)) (lf 1482899) (lf 68725987057755) (lf 3178785)) (node (lf 99516071190675) (lf 1564735) (lf 129757943210180) (lf 3490145)) (node (lf 1302559) (lf 110514274869385) (lf 139104127639725) (lf 12483354682)) (node (lf 8412526040113556504708) (lf 118761551593620) (lf 8389615675) (lf 126455112319016))) (node (node (node (lf 95118293049477) (lf 14228774996) (lf 95118293049477) (lf 95118293049477)) (lf 11437512784544503480342) (lf 139103053766813) (lf 3359031)) (node (lf 47830836387863) (lf 499745) (lf 1071984270166769830) (lf 3375473)) (node (lf 6509830175) (lf 1053962173398220994) (lf 7449944145) (lf 16644104312)) (node (lf 1384489) (lf 118761685827734) (lf 140754468831452) (lf 100067638165556)))) (node (node (node (node (lf 873787397950718084) (lf 116560447045686) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 119311441764505) (lf 3293443)) (node (node (lf 5435957257) (lf 126458199326806) (lf 5435957257) (lf 5435957257)) (lf 1548349) (lf 53332690018385) (lf 3342663)) (node (lf 88520954929289) (lf 125908377215173) (lf 136904835915945) (lf 3187075)) (node (lf 1368227) (lf 1712209) (lf 8121131093) (lf 92369446043676))) (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 9150593986187843240136) (lf 3326223)) (node (lf 1237139) (lf 103916399665309) (lf 7181475939) (lf 3539285)) (node (lf 1286173) (lf 7896134315035445444742) (lf 7315742821) (lf 10200743943)) (node (lf 99517413499043) (lf 1744981) (lf 7986798647) (lf 98967321215016))) (node (node (node (lf 92919001325701) (lf 16644595832) (lf 92919001325701) (lf 92919001325701)) (lf 1532067) (lf 68725987057749) (lf 3227943)) (node (lf 117110136283283) (lf 516127) (lf 1062977070777794724) (lf 3391845)) (node (lf 2080595991) (lf 7969930299079227113608) (lf 1135037413930401964) (lf 1695879)) (node (lf 56628540203047) (lf 48934106587207) (lf 8255135803) (lf 100067101294636))) (node (node (node (lf 385041) (lf 15301640271) (lf 385041) (lf 385041)) (lf 450613) (lf 139103322218653) (lf 3359035)) (node (lf 84022336846697872777953286) (lf 581699) (lf 66527500755045) (lf 3482023)) (node (lf 6509830173) (lf 7315529805) (lf 1657385143260479536) (lf 94568200896536)) (node (lf 1044928033423917192) (lf 48934106603593) (lf 1720442135784570974) (lf 109963242962996)))) (node (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 3154468903) (lf 119311441666201) (lf 3449251)) (node (node (lf 9731940489) (lf 126458870415456) (lf 9731940489) (lf 9731940489)) (lf 8389107771) (lf 12986944728738600452128) (lf 3457353)) (node (lf 972865490711134356) (lf 125907840311429) (lf 128108474212521) (lf 3416479)) (node (lf 55528894275619) (lf 6510223433) (lf 8389566517) (lf 102265050841116))) (node (node (node (lf 581639) (lf 1695939) (lf 581639) (lf 581639)) (lf 3288670225) (lf 6107586587) (lf 3211543)) (node (lf 46732801122323) (lf 139100906021021) (lf 1876069) (lf 3490135)) (node (lf 85837127663781805736230924) (lf 44535120453701) (lf 8389501029) (lf 11275395112)) (node (lf 125905692598437) (lf 102762974726248130400632852) (lf 140754200363224) (lf 13087604776))) (node (node (node (lf 110511187435657) (lf 116561655005256) (lf 110511187435657) (lf 110511187435657)) (lf 3557072917) (lf 68725987057693) (lf 3391789)) (node (lf 99516071190661) (lf 4228309039) (lf 108203214782563847118798886) (lf 3539301)) (node (lf 10805829783) (lf 8560262142083443753096) (lf 7449927727) (lf 14362402902)) (node (lf 100616656707747) (lf 103367511432038939215151126) (lf 14020088513050675216444) (lf 109962706092076))) (node (node (node (lf 1187975) (lf 16643981391) (lf 1187975) (lf 1187975)) (lf 991287) (lf 9298167940976811344076) (lf 3350935)) (node (lf 118207768879251) (lf 1630403) (lf 7047274537) (lf 3391859)) (node (lf 88521357631641) (lf 14027432133) (lf 1007733) (lf 10201096216)) (node (lf 32438613270563) (lf 66526963769431) (lf 1720439936224313406) (lf 117659824472116))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131607680490036007400f8093039e006415483eb0242096c09b8980894f168c2d2888a87d710d4218893b11421694333435784ee205a0e7c005009e012c03c8075003e008400380030002261c0e784f306ae1fdc28c851f100a200c1edc5a9096a165426386d50dae189c30e86e10e1613842dd83db01f20cbc32086ed0d290d5e0e784f3130e0014076804f003e00840248357008a1d5432c851912e21d9c3b585a9096a25e436a86270dc2157426f4357809e00641ab883d11f50d5e4c380ed012e024c00e80210092006449a88cd009203b44c381cf0a3e25c449a851909e6025c049808f003e007401080190246048406784c50376254c47d82fd05fe210c334885306ae16a44bc84a70dae0fac30e88470e160fe42dd495390f2213c4a98017030225ec04644c5839e147c28c8095003e008400d895d109e1f74262885292bb006447d44c5855a13124a9c9891115073e4c380ed012e024c027801d0042012400c81cf0ea6011402387470eaa196449a875b12aa254c2188762839f013c00c81cf130516b630e870b0b75073e4c3800501da025c049808f003e007401080490032073c4c989430b59236e19a83ee8b5b048c4ae89710b5a25dc0d881f711b607ea2d6c8030ff61fd43fe895512a60cac4008181011a090c0fc81e303ca1fbc2d6880492bb1fec3fa81bf12ba07ec3fe824312a602340c08800932724d4466897311f522ee2e4854b0bb90d8e215831712ca06d400b80d1079d073e4c3800501da025c049808f003e00740108049003222ec1b181cf0246250e218842b1002254c3fe41cf80320124010801d003e023c049809701da00144c388bb06c612fc4ad88db03ee06540e748db8ff6089404681811002254c3fe897703be250a1b1c93506c62336218899311f50d8e25f893506c6048c09080cf12e6233400b81f703ba236c0c0808c91b7165425f801712aa077c0f0832b132a254c44685a911b526562ca881b113e16b62d688db89ee12d44bc88db09c1264e42189531095261613f881a9177261c09b80ed012e024c047801d0042012400c88bb0fea200c4ae87fd12a620042188121130302d4075494384fe1fba45dc935128622ec4c28658917721e44458953113a10c40918121030222ec046822503ed250e0fc81fb1302064c0e18431128626264a9889c930f013c00c8989130e1d54290876e930f261c4c149918b9e177a4c3c521130d263e1f9894d12652626076804f009200644c58988931b236c263498b8ea6011402387470eaa1dbc32c8935086a25524c4c019009e260c00c8957130f215c47d88069177200c42788ba930b08941234983907a23ec3fb498183f201140fd8121019e25cc466497f895e06224bec6f70e4525ee12181dd03e525e625a84f7098d250e4278943111525de215894112eb005c4b9c2fd05fe0d6a1b1c363107e0e3c1c8832906b125c62ca8597100624d4445496f90ae250c447496d8db61bdc359496b84a6005a4b4c22702c20232334c2fd05fe0d9441f83ab06ad188613086210cd1259e1c7839106b9199e22c864b827e192430f866704c11896312864a8cc71bdc3314965862e134a4b1c57b09962586378895f8e3e1b5a4aec42b062e048426980d1036a005a4adc1fb03f2064c0e74005809a012c03b807504da00124acc7d112af10d42e2495586ba0d6c1bf832892a7165c1e284590812251a4a8c61f0d95253e1fc894d875a0f021e2c45908120f124a5c7190c85197e38f865e92930fcc2e249478946246648c86ae928b154c2f84941885625024a1c42b002e250606881208cb71c6432d493f9086005a49ec6010b8d24ee21a842b111d19863ad886f0119131625a854309ea0834262866112731c3c36c4827904e1d3c00b4937926a222c32c87c6926b038c2158120926710d420f88988cb3147c0e181f6800b0014001800101ee076432086ed0cb116fe28885be8e531ca417949318bee24be48286c6925b10542e1492b8e561bba494c07d06c218c438c86a4924f11d41e6492588f617ca491c4730799248628885c08d9f1b44367491f885a171248ec49d12371c7448cc71f0d91245e46f86f0922b15dc2fb88ef920a1bba394c8ef0e511b9638786e492270a043e046738c4a19ca488c553121f06fc486c51d09a1242e22c81770939242613d87c0920f05dc17949058e561ca2481c2490fed2406372870f0e5d23fe387870c91fb236438448fb849e093400b48f98aba15da47bc2770fed23d613e881091e71cbc478c70f0d7523be39586808cdb189433648ed8c4619aa475c0d1079923a623285de91cf061c04646fd8dfa1642472c0e304cd238e34b863780fa186c31b46238c461ad2470c68311bf1c7c38e48dd885a170a46dc6d511b31cac370466f8e5619ba308c00900fa182c38c86308c1f0024308860e91af1bdc36d468b8c4a1a2a46ac71f0d5d234e00483610c1e1c1c35348d18c3e199a467c71d0e3e1c2a466c1b30382005a2afc829106a20bc18383ba86db0db400b43bd877a160c1e241d783ae157c26f48cb873a117425148c988a2121424e48c7918e0ffc2088860918f224c2018862918b221c1ff888891870c5c1e548c190320ffc40d48bf8a0613ec45248bd8a06207245dc0cf01be06cc00b48b984ee22de13f8806916b1d2c459c27f0edd22c613b827d0ef1) (ReplayFast.packedGroup 6 0x1ce43c0877900060a644ac877c8007148400187790b4a264c4768952800718843c440018006000400c828f04fe09243a5428f91f609fc124880e8037187435783c0800700040278003000b0a143fb40038002008400e8093050a025c00183f3086210ac20f88010ffa1ffc2cb801b129d000e00080050032012407682850e8e1fd413f80030fdd084630385f28413037423d83cc800b00040768097012600740108049003200120cac61b0d5105062ae8578827b12242fd4005800a04be142879a800b0a143a3894302421fd413f87ef04a602d400b4001809e012400c8001134603b44d2825b086a14844b9898b11f5000607680970126013c047801f003a00840248019000200143fb88691306217c2d2875510ba20f409e829705320a9c41487df025e0fcc219842110c621841d6801b078104f63aa883d0b4a09dc408800307e6108443083ad11da0f02002c00101da01244c38001000e201c49e8005111d04be091812102fe0504066808d002e082412181b10421001602480ed12b6228404b8093003a008400c8277104200141f98933131e006e357861d0d921224250400590ae1dbc001c121019a25aa000c0050126013c00f801d0042006c000800280f314844ae40038fee1e8c43482a906c604f4279851d0a2e192443288670c3e168c25a86d9098d000600080070f61000600280ed012a024c026804b00ea007c00e801b00920064001800100f204f4323861d0d060bcc13580f70c7a182433a828f07d604844c083b713261dbc4b78253104101e61548807000f14844ab4005809201340768007009e1f04025877500f21edc002879701b6065404b809300ea000c000827f126a256c07b87c70f9604bc31f41958fa210d4090412f8c1a267432186af0262187436489a080f3001c0268195009a012c0038775009e1f0421a80050f2e03b4024812101ba04bc3e340078096001c00c88430d69001e35a804f0032268c00c80ed0d6a01240278005133e09fc4d480ed00921ad44d380db0242107c49a80190042007c047804f009a024c04b8005133e04741f9817f04b6012c03c8075000e000c00080f70c7e190430686150c861a54098843f087a268436386c90c4e187435c86af0dae26743308887102e16ac1ee81e30662196449b897112f126a600c80ed0d6a01244d380db023a06143b1884b11f5269e00c8049009e024c04b80ed000a1ad44cf804b00ea1e8c49a87a7133a1abc30e86c904fe1cec3d080ed0032000c00080f70f3a18fc3068643026226843d584310242033c4b5499f933e036c09089a3086a26963b7885711f5268e41e875511f5267e3d0873b11f51ad602586b5133e0a143bc49a1887a10ec24f499f8d6a001407680970126013c02580750092000c000827f050a03dc3fb879b0c7e18343218131087a10ec4ad8801093e1b2430e86af133a261c3fe499d8b2e00140258075003a00840018001129e03e431f860d0c8604c421f843b0785266e15382990fb126662fd8997920a1c6a4cac1f9032607ea495c45709451b8649586e0932714842e246b5800a03b4027804b00921ad43c187f70f4621a4097885f130710b44c146b580961ad43bc87930a421714214812f0f112626155879492a70fcc20e83c1075a1e2a35ac00501da01244a9851f0a42229c3d888070b461ad44c3c42b13070374090412f8b4a04ba4bdc5a50b3e22424bbc2a705561fb24a9c00501da01244a9842b024203744ab87b092bb10d42e3495b88620614091495392a6255c35a412f800a012c03a801f003a0084001800104ee03dc31f860d0c8604c4097843f08760a641e188ed91da098235ac005009601d400f801d0042000c0008807117203dc31f860d0c8604c4097843f08760a64130866b0da2223c35a83c292b3096412b801692a7255c49ec8070b4a223a253c4a70ffa16844014089836a07da002c019009a001404488cd8e7e1efc47d4089809a00143db804d000a02240cac2850fa10226154808909e6013402780050f82007c00e80210a2a146c3e781950f9913162a984d0811300640268005009e1f0402580890ee90f6e14287b68113256439f87bf050a23ec3db4005800a013c025807900ea007c0108007000600040448783098a13cc28c851f0a421e443c783db0f251316044804b098a1de400c88438e721e0447d466783ce07da262c04b011213141428792898b012c04487390f020064262864b91f61de2262c04b009e02243c182a9098a188621485c4898b012c02787830126007c00e801b0f121694325866708ca1e343ca81cf885e24f2044c04f039e022425784c509e602240e782a9009e007c00e80210a3a145c432819510cd13160278089039e024c00f801d00360d8c257c28510d10d8e1548363123e217a1b1c5a50c96199c232886310d60776219893c8113073c14281cf0552007c00e8021011213cc28c851f0a4222ac4538195896a168c26386210db5022600d801d003e024c0e782a907d604dc076808f0092022402380850ede0d740918189095e171a044c0490036007400f8093039e0aa41f58973003213141b1825b026e03b4047812312ee06540c4808903ba091c4ad41dd836207dc0ef85c50cd1065600c804901da13144bb801b003a007c04981cf05520fac0918967011e060404681dd032a07da334c2771041)) (q (ReplayFast.packedGroup 6 0x203e2a189348feb124c30247dd849e005a3dfc39d12511e8619a84e88f0324142fc4771802a004c413476b89060fb2308c1ff03fa18421afc3bd09460c041cb835e8ecf0e2447183328ec708e42bd475f84f609f43ba47558eaa1e6414d879e8eb7134c2688757870a0c923aac29d055a1f623a9c7c30f7a18423a8c2330a7224a23a1c4b90cb91cee29f87cc8e57164c4c840178ec6005a38cc7710e311c3e39c870e8e0f1dbc38347058e961c12381c7470e051c063ad893e8dff1d7c38046f78ed61bfa37ac73b0ded1bb63b386f48dcf1cfc37646d18e861b9a33fc7550da102a61c880a886df1d5c1b74037806e19fa17fc04705fd1c7e116899686770e4419d433787220cda19cc39106711b163ab86c486670e24199433187120cc2197c389065d0cce17b833286630bdc198432f85ee0cba1b7c75306dd005600a836e801f003c1b7401380260dba00bc84b002d1c6642d80168e1f1e0400b470790ae005a382c80f002d1c0e3fa80168e03211c00b46ff90a6005a37bc7a1002d1bd642780168ddb1efc00b46e78fba005a368c83d002d1b1641f80168cff1d4400b436b86d6005a17fc2ff002d0d961b2801685fb0bf400b46198cfe1862322c67f0c8918b633f862c80131b1400446138dda184a32bc7070cad1a4e3838692803b1c6400e460b8e32182a361c7190d8518ce38786328d3b1c3c34e46178e3e185a33cc71f0cf10576368815c813b1b4404e46bf8da21afa350c6d10d411b0637b86f48d3f1bdc373464d8dee1a7a220c72b0881164638185908c731c142c846338e02164230bc6ff0b211106360844082bb19340ae409d8c72027203ec63300f9002630b80088c27184c00446198c3200224cbc5310ad1193e1fe864e92a316d44a846d7801e1b5a4c3c2fb130d25ce2d08996894b109c252495592e625524c8c3ff134d24d62d08934929f16544d143c58b2e0f120ebc5b703ad0a862cf82a08db3167c4c8461f8856187a295c54f0db1149e27b852a81530bfc2934021815200821f5c59d07d519662cb894e8627018432c41d9807a076207bc03b01ed076e01e81da86230bd4189405385ea0c4201cc03900a50cce01f8332866300fc198432f807e0cba1d3c387074d03e601d80f88c3b0e5430e464b8726192a192c2fd0649018e020806287570e3c1d5410b8086042a086c04302190426021810883d701140f541ed808a07b2462c9bd118912461c9849086470bf4191432785fa0c9a2b4c3950ad10cee17f833a866f0bfc19b433985fe0ce20b2c39302c9273e2ae84b509bd262e19a898a8c6b18d403e460b8c160022346c05503e519f6346867c8cef1cac33b4969814e25a237ec5010b75197639586fc86c324143844195840a0d840ca865c939b17dc4e5c48307d127260de81f2809b01342ef49ad905a26b24e3c8cf0bb527162d484fb0b75270e1d788d28e2f123c246892887730ee41dd462f8c5e01f2327c49b067e0f72317c62f0e2e193a4e0c55d106d26fe2e485de8c6b1bb431a49bd88120fe4449435590661224418432986aa0ca41af49bb80de06f410943b98b1e0ee426349b981fe0fb24dbc3ad077d1c761ca839109dd16b62d6871c834306a40d087cc86ab0bf417f8354936b177c4d9c58d077526c61d683e0935f0e7c2bd466180b619824d6c74f011926ae0e284d085430a841304485876612141ee49a98b9217ea4d3c5ab0b751a463838690934716ac28185ba8e1b1c3438786f28c571c1c31549a180c20d7a4a8c4fd065a0d141ee86950d311aee24e89510d75267e20c83ec933b236438d46a98d520d824ccc6050b8526461508990932f0eb41fb8307078225b4260498f886a14844c5c06106b5261e25d84bd11a5260e2ce8457077d250e1838942809b01341df49818832170a4bfc5dd122e15ea4bec32d09c125e626086db92fa1b6a4b8c59b12df14fc2ee46318c6201f24b5c32d12bb12d426e495b885e170a4acc68b05e5255e1cf84a292a70cac27646a78d4e0d824a3c9471199250e25a84c0926f04141f74935860e141426548fb88421712476c0c711cf1164466c4071199236e183894c919b0c1c1de48bb8866170a36cc2bd040e084a321c5130c851b5e32481c503ee1344269838500560c9235cc18111cd1ad62e782d90b6626642ee46b18b6216742e4848908ae17ec4cb85de8d5f166c45d46a588da0f42351c5b50aba12242bc83dd0dde1a5639586b88ceb1474330c1c503ed192e0b180a70119129606880ff079a12941f64649838a0c842694647838a134a321c1b509a118f60f384ec8c4f03841e7461f80b20c641ad461d814e08a404646098c121a8c1b0461b820a236a30ac55d091217f2295c595096a130a293c33b0a320cda223c5270a5613020b2c165088e1242306c3ad07bd17fe1a48097068917f62ff85850bf910fe2ea8292887b201c0d288a6809f08ac11481f8809b1c84025c70f0d6100860af897e8003006402680010e7e1efc47d8021000201341ed4021809a012c0008775009e1f0404b8095003e008400c87d1087a23343db443d886a171427985150a361f3c3e684b50b46131c36b861d0de205021f5c3af08a60f0a1b1c55d0ae90a3e4b0857a803b1a941b040038b921772000c0190096000439c8781003a007c02787830042000c3c982850c95000e39c878111f6) (q (ReplayFast.packedGroup 6 0x12d4183897309821b5436e86950d420f841ee83450692120c1cb8111096210cc3be45ef8c022a3a13cc60104f220bc23985ee84f309e416486010b8610cc217877d0bde20a43008981106213cc41a84770f3e03045498a79106d2a564ad88289527145c266c5c30f7610cc54942c98c02170213cc60113c209e43dd851d09a2070c0df82c908ee17ba13cc60105122a5205ac4cd016a09e455087f10b4a20bc07080d1104d2a8605a8279153f037c0678826951f10942e1431d88b20e7c203817706392a361968962879317c42f9854f07911336546877c816b2a343be8279151e038c3f880b509992a3e41785a5049a1fc2546c3c7016b09e405a88390b2e166441787f101c60a343be40b584f202d428e88350b4616843f88a8d105d02d605a88350b4220bc2d187f104f22a3607480d7049a209a1e4c82d08da2a3205ac279016a1fc42d2882f151e134c13c83c90b892a3e01781b5104e0344537c2830ef902d60e18279016a093453784d284f309e4417859d0b2e16942d0883b10721fc441a8a8f0f76070c28e8a9104ce17a42684a9d8d7e1ba2547c279105e16943f8827b151d2a6619686a2952b22ec3be4a918a3a17024f0c5f30be211ac54c431d894627842bd427984f2202c5488839063a2a541e7427984f220d42d18a9784921fc218eca91107209e441a85a30fe20c7421482491016264c3b8c27b0f750c76548883904f220d42cd883b0b461fc418e83cd07060c9c01985c30d4b17ac13343c785121eea18eca91107210b43be8279106a168c3f88249078d09e65488839152e1fc42cf883b0d4a0c8418e846d079a10b43be87f10e9e29c413c880a863b2a5c3f8859f10762a645488839063a134428e84cd85021eea18eca9110722a5c3f8859f10761a94190874f063a11ec1e6842d0efa29c41e3c27d10150c76266882d063a1dc43f8859f1076171421683c70efa27fc1648289037e1eea352ca970fe2167c41d8a9110721a9454c84cf0a3a1eec1e7842d15370a1c3be4a99905a15342a88770952f1d3c54b8a888b7f18142df4a89879e093c1268a88952f2a4441c824910162a56216827d0ef92a4e144877c952316643f8827f151f09244054a8d88f21dc2545c27b10152a2619082fc950f202c2e78822950b0aac541c29f0fe1299e14f8a6692b305ac4ac4a8182d6049253fc6c10d0d238611c854705e623842ee4a7d882a0fa253dc5af065a122426e84a10d9e1ba253cc3070b4212d420785b5065a25cc4a686ad0d66236432684dd0ad60d12259c483096529de14487d294eb0f2c1e68a7380620c9a05bc0b7021929c6129825505f929be018882694db17dc535c8ef0ae929a600189170aed299e14b82ab055e0ac43f887d90f3e1d0c0e381b714cb093c413422b8456152c531c8d70e461772530c5b1091217da52fc5dd122e15d24f4c407077a281c18189288457152c4f441eb845607aa52ec4c10b1e0eea294c29501620a4c14a8529026219143544a5b8b3a0ebc2298a450bbd296628d8a57885e17123abc9db0eae134a52ac8ef0af124c6498849a8393099c127824d039207343684a53849e1b42528c79d01ca1c124a6c3fb1299291e2ce840b08ae291c2ed49b787f626da527c59d08ae0e7c2ed834d0d3a1c82526c7f70a2a2012525c04b1272132c26081990b1e099c05c83c09493237c2ef4155825a0552523c72100960ef2522c72100960eea521c3b1078129061d88616947f12dc2604a3d8d4e12e43074a27803a0b7c5138928947714fc41a4a398cb618c23a1c267049e09343a14a37849e1c3a4a5c94b026128d63d582c10fc9055e0ab829494670e1c1c5849a9463093c3824a2f85f20bd41dd493f897224fa516c4830bf50b862d5860c85bf0b8416f8630927f066c261474381ca209a347c57b127e0e9431840d381a60394387460985860b143cc43118d52182430c868f0e860c42515c387071612821cec39d08aa126a220c5530be905561d7844d090e11020a9c15302aa17ea514c38d071617da16ec5d509160b7249fc57b0aee0e7449f42db8baa0b6c513c5610bf128962ac84ea94471cc434f84dc9443284c50fc6330e5d287629a85ee943709243db4a198a821a9a50bc2830ee9285616885fa94270b444ec4a118aba258a4cbc17108b20e7c4cb4a0f93c215e2429c42f10a528362ae85af0bed282e25085710bf9282629b84b70985281e1d7844d077d0b7616e85fa922b13fc2ae8914940b049c2418448940715744ec8a0191de15da4ffc54d0be927f648289ea93f70b142f94107820e0fba4fcc2d505ae01f24fbc201125127d64af869a93e71acc46b84c693e315442a6883c93df27ac3ff49ed81de18324f5c5d505a204f241ec7fb107927a60d184c293cf205400a800f00261c124f2c9610aed041e08389e389220fa24cbc9970af1278636786f893bf102c0608459077d27762ea813c93b7144426849d98baa213a4ebc51b13ab10742e249d3827a20624e8c4e909da08ac2b449638bee23cc1ee4235846a150c1cf8962937b113422a86a8934f268c3bd48f992be1bc447c49a384921de24cbc6f90d9e128a4c8c2490ef524fe2ad801c90b70cac1a2413d8b6204f242bc41d10a714542e2484f8b5e15742fc484b8d3a1bca3b8c00f0ee1211e243848b125120fe477857a907b0054009800f0e05) (ReplayFast.packedGroup 6 0xe6c34a890512721c5c4d482d712520ecc1ee833f0349273653389cc869713f4196834a939b20c41d6883308ae02d41aa85c90b62177c38d87210e4a1a54025895d8d9e193c1dd491b8bb6246c24d47f58896117c1e680dd0f3d1d3e27a85af0aba25721e3c4f5139d0d063fa8833078e1df41f985c5129220a41a0882f07ee1296418810507de1d3c19c8517049227343dd43418fea20cc1f983c70efa0d0441884a5020a265c129882686831fd441983f30b8a2524414807510760f1c3be874f068214fc41a851d0f7623bc4e6c2810fe123be0718a88868313cc03a883b14ce02d41a088350a3a14443dd8837047a23ba1a0c0751076299c05a80030e4224e438d88d909e617244b588370a2e1eec11e897f068206960d284ca92d716c42ae896a929301d441d88530a36148441b88350f7614fc4a447f580ea1fd21e3c0751076299c1f980751076273429f88350b8a14741e349cd87e601d441d80b505121eec00185c50e36241403a883b0b920fcc3a785210a2e20a419c8837080a16bc2ae89cd106129ee03a8604938f271c2dd49ed88be26fa0d2c1a5152d254607183ce929308f427980b514ce23be2ae8a688fb30c942a883830be917be26984d10aa20c92292c39f094104261f783e902ce02cc08443c98bfa23bc5524279909e162c26e40ef8ae21d0c2e885f880eb09e4419874f00ea20dc29284f30bde20a419c839f01de0f24405827b04fa0b4c13b87bb0efa1fc428e883512921f640dd824d05862a7c13349498aba02d411c85430af21bbc378890512be17f44a1848314fa20ba1e4c279079201d441b852509e617bc41480ef0e9e0ce42de83ef020a24c63be8283152d1a8e24184a08bdf2b0429240ef906216bc4198abd07fa03ba292c075106e16bc13c85c507e62ae441484fd0a4a202c12487f105061df42108aa701df0bac077452589fa0fcc2d7827d05a61df42108aa681df13f4419839f0b5e15744188aa7065a29ec174858f0d4501d603a88290a2a2ae42e2407580ea0f2413c8833016a1d34412882b067a0e7c54a83f30b7a17bc07788350a0a27b43be8421085a20c41aa882f0b620eb452a839d09d227442ac8525156224a42e9844d126103be1e485bd09da13a44e8853101de276c267842d0642064c3be882704fa095440545ef8e9e0cdc2108ab681df0da42a6807b93b617bc2674075879209e4419807b00ea0b5c24589490d8e1a5448285fd0aba20dc0778951152b171428b8a9492a3122c16b85fd0aba20dc2ac85bd09d60cf424582d70bfa157441b855912a210843be828904fa1eec0f3880a92a31d3c19b84e881df20dc41485150b8a0fcc077494984f2252455d8950957b20c441983fd154d2546419816f09160b5c2e28abd106e15742d785fd0e621a7c4a88ac110520e7c55f84a09583148454aca950f752afe419848b05ae17f439886c102de053c24f8579089608f43dd85210a3a20a41fe8407106220bc53e83cd079612440188367064d2af628a851710521eec1cf82890502128424f877d0fe2101c225882f01c60f3255dc279106605bc24583f309420e7c4148ab9886a2ade3be89ed84fa0a0c54b880a929309e4419816f09160b5c03a807b09e625242fe87330d7e17141f984a1073e20a40778435083a10a42d7877d106227b4417494989e615bc4a484a094ab0b542b0823314aa17f21cec45506060e74471c919077503be414841d106216c4214882f086a1df43a6882b156e183419880ef11c52ab62e88aac956f10742148831105e16c455ac3ad07b92866349853714312ac61d28ab0956703b40914ab182f6090450784a0955f157442785fd0ba2211a556c5d312512aae39687330e62257c35086c1098e0d342bc8199009208bc0f94aa78aba20cc41883550c2a0cb439987310d7e1a7c1ee89e18b1e13724cbc0e1079e00ac0904951906e13cc3a7832b0672137428d84b510691efe18c86268e870e943df44c98b1e13222f7c03306490f2613c8833152a1eec5538829073e2aa42e085c3106e14741f9883507921df446e8421105e20c418383ad13c225421e4ca950f76170428e8835154e20a44cb82390fb209e441982830fe206ec161874307921e7c2f7882e93c309e42448832932f2a9c4148a950f762ab43f88aa9106e13f413c8833073e02d42e085c30a3a0fcc41a89e10efa05e455585790de21be44af86cf09420d54496882f132e250c3cf8535058a17c24f0ca950f762aa441b85c307e62a9c41484fd04f220cc1cf88dd13c12ab613c8833154e20a41cf8a950f760a0c3be8aa9106e13f455585790dde236455488370b82170c28e8421106a20c425a85b5065a1372555ca950f762704554c5170b812a9e54a87bb0a42170254aca9515152a961cf850f0af12a8e1cf8a989543150c2bb4a99880e128a54ac281152d2a4e46a83be93c310844178831075a2a624b9c55d06c61b8426e495b89ba1ba437286bf0e5e0f744a3c58d14c117be209839f099b03040b88459128d09e630082790b81044627c811084f309e429a860109e6260441885ef105e13344f0883512b620dc54a8111896a0eb405a83f702220c1c225896d898225b41dd495b8c022a4a266c601099a2a4c41b44cd84f217b42f7882f0c02260441884f30a6a256c4148111106a1474266411187ee0cb42da83ad016a)))) (q (q (ReplayFast.packedGroup 6 0x29842b8856d123515ce396873311be1b3c2ed8573093503c60788993085e1e34290822f03f60d4c3a6878b00b607d40e882e915c61e440f381e10ef61c3c12788b095c708e43bb85b515c6157430a87310d3e137c3c78acd8aa6135a078cacd0a4208bc0fd805b03ea17141a9842f15ce1d341a880f095cf148411781f503f6016c56e81df15cb095456d4ae38b8a2b8c2e0419785061ffa078c04503a209240cb824f09a6005c1b686ff0dda1c144e885b101e2251c37b4ae3885e1812570c2c104cd2b7e14187fa95bb0a0c56a4adb85061c0a4a3c4890aba137c37486e50d7e1cbc4a383de85b30b6413744df896a13d426f4ad995b22b6c4448401110d2b6e20583fb11252b663c4878d07ea1e2a56bc27d10452b5645887ee95a708e43eb4ad184721dda567c24b000d2b361f989929597148403081fa95930be417a83c2958f0e2c30782d105260bcc10c809100f91c8e39186c10e36241427a855d06c6125c2fb4075947a285c03a8913020a0fcc1298255126e0fb417f89970f8e101c3e584a9004f047c0138122958b139c19c407587e60a143e885c507e628f450b82850fa201d43e989d70e760aac3e685a309e614543e787818b9216bc2ae800314d21c6c174878080eb275c3e6810510ae0fbc3e7832b0e9e1b943978a1304a201d250bc281142d28f614082770f7124c63e387cb07ea1f221f3c25305fd028e0fa80a303ed042e0f385170b8a0f9c12a8abf126209d4129804309da0bfc19b8a3d086a07dc0fc804f158a042a498c5170b8a2afc0f3822d09da011c51e81f7126207e238fc45f12390f9e12a85170b8a2afc0f3871f03ee07e402781e709da0f9c13a893184a6094417f8931158b06f4561c081048d2afe0f3851709d506d60e281b515770bfc276471f90ae145c2e284190842105412481e714ca0f9c13a825304a20b3c27582ff000e156438f822d0dae00a402a802503ea08bc2b482470a66084c14b8abf15761dcc560c2830f352aee2ea8aba957f1e3455ec28310012aee253817705e61a04341890511aa17e42c48abb0ef21e243c188ed0f1d2aee4ef8a8b85061ff2532c1e7148f145c2764a3d86a20cda471c8e3093528ee2e485b10a7e14142db855b0ac2166c2ee88250e360e6c1d189050e2e17ea508c5170b89256e19685b107fa12244ad858b0b1e258a277c519066a13ba151c2a3052928061e0858f0981273608283ec93830e7c24d4973896e28f24a4c105082e0fba0afc451090e126a088c12502be048204bc007050a20e2049c09701261282003c111101609f40034917882a171247dc22f03f1172e20a83cc8a7b172c29e85dc906b13d42af482f849a29923b8c5fb125e1272084c41514fa0fbc0848167079a110c24845b7940217e22afc84f0aba2802003c1111016001c3b840b581ba0f4a003c0b51052001c3be40b58efa01d441d80b5148e1eec2af8833086617142798517147620dc2e489c115161774534871b05d225222afc5b7106e145c41788310abe27344ce455f8abe1712417c5b7106e1fd628b88fa8b6f1fd428e88fb0fea16dc417842d153516de418832d07fa044440585b7092601d441d83ad10620d542e48a108feb01d441d88350a7e20d448b87f51061245e1cf84f9096a044440585b712e51fd6210839f00ea20ec27c80b50fea245a55bc4c113eb27d41a24a3b80ea20ec28e8a3a953714742e249cd80ea20ec1f98421086610b44e6882e9383145c4e0437b8bbe17741bd844f0d4d2a5e3718a9391aa0eea545c07514ce20ea48bc5c90bb6245c1b147f588ae1fd44174a6f8a7e132a2afc83500ea20ec1f98433085a20cc41783ad0abd291e0888a8a933b14442e242878aba26720d2c69f0d65044654b8111105e069446e8a6e8223069455b8111106a2a443dd828708422a6a143cab7050e10cc5374287850e20a455b83f300ea273441d4287822220d40d2851b0b81044655b83f300ea20ec05a853f022220a420e8435085e20c43be88331526115c025872114ce1792088c075107614fc55b83f3060e044421084190efa20cc061855f0b1a291a088c075107614fc55b83f3034a20c41d6855f106610cc3be82870f762aa4088455f860e141419e853f097e0edc05a84570abe1acc02588d70e4213042c585da9573112c1df4ab7834a170a546c93915192ac605c81248223044441b4a8d8e42000a1d9c3b3091a16c42ae8a8c954f0b5c4944aa58a42188254fc539153d1d46119875112522a7e2e585dc952b15842ad892895270eb40618982923b24742ef4a7b804e00bc0fb4a4f805600cc0fb4973865a25ca511c4f50985273e38d8949920a213a498c22d05c924ae0e884e2909714fc1838505148e0454527482b95261b22412c53f0a0a25fa3a6c41d132512961818344869710642e243418a7e0e7c4a1892b0d9e1b7219fc8df000506964988a7b086617144a484a514f610cc2e28949105213cc03a883b0b92299c1a080b50e9a209441585b1034a20dc196855d067e20d428e87bb047a29a429c81d30a8a014438b89630bee163c511405180a20e8c1a5884b0af1074e2ae82d503a62676427890109c50cfe29f896b133a000a0d2ca7b0b6210cc2e28949105213cc03a883b0b92299c1a080b50e9a209441585110a2e20d43dd853f047a000c534897f0e361c842b0855b0746) (q (ReplayFast.packedGroup 6 0xe7c209833d054a190c587836312861bbc2518905089611645098ac1000e28c615f85f48c8714743214a25854a0a243db851d0aae0cf429a8a25161e190e0f386430dae095455d4a258a6a0a9414487b70a3a245c3fe88f502f220242ab839f082615744a184a308961164560894d0faa08e42bc86ef120a28665098b08929b0b1c2fa49438aba1b1c36689050d82213c174857891eb0a243db8a9109262bba425c6cf0a491ce624485248aaf155c2f0c5e105121eda2f0c10f142d155e08780f10bc10e262d181a90a86288a18fc917082a147428b833914fa041c1b384430b9629cc1e542a5821e246a0b8c4b50e622aac34f8a56817703c448d88f501762aa451284fd152225b41528aeb08260e7c0848aed125a275442584cd02e22b5a152c4fd0b5e2604576896b065a0a9454789d4854b10142d083071299042627e855d12b502ee48d873901e2250c00681c1017625b428e8109054a181426986d70b8a00ac18f841903f60cdc11281ed09d2134410785310aad0a962f489aa821314740e082670062134a05dc91b1286070407888f5097e092c00381090a2e17141f980bb15ae1804575839f02e204dc26689d5122e03a4576826705862b4c54e417184fa2c0208ac3070b420e7c282869d009624e41a68345022a0bdc1c483331402281c50c40bb91ea176415280bb0c090426512873901e20ce447a85051286246c2ea827d14261cb4399873111be1b3c34f8a3112d6208c576860116022bac084817108260e7c4ea8459094528c615289709287246c13e8461849a28c205dc5c904fa20343a488130a0a14fc2cd80030f021c8440f804b1272145c2e283f3084a275449a83071402008c52d8a3f0982250c05d84b908c2234a152c29701ca2b9c1528ace95cf09f43ce43a1874205ec2514adf874212824bec4f9096a25f256ec26d09c11ce63a5827d0e712b663c3827d10292b36244813d0b1a0f7254ec489052e09f40bc881d0f3a26dc56b85c90b361c7a4a6c6e30dd2235435f894d022626c252ecadf0f0d246e56e891a92db09f440e484b8a7e166c47a89d515d6115c42583070b1616344b64a2584fa207a31cc3e10d7e18e24eac27d102d26d601581f28183030453c49438bc61c84025893914b922c62828307009624e4500825f12691b862d089428c8f235446f89b484d70f3c1e683010896130436d826a864f0f3c1e68383064d179614188088bc30a0c3fb4359953a0f821a9c53f14c62b9a1a8c1f5005207e202ac24500aa06f40fd426b8bca15fc2f041f18dc215da078c64704d62b74586864704d62b74323826b0a4203c44ea819681e3191c56c826b159a05e43a380f1154a2a2c1a8840b0a420f5424483ad0b8a22c44018a25161e0cec2ae8a610e661b3c250839706b207c41a984d286b3016c3a38a7106b1016e02d831b06b122c6135864715b22a94545840b075a12242d885a116162c3c2ae84b511612c2e29081e716162b962ac8abe959b0a0c3234a2583ce28921a8cb090a422c543a685c5032e16c4141880913d61cd4398868b06a21a7c5898b0f053615743ea8acd037a06c45724acd83ea07ec0e8835309be2b344014b158b3a115c14f85df0e4e1a2c589c2d102f20bca588c54700052c3e141880495b3191c13586b11579295e0e884de906b0a0c40146478a42191c52b878c8c8f09ac323883515b22c362ea8b0984a2001a56cc7790f1e168c584879103ce2a943c484930a421d343c58ad909120eb4512ca25161716c44a9896296132a943c485af096a15743a6878b075a22c650f8a60906b09ac48d42d58b5e0b542b285f88c8f148441a877b04a60954387831b0c8d20d613588b087f7016c0e281fa87030e041d5426b8e9a0fec3c580f10a4209ac3ca81cf0f1a122441a8a37161202e43c7824d01a61dcc552878915b20eb42d0882b82ee11644154b09838628dc126824f09a600c43874835858a26dc0bb877284d70fec135878d0d6310bc4c945db8b9214fc41a426b87f617643a6878b0a42124c13587890852171e30285c684d712242d883ad07ea176c02588f11306183405c8a37052e1ac41358990946f099c0d981c1146d176e1fa84570b3a12242e487210d961cbc2ed849b0ad62982582c24b14cd03960728afe87f709f41fd8b04960f166c29f8a68951b166c5464b05954a2be6124881695df176430243fb87f6092457743fb84fa0fec4c9842f0492206a1fdc24907f526de14b82b9000e27ac168872887f716c42448af902f20fec13e8823160211644db857f0ee22c0e1688ace96031e74162824f049a1c145288aff8382099a57ec5d5143e27aa175c2eb12392be60bc8af895f70abc3574af98802167422b89b6809b16740264aef84fa1d3440c49b7893a1b1c364869511aa183408989b681e303c41248aee95ef08e43f14af584721f82568c2390fd103c65778ad101e20a0c57a4a8d8a7e2a3457343518a4217140f381f906a2299257ac2390faa06f40d88af384aa1c0a577cad115de2b72578c44b0ee12bbe07881bb15a22b4e13e8ad295db09f440c4aeb84fa206a574c041008a07e2573c59b0a7e288a568c0f115ce2b443bd42df8b660b7c318848b0bf5288e25a8a2295a322c40dd8ad095cf03c411c8777037a06c412a870e905720ac24e4ae3932a07b248dc8b10ef515ce2e484890ae6) (ReplayFast.packedGroup 6 0x5c4554887c82e31f143a6885d073e13f41c8839314fa21bc205855d011622143e28a9110f2168418384cd02e21e94509882d057e17c2597c433165b18042e14b21857a17d2586c87d14e7145c27446c5850a1b143fd4653905a284c329887c8d8b092436249f98cae27e2329c7c507220e540f384f0835f13d453940098012194c0d7408b8116299c155824b0ff51f1659087c48d8b09fc40a408b965a20545868b2f10f2022c13f888081172c843e2851d049a093c045831f0d892cbe597882d0b9e2cb440a85d916421f142cd853f0bba1c6c482827f1102284c43e851715521714302843315b12cbe1258b0c965b09245864b298aba2c9e11c854714d12c363fd8b0d165220b45938a12965718145484b2996520b4c128881496531fec2e48b27109e2c3643e8b0d0e3a0a144404b278b921fec2cf85d916421f1439688df0bba0a1452e853f110221e45488a9b0866181238ecb210f8a079c28b871c964b1ca44ec4b2381be099a590cb2104f62052590c28104921fea58fc57b11621bca58ec0ed07c508ae157822a96370bbc1738770963305ec31b4b1788e612c258ac95f0dc12c4e155800292cf01844b3408b8722022c1ca8249049a13a40f64b0d84ee205257bc80304ee2072147c505073e0a3a4f2c55d15ee20043f2823913c92bde2ae868d15ee279458687e295ef08e457b8b0d82121f7a330c8a50cc222724f2c543071213d44f24b0b922e18840514aef84ee208a217c42f0832028a49ac9350a0a24e4379839f0ae92bb63dc827f0fa1288e45b87ee91f323e45114aeb81b6099a573c2ab02b52b4e39685f8959b16c43ff4a79850229e2564c8d9120a1d3c506832b13952b163e9828110112b0611485689577201c555c2810fa12a761458a958502201a53cc27b0fdd0f6e1ed87d094e715745834a6d85021f32535c8a70a7e22ba530c90514a1148e29185c494b724142e4884e94af08f43db4a518b9204f221cc4390ef1292e28785050f9928fe3e58a3184f6206a513c109115928963e587c10f9204243e74a19909e20124e9c9d31035282e505850709fe2292505c7cd09ea1f3a287c5070a1e21924e3c2810ef123863e582811001233e2108435014508d62d0830704691c8e133824d14a10f4619083d08d27233c357464f88ae10244e3462f88be05dc24483fd0ee1013623283ad07ee0132316c62d0d2d0d06317817c81df0e1c07743318b66282a188c5af0e4508fe2ce834080a308fc0284235834608d2111c2af11c1056e22b859d0b92177c38d890514c20fd434a83ad0b6212241ee872100960eec39286cf0c9e04f4111860d02b60e3401d849d0936026403e86930aba0cc217ac2f506211d461208750941728a451349e9959227a2135c59b04d5251e2da8946868313f41a041d38b5e074a028c50f00a128062d08a4a846b143c11a43e18b6a0f824f8c5b115f927862d88acc92d7168450048b18b4622c24b1c38d15291d0e1c38742904b166c412439d880e0e7248ac5af12291c5e1c587168457166c11548478b62258a323c38b108d016e0e2805a86a7166c1a945ef8b3a191a060c4f50181133620784cc8ba700342f743b38ba60eca3a9c4fd14f11b5e39e8752863f0c7c36b461b883e186a0dac5130369175e27a896a8b9b173452d41558bae0552298c2450a611b8627c86e087f7147c1fd42d98b660b6205dc10f01750b861fc82e08ecf00fc3b340d381b6034a4efc045158920be125882e8153011c054433b808e0cea19cc047067120e60038838928718dc4de40b38166048a0d2c1a507810f861fb832d075a168425a84f9060e131c36a86dd0d2a1a8431183e106920f0407680490172048247ac0570cea07ec11281ec8fb31b54263475784be131a34dca930d351bee4cb86f982220432351c317079d0086030812506ba008409040818102017408681228617168c18581ad098d1a363fb81090ffd198643281091129190e27e832d0d2a23644f083e087030a0c21c405b8a3e0c6c02d838109ad18f612a87068aaf079c18e455394d617f2298c1bd0d1910e608a8337851a201a18fc51f0cc10c7628984ec854b172429f845b089e2a5453641158506045203dc4e913a20da4298807a826b10e419b84e913a214c4267832114e1028e023833680c7028c03181f6822b0a242ab833d054a1edc18e811509e613f42828917100a200c0f386d704aa06d43ab4115826a200c08a85af0aba0a942ab82890f6e0c743a3839f08260cf4249831f0ffa129c18381711431045609a8803054a155c14487b7063a0f543a287f30ff20e7c20988050a2e2afc48b85590ffa045436586f30e5e15e42ba823305d2090417885370a82211c505431d8e8e0cf43ff833702122994402413585121edc3a38557067a0a9428e81350ffe0cdc084863d100904d615282890f6e2a4428e8557073e104c19e89170ffa1bec2bf858d0b921754404800702f204d43218b0f0aba0c742bc822f04721f540df82bd09ae1f6401581fa863b1bc437c88d50d9e277c2518ac1089628c209ac179073e104c29a85e713e2154c3ea8239063a15ec56086f9026a1b3c35184488df70a243db851d122e1ff45488557073e104c47a880902f228944a185e713e2154c3ea8239063a15ec56086fb0df21a2c36784a10906112409a800705362c4a4a1c1790aae))) (q (ReplayFast.packedGroup 6 0xe4c0d089eb0f9a1cb44af880e93a327444704a4b85021f2a4e8c42d119e10d452587ff0ffa12241d689d102b62d361288a8493a31ff43fb87b707e620241c9839f1006129c183823511c61f5422585f50a9e17cc2de89d095270c1c549495d875a1cb439988d50d7e2572525c42d119e10d41f9828112871f243e383ad0b4a12243e0873d0f7a1f0c1cf807b14aa094400385d505320b444f587350e5a1ccc33e86170d9e0a4c14a852f0a4a126c0a8817b128501ee279807b14952d2e0b789289693033406c86fe968f201c447893d168b0eb43164b4388422aea5a0c0d90c792cfe0a6803508fa0c8a294c1b303821c1a0abc1570a512b362d88886932f0094566496f820a105c4a4899705fd20ae0f3831f12dd18b6063882a86670d141a683330c5a00e210ac55504292cc60078015166100962d3802492d3079c1a88968967b079c13a46278642189a23fc38308fd2cee2d98822967316bc4564b37824a0f3c0158326872b0aac1ca88ae966b03fc09044c5837e1312598c0130e1d0af615e85f0962f060c08e80d9019a1c1a560c76f04ea245c31e497984a61c1c53d8319079d02d623d80b490b706143d841e983d213b2044c1df011101b60e2806d00691bce041818880c7018c1fa840710c1018e44383fd10bd017e02f80628c9b017c046406383060492012c02500c616cc41040638c3605a414180630842284451e461b8b5e16cc40f41698b6616c440c40638b661dea012c283004a018c42a876d0ede1e4c2d785b1115622640f3810504a209d431e88390c36015c14c8869122e0fcc20b888f063e229c1a884f302d2106c4504169860e0b3c2c4857d073e1bcc0cc81f3044e21cc172811d02d202e41f883c106561acc32683448de70e7c18385870afa1bcc26385590dba13c4350885a86a3015c0f3827506a229ec49ac87302390c7e289831e922f015c013812110e600bc0f9406380c6245c49a8945886614ca49ac43314222cca48bc06305062cc459a851706951e96183897880c70a0c4a28063084214ce082821387de07d62e2810b8a2e148419c406384a2001c14c82d105062cc44a28b170a2e10745548251000e079c12a87a50f1e1e0c1f989170f122afc2ac810b0f1a1cdc3bf86050de606640d481f500c61ddc560806f058e153c29982128de70e7c28283070b0e16142be8935098e150429b86d50dba24e433b89050d421bcc14985fd069a15e410c80950c8d2c5e1418a1116612516599851703ce2cd450888cf09d900960128aaa90fb112c22f83cd01ba1ec242ec8df137d0e5614b82a7128a1faa012c025142e10cc2e185af026a2cdc0128a17086621742d88b17133a0e54288891305021f1c3e680750fa61cec43e886f91621c82288c1050a212176219886f10ba0aac2d8818504ae226c082811f004e033438c4b37804a0a0c3008981165a10cc59ac5b10f1500960128a17166a2ade21085c2804b181401285af026b0a043e74025826a285c59a8421020a215c2e283ef09e60cac273827504a20f9c1f6899702ca05a417284910106110c013818901b20484012814b058e161c2be891305021f2c3e387cd0f6a01d41cf83070a862ada59ac5b1162f0a043e445119292265c1f3413585062cd44ce8511026a2c5c50b4b3596622ccc210810513ae0ce41f74b338b5e16c444b4b318b5e1e4258bc435119e01ea09ac99d085a04d2275c4f1015213aa585c2ab16152c3615482990f3d2c2e14c883a95b30aac4484a978532209a52ec46f08fa279a1a8c1e709da0d441f34a1d8a2619244b748d788f2235a4fdc50d0a0621924b7c1e712d30f9c18e496783c602321f3c25507cd235e009800f002a005a442c31907a518f6129863c91030a643dd40478086011c1f7487d8b0a15f44b740458086011413a487983a221d61678274898704b4494408b943a130a007c08b001d004e0458012802b022c00a4873811625a235cc08b0d710236045808c90df16e414c883890bb0aa415587b2905b079c28c833509d920561e5803107991fee46b84c08f8b096c54547a5836a1e1e18f8062814b029405581f88e3b145c28887cc8d8b1f3c55288668c431f3c54d88a48b8f145c28a87c0826b14444ce89171616188409a804509d912c614a883888ef10542e343958a2a0d2a1c9c51100f50e4618d82fc871f0a5c15384410fd5041e083844307960f340188a708593011c4ba4115893a0dd425040c3852e0aac15488af124a1ec2045c08b0d8a22042d785b310fa1c7440a40c1881a16ea045c08b0d8a2202045c08b110a0e3c1c9839110ea1804060886f084a2c5a060c08b110a0e4443a86010f8a2aa443e8115072221d4060808b05922212060c3950f0e022c44286010f8a1474290887910ba03043a987a5018611dc4fd87fa872b022c44286010f8a0e3c1c98433105a077455484b110ba147443e844b08e60cb443c886f0e9e0c1c1fb83ad0b422a5a1c8c7c507220e544398b0c92c3145c48f4873822a1f14084885d01e220b63e28521086a259a08ac391072621cc08a857588420fa20b8c6e112c215d208ac873011622143e28395022a2b6455f887d0e9a21740b888750ca718044c0417189fa157429a839f0aea1bbc48286530496297208ac08b110a21cc0b8860110ea1e1c56c82490229133615e821482e31e1c3e2898110ea) (q (ReplayFast.packedGroup 6 0x20225b2c501065a2d92553c68d10090efe1df899b9336209a519c42b07312786244884b162d12163a287f30ff21fdc3cd87ff065a14040bb8b650b76256c38487130ac6159434a86cf13c212140ba8115154d266e14287f70fe21ffc196850116ca27aa4b3c05d03060472425c41707330a143fe4355920a2852170c2d1149500de1cc83f3006e0d5407682e1126610de24483f196861832170c35501da0e6401b841f012a0fcc5b389c50e121a541708b16877f122458b435596c20e6401b83b7012a0fcc1aa880710fe1db4455893309120eb45a387b104aa094c128863d1072006406c85d505a20a644f5822d14661cd43968455089a19f430b82950162261a1aac41f012a0fcc1288355162e2d9c24483ad025e05dc1428459093a1fc416883f086ab094c12a8b6100c20d541df811c86ab09445b08061083e02541f9818302fe1c1c26d8b67059e13cc2dd8709120a10dc50983548e0f01144b3827489b7094413882e5044e07e221bc4f30b761c24482855d0bf90fc636386cb0d2a241447f83dd0bfa136c2dd43bf81b2266a1ccc3b70b2e24f201bc3b7086e041404a833916c20fcc3838037017209441f884830732201c3d8883905a22da21ccc3bf05a20e621dfc33916ce001428085bb0e121c2c48288d516d6212c1df4b6b8b1a28b41f84037812a2d8438383b7086e041419c83f304aa094c12883f1090600dc22c812f0f612da622c81770ee216343164b67850a2012425c459025d1c1e38380cd01b2094c4cd863c8e0f0edc21b810506720fcc12a825304a20fc424188270e0e12bc3fb4827900a0a144554707904e1c1c41c80570baa0b4408e85fb02d620de4258732904f14042dd8709120a20dc4138a158baa285241bc00b00ae04740c1817f011a078c13a82cf0bf617541ccc2850fe100de51986fd006e19fc1cc88288dfb20dc1cc86f6806f00dc37e4a338e0e20e41ccc0570baa0b4408e816b0ee100de385871311aa1b3c517849d146605ac08e8057006e209c16883988e3f05dc38f4b658e661cbc35f88ff07ba160c2dd46bb865a05dc22c86bb152d2d861248b6096c716844534b6196c22382569c4bb0ac6185c5694b61948e02545b08807100a108421a868c96c3291c04a82810fa2108421a8a2496bf1ec421687a68c5b16943164b5d8b4a0fcc15487b10f5e108421a87a9168b04245a24b5b913210b4443449b8212217a1ccc7130d9e0e843848905093a126c2fd85fd02de0e642b28aac807f1ebc19687a2807700ec01f83e2962f0a143ff464d80821932586cb0d0fe11e661548798812b092404a4adf89122aee0bb82b10e3d0b8624482e0818714342dd4095818602541a8c2851001025655d81e701860fcc04a8adf0f3605dc12887f10baa0b4458b87ff09121dc422c87fd08560d4258bc17707e6105c20f87fd0fee20ac2cb8459100614242dd8713126b1b3c4ab43518ffe1fdc0518525063a1b2c40188ff129d02560618abb03ce0fcc56f8935012a1ffc5ad8935012a1ffc0f385b907e610dc3fe80610a322d640fc8681045e09443f882d1045a0bcc076816b04a6047412a833381b21c0a04ac1ef09b20fcc08783d5020a105c20f8255167a094c3fe87f70e060b3c4158597001600641a880d900ae200c279811d060e16ec0b587150e260e7c34586a1069a0bcc04a8332926b079c1f989350ffe2c5c5adc42b0fee028c18e88030b2a14245a0c5bb16b21c2258bc9350ffe16e41f984370ffa018428c85970cce2d6438485bb04a222040df8503100524d60f3810504aa2cf41288253110224d438145f78912079c2fb8b0b8ab213aa56fc285018524d60de800b01b2015c49a81f282eb05d456f4abb948e030a55ac16d02e601f254bc48915691e7e3d489eb0f3d298644d89eb107527f64fe8708948f0a1414587b693370a14381497792ee202415787d4924b1edc15587d29103266c3f8829b0fa920fe54b870287730c1c4af88d50772233236dc16f093918be5428b0b101115ce44087b68187092406144cb819e037c38342a58b9218ba116c48913ba23cc30641a18db6132a061c3f30342079c5238807114208b420b842b1132028c4348489063a030c3d881770a4a1b1c4828aba8187229c2d188a109121db442a887f0c0e0e7c28280c3107e1724412853f048215cc58982a50e360b5c530483f914e22bc49282c7057e1fac41c82390a8620fc4f54925924a22ba116ca471142201c1f9822d0f622c5c4998489168d2c5e52388a1111e11640bb83f310d220ac45389f591da012c3658956845b291c44788a10ede079c1f98b5b020a107c59e8b4110d218f4129882b06a2015c58b88a709e60474183817f10e60e7c04681f3045a06640de84f10fd60cac4fa880e96b7291c44788a1086e14645238899075a12240f383f309da0cac1ee8b4391e21cbc55dc9eb1497094441c4a4783ce233c52341a187e62d0c55d842d0342292c40087ff0ffa1e6c244817708b212743638b59920a27ac5abc2510fe1292e0d08a4b07e610b41408b52968b21845a287a296ab22543d68b4589122d125a9c7c90f8e1e5c5a8c48913a316945a241a1885a233c21a89d1052e068440087b70ffe1fdc3fe815b10120b1c3ea8393046a200a0d0ca4b052e06841408b4f8f92056c3e341a185021f243e087c70fa60b1c15f87b5000e) (ReplayFast.packedGroup 6 0xe7c1ce80a312850e762798105126e0cac4ef834504ea094434c82cf000e24141f685d5145903de3e385c50f9e03dc3e48a25075a146c3e684b504a2001c2ea8a2081ef1f3c2e28251126e001c19583391426146c398847b0f99024e13980190b8a13cc26d84d9133a129c14087450fe61fe43fe8a4d14ae200c1838407073e03dc3ff8489075a0e744718a55089a0944003849b05a21cb439983c912be1a843678447069a024c25040f789e6041449b832b068a1a6448280f68127024c5a544db8b8a0a0440287fd09b61ffc34683ad0a36129c40184b504a2001c24d85d5143d136e40285c504a224dc003832b0672284c28d8731100611ee34f874e842311ec10844d78b2e16643fe44c58b921f2424487c7169e115c58d449b93de1fc215ac2b50fd90f9e08a88c91251016608283ef0242016419c42f9853a2c3208dc11b0f6109ce13982f906fb092440342f98492291a02cc05907cd09ce555825b148d07c623d894c834b0a5c108411b93da266c38d4119968e1ec207bc25107da1fc42418a1481d70f9c49b40958b5a177a01dc1b103e6090c122808c8033092400c40378332070c44e85a1096a13e4183898d12f900665b080370032025444f82530842224c2168889086a218c19683f31002169401d80b9023621e400d84fd0aba04fc44e80f704aa03aa07bca7b005e00c40e881fb09ae138c117853503e100ee01b842d003222242d28b61012a227c07b82530842224c21a886307e600ec3d580c7027e227408c8255002d046602b8119023904fe1d68307034a175a08cc675038a078c262401b875a1474048889d0dc60c1c00d40f78842224c21a8863065a10b4444876110920fcc07680fd023226c435e88f10d3e1b04397809101ee08bc27e855d09ba15e42c584bb07460e6c16a8717141903de4ca81f903f6005c0e881c512fa2272048c51d0bae227201dc25516c200dc129842d003222242d2842111260eb421a8863012a227c00b825100ae20cc26d85d50a3a2274016c4b50bae1a7c2c84019849200dc04a801904a610b421083f3005a20144468897075a122431687af01b2033437b402d885a10d421083f3005a022c01d835481170364066808a805b02e42168435084216e41f98b5b10e21ffc3ae884510c22d2401687a902ee116427e839f0aba255c36386d30d9a241431286c1027e0d8c2bc809106fa0ba41198aae8033006401b842d08422d8404a83f304e603dc216843508420fcc1aa803b05f110de28e84a7168a126a17cc11901fa10d421085b907e62d6c43087a902ee116417c82530dfe1aec0fd822f09fa0e7c2ae8a0f12ad0be621087a902ee10b41f9851d05f2089a139c01901da00dc21684210b7202541f98273111a10dc44b43f196860f7a139c019006e10b421a8b6104e6126c24480ed0b720fcc1f84273823203f421a84210b722d6c35b82530dfe09cc0fb86bb837a071444046b790c213cc2de851d112a22041cf855d02e214d429f889b058e17c226dc11d12ce05fc26d87068033095400c43558ffe1fdc3fe879b09121aea17cc435084216e41f98b5b10c21ea40c8c45913e900ee24d85a5168900b61548b5d0f4d00665b0803704a610b4210809507e600b401d8057003203de402888d112e2d443d7403b8e061bfc3808b510de900660168b61006e094c216842107e609a408e8251000e0b44379827503c620fc00385d502d610b421a842107e6043c00c86fd098a089c25a8191094e12244f5872d0e66185c35f86cf05f20eb401d8a2b0ffa217c07b87a683230fcc210842d044e12d400389f30baa10d42dc8b5b0ffe1d74422886106aa1ea42d2848b018e11640c888ed033e1ab435b86770cba1a2c31283b1158e04fa262ca910a3a07ec0538605098a091a379c1610de60b924f9c29d05321e6a41fc7030dfe1c0437a848916d11bf6216843508420fcc0e281bd13ca089e253880316aa222a0c8c42d094e10d421085b916b61ffc43087a9112a13e418388ed096a27ca016cb61006e094c2168421012a0fcc12880070baa0b4441f802d100a1da4428887b111a225c37b85a5075a08b424489eb00321bf439a872d08aa113433e8617052a0a4c29781910162234a016c03716c209440038253085a10d421083f3005a015c37f87010cfe27ac19687330d7e2a5a016cb61006e094c128883f000e259c2168435084202541f9811d02d605fc38382e509b609c411384f30b7a14740f984a70cc200b4165c6ff0117042433f402d896a066416885d5037a00b4440848913d61dc439a872d089619f44af8295024e052c04582ca9103279444a483f907e2204005805709ca090c0de835183c607ca01bc249006e01b61a888a080b70c6c036805a90f3036443c4a338c1619540ec484b920a212a43cc0cd002d00de1248036906306cc0e0870086ab21e441883550d8d27862e48aba927726a4173815a90f3221c48587a890971a5446c83dd0b1a163c2fd887909c1139602b80d912ce04740bf808c806f00dc425888f082e2d6c04a88ab1276086e084886881ef0aa40bb8489065a175416889eb0ee21cd4399873108ba1144345867d0d7e1b3c34f82f3052a0f8c1ee8175025202c42c780f70c7e190400e86350ac6086c272484b806e28cc425499b920a2832425c037012a0fcc42589e104a2266a5b3c5930b32))))) (q (q (q (ReplayFast.packedGroup 6 0x16e038805b00ae018400c82190117094c12a806d85961bda02dc01900e20864017805b00da264c031405b803200bc02d806d91ba0824302405b803201c40178993003201c4017839d0432016c08080ed07122a6c049808d0306049406c806d011602a612986f68117094c045409383c6094400382d1015212244f5822d0e66223435f80928153225c440803b0486272437f40938c1a024a036c101112e2d240ef803b1101016e1c4833b0242094c06c8b490dee0bf44c7808a805f00bc036405980b2094c068896e805f00bc038801900b61dbc40388af0b3e1724155811b03ce086c560889902022b9c2fb888f0e5a237c58989bf13da112c3d880dd07a613ac0a380a901460d3c0fc861d0249051e18e8a6a823722bc15585c90b3e22ac0f8833b1132122408d88af15ce223c2e4859f05ae03f419283fd10d201840a3808914d60c445894325915e2b9c44780dd064a049402b863c864b22bc573888f09120aac2e4859f02d621f448e42d795ce223c3b782d683e322ac2e4821905c21ec44e789ec80b700bc038801916ce016c1ce821b03e22c5c24483ff072107c60f882d701da0de40f38b67162e122419287090b760a1427988090b9217dc39986bf12a60f8a0f8c8c5162e12240f880ed050a1ff4404860d11e624ea0f8c1e7167a094c48b82550e021c0c573871880b700bc0f8805b06f22c5c2448b6707230a143cd89e11011016e01781f100b60de61ff8b1680b700bc0f8807100320e745b38251077e016c45f85bb0e122414142849a85af0374090805714e20f3a0f8c0710032041402c89370432094c19c8061059207c420483988593250407082fe83e32d9c142879b10120ac42e4876b0e3d0466280832d03e100be164801900e200bc1ce821b03ce0b5c56088990f6203f4244817702320de41fe88690a3225e21bcc8990912079c56080ed064a1b1c24e844b06c7205431e432589121a5448283df0b1a17da18bc1e70a2606d433342d7803201c41ce821b05ae2c5c24483ff050a1e6c0bb825504a6094438187f1102a17541688af085af0064038839d0436111c24482850ffa1e6c5ac86c701690b2600c8071005e0e7410d81e705922b0444c80ed05ae082444742d789120eb41fa83f08593082446282850ffe2d64384882b129e200a10dc1e7020a24dc12a8b3d04a6245c17f421980b20334164420380c2051e18b851f06b502263b788a70a3e0d6c044839081370c94267409387c60cb442f402f812600bc04d8807100a1ffc2ca84f707fe16ec384890504a2126a04dc093043600bc2d18285115622643d884b50136094404b85d513d61cb439886170d3e0f5c3a7409b855205dc24484b50eda215443f85a304a2025c2ea82d113d61dc439a872d0e661174228868b0cda19f430b86cf05e60a5421f83b5094204a409c8219013624a41308631040606b43054119911e0fd408c402f843601c40a38061012612fc00c8105126e094c091832b05ae129c1e481d1005e201c40287fd096a13dc20484e111fa16ea017c0710436041400c814700c2048c1e481e303a2024c25f825305ae129c0b589370656016405c839d050a0b84455888f0f6212d415484590c7a00bc1f684830c96058c5b481fb011a023c3b6885509e6138437586e311b21b942ae868b11aa1bbc39785f90bfa0bcc2c685d1092e08cc1e1864706f20d8a1e4c2510de609d210dc071028e0184049801907120b24104821a86e308e4179421b897e129c10d8807100a1ffc46284f71681086e25f84a7050a22ac44c888f096a0eb41288afd107107c60f885ba812701c41ce80190792024c10d833b06e2018428f835b063629c210dc01904360dc216bc105128225ba10dc061020a048c1ce821b04a21bca10dc061020a048c13a80eb03c60fb432583fa8127006419c8937088e086c24488070e8a1fcc3fc88050fee1e6c4638501065a2d940bb848512b6024c2bf85630aca1b1c2fd817505ae0f9a10dc285043622aa223cb1711310f26038839d0032051c02d83708593016449b825301b20bfa02dc0610712147c04489750592036419d805a873b0214043804504a20b921c4c0fd019a0482164c059126e036406682c886e3229c142880283e3024c384414780320ce449b8aa7028e209c08484ae828f0a1444c4071849223841248070816b0fd4485403f8f4e00fc54b409f847a05dc14e872881271a5458e884a80e309cc04988dd0c0a09cc049891f09e60edc00c85d90a2207c43e1873d0f9212241c485c707fa0e7c52a8251000e15cc2ea82d113ba1cd4399867d0d9e0a5429289c1024e10ec0b5816f02f605dc22586310f2e1b0c06e80b50292119c0928147058e0dc4015809f00e10e26139809303e2006428887c90f6e1cf43de891f09e609a451287cf0a3615743e685a3096a094400385730baa0b444ee87350e5a1cc433e895f0c2e1a7c1498389076a137c10f818f03b2195432d860b040a06b450441f1803209cc0498511123e13cc1ce84d9133a0a043ff8a4d14ae200c24483fd073e094424d87330e621b3c36085250af605dc29a85430f3607c43ea439d923e0a0440287ff14ae1a34244851b10060944003849b0baa0b4439a89150d1614d42a187d503e21e6c4f9890681ef181455b409384e600642e280930f6e1f1c2d280f70a2a1c742e38307080e) (ReplayFast.packedGroup 6 0x122440c841f10222c041568177032708e417989350d11051e0d981c10e0905163ce82c5049e1c8a04fc285104100a6014814480f7112c1e640298052064c03d89988053064c014807b0032027c3dc82d3147a1edc071831104961f2400389eb0e6a1a2c104879702ee0a7417982390f6a09341618267049e051a04fc19300f60064197827b14f220641258489000e01b416b89eb013e1e72197c193005201ec00c8a790623011c07185c30b960f3c2f58267049e00cc15ec24d05f90a6e24483ff093907ae41085931045057612d859f16ce22ba038c607057900a60c9807b003201c43dc8029147a1edc3e3845902ee0b4c39e87bd02ba120c243848b09121f242e284f30496001c14e817f0f82171c4eb87cf0f9a2764398869f0e9e0cac1f4417f8baa0b4c203839f15461b1c36986cb0cee2414345869d087e213c2fc82db05e614b412083310ece12920aec7c708b205dc169873d0f86022c49883f5080e1f042e2885713ae13cc3e787cd0aba12d42fe87330e621b3c34f849f0e9e137c197869703ae0e94136863702ba04a4567408b88b205dc0f54029832601ec4cc80710f2e00643dc82d30e7a1ef43e1819300f600a42418487091612243e489b9147a1edc06d824b058a0c4413385c5000e05ac0bf81830116093427987cd008e1b9c04681c7042e1ed414d854304720bcc53f868e86b71414183869b06890c764b18aad0bf100a60c980710f2e00643dc82d300f60c743db80db04960b14133824f000e09342ea86e70bf6071c01487350f6a0494345829b047205ac179431d803228f2038c27b00e2064c00c8817063a121c2458489103211640bb8a3d0fde08f41258007053a01b41a7c5d5101a1d2417986810d12241436789d90bf20b6c40f855b10ae1d0c54c8810863b006403d8a3d0fde0c74192c24b00d90c7622c8177063a207c4ce85c5103a14542d08811080e0e7c18387710b1a238a18ec177047a15742fe87350d160bcc14e8ace8623036c1338125049a0fa401482fe85df0b1416387d480e309ec03841cb857e1104237847d00de072c295800e80e3064c03d8019102e1e741778489103229e42e285c309e6181406d82c500e2099c40e824b08c208f4003806d038e17543eb82350a8620442af8857103d0bbe03d801914f20b5c4cc42eb8b920bbc17382ea85df17244d487710e5a0bbc52442d781b60b14133824b08c2001c03681c7005217542fd87d7024a08f439a829b12b101c606d82c504ce093c03840b5891202d2165c95500660d6a113c5d51071046e23688d680f7046c03d421b8f3a09ec3cb413982720eea03dc07b028b1f2c00c8a3080f701ec1f98019028a1ee43e3879705a611640bb8aed08422d4c3e487b7091207ae3b885d5159d051603d801903d6051210cc817104620642e4859d15bd07c61f9879d16be1ecc3d487a305a604f20f5c42104f629e440b879d1032122405a86c7120a27ac56741b982de2c620a2c01902bd01ee03d811b885a064a038c1b900e101ee00c8a3f003228f40c988cf086a10841f981450f721f1c3e487c1098a1edc16987d301b62894162839304ce1f3403d85a10235051653c827b01b6205c40c88110912051441184570b3a257449d41458912204440b8813101a04dc1628267049611840ed800700da071c40e85d513d608b43eb85a10a160c1c39a872f12ba0a6c33e8a0108aa11340ab411b8236051209ec59d0279046e2de811a83b720441c98109103d064e00c819195da057e13d828b1041051e0e386e68197184c31d80ca828b13b4274819303d504f6244845712ba294208dc307075a12242f985f1089614d44ae83bb027a1acc2c587fa8153206440f81091021028632b81da812701bc59f408f80de05340a28035088a11fa045c1cd03721b9a038c1cd0e0901b616982d11015016e5b1888e80b320842cb8816805f0c9c01983ce8033092400c40218aba0e7c2a181708037168446d4019803201c40178a11004214cc4498801113e006c48f8aa510c60244372872f14260944419401b9112006c4c98862803728442998893153622742d1889f07ee0f842e2825f003500860108071005e00642998993154d008603880190042015c0308339126e022a010c05b00e200bc1ce80191536023c01088dd123e2a9402c84f30cc2181403685a301fa040405083fd10ce2794049811b0cfd028654d8aa5123e198427988971102051c049c55d096a03840de81250312029c0508531006a074418084df0dc61b944af872f0982284c29a84cd000d008654d853306760084031408f80b601c4017839d00322a6c049891f154a016427986610b4601b407680fd0202023c0af80a90212251c4f2867f03a200ea0afca9b154a247c27986610b4601b407e8101011e122407681ef01c204940b5818902be1b1429286c7120a27ac584415f928e27940e88530811f19843d488710eba211444b88611102023c0a3c6ff0237077c01d408f873e157425a817701c206f40928189011e0284298803503a20c0426f86e30dd223644af86cf0dde130429288cb02be15e429b848b046624a2036c12104a60344070806c8127016c038802f00322a6c299833b0126008603c8521131e00840188954812701c401780191536016c29982270b8a024c3d4888710c205dc0c84093891210dc44689d10f5d)) (q (ReplayFast.packedGroup 6 0x9dc3fe82c505720b0c3d380070fc205dc2ea89eb136e1cd43998237046219f4367843f052a080409483e6810702b4010802906f2020613b87fc80870184290898f06ba0dfc01fc3ab010602ac57180a48043000401480ad00320b4c072829700420fcc1fa8407142200fc0bb827702e20ae416180070baa04343a685c51536219c3ef84f310ca157411c85430b6d00fe20383f501f20b14040402181ca0a5c05682d300520004010817704ee00fc5088043016a022c15c82c30912001c086c7e3112e08e459240b58ffe02d4402404385a605dc13b8459052e0f543a6810d0b8a2a6c04582b9058613cc243848b000e175402188670fbe2194085c2390a86157a021c45902ee0b4c0c987db0e8205fa01fc2d302ee09dc22c8297084210d4085808b058612243f1819310c1008607280ad05a600a4000803f1422008419d827700861ea43cd87af0572182411c8109000e26dc3d1822d02d601845594043858a0afc0ff87ff000e0184290898f045a0d74076837f0756060c09140218052000405680e5007e284400c874d0b8a2a6c279827700861e8c3cd87af0f5a00843044043858a010c402403f884210d4467827703fe0b1415c86090f461ea43cf87330e621afc360803f0726062c3d641ff8f361ffc3fb82ef057e126c39987310d7e1b0454b832d100a0e4c401818b8a0a150c1cf876281cb02b4000802901ca0fd4203827702e2093412781550dfe1d3433f41718ffe1d343fb40f98f461d343d44081880e02043a688f681030fcc031833b0101039605682d3000200a407c824d049e055417f80e50dea022c24184890aea1bfa072c24f049a055417f80db01ca099c21a80610a42070c4aa415581be2bfa072c24f049a036c07282670cfe06640dd81c30da206c437640f9815a0b4c000802901f205dc22c827702162844402810d0ffe02d630a892f016904363a68a9b0fee129c4018957060e1b1c364890511aa26cc50c410b88b204dc2108435119e0d543ff87f7100a0eb405a83930d92129c549880281f302b416980290002006407c8a1102aa20143cd804306761ffc55384890c2a0184290898f0e660d7435f837f075618340c18ab2808715743fc87f30e8a1d1c3a681bf0b8a2a6c3fb84f3094e200c1cf8171060e12d42a185370a821f54021810d000e1c0c2ea8a1303161cb4399895f1482185c35084c7075e0d34354801f0c3102060308521131e0d741bf80810755010e2e2810b07de040c02181bf04ae04341b589e2821b06f408640f985a6108421a88cf04ee1ffc1d684890fee2a9c1cf85170726129c40183070a0a238c22585f50a6a154c04ec55909d100060568389015a00a4169839104fe0cbc19187b1052e0ae4161817710721fac1d283f5080e21a411c82f30d0219bc00040698a52099459a4001913217540bb876d10aa21fc169810f0cee2414151843f05ba17ec2fc812b03fa07fc24b8559077e074416c80f90c7e1904305863500d2000411b809d0d120bca1dfc4ef109e22aa1d2c17706460a5c16983a506460a5c3408370874b11642ea82d302ee1dc433b843f03fa080424584870eda215411c82f30d121b3c3a184a2872322e4056438d89161b6a049c057037a024a1c5c4a3043a03ba1c4c27f111d0de6126824f0e0220c4591434f80ae2692191c24d09960c8a198c6890d9e2a8a197c2c501b60c8e127852904cd0b5e2d280bf14850a3e1c6838b0bf90856226897282ab09dc056c0290032205c16b80ad0fde092c580800700da055411c81db86621f5a0aac29d0baa11640bb82f30d0224140aa82dd069e274a056c2d70052006440b80ad0fae076c54d881d035206c44c988108103060c02f80cd0101076e40b8421086a233c40c881103b620740d481b18a8608e4147880e815b0b5c0148019102e02b454d881d03621e740bb8459042620643a6881111da2464551421389120fd44e841b1803200a416b80ad1536207440b85a50e96084c0d8810d0e0a062c12b800700da175410a881913a60fd41d6872d0e66185c35f84b5152e207c195851703c213b210ac5d50b4a204c40687490e9a171440884f30a2e0e7c40f855d13b212d40b8872d148214dc2a0895f0c2e0c2c4e1410d858e2a6c02b80d900de04440928121006a060c086808d0e9a090c10a8322836306f40d88704842700640148259019a001c03685d5037e20644e9848907ea08b439980ed0d9e048408f806102d6149440841bf81fe084a056c8170b4a204c406874907e6108421a88cf1032204424483ad0c5a1e7405681db103a06fc00385d513d61cb44ae88d50c2e1154226801b019202fc4b941bf886a233c2108819058e076c12b82590e0a015c06c806f0a5600d452e83230aaa17d2056c42110320eb41f98489086a20442d28813101a1d240cc81bf037a06c440e8705015a096400385d5053227ac39a872d12ba19b430b8455089a0984064897285af006440b80291042016420482d7013e1fbc1258b0100da202c0bb84590baa1dc42418489103226e40a38379065e1f5a1bcc40916021164125806d160205dc40585d5053a08e417986810d0a1a2448288ff0d9e17e42dd856f0945027e00c809e85af0064410802905ae1f5c14287ef066306ec197c2c31646118216bc01910421024014809f0fde2c040bb8459049601b440585d50ee2) (q (ReplayFast.packedGroup 6 0x10ac04582d3013e12240548177015e22e413f887f10aa1db4434832305860ae43f588390baa27ac3b887350e661174228868b0cfa1b3c17982a3087e05d4118812913ed02be0548029000201c420b842b00320fcc0458297053a22dc0718267038220ba054c0190052000403883f3082e10ac04583b7015209fc5af40a9803200a4000807107e6105c215808b11720b14108409f84fe2d6a045c7ef1032204412584891602202c0bb8079906e27aa038c0010052006402f842d12c207d4031803f04ee02a201fc42d00c214844c7835d062a00fa031c1f50e9a29f41f78a9b02ce12441b3846d14e9017e13b809e8043153c0384001805200640008021102e09fc44780790042006440b82d300022244014827f111e017c3fe80f7110e294439688df06f2217c15287a705821f8457d8b2b1115017e010801906ad0086014805f000201e402f8021052e000400c80c305a6039407b806301de172422b859d02b626fc3ae887110c21ffc175871b0e421c94243848b0cee241402586cf0742022c0578998811717242ce829708ae26fc38d89050bf21c9436787270d16122c243815b108a1d740bb808a815f0b4c2fc85b9052e07c415b8007087e0a54110852d015d03be06180f70052202407785a1165622a2077c89b075a1224435888310b20b4c125800714c2175411689f10e6a257407980f50cfa1164226843f052a14bc0988645137903960008021052e017c13b80c38032208c408815b080e2064210810c80bf0084000802900320a5c040805f07e60fd42048407104222bc44c880710d20b4c22b859d00c226fc034871b0e4e241434589a909320bcc11781fb09e6146428f88ab14d61e0202fc081052e023c07c80c300be167414b8457137e1c6c48282d31352121c2e485f90e4a1b3c1c68721009628bc393868b01de0b4c030859d052e115c4df87270d16039413f88b90fd61ec411c80db15020bca02fc0610b3a115c4df87250d9e1c8447f804b02b61d2c41088190fde16ec17584f3090626e40a381fb03ee089402f879d02ee0d7c05c80a7824a0444053818880bf036c02f8111011903e614b808f02b6030c20f8933019709fc40c40c3811e115c2ce8297137e1c94367838d0e42012c51785c90e362414393868b01860b4c4d485f9090e032c07280ef82ee0bcc251827f043a1db407740e584fe22e416087b08197167414b8457137e0b4c393868b1172032c0bb827f05e608e43f540cb8b3a0a5c22b89bf0e36241416989a9090e1c94367838d0b9228a4390804b0cee09fc3b688690fd61ec41d082b7107210fc14a81fd040202ba061c08f0b3a0a5c22b89bf0e4223fc41080c3102102d645c8820811f22bc041c27f104502061428668804300a40108001003202d404082d3011e0fd42038277015a03942e484570b3a020c0bb82b113da1c6c39389050d1626a41798483045e26e406580f900c21484565899515d206f44ba40f98fee09340aa867e81971d3411187de810700a407c80cb010601e43fb40cb815a1724169818302fe26fc38d890513521264111408f8002008400c8029016a02041698171015a172422b859d011e05dc15889ed0e361c9c39289050d161b3c2fc82f30ae2128a047c029000200840b880ad08ae172400c80b501020b4c04780e509120eb40ad813d14a21dc4533872d02d6092c46a87f713060184558408f80520084000807902e200640148001004202d454d80f90196020c40187f9015a167422b85c901020b4c04787f7000e299c18389bf0bde173438d872105d61b2439686770096122c2fc843f052a088429687450fee0e84057c9e905be02bc4a5408f953602b4125825904ae1fdc401870300ae03640de808f02d6284411f8804819700a404082d300f2032a07cc79b049a055412786f48197060c54d80ad0b3a115c087817f137e1c6c39089051352120c4dc80cb049a055417f83e88197115c2ce804b145e1d143fb8803060e23342a583bb01f20ec4011819d0195060e3ea824d02aa294a0bfca67049625da0b8c0010042006401480b504ee020600c80290102101c03c881081030064040810d104501e63028078821b00a42ce8457021a120c175410d83ea0fa207cc939009613241dd40b5886a10841f9808105a602d413b80e502b604f4533824b0fed03963ff824d02aa093c37f40b584ee02b6404824d02aa093c38c408190462064573815b160a1fba010c00100520064010808081571c6c3938725120a1a2c36785f901170e2c17940818102208c41080590b92115c14284090fde022c3ce817705622aec10c89ed09061c8439289b9009623fc36781470b76128c13384f3072e02e41de830106862684408408b90420a143f780db04ce093c0a340218042020422c83f31046208402c817704320a14158841f0fde27b440887210e4a012c47f86cf0b76128c2848343103a0f140e180b904cd00860408020810706ec5754081917209fc19140219046208402c879d0b920a143f780db04ce06ec0e187d7103a0abc2a5815b0c9e2064284841f1021000601480ad00020084169808307e62844446808106f20b1415c82c3052e02aa040c021010202b2041c0ad00420b4c014800101060a5c0458a11111a09dc3fe82c505720b0c055c7a7000e2bd40bb8b2481170a5c169886d10821d6421088870912) (ReplayFast.packedGroup 6 0x22bc2e484570b3a1dc4243848b0496027c41c40a1800201043c9409f853e02ac4df4081866e1de202ac28d114100de01b80550102027613e82890492026e05d87b88123093413381c10376294a045c28f0639020602a8037051a01ee13e80658492208202ac01f10020e0401bc01f00021de43c680550f2600dc05c80650eea00b407887730f0605dc22c840715461b2446a83bd11ce0c043c781c30a3a134a032c001003e017c3bc4037806e1e3402f8775005a03c451b87730f060a5c161817708b2101c0c9877680bf09ec4c840558002007c3bc804184fe2642016c2c5005a28da01bc2d3132100b612680d2803f00b400f897b006e000402a800705a2010202ac05505a60a0c00082510ef501560008037003e25ec020c28304b61e343ca89890b92115c4df871b120a17e442782810ab21e443ba8abf1235007e00f802d80021f143c4401f8002010414180370002007c16982d116121dea00fc02d006e017c0008a1701e21e0c1cf840704b6246c39b877f0f0a169402a877d00ca1cd439687330e5e19b446a86a112221e3c183850511620d342a0807b05ae14dc00f825f033e281c469407b860e257c20385a504c2032405f84c7042a0ee2032c5d50115017e016803704b600043bb807b0ee6017c15f877d0baa0a043ba891b01e21e0c11c839f00ca06640d4878f152217a404589db0e621e4436084fd0281019611c85a505021dd42ea87370efe1e1404587350d1619b433e82f304c20a4c0b7817b019202fc308405f800200dc01687770e6e1dfc3c285a504b601543be85d505021dd448d80f10f06101c02f806504c206a43c7808102de05ec04587350e5a19f446a8293040207f44f481b91379022e42785f915ca1e42032c2390baa199433588d10cee2414311868505260b742fd82db05e6080424a817b13d1017e000877d05021dd401b802d00f603c43c184070ee602e412f81b10f1e1474548805f04721754040816b0bea05240a68535024e019414a820d0cc619ea02fc47d08de179c598805f0135020611c85d503260bcc22586810bea27fc33b89050aa22cc414a8a050bf501ee0bb821308b20a043c587750e9a1e0c203819280ab000412d8251123500b601b8001052e0aa43b982a70eee0a6400380550f1e285c07882ed005a1e0c2fa8407073e141429a8b1e80ab095c0e582590e1d0106141878c806f000414282830f2500b612b847d08de0964598870f0a9e081c4dd401989ae24f200bc0db15c1000600c8029000200b401b8081100201044c288a1085a005a01bc001005a228c00c881b005209fc4508081100203dc449899910360b4c2e4888900aa1c6c48285f90ab216741f98435119e00dc539889e80ab022c582859d137e000c2328547146900de431832d09b222241d6881b0d2a23644d8809104da029c01b889d0eb6003403d402d800200a400c802d0102200402a88a1085a018c00b4055803200044c2401781c6093c126801700ae1bea021c55d11b2241413c402d8002006440d82d3005200b402a81f51422227c021886309fa0204400809f0116028441982c3113a175408587e4805b000400c881b00520fcc02a8421086a233c44980811002027c419808b05861f94050889d10c622241d685d50b4200b416980a7113e08e42828543013a16da053c32d09f212d430b86390dc62b72050c51d03860e4c2e9807b0fb900b628b802d113d022e126808a813f093415c808b82aa1f72040c019000209dc40d407b8a3a23d202fc54d135501560008019103609fc45040218a26134a000c00100520064010805f0082015430288dc80ab038c03d80550116020404f85930b361dbc54488a6813f0b4c13f889914a221f442e872c81170b4c071807b076e0fcc21580810116160c2c9859b16b621a4453848914a21ccc35f89a507ba192419685131155022e2e483f305a607bc13f887f10aa2d6c191886909120a9452882eb0f621cd4396873308b6113c12582c10ce619f446f86bf10721fac00181570a7a10fc13783e306f6087c0c7832d0141020613f88ae80ab038c411882103d620644608055091210ac1e6844b05d501ee14b8b0504ce093c12681c10e310156411882103d6206440885c9160a092c03689d30e5a1cbc46f88ff00061cac29a84f30a1220740e184d08083038c20b83cf079a01041c1807b0286120422189b9049609341f483ed059a0bfc08187bf03120ce429884e700a901ee1e78267049e09340e0804705f9017e000805f11ba008430240718c0a24b202fc01900be288a01fc081144500860008029003201c4010842d12c207d4031803f154e038c46e8a9b079a00bc352402180e2000401480190116008404f807b05a6029c125827f041222643d88323107205dc16189eb0fd61cd43458370814f038c10483cf079a11b402080a9137209341f483ed008e0bf408b81c10f7e029c0f9833909ce07ea054c163092101060718125023e010402b80ff057901ee071882104962c04036880b02ee175405488191182122403d8770815302a43df84608153038c1e6844b0496202c2ea8b0102ee01b440884110ee2120c4dc814704ce0b0c0c987d6813f00640388a2280430a5c01080e304ce06ec12582090ea9008614b82110f360be415687d5034a11b423c80211079022e0388001076e00a400c83f3082e)))) (q (q (ReplayFast.packedGroup 6 0xfe408b80938baa025a00ec019050a092440285970b7202cc040833d081a140419c85bb0e1200740818937088d007600c85970a0210342dd87090b7209240598081003e106c08184468033014412480b30102007c1db801d03ce0e74018801910d210c428c8061105a2b0433380fd020206d400d8075809e15a40ad808d06d229ec1d483288037079c2754019876e007c0188019100e079c19e80751582041422380a307ee006a03ac33d076e007c0188019100e079c1f9841b088e028c00dc557114e01d4457801b019a022200dc33d0146155c45383b70d5a1b5400d80b9018e097c3d8880f030a1fac16380930c7902264828b0b0bf101d629f80be806310cc508401d80a209240598081003e0edc00e803110d2018400f8431076e00644558075020a03f4223833b01120eb406684b5143e213a055c061086222ac08280fd067603fc04440758ede2b0409181e30d7100c62198155165a0e742538945067600c4432886b01fe219a018c15508661484030898f0596255456581f7006208940ad4049913603fc44a401d849202cc19e8339015622ac03a88af0192007449b8447019a0fdc1db82490032201c05980810186229c19683f7075a007c08186990d5a05bc05883490782012405c80c710b604920b7c25d15720e3a061c16f0d5a1b54061416f896a0eb432e401d915e0074066c5d51495032627e88aa803b092400f80b30836111c19683ad07e60edc00c887f10aa201c02881ef0102040c34c86ad0daa030c45380cd01620d142ff834907820eec56980c906ea00e431483b3003902c6196887f0eda0c2418183b3016103361ca84ab071d02c62ae884f0e6a1ccc398867d0d7e1a7c4d884dd130e02c412884b0818712d41838757003501d61db824901560064455887f0eda2154403833d067202cc15580c3126e111c1fb807481870924055880705560edc00c88ab10fe1db442a80b3003e0fcc20d844700eb0cb41d685c90102007c24980748157014412480b3003e0edc2198155165a129c4a280ab101222a445680c3113502ae1db8249003e02cc0288155094e10cc0f780ab100a188444b853f07ee02fe4378b12815717241db8249003e02cc0288155094e020424980ff10061d944268877112a0aac1d683f7065a01d62ae84fd01de0ecc0558043108e151432886810dde1c6c24780f30ea20bcc2bc809902f9014612480b30102007c053805100ea02fc42987c0817f01d400f80a70502214c3fb4075803e029c2198163165a2b142ce80bf0f6e24943e6873b00061c8445883f70f9201d44c040bf867a007c053843302c62cb456285c90502143c4018a570a7e16dc2b080bf0ffe041412980cd023e267c25485c2819b0c1c3fc87f30e8a172405c80770f3603cc158871b0e4e1c8441289050d16012c1cd83a305e60fac0b6831c817f1fe43f9874514ae2d3451d4077819a0cca028c24900a204d440240518492029c00f80b308662cb4562859d0102014403b85c50a36244c3fb407780ee0a0407f87cc80ef03fc40140518492029c00f80b308661714279833d06722cb449b85c90b3a020400f849300a21cf43de87c3124a1f2405583ad07ee0cb42ae80ef109e0ecc3288043108e151439886810dde1c6c247869f01e61d4405f82f300ee05f2028c5c90b3a0a043a287f30ffe0eb41fb832d0aba03bc02881d3108e151429c871682cf172407980f50f5e1fa402f801682c710cc4ce415b88621ae408f8125020219320abc89910a621820aac433153504ee36f86dd0d16188c17983c102760eea026c0b901b601343d7414195f6152c0d181a0827b167409e413f8172036c02687b0827b119452280f282631674183853f14c629ba026c2b1009904a62ea8117909e0d844e2410b855a05cc085410d8a86280a085c23705e5040e196804281ff13d429f80ee81f31eb43f380f78376005a07ac2af162103ce2ce82b111d103be2e4878105da157a072c2f705f61372059c0b30f260a144d140b38102007c12487790b4a285c078878301661e543008b2d1552260454885c107e61e443c5878f09e60cb425a8307027e010c12f87d88167285c15580b30f22034e0f38517142210bc27640b381e21e0c27e87810a6a151c29f8777121e1e3a055c5c90b3a13f442787810e5a151429c88df003a114c2ef4081803e0b4c04080b30156246c3f78823050a169451e88210866077430085210a3a145c4c08811103a207c40c80c387ee0f8412f813e817f0cb42ae84fd076615e42bb84dd06ee0e8c25d89288167020417382e905a6007c055891b0fde0a1451e882108662a6c2e2881d0a2e06bc40f40af8e9607940f086b901661c12055c2d10102025e12880968153201459487d4812f025c3f840a7953a0f6a050c5290fa1027e15c82b481030924192405f80be06ec0d981c10da1017e3da81c7036e1b9a01bc24b0ef9007e01b80010f1a01541db801f006e200402f87cb00021e3412480ba80bf00dc00082890f1900de1db803700be000400f809f0f2a092456b405f876e020400f8037013e00042ce85c908ae029c582815b0bbe1e2c39280a10d9e1e0c203805f0eea18144ab839f15220bc4412878e814f0edc040801f013a027a050c41d1331027e0008438810300dc00f80010102027c1698991051a019204fc0a1081605e414688550eda) (q (ReplayFast.packedGroup 6 0x324218851900c201643d880f305621c9c3458017024a033c265852903c207da00bc16b0d720bcc0f288fa801300842e485d9076e09fc02d88a710fe1db442a825b0322057c00f853f0a0a180c01b85610112017c00487b1030a036c00b82670fd60a5c15b82391072209435a839709650026282853f060e03cc23282b10e4204c402589390982163c25c83c3018a02f4004860f156a088a02fc1910b920224183841b015a01343d8813f00bd02262828199037604c415787ea80bf21fc3b68855002e099c3f58297047228ea02cc18501b60492010c191116a007c01080c908621464030805903860c4c26981e506361ae4057812480b3008406483b700b2208440688130e92064400f881d117a017c047824b1602202c2ea829d013e01341fc894f01121c2438a85370a82241434585f90bf60b6c2b6871702e60bca04fc0610a3210c419a898b06ba255416583a901be293c0fd826703ca0b0c12340898baa0eb41fc894f0e121c2c33b890511aa257c2fc85fb0126156c246830d061e0bd4095829480bf208445e881d032200840648519076e016402f853f0e4200dc47f85590b760fe43d0804c80430edc02c8821101a204c3a4819109b2007c28680c10e121c2c33b890511be017c047824b1602202c2ea829d0bf6120c044881d0386144c01084d1070a15344f3846b052a049c22440898a1a030438489050baa17ec2fc82db053a1c4c350870b12be235438a868b0cee10341838089012615b42b582f3068a054c0b98766812713044b5858f02720a52044c8d5075a1964063848d0776031405e846312e5017e2e480f501e61f5c07b879c8047007c0408019000e00742198a11004500de2e485f90b6e1cb4176833e8047007c0038081003200742198b2d02c602fc04480510b92214c2e280b309e600dc13d8023033204c4157824f00bd008e0408019003e001c00e803704f61ef439e83070b9214fc2d080bf147a2c1400181310e42012c49c84c10b1e12e404987b5002e086c23283c3004602f400440938b9214fc2d080030e3624142fc85610e42012c3e187bd0e7a0c1c00f84930472088c0d5882502a60e8c1cd86d70682258c05e83ea806f0c1c2e4853f0b4202fc3a48813101a1ee411e81410b6e1f5c2b0803703322c140984037847a0c1c2e4853f0b4202fc5828017000604c410d87270e42066c0d384650d16012c49c82f309822ad42c7860f017a0f0a00ec3b70e6e1dfc3c2877b1236007413f87930a2e03c455485c50f0618041f9842f08321e541c9878b0b3a1724582878f14760c1c29f8505047202c400187770ee61c841608a00800f00640408093006e001c065809f007d032e40f827f1155031e1d6861681630eb41fb813c815b0fcc20d813d075a013204fc09f0192018405683130386147c0fd8225049a07b2056c0ad011e02c413f88a7064613d406340b18aba208440e88bd0496202c4ec87310d8202c40ed40c9902209fc434409f8aba13f406481c30196023c125809f04fe21543b6887f065e0c8c41c87b1052e0b0c2ea89d90fd61cd439882390d1619f4360857705e6042c21f82950a7615240b681fd0985032e27e859d0b9203bc42785470e5a1cbc46f88ff01e603043d880170fd5032627e80ad011e027c13f88a70646031e16187eb0472150c2af82b9044d027e1db882100b2092c2068129101501360658898800f00dc04980190102001c0268805012309dc40f404d810200640498037000e007c2198a9b003e10cc1db84a715ee03fc024cb2d15de2022003c01f0866001c0aa899310ce001c00f8433015a2cb44c9886a800f007c219809f00922a6c00388a5009a2cb4456404d860e214443d876907ee0eb42e4813d009a1ebc5828a3b04722b441608090815b1724063409f867a0ce400f843303de06fc5968007115a16742e481670e3624144e585fa800f007c21985c509e62a6c596825b0aba03242e485d5115202b4003809f0162150c58a86f08193157400f84330b8a13cc54d8b2d04b6213c39a872d0e621cbc33e895f0d3e1b0407280c71152220c05688230b4212d405886e109be0a5c0eb809f0a6e15040ea883b0c6610fc1d78194818f213c39688df0b3a03fc07980f501f101262198897165a2a6c44d859d009100de04980190102007c3bd891b0f2209fc3c98037165a2a6c3ca878f0b3a03fa01bc0f10f0613f41f984190f160cb406385d5006d031e42782870e6609b4061c6bf1361024e00c8081003a02fc0498190817f28f453c87b68127007c2198075012602cc59685c500a2146c2ce80ff011102ce48488108127007c2198075067a2cb42e2852300a213cc2ce85c901de151c427872d11be03cc10d80db03920b043eb827b0f69022640e827b0f9901d640f827b0f9d01463e9827b104500763af877a8033020400f83b7016609240288019050a1d1c00e81e701121fdc218851900c207e404980fd02020c5c03a8105003501d6030843100e9024e59e8873024502260f382850e8e024c044810504aa2cf412989170e05022619e81e7050a165c0518557100614240444093867a079c2cb801f0836028c2ab89fb011303043848093011102c611c8aa0803b092400c82850e8e01440598081003e00743fb843100c202c408281230302061c35c870703c6245c07540b1850a20142cb85b9088e) (ReplayFast.packedGroup 6 0x844e3877501961de41558021138e03043ba4021938e1dd43bc8025000e1e2448d8429082a028c212878d013229943c84009809609240108029111e208407185b30002109c0048923115d0026010804b0052223c12488210b66000421382d301c61dbc0158a890002109c071876f0fa20f342258b050b92229c028859b024a177c0b586b90e4e1a2c179822f0b361f442e48019044622ac3f581e503760022015c0290492057a014c021049200b4014802b00b600042d9861b12c21ee202dc42d01c62cbc3e98a9b00b500ae21685d9133210b40158a9b0e7e23ba015c02b085a038c02dc3cd00a2049425688ba80a3018402b8326805700ac071842d0f9e214c03388dc8057038c582842d017a0f341e7824d049e237401586ec80530084016842d049207bc02d8051005205a41888b3a80a307bc597805080b70084016842d0bb22664010802d0bb207bc124805b00c6030c03a4067879a0f3c193802b895a00aa031c0e3064a2c1411e827b0b9210b440e881f0b3614fc42985dd0e4e1a2c179816b166d00ae015812480b70084016842d04920c9402d827b0e9623ba02dc24904f608f42ed881c805b012c0108249102e0b4c2d98001086600b43e3837902aa284414b888b111a13d405e889105720b0c41c87e115ea0432016c27b102d0086124804b0f121e4c3bd82d300421dd40168a110f2203143ca824b0efa175402d878d00c61e2c078806e80b71804033805b125a1e3c3c180230f1503160168021160a03143ba40cb95361e3a057c1d1065a13f405b402d80421dd43bd82d307e6109420a84290f1a1e2c3c18489015e1e54016877302ee092c03c877c815f10943c684290f0610543c58b0514a202bc396877311be039c51b82c10eee1abc3c7851d0c92210a063c78d00c61e44084878a818b2a6c3c780c1817a28443c840bd8b3616bc00c40b181d2035c3874099882a10a43c5806f82121e0a025c037051a01bc0258037000e0e041418997157a194c403404b800e00942d785b30b4e01bc40387ef100a012c3db8aa901a61812037c0370492001c2d985a700cb024c410404b851200de00385a70b6616bc01280bd006e03040258065100d012e037804b018901be59780250b1202643f78805132e200442b810508421fdc1f7899d080e0e7c1958803016208d4225845901d61f543cd83ed01b201bc16381650295026611e8b2f049620e4124861b02d2206c42b84211022267404c881d028a08d43eb81c700d5026614e845902ee0cc41794037800e169c2d985af018200dc04c80c5804a201c3db88050fea265a04cc0650097092430d81690fea1ee201bc0c1017a001c2d385b30b5e00942c385850afa08f40258839018a202454e88050ff21d1431780c3100614fc283803704562c1c4bf871b0e4e1c842ad85610cee1a2c49c8295087e0bcc49f8151040a026451c40c58b0e16142be82491046186c0af81690186215c40e850f102214fc3d28036818724840b186048097009402540c1800e16cc01289a6817b001c2d382d1107216cc01282510fde2c0c410404b8496012a05bc5af050d02ce27a88f8816316841ad40af8b620a9200fc2bb003d010e2d7804280c71054031400b8016245a056c51312d102a62da8642814313fc0e9403b80161392008c0110075027e21085108137166c53740938512026a047c42b0f7d02262da897c8103167c589407788e6046a035c24908c101a62ae8b07047a0062033c6011521017e28e81c30f0d016e29081ce80b31de40188804809b0aac169804b84a21fba01ec1ef00320aac15887790f3610cc12b818500ee049402b82590e05006627a855d0a7e17240018a8d035e297c38d824104660e1c46c8905078e17e401e818d05a6006201fc65703b100de29f8a670bb9008e42789010bad008613d877a803f095c0a6814900de04cc381401d855e2c9a00cc9f903b1005e141807b100d001e003801704fa0a34410828306f9005e00382890506043c00f80170f6e03c43fb840f00321794300898115522a440cb8b0f106a0cb43a985d70226030c3744019802e001c14482830f6e09f404d801f01a6167400b80070506043c14487b701e21fdc13e809b161e13f4129825104aa2a1456d8781015214d429f81bd121a200a00bc09d000d00261a781f2800f007c0408019000e0074011803f032222d400f83b7004209fc0048323002e013418940178386144c268875b01be015c18f81fb03ca083c35c8125023a106c56180b68013008413f876d10aa06440af88b5003e0edc453805b0012023c19783230f620a5c15c82c310721fac2ea8037019210c428c8061009a07dc0fc819901420b2c1328069045e0cac0258121024a055c10b80ed002e0eb434086830a861a5432e865f041a0f9425b806b00ce1c5a026c061086207940f086b909960492025c6b9024a047c02e80fb011900de010827f0012023c0c88323057220e42ea82c30fd60a5c19787b1076e016c453876d10aa007c28282390a8616dc2ac803700960bcc0b581910646098c1a78124809717542db86810d0e19dc48286c1054617ec2bd812d02b20e8c1cd8962806f1414183833d0baa064413f8323052e22d41f9841b014601341d6813b069e098c27881d103ca1ae408e80ed05b219c433c88d501250026010827f032222d400f85c90012))) (q (ReplayFast.packedGroup 6 0x24013883905a20a0c0878030804f0a0c08780270063008c05d851d0b92034c1a58b33000e217c3fe8887111a02bc02f402785a609440258816804702742f0401d9136228c43586051552289a001c0090506000c0048ad70006092440440038006200c004824912d9000e00e800900060a7c15888390062008c125879b004e01c2011c10f0496008c56a402784ae1d1c212803c8047043c12580230872009a011c24b0f6e1ffc3fb85c901a620140268022807b11d449383cb102a035417e4003800600c400480bb04fa1ee2001c031003a00f40018902807b02f401f8070800700c400480bd007e00f4010859b0a7e18140018aa90e4a1f2c3e486cf02f21ce201fc03d01a6286a01ec249100900c61448008804f0924400402188261014449401d80120a0c015801d0b66012c57c401d8012001c3fe824913a9006e004804b05121f1a00cc04b1599002600c80090042006c01e80b48037008400d819900321e4c0048807003a22bc155803f0fa2018401288a7017a22ac45c85190cce2082012c51f12c9008600c87930012201c0128001003a109c018802108e6009a010c01d0062002400c8807115e05741558021009220e402d844b137e1c6c4828a1300b1016e0048019100e00740188793004a00042138027804e02d400c863c80b322ac50e80b48093006400480b50012016201fc00900322a52018c01b033200643c98009100e0094000801d084e229c21e81a90fa21fac0188473007e2c8441c82d1016a20e42ea88690ede012444c80231156079c56081010c7a015c29881f3011a08a4275403f8aaa29d200dc01b0032002405a403d80321e4c00e8009100e00940008473084e00f431e401b803600643c9801d0012201c0128001084e11cc1b1403d81c22212013c3210079006e0048019016a00643c9805b115e17240048807055605740128001003a109c01f80270036177c22588c2807f006445782e10012201c01f801b80321e4c010805b00c222bc2e48009100e0aac0ae802500020074213871b0e4e241433685f904c2156405c8121020a006c055405b8032002405a8019006200843c9801d0012201c0128001084e012405185571156009c45780591072016c36c844b14b6199415080b90799016e2e489ce80b30a4404b40318032002401880b480932524082833903ce2b02018c019115e00244038031007f29ac040403d81c20f4a018c0190f26008413488a7004e07bc43488af0b92002440382ab02ba0094000801d084e1db442a871b120a26a42fc84830ab200c41ea8251107200f400d88aa807b13e40344031939a111a016c55d09fa1372013c2d11072006416982511041008600c8009014d007e01982fc803b0064025888e80330024010802900322a6c00c802d0012008400e801f004a00040b18134803b0024010802d0032007c012800100b200245628009004200b400c801f004e02fc3de87c309b200940008a59123e0ce43e084f312921f24196806f0b3e157400e85c905560b445098043016e1cd438d867d01022a7c4df82950526151421d818f043e0652013c009004200b400c8281003f00f4000801f02c6201200fc03d0002016c3db85c909b200f400087f30e8a00a42ae823d04f613fc3f78a5906721fdc4a487ff065a028401884dd0b02163c25d801d0faa007c534854500c6286402187330d021bbc38d86bf05e615e44df816b0746112c38b88eb07ca03b4013803984a61c0a018c55d0b92236437286ef0e5e15dc2bc8a0d0a7215141d18716803300e40048021005a00c4012800100320164454403980320024010802d00620094000802900720124012800112c21ac44a28b2f10d6226c45685d70dca1cbc5098a4a80730024010802d00620064012800111ba180456240198012008401680310052019c00c8af712c2229401280010aba21dc42681ef0b3e172415582690d6225142e28865112a13cc19682e1109e010c05b87350e621c6c33e869f010226fc54f84dd0a8a12f41288839052a0a4c21d821f007e1a9a00cc009004200b4018806712c20064048802d0042258401280010a7e020439089390d3a1c6c482885110f61da40f7800900521ac44a285c510ce225c27982e10071006601281ef0b3e0aac00c4069896a009438d87210cee2364482865d12720a4c04482d5076a0c2c0c78a3280cf0024010802d006229b40048021005a019c01880690e761f3c040871b0e42241434e8939017e1ef439e87c3004a000404f8853123e1f243e084f300720b44037c2510f7500e62e482ab004a26a42fc8a3b091e12342b085710482022c03e83050c56026c0d68039068e0f641a64069850200c2033c009004200b426c80310b3e0aac0128a0b00d100c6401803d000200c402dc80900b3180446e403d8b66265c04f87ee8063166c01881ef00b216bc00c803d150900c601880be803f2a14158879b030a037423a801e8063247c52b805b149a027c3ff80310ff21fcc3a28a3b00c70b445ab405b835e00c61288a66805b00840168025000e0004018888b02aa016a018c025000e0004031803100b5018e012800700022cbc56c8891111a018c0f780bc80c70094003805b85021f1a016c0090057012c3fe4029884210cc4cb8000804300243bc8025000e1e244e38775004200a43ca899314222cb406387828053) (q (ReplayFast.packedGroup 6 0xea016c42b00590166142802080af0adc01b401b80361fba029c0e7006d013e02580030fa1012e2dc82730321011e06e80368087029c01b403b8a1202da01bc0030f6200dc097403981c601dc058403780061ec413f82490f390036029800c806b082c166403383760032018c2c1001900b607186a280570b0c006402984fe001a010c003100e0a343bc8003100e09fc523801f80021fba00ec50d003a1c344d7401d8a1a02da00dc0031171005603f81f280230c6407483ce801b001c006827f0fad003e07180b8801b001c14282490fa9002e01989b48003005c00080e101a200e2000c0010016027c00a80508003002c04f80151006018c1ea81210222049407e80a1000201a4006870300221f5400d8997000e00840078809013a0f32007c00703de01bc3fb80bd00e90036005809f02220494000806903c6028409080fd002a200c03183d5001a00740cc801f037a0f4c3ea801b04a2112c04e80a9015602b43f88809001e23742e780670a96201c2f187211272149c03e8080803b002c04f8111024a000403480a1002a200c03183d5015e1f5400d8815013a02a4056880900e6237401a8997100e0c6403787f6802b002c00a804b0ffa027c3134015802a03b402f800700c60f5408780370ffa016405187f7012e100c19680430e1227142c0858306b200b200ac007097e002c03183d5021e07bc0428071006e1ff405d840300861c244e28b67017e00e2005c02b0016016403183d501461a3404b400b80c6000c40383ff001604040768803005201a400a801d00f6024c4a7832b008d00560318003100e00541ff85ab006100a603188030006201c00a83ff0b56002c08080fd005200c62798b408053018c1ea802100c2015c05187f70e0602cc043402183c6018c1ea804f03ee07e40cc822f00a61f540188080803b200c0018807002a018c1ff85ab0056002c07e83d500e213dc2dd87090e22236436080210fee02240e8801d03161f52010c05d0856187c1ae870303be029200ec10101fa017429880110e05002e005825304ea078c014802b04a62bcc0bb80630016022c13a81d100ae038408e812107e610ac21687f7100e140400e86cb00c6232404585b50e8a1fcc010848912b61c1c08a81750aca158c0a780b480531e6c01d8af2803b16d437288ff003a160405b400b84e2002c1298af28017002c02b82cf00c60f544cb80290056201c070811d011a058401081f303f201a40e284f305c6005404887f080c703040038063082e012c124839880c7018c060810504e2002c0754063818204140458063002d030601f82490ffd02be1218350800b0924002409187e6027c2dd836113b9019600080af00d10166030805900ca01c404840bf813e027447540478e121a5402340bb8ffa1de43db87f700ca200a05cc0610856049205bc4110b75025620885090129024604280fd012102ce2018489016500262d58008816b24a405a803f0ff102d6003827f0492204a059c5af0231010e2d78042808f16c4023402d8b5e00b2033c5d900cd00060c38000815f060400040ad895a0002055c469000102a62388000814f11d400040a1830a000204fc42700010276239800080ab108c0004053848a090c034404986e6014c02483a6800300043c6800300a9000600188a10b4e0002037c6930011018e02c806f1291010e46c855d09f60cb44958042808b038c031401f808a007a042c0450109026e0228a888133011417e408d808a21ca034c0450119004e02280770e1e0d941b5836d00be0004009806880ef0a3400340138926109c03b801280870cb4280855d015203b443a804280bf169c003405b80b6017a04bc55700bd024e276805e81230c5c02f408b967a017a043c1e900bd0216056805e810313ac02f407f83ca017a03ec56700bd01ee0f3805e80f3144c02f40758a32017a038c4d9067501be26c8338808b001c2dc88b3010e02143a5806f05220b94022406f8e96021c042807f04a226b2034c04b0e01019e2cf8b67100d017e02f803f10090196215820280c7105c1e6405f800e092413f881e80b7018428c81f680b3018420b81051292094c1648120809b0c840e684d4802b16642ca880280270dbc00a800f00260bf41e540498d221aaa023c48907c5010601f87790082001a01fc285000d000e2dc8002807b140c04d40318b2a150c059402788be0252008c1df0021008e37c81208043061c000401d8b560cb428084e08037006c3cc87d480370ab4153879a80330a3413e8064802f012c00382850ffa09fc57c40098b2a142420185ba800f005c001c0030012043c07880228007000c004801b000601ec0044003800600240878283004e092421c88010c02194c5478019000e2a2a001c003002f005c004401b8506201a001c0090006006c43580311146008400e803d15ae01c441588911672001a01ec41302f2226c5308489106d007628e801d04a22cec0038477112100c600d8003009622442128a9b0043006c53b80088037000c01e8b2b007a006c0018009009200c441c8027004200fc2df8338807f011c0838a7c804300fc0108863004210044304049807a006c00483f3082a00c441c803f85121f043e587c902f2122403c403d803610940018a9b0012009c00482490bc100c6128802784fa024a00dc02700062cac00d40278006) (ReplayFast.packedGroup 5 0x17000e016401480e30002027c0094001800e00a4001804701c6012c13f800b04ce01ac00685ed0001000e0238003000a01bc4574005800e0a2c0048029000a011c27d82b10b5217640088249049609fc0648a870029001600485a9008e00642a38239003a012c13f800f00090066014824900622bb2002c005102100562088026801f002c0074009802e00fc0048249004100061e880008027026c0004011805a0002007c0250001003602680008017070c00040098036014400080790c92070c127806709a50006003800b005616540008009051a0ac40bb845f008227b439286cf00260034031804a801b016400b80010016002422f81770056165415889ed0e4a1b3c009827f0b92169c02e8811051a0104006801100d500060038285000200e40258269001d004e14d800a801f092400f40018b72057c00c80410002013c0188046801b10ac20b88608017005c02880010056002c02a802900c200242e4803f005e004c4b8871b008e038c019800f0492093c0888065004600345648014805f092c0234013856200dc541400b800200ac0148003013e004c004853f008e038c022895100760a5c0928111064e09ac032800d001612d403f40298072001a000c00700a200f401c8017067a00a400485d90002027c071802f0086092c01a826680030004003403d800e00e40238051005200242e480070b7200ac00b83b7013e038c01d8249024a010c1e7806505660c044b880490e4201fc49c803d0332016c0644001850a0002028c04b000d00a6003802900730a340204029808e005c07180390492093c1338029028d00e60048007002e17640238039049600d2024c5c9005625c439089390b36150c2ae84b509ea0d4c0d78a5f098206ac11d80488077038c02840398b4e00ac14b86af0e4223fc01d871b120a015c0298039105227ac031405380a6017a033c24d01310006000801a80bf003c21580690799011601988e4807309fc4084031806600c401c402b808e00ac00188a680570924015403980be099a015c27f1039004e4fd88a70a0a21a2004c00700b2005c003807104fe0a340208009011e01aa004c017000e012c009806700560ae414b85b90012112c04e8177049203240368411032500260038017051a01040718045079a027c124800704fe16e4064880b103220744fe800880270934127803915fe004a01bc053006d01c6003806f8492020a023c059000d010e04f8047006f010c1e64035826e00d2018c031006d01a60a1803680cf0b1401b405f81b600da02ec5950129009e2c98026803b164c00e403b8b2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h63 h89 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4027,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1032,Z2230,Z3302⟩,⟨⟨(R u71 Z320 71),Z4127,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 (R u28 Z1405 28) 32),Z2379,Z3614⟩,⟨Z525,Z1712,Z2655,Z3837⟩,⟨Z791,(R u101 Z1934 101),(R u57 Z2916 57),Z3947⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1145 7),Z2259,Z3335⟩,⟨⟨(R u71 Z362 71),Z4150,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1507,(R Z2460 u64 64),Z3658⟩,⟨(R Z596 u92 92),Z1758,Z2693,Z3876⟩,⟨Z875,Z2029,(R u57 Z2954 57),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4085,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u56 (R u32 Z1202 32) 56),Z2299,Z3427⟩,⟨Z453,Z1543,Z2562,Z3733⟩,⟨Z689,Z1829,(R u56 Z2765 56),Z3901⟩,⟨Z904,Z2141,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3987⟩⟩,⟨⟨⟨Z187,Z4106,Z187,Z187⟩,(R Z1313 u25 25),Z2346,Z3530⟩,⟨Z481,(R u63 Z1572 63),Z2618,Z3784⟩,⟨(R u71 Z739 71),(R u37 (R Z1888 u5 5) 37),(R u63 (R u56 Z2815 56) 63),Z3925⟩,⟨Z947,Z2194,(R Z3182 u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1060,Z2235,Z3318⟩,⟨⟨(R u71 Z330 71),Z4133,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u32 (R u28 Z1411 28) 32),(R u63 Z2388 63),Z3618⟩,⟨Z540,Z1727,Z2661,Z3858⟩,⟨(R Z808 u96 96),(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4053,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1165 71),Z2263,Z3352⟩,⟨⟨(R u71 Z369 71),Z4156,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u32 Z1512 32),Z2471,Z3670⟩,⟨Z602,Z1763,(R u37 Z2710 37),Z3880⟩,⟨Z882,Z2055,(R u57 Z3001 57),Z3972⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,(R u121 (R u89 Z1265 89) 121),(R (R Z2325 u105 105) u125 125),Z3454⟩,⟨Z460,(R Z1547 u96 96),Z2566,Z3759⟩,⟨Z701,Z1842,(R u56 Z2769 56),Z3905⟩,⟨Z908,Z2158,(R u63 (R u57 Z3106 57) 63),Z3991⟩⟩,⟨⟨⟨Z264,Z4111,Z264,Z264⟩,Z1341,Z2356,Z3568⟩,⟨Z486,(R u32 (R u28 Z1611 28) 32),(R (R Z2641 u113 113) u123 123),Z3791⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),(R (R Z2856 u120 120) u127 127),Z3929⟩,⟨Z958,(R (R Z2217 u105 105) u123 123),Z3199,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1123,Z2240,Z3322⟩,⟨⟨(R u7 Z337 7),Z4138,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1447,(R Z2432 u127 127),Z3635⟩,⟨Z548,Z1734,Z2675,Z3862⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z1997 71) 101),(R u57 (R Z2929 u25 25) 57),Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1184 32),Z2267,Z3384⟩,⟨(R u1 Z398 1),(R u32 Z1516 32),Z2482,Z3710⟩,⟨(R Z621 u5 5),Z1788,(R u101 Z2729 101),Z3884⟩,⟨Z891,(R u57 Z2074 57),(R u63 (R u57 Z3011 57) 63),Z3977⟩⟩,⟨⟨⟨Z160,Z4093,Z160,Z160⟩,(R u121 (R u89 Z1274 89) 121),Z2333,Z3470⟩,⟨Z470,(R u63 (R u32 Z1557 32) 63),(R (R Z2589 u113 113) u122 122),Z3763⟩,⟨(R u7 Z707 7),Z1853,Z2796,Z3912⟩,⟨Z917,(R (R Z2168 u105 105) u122 122),(R u63 (R u57 Z3116 57) 63),Z3996⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4116,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u89 Z1378 89),Z2366,Z3574⟩,⟨Z503,(R u32 (R u28 Z1623 28) 32),(R (R Z2646 u113 113) u123 123),Z3827⟩,⟨Z771,Z1905,(R u56 Z2869 56),Z3936⟩,⟨Z1008,(R (R Z2222 u105 105) u123 123),(R (R Z3206 u122 122) u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨Z35,Z4042,Z35,Z35⟩,(R u7 Z1132 7),Z2255,Z3327⟩,⟨⟨(R u7 Z343 7),Z4144,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u32 Z1501 32),Z2442,Z3652⟩,⟨Z581,Z1753,Z2683,Z3868⟩,⟨Z864,Z2022,(R u57 Z2950 57),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4062,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u56 (R u32 Z1197 32) 56),Z2271,Z3397⟩,⟨Z440,Z1533,(R u57 Z2497 57),Z3716⟩,⟨Z659,Z1814,(R u56 Z2755 56),Z3896⟩,⟨Z899,Z2126,Z3052,Z3982⟩⟩,⟨⟨⟨Z182,Z4099,Z182,Z182⟩,(R u121 (R u89 Z1280 89) 121),Z2342,Z3503⟩,⟨Z477,(R u63 Z1566 63),Z2594,Z3778⟩,⟨(R u7 Z720 7),Z1867,Z2806,Z3921⟩,⟨Z938,Z2175,Z3158,Z4001⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4121,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u28 Z1397 28),Z2372,Z3591⟩,⟨Z515,(R u37 (R u1 Z1677 1) 37),Z2650,Z3831⟩,⟨(R u32 Z777 32),(R u37 Z1911 37),(R (R u56 Z2884 56) u64 64),Z3942⟩,⟨(R Z1021 u92 92),Z2226,(R (R u63 Z3233 63) u64 64),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4028,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1041,Z2231,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R u71 Z321 71),Z4128,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 (R u28 Z1406 28) 32),Z2382,Z3615⟩,⟨Z526,Z1723,(R u56 Z2658 56),Z3839⟩,⟨Z795,(R u101 Z1936 101),(R u57 Z2917 57),Z3948⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4048,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1149 7),Z2260,Z3337⟩,⟨⟨(R u71 Z366 71),Z4151,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1508,(R Z2461 u64 64),Z3661⟩,⟨(R Z597 u92 92),Z1759,(R Z2696 u120 120),Z3877⟩,⟨Z877,(R u56 Z2030 56),(R u57 Z2955 57),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4086,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1209,(R u101 Z2304 101),Z3443⟩,⟨Z456,Z1544,Z2563,Z3743⟩,⟨Z694,Z1830,(R u56 Z2766 56),Z3902⟩,⟨Z905,Z2142,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3988⟩⟩,⟨⟨⟨Z189,Z4107,Z189,Z189⟩,(R u89 Z1320 89),Z2347,Z3531⟩,⟨Z482,Z1590,Z2619,Z3786⟩,⟨(R u71 Z740 71),(R u101 Z1889 101),(R u63 Z2817 63),Z3926⟩,⟨Z948,Z2195,Z3183,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2236,Z3319⟩,⟨⟨(R u71 Z332 71),Z4134,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u32 (R u28 Z1412 28) 32),(R u63 Z2392 63),Z3619⟩,⟨Z541,Z1728,Z2663,Z3859⟩,⟨Z811,(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4054,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),Z2264,Z3353⟩,⟨⟨(R u71 Z370 71),Z4159,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 Z1513 32),Z2473,Z3691⟩,⟨Z605,Z1765,(R u37 Z2712 37),Z3881⟩,⟨Z883,(R Z2061 u120 120),(R u57 Z3002 57),Z3973⟩⟩,⟨⟨⟨Z152,Z4090,Z152,Z152⟩,(R u121 (R u89 Z1268 89) 121),Z2329,Z3458⟩,⟨Z461,(R Z1548 u96 96),Z2567,Z3760⟩,⟨Z703,Z1843,Z2771,Z3906⟩,⟨Z909,(R (R Z2164 u105 105) u122 122),(R u57 Z3110 57),Z3992⟩⟩,⟨⟨⟨Z267,Z4112,Z267,Z267⟩,(R u28 Z1347 28),Z2358,Z3569⟩,⟨Z491,(R u32 (R u28 Z1612 28) 32),(R (R Z2642 u113 113) u123 123),Z3792⟩,⟨Z758,(R u101 Z1898 101),(R u56 Z2862 56),Z3930⟩,⟨Z964,(R Z2218 u105 105),Z3200,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1127,Z2241,Z3323⟩,⟨⟨(R u7 Z339 7),Z4140,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1469 u25 25),Z2435,Z3645⟩,⟨(R u28 Z549 28),Z1735,Z2677,Z3863⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),(R u57 Z2947 57),Z3957⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 (R u32 Z1191 32) 56),Z2268,Z3385⟩,⟨(R u65 Z415 65),Z1520,Z2486,Z3712⟩,⟨Z631,Z1791,(R u101 Z2742 101),Z3885⟩,⟨Z892,(R u57 Z2076 57),(R u63 (R u57 Z3012 57) 63),Z3978⟩⟩,⟨⟨⟨Z162,Z4094,Z162,Z162⟩,(R u121 (R u89 Z1276 89) 121),Z2335,Z3495⟩,⟨Z472,(R u63 (R u32 Z1560 32) 63),(R (R Z2591 u113 113) u122 122),Z3764⟩,⟨(R u7 Z713 7),Z1859,Z2797,Z3914⟩,⟨Z924,(R Z2169 u122 122),(R u63 (R u57 Z3117 57) 63),Z3997⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4117,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u89 Z1381 89),Z2367,Z3579⟩,⟨Z509,(R (R u32 Z1630 32) u64 64),Z2647,Z3828⟩,⟨(R u32 Z772 32),(R u37 Z1906 37),(R u56 Z2875 56),Z3939⟩,⟨(R Z1017 u92 92),Z2223,(R (R Z3207 u122 122) u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4043,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1135 7),Z2256,Z3328⟩,⟨⟨(R u7 Z344 7),Z4145,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u32 Z1502 32),(R Z2456 u64 64),Z3653⟩,⟨Z587,Z1754,Z2687,Z3873⟩,⟨Z868,(R u56 Z2023 56),(R u57 Z2951 57),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4063,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u56 Z1198 56),(R u37 Z2285 37),Z3417⟩,⟨Z444,Z1534,(R u57 Z2499 57),Z3719⟩,⟨Z665,Z1817,(R u56 Z2757 56),Z3898⟩,⟨Z901,Z2138,(R Z3073 u64 64),Z3983⟩⟩,⟨⟨⟨Z183,Z4100,Z183,Z183⟩,Z1288,Z2343,Z3519⟩,⟨Z478,(R u63 Z1568 63),Z2600,Z3780⟩,⟨(R u7 Z722 7),Z1868,(R u63 (R u56 Z2808 56) 63),Z3922⟩,⟨Z940,Z2179,(R Z3179 u64 64),Z4003⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4122,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u32 (R u28 Z1399 28) 32),Z2374,Z3594⟩,⟨Z520,(R u37 (R u1 Z1678 1) 37),(R u56 Z2652 56),Z3832⟩,⟨(R u32 Z778 32),(R u37 Z1913 37),(R (R u56 Z2885 56) u64 64),Z3943⟩,⟨(R Z1022 u92 92),Z2227,(R (R u63 Z3234 63) u64 64),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4029,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1046 u5 5),Z2232,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u71 Z327 71),Z4129,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u32 (R u28 Z1407 28) 32),Z2383,Z3616⟩,⟨Z529,Z1724,(R u56 Z2659 56),Z3840⟩,⟨Z797,(R u101 Z1937 101),(R u57 Z2919 57),Z3949⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4051,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1161 71),Z2261,Z3339⟩,⟨⟨(R u71 Z367 71),Z4153,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1510,Z2464,Z3663⟩,⟨(R Z598 u92 92),Z1760,Z2700,Z3878⟩,⟨Z879,(R u56 Z2031 56),(R u57 Z2956 57),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4087,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1220,(R u101 Z2311 101),Z3449⟩,⟨Z458,Z1545,Z2564,Z3756⟩,⟨Z699,Z1839,(R u56 Z2767 56),Z3903⟩,⟨Z906,Z2143,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3989⟩⟩,⟨⟨⟨Z247,Z4108,Z247,Z247⟩,Z1331,Z2348,Z3563⟩,⟨Z483,(R (R Z1603 u96 96) u127 127),Z2620,Z3787⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),(R u63 Z2824 63),Z3927⟩,⟨Z950,Z2196,(R Z3184 u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1102,Z2237,Z3320⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4135,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u32 (R u28 Z1413 28) 32),(R u63 Z2394 63),Z3620⟩,⟨Z545,Z1729,(R u56 Z2664 56),Z3860⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),Z3953⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),Z2265,Z3359⟩,⟨⟨Z387,Z4160,Z387,Z387⟩,(R u32 Z1514 32),Z2477,Z3707⟩,⟨Z609,Z1773,(R u37 Z2716 37),Z3882⟩,⟨Z884,(R u57 Z2067 57),(R u57 Z3003 57),Z3974⟩⟩,⟨⟨⟨Z153,Z4091,Z153,Z153⟩,(R u121 (R u89 Z1270 89) 121),Z2330,Z3465⟩,⟨Z467,(R Z1550 u96 96),Z2583,Z3761⟩,⟨Z704,Z1844,Z2784,Z3907⟩,⟨Z910,(R (R Z2166 u105 105) u122 122),(R u57 Z3111 57),Z3993⟩⟩,⟨⟨⟨Z284,Z4114,Z284,Z284⟩,(R u28 Z1349 28),Z2361,Z3570⟩,⟨Z493,(R u32 (R u28 Z1617 28) 32),(R (R Z2644 u113 113) u123 123),Z3823⟩,⟨(R u32 Z761 32),(R u101 Z1899 101),(R u56 Z2863 56),Z3933⟩,⟨Z969,(R (R Z2219 u105 105) u123 123),Z3204,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4040,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1128,Z2252,Z3324⟩,⟨⟨(R u7 Z340 7),Z4141,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1470 u25 25),Z2439,Z3647⟩,⟨(R u28 Z560 28),Z1749,Z2681,Z3864⟩,⟨(R u89 (R u65 Z845 65) 89),(R u101 (R u71 Z2000 71) 101),(R u57 Z2948 57),Z3958⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,(R u56 Z1195 56),Z2269,Z3386⟩,⟨(R u89 (R u65 Z421 65) 89),Z1531,(R u57 Z2490 57),Z3713⟩,⟨Z635,Z1799,Z2753,Z3886⟩,⟨Z894,(R u57 Z2080 57),(R u57 Z3013 57),Z3980⟩⟩,⟨⟨⟨Z179,Z4097,Z179,Z179⟩,(R u121 (R u89 Z1277 89) 121),Z2340,Z3500⟩,⟨Z473,(R u63 (R u32 Z1562 32) 63),(R (R Z2592 u113 113) u122 122),Z3775⟩,⟨(R u7 Z714 7),Z1865,Z2799,Z3916⟩,⟨Z932,Z2170,(R u63 (R u57 Z3118 57) 63),Z3999⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4119,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1392 u92 92) u123 123),Z2368,Z3581⟩,⟨Z512,(R u37 (R u1 Z1666 1) 37),(R u56 Z2648 56),Z3829⟩,⟨Z773,(R u37 Z1907 37),(R (R u56 Z2880 56) u64 64),Z3940⟩,⟨(R Z1018 u92 92),Z2224,(R (R Z3209 u122 122) u125 125),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1139 7),Z2257,Z3331⟩,⟨⟨Z360,Z4147,Z360,Z360⟩,(R u32 Z1503 32),(R Z2458 u64 64),Z3654⟩,⟨(R Z593 u92 92),Z1755,Z2688,Z3874⟩,⟨Z871,(R u56 Z2025 56),(R u57 Z2952 57),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u56 (R u32 Z1200 32) 56),(R u37 Z2291 37),Z3422⟩,⟨Z447,Z1535,(R u57 Z2503 57),Z3721⟩,⟨Z673,Z1818,Z2762,Z3899⟩,⟨Z902,Z2139,Z3095,Z3985⟩⟩,⟨⟨⟨Z184,Z4104,Z184,Z184⟩,(R u28 Z1300 28),Z2344,Z3525⟩,⟨Z479,(R u63 Z1569 63),Z2615,Z3782⟩,⟨Z728,Z1869,(R u63 (R u56 Z2811 56) 63),Z3923⟩,⟨Z944,Z2191,(R Z3180 u64 64),Z4004⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4123,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u32 (R u28 Z1400 28) 32),Z2375,Z3596⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),(R u56 Z2653 56),Z3833⟩,⟨Z780,(R u37 Z1915 37),(R u57 Z2914 57),Z3944⟩,⟨Z1025,Z2228,(R (R u63 Z3235 63) u64 64),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4031,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1058,Z2234,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u71 Z328 71),Z4132,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u28 Z1408 28),(R u63 Z2385 63),Z3617⟩,⟨Z538,Z1726,(R u56 Z2660 56),Z3854⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57),Z3950⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1163 71),Z2262,Z3341⟩,⟨⟨(R u71 Z368 71),Z4155,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u32 Z1511 32),Z2470,Z3665⟩,⟨Z599,Z1761,(R u37 Z2703 37),Z3879⟩,⟨Z880,Z2033,(R u63 (R u57 Z3000 57) 63),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4088,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1232 u96 96) u120 120),(R u101 Z2317 101),Z3452⟩,⟨Z459,Z1546,Z2565,Z3758⟩,⟨Z700,Z1841,(R u56 Z2768 56),Z3904⟩,⟨Z907,Z2154,(R (R Z3104 u92 92) u122 122),Z3990⟩⟩,⟨⟨⟨Z261,Z4109,Z261,Z261⟩,(R (R Z1340 u92 92) u122 122),Z2354,Z3566⟩,⟨Z485,(R u32 (R u28 Z1607 28) 32),Z2630,Z3789⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z2845,Z3928⟩,⟨Z952,Z2205,Z3198,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1117,Z2238,Z3321⟩,⟨⟨Z334,Z4137,Z334,Z334⟩,(R u28 Z1418 28),(R u63 Z2401 63),Z3632⟩,⟨Z546,Z1732,(R u56 Z2666 56),Z3861⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57),Z3954⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,Z2266,Z3382⟩,⟨⟨(R u1 Z392 1),Z4165,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 Z1515 32),Z2481,Z3708⟩,⟨(R Z620 u5 5),Z1787,(R u37 Z2719 37),Z3883⟩,⟨Z885,(R u57 Z2070 57),(R u63 (R u57 Z3010 57) 63),Z3975⟩⟩,⟨⟨⟨Z154,Z4092,Z154,Z154⟩,(R u121 (R u89 Z1271 89) 121),Z2332,Z3469⟩,⟨Z469,Z1553,(R (R Z2588 u113 113) u122 122),Z3762⟩,⟨Z705,Z1848,Z2788,Z3908⟩,⟨Z915,(R (R Z2167 u105 105) u122 122),(R u57 Z3112 57),Z3994⟩⟩,⟨⟨⟨Z290,Z4115,Z290,Z290⟩,(R Z1367 u25 25),Z2365,Z3572⟩,⟨Z500,(R u32 (R u28 Z1618 28) 32),(R Z2645 u123 123),Z3826⟩,⟨(R u32 Z768 32),(R u101 (R Z1904 u69 69) 101),(R u56 Z2865 56),Z3934⟩,⟨Z970,(R (R Z2220 u105 105) u123 123),(R (R Z3205 u122 122) u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4041,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,Z2253,Z3325⟩,⟨⟨(R u7 Z341 7),Z4142,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1500,Z2440,Z3651⟩,⟨Z577,Z1752,Z2682,Z3866⟩,⟨(R u89 (R u65 Z851 65) 89),Z2011,(R u57 Z2949 57),Z3960⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,(R u32 Z1196 32),Z2270,Z3390⟩,⟨(R u89 (R u65 Z427 65) 89),Z1532,(R u57 Z2493 57),Z3715⟩,⟨Z652,Z1813,(R u56 Z2754 56),Z3895⟩,⟨Z895,Z2117,(R u57 Z3014 57),Z3981⟩⟩,⟨⟨⟨Z181,Z4098,Z181,Z181⟩,(R u121 (R u89 Z1279 89) 121),Z2341,Z3501⟩,⟨Z476,(R u63 (R u32 Z1563 32) 63),(R Z2593 u122 122),Z3776⟩,⟨(R u7 Z716 7),Z1866,(R Z2803 u120 120),Z3920⟩,⟨Z935,Z2172,(R u57 Z3124 57),Z4000⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4120,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u32 (R u28 Z1395 28) 32),Z2371,Z3589⟩,⟨Z514,(R u37 (R u1 Z1672 1) 37),Z2649,Z3830⟩,⟨(R u32 Z774 32),(R u37 Z1908 37),(R (R u56 Z2881 56) u64 64),Z3941⟩,⟨(R Z1020 u92 92),Z2225,(R (R u63 Z3232 63) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1141 7),Z2258,Z3333⟩,⟨⟨(R u71 Z361 71),Z4148,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u32 Z1504 32),(R Z2459 u64 64),Z3656⟩,⟨(R Z595 u92 92),Z1757,Z2689,Z3875⟩,⟨Z873,(R u56 Z2028 56),(R u57 Z2953 57),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u56 Z1201 56),(R u37 Z2294 37),Z3424⟩,⟨Z450,Z1536,Z2541,Z3722⟩,⟨Z678,Z1819,(R u56 Z2764 56),Z3900⟩,⟨Z903,Z2140,(R (R Z3099 u122 122) u123 123),Z3986⟩⟩,⟨⟨⟨Z185,Z4105,Z185,Z185⟩,(R u28 Z1302 28),Z2345,Z3528⟩,⟨Z480,(R u63 Z1571 63),Z2616,Z3783⟩,⟨(R u71 Z736 71),Z1870,(R u56 Z2813 56),Z3924⟩,⟨Z945,Z2193,(R Z3181 u64 64),Z4005⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4126,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u32 (R u28 Z1401 28) 32),Z2376,Z3613⟩,⟨Z523,(R u101 (R u65 Z1698 65) 101),(R u56 Z2654 56),Z3835⟩,⟨Z785,(R u101 Z1932 101),(R u57 Z2915 57),Z3946⟩,⟨Z1028,Z2229,(R (R u63 Z3236 63) u64 64),Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
