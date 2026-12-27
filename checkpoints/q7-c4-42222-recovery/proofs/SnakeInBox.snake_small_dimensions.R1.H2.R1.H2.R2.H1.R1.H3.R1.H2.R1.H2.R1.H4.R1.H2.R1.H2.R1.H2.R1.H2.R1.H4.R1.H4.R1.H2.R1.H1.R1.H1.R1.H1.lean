import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2354810 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 55531042086981) (lf 15638241481)) (node (node (lf 3288473609) (lf 3441021) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 62128917192721) (lf 16175194287)) (node (node (lf 10268893331) (lf 1867876) (lf 10268893331) (lf 10268893331)) (lf 106114751766697) (lf 123709622395033) (lf 140754267390142)) (node (lf 10671579287) (lf 1126004372998078634) (lf 106390194929471084095537184) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3195229) (lf 10000375941) (lf 10000375941)) (lf 125906229502117) (lf 1630279) (lf 16040943787)) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (lf 792728653582860428) (lf 1745107) (lf 9445818464107210014928)) (node (node (lf 119309428072601) (lf 123158724870216) (lf 119309428072601) (lf 119309428072601)) (lf 12550824083) (lf 53332555817045) (lf 17249050849)) (node (lf 35736342700049) (lf 35738221912093) (lf 9445746396616225063072) (lf 3211559))) (node (node (node (lf 92918464454789) (lf 3457381) (lf 92918464454789) (lf 92918464454789)) (lf 57727112224777) (lf 8560262142083443769540) (lf 68726792233005)) (node (node (lf 15944596496389) (lf 1376296) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 990910679573217476) (lf 1693423835615526968)) (node (lf 837756402579759250) (lf 101167217918116) (lf 123709890977949) (lf 3318163)) (node (lf 123708011454621) (lf 12953575599) (lf 130307497681093) (lf 3391797))) (node (node (node (lf 95117487743109) (lf 3457393) (lf 95117487743109) (lf 95117487743109)) (lf 32438747504683) (lf 7315628109) (lf 130307497500845)) (node (node (lf 99516339658901) (lf 131952938975276) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 5973385289) (lf 14020102025498287898684)) (node (lf 990879889489084564) (lf 106115288703145) (lf 9298167940976811344028) (lf 3162383)) (node (lf 12013854883) (lf 96718788228420168508112928) (lf 127558517047462) (lf 3473729)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 99517145063587) (lf 11953940565911115702276) (lf 15638012073)) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (lf 59926672416805) (lf 123709085556937) (lf 1974385)) (node (node (lf 18143619751945) (lf 116560715481146) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607917) (lf 6241869851) (lf 2105473)) (node (lf 14966579351) (lf 35738222026805) (lf 123710025212113) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 48933703852101) (lf 68727060930667)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (lf 1062946280693858444) (lf 1728659) (lf 9445818464106941382832)) (node (node (lf 7969822190145161576584) (lf 123159530176596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638464533) (lf 68725718605853) (lf 17248821441)) (node (lf 87046200935750735069642768) (lf 68723570810925) (lf 1925347) (lf 3408169))) (node (node (node (lf 92919001391241) (lf 3309929) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678582280) (lf 876621) (lf 132507057873069)) (node (node (lf 46730922074117) (lf 123156577386536) (lf 46730922074117) (lf 46730922074117)) (lf 16040452267) (lf 990910679573102740) (lf 16980598971)) (node (lf 33537319477269) (lf 101167217803412) (lf 123709890928845) (lf 3449251)) (node (lf 123708011454609) (lf 864796144299262110) (lf 1062977070778040484) (lf 3522869))) (node (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 117110136316053) (lf 105565196386356) (lf 117110136316053) (lf 117110136316053)) (lf 35737416572945) (lf 53332287234073) (lf 140754468946140)) (node (lf 1302559) (lf 105565532881064) (lf 53332690034719) (lf 3293455)) (node (lf 8338730055520019054755) (lf 141300197695665) (lf 7584161893) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (lf 125906229436579) (lf 117111478853765) (lf 132506789159081)) (node (node (lf 14026940557) (lf 98966247473176) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307651596) (lf 132505178579089) (lf 62129454063665)) (node (node (lf 84628054252200188107210772) (lf 138550948364346) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030800529) (lf 14832853203) (lf 70926889525345)) (node (lf 35736342749209) (lf 33539064504365) (lf 141302345474257) (lf 3178785))) (node (node (node (lf 22541666164741) (lf 3342687) (lf 22541666164741) (lf 22541666164741)) (lf 11342766243) (lf 99135754527527676485877828) (lf 68726792478765)) (node (node (lf 12013756563) (lf 109961632350236) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 1531274456747122756) (lf 2056371)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674337476628) (lf 68725987057741) (lf 1157563658807279808)) (node (lf 106113677910169) (lf 1564735) (lf 59930430971973) (lf 3244331))) (node (node (node (lf 756688309946753156) (lf 3244397) (lf 756688309946753156) (lf 756688309946753156)) (lf 128105521225897) (lf 1925325) (lf 139104396091621)) (node (node (lf 83418980840614172431630340) (lf 98967589650476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 8781505959783715651750) (lf 122060287918230) (lf 16846250171)) (node (lf 85837127663781805736230924) (lf 4362543157) (lf 123709890863261) (lf 3178761)) (node (lf 1335331) (lf 35738356260897) (lf 1062977070777794724) (lf 3326269))) (node (node (node (lf 385055) (lf 3473785) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 13758931085) (lf 62129856929839)) (node (node (lf 117110136283269) (lf 125356405981236) (lf 117110136283269) (lf 117110136283269)) (lf 91882494582086001678942224) (lf 14564368585) (lf 17248936159)) (node (lf 2080595991) (lf 1531963) (lf 1843423) (lf 3277077)) (node (lf 55528088969251) (lf 1153027620231119008) (lf 7047258153) (lf 3211591)))) (node (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 125907840311429) (lf 7449960491)) (node (node (lf 11879587985) (lf 109961363914776) (lf 11879587985) (lf 11879587985)) (lf 130304007577771) (lf 132506252353681) (lf 111225898279995991730552880)) (node (node (lf 88520954929301) (lf 125357211287616) (lf 88520954929301) (lf 88520954929301)) (lf 12550840499) (lf 14698569883) (lf 8657969217)) (node (lf 53328528777241) (lf 68723570860061) (lf 8302034753247350751392) (lf 3359011))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663433) (lf 119310502125765) (lf 68727060930605)) (node (node (lf 46730922074131) (lf 131951865233436) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 12544200349672429617172) (lf 137454121795762)) (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 101716973740197) (lf 105181121531399715726917660) (lf 3227907)) (node (lf 106113677893785) (lf 1432179320012783646) (lf 1603340847951945764) (lf 3178801))) (node (node (node (lf 24740957921293) (lf 3309935) (lf 24740957921293) (lf 24740957921293)) (lf 8560118005452542083208) (lf 5436448837) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 109962706092076) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 1777753) (lf 1711438235534458972)) (node (lf 88521223348365) (lf 35737953443865) (lf 139103053717661) (lf 3178765)) (node (lf 11208532131) (lf 96716463925156082222497824) (lf 16040878279) (lf 3326271))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 8707854109071898083468) (lf 16175194347)) (node (node (lf 17044108140563) (lf 1572928) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849709) (lf 14564270233) (lf 16846151871)) (node (lf 6375858207) (lf 1414164371881811994) (lf 1843297) (lf 3326231)) (node (lf 55528357437477) (lf 1613893) (lf 62129453998121) (lf 3424585))))) (node (node (node (node (node (lf 141839281831940) (lf 3244363) (lf 141839281831940) (lf 141839281831940)) (lf 55528894275589) (lf 55531042021381) (lf 15638241449)) (node (node (lf 5435957257) (lf 3473789) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 12396644407632368042000) (lf 1958123)) (node (node (lf 10671562903) (lf 1966192) (lf 10671562903) (lf 10671562903)) (lf 97318390276241) (lf 1008925627771322520) (lf 1153058959534047422)) (node (lf 12819095707) (lf 1126004372998078618) (lf 106390194929471084095471648) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3244381) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 2670663) (lf 9224444023324234498218)) (node (node (lf 1812127763) (lf 138548666662936) (lf 1812127763) (lf 1812127763)) (lf 1062946280693907620) (lf 14698586323) (lf 9445818464107210014896)) (node (node (lf 6789122479188201341064) (lf 125357748158536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 837768498751226002) (lf 68725987057755) (lf 17249050817)) (node (lf 53328528744465) (lf 68723839311917) (lf 1876195) (lf 3227943))) (node (node (node (lf 92919001325701) (lf 3506533) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128457) (lf 8560262138234951729288) (lf 110016824868412175078228012)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 990910679573217428) (lf 2072827)) (node (lf 981871590655615122) (lf 101167217918100) (lf 139103053766869) (lf 3326211)) (node (lf 106113677861009) (lf 12953575583) (lf 130307766132933) (lf 3424565))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 7315496973) (lf 139104127393965)) (node (node (lf 117108525703317) (lf 138550008840236) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 48933972287513) (lf 141304224653533)) (node (lf 990879889489084556) (lf 106115288703129) (lf 9298167940976811278492) (lf 3211535)) (node (lf 15235080355) (lf 106115691389105) (lf 130857454583974) (lf 3506497)))) (node (node (node (node (lf 10872832132) (lf 3178833) (lf 10872832132) (lf 10872832132)) (lf 125905424130211) (lf 117111747322053) (lf 132506789388489)) (node (node (lf 82209907429036952849055752) (lf 85772107743256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 90671650296583557193433100) (lf 132505178579145) (lf 62129722695761)) (node (node (lf 48930482233365) (lf 123157785346106) (lf 48930482233365) (lf 48930482233365)) (lf 132503030833297) (lf 6376087579) (lf 8658067569)) (node (lf 14966841503) (lf 35738222026797) (lf 123710025212065) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3244383) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 57729796874309) (lf 62129722712109)) (node (node (lf 12013707411) (lf 1277980) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 14698569875) (lf 9445818463007429755056)) (node (node (lf 7969822190145161560200) (lf 125358553464916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 53332555767885) (lf 141304224686305)) (node (lf 87046201075363972919820304) (lf 68723570810909) (lf 1859747) (lf 3424553))) (node (node (node (lf 110511187435657) (lf 3359083) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678565896) (lf 876635) (lf 139104127639781)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 14967054535) (lf 2056427)) (node (lf 51131384569877) (lf 1515577) (lf 139103322218709) (lf 3482023)) (node (lf 7084274890716363292816) (lf 1581121) (lf 8707908163813707907236) (lf 3359035))) (node (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318601250) (lf 14027432077) (lf 9298226494919463764140)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (lf 62126769446953) (lf 6510288921) (lf 139105000063196)) (node (lf 2214846491) (lf 105565532881048) (lf 192420910940190) (lf 3326223)) (node (lf 1351717) (lf 141300197695649) (lf 62129454227529) (lf 3195205)))) (node (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (lf 99517413531813) (lf 125907571875973) (lf 1080992018976014504)) (node (node (lf 10805715081) (lf 1245208) (lf 10805715081) (lf 10805715081)) (lf 90673421238057828838834188) (lf 132506252353737) (lf 111225898279995991999184976)) (node (node (lf 84628054252196339615170568) (lf 109964048269376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 132504104607889) (lf 16846135515) (lf 70926889525313)) (node (lf 53328528793625) (lf 33539064504349) (lf 141302345474209) (lf 3211553))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (lf 11745435815) (lf 99135754527523827993837576) (lf 68727060930661)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243499) (lf 12544200349672429617172) (lf 1859795)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 1387139475112755220) (lf 68725987057693) (lf 3162371)) (node (lf 123705863954585) (lf 35738356244527) (lf 57731139018789) (lf 3309867))) (node (node (node (lf 900803498022609028) (lf 3162479) (lf 900803498022609028) (lf 900803498022609028)) (lf 6789194545579406164104) (lf 1925339) (lf 132507057823949)) (node (node (lf 86321931657363) (lf 1409068) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 118761350283414) (lf 16846119099)) (node (lf 121506840682651) (lf 31339638497305) (lf 139103322218653) (lf 3211529)) (node (lf 2617548835) (lf 70922862583869) (lf 15638225095) (lf 3244351))) (node (node (node (lf 148437157003280) (lf 3506553) (lf 148437157003280) (lf 148437157003280)) (lf 102815948431523) (lf 15906611405) (lf 201218144985134)) (node (node (lf 7822122132367603810436) (lf 131953475846196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494649641645491191824) (lf 14564368537) (lf 17248936127)) (node (lf 4228112411) (lf 34638710399003) (lf 15101321375) (lf 3211543)) (node (lf 55528894275619) (lf 1153027620231053472) (lf 57731139051561) (lf 3227975)))) (node (node (node (node (lf 10000343173) (lf 3440987) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 125908377182341) (lf 1630363545496281130)) (node (node (lf 14027071633) (lf 116558433779736) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 1080987069898653896) (lf 111225898279994892218925104)) (node (node (lf 84122774184073) (lf 131954281152576) (lf 84122774184073) (lf 84122774184073)) (lf 12148170915) (lf 16846119067) (lf 8657838145)) (node (lf 35736342732817) (lf 35738221977645) (lf 9445746397716005191840) (lf 3424547))) (node (node (node (lf 9740061028098951421956) (lf 3539297) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 57727112241161) (lf 128107668906183) (lf 68726792429645)) (node (node (lf 29139004465171) (lf 138548935098396) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 121510330785941) (lf 1056873)) (node (node (lf 120409073885339) (lf 138554572243056) (lf 120409073885339) (lf 120409073885339)) (lf 101716973740181) (lf 105181121517887267174711324) (lf 3252619)) (node (lf 123705863938201) (lf 106115691405487) (lf 13134568226422339960868) (lf 3211569))) (node (node (node (lf 9887797112474236461060) (lf 3342703) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034123400) (lf 6241755205) (lf 132507057627309)) (node (node (lf 117108525670547) (lf 116559775957036) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 53332287332425) (lf 1711438235534458940)) (node (lf 121506840682637) (lf 4362543145) (lf 139103053652125) (lf 3195149)) (node (lf 11476967587) (lf 96718788228421268288241712) (lf 15235342503) (lf 3350935))) (node (node (node (lf 11678236816) (lf 3375485) (lf 11678236816) (lf 11678236816)) (lf 129205167055019) (lf 1712209) (lf 132507192090799)) (node (node (lf 152834129723415) (lf 1638472) (lf 152834129723415) (lf 152834129723415)) (lf 106114751783081) (lf 123709622493385) (lf 16040845503)) (node (lf 10805829787) (lf 1414163272302936090) (lf 53332555800657) (lf 3375385)) (node (lf 29139809902597) (lf 55531042054213) (lf 7047028777) (lf 3457353))))) (node (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 88255274414894044026257412) (lf 11953868503918762827780) (lf 16175145161)) (node (node (lf 3288604689) (lf 3506557) (lf 3288604689) (lf 3288604689)) (lf 26941055131661) (lf 12396716465226405969936) (lf 16040943791)) (node (node (lf 86871620378770) (lf 2064508) (lf 86871620378770) (lf 86871620378770)) (lf 132503030833321) (lf 1794139) (lf 140753462083774)) (node (lf 14966579355) (lf 1126004372998013082) (lf 106390194929471083827036192) (lf 3195163))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 1646791) (lf 1941613)) (node (node (lf 1234000593027235859) (lf 92369446043676) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1062946280693907596) (lf 14295916691) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576596) (lf 131954818023496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 53332555816989) (lf 17248952545)) (node (lf 53330676293657) (lf 68723839311901) (lf 15772459235) (lf 3309863))) (node (node (node (lf 110511187370117) (lf 3539301) (lf 110511187370117) (lf 110511187370117)) (lf 89464347826477860678582308) (lf 8560262142083443769480) (lf 132507057873125)) (node (node (lf 46731190542357) (lf 109962437656616) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 972894631594852500) (lf 16980599019)) (node (lf 981886983952621714) (lf 828761849185206420) (lf 121510733455517) (lf 3350935)) (node (lf 123705863905425) (lf 12819325103) (lf 128108474179749) (lf 3473717))) (node (node (node (lf 112710479126669) (lf 3506545) (lf 112710479126669) (lf 112710479126669)) (lf 58827831877675) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 99516071190661) (lf 1474612) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605713) (lf 5973385241) (lf 1153060609606910172)) (node (lf 990878240020267148) (lf 101716973658265) (lf 9298167940976408625308) (lf 3244303)) (node (lf 12013887651) (lf 141300197744825) (lf 130857051930790) (lf 3522881)))) (node (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (lf 99517413499043) (lf 125907840344261) (lf 132506789388457)) (node (node (lf 10805715085) (lf 92369177608216) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307651620) (lf 132506252353741) (lf 62129722695729)) (node (node (lf 48930482233353) (lf 125356808634426) (lf 48930482233353) (lf 48930482233353)) (lf 106114751733905) (lf 1558297154291458074) (lf 8658067553)) (node (lf 1318945) (lf 35738222026781) (lf 123710025113761) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 161631296618535) (lf 48933166948361) (lf 68726792478821)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 1744981) (lf 2056419)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 68725987057749) (lf 141304224686273)) (node (lf 106113677910173) (lf 68723570745373) (lf 15772442787) (lf 3457321))) (node (node (node (lf 110512261177481) (lf 3457387) (lf 110512261177481) (lf 110512261177481)) (lf 128105521160359) (lf 181426532859980) (lf 130307900350637)) (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 14564253847) (lf 2056411)) (node (lf 85837127663781805736280084) (lf 35737953542185) (lf 123709890928797) (lf 3514795)) (node (lf 8265006124671624773776) (lf 35738356260921) (lf 1044961022799544484) (lf 3440955))) (node (node (node (lf 253969) (lf 3424633) (lf 253969) (lf 253969)) (lf 96218878664867) (lf 14832738501) (lf 9298240007367613317292)) (node (node (lf 117108525670533) (lf 116560312827956) (lf 117108525670533) (lf 117108525670533)) (lf 62125695639569) (lf 5973286937) (lf 140754468831452)) (node (lf 2214846487) (lf 101716906541208) (lf 15101321435) (lf 3490065)) (node (lf 24741763391523) (lf 869299194036617376) (lf 62129454227497) (lf 3227973)))) (node (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 125908377247941) (lf 1925227)) (node (node (lf 11879456905) (lf 102264782405656) (lf 11879456905) (lf 11879456905)) (lf 90673421238059478307602444) (lf 123709085524113) (lf 111225898279995991999184944)) (node (node (lf 84628054252200188107210760) (lf 116561118134336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8855234388183685070992) (lf 14832853147) (lf 70926889394241)) (node (lf 53330676293663) (lf 68723570860085) (lf 123709622460577) (lf 3277089))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 40133852274697) (lf 40133852274697)) (lf 95668787273890) (lf 99135754527527676485877768) (lf 62129722662957)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 1531274456747122708) (lf 1859763)) (node (node (lf 120407194837147) (lf 138553498501216) (lf 120407194837147) (lf 120407194837147)) (lf 1387141674136010772) (lf 68725718556749) (lf 3187075)) (node (lf 123708011454623) (lf 35738356244511) (lf 59930162274341) (lf 3391789))) (node (node (node (lf 900812294115631236) (lf 3211631) (lf 900812294115631236) (lf 900812294115631236)) (lf 8560118009301034123428) (lf 15705260236) (lf 132507057823917)) (node (node (lf 99516071190675) (lf 102266124582956) (lf 99516071190675) (lf 99516071190675)) (lf 26941189365801) (lf 122060287819926) (lf 2072701)) (node (lf 121506572230805) (lf 3825639465) (lf 139103053717709) (lf 3227913)) (node (lf 2886000675) (lf 35738356228129) (lf 15638225063) (lf 3277119))) (node (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 14832738445) (lf 201218077835310)) (node (node (lf 7822230220957683957892) (lf 138550545711156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318524526761) (lf 15101272265) (lf 17248805055)) (node (lf 4228112407) (lf 33539064422427) (lf 1827035) (lf 3277079)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 7584161865) (lf 3342663)))) (node (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 954875284611965060) (lf 16040960235)) (node (node (lf 14027202705) (lf 123155503644696) (lf 14027202705) (lf 14027202705)) (lf 130304007577765) (lf 1008921229187940496) (lf 132507191877809)) (node (node (lf 119309428007063) (lf 138551351017536) (lf 119309428007063) (lf 119309428007063)) (lf 12148170899) (lf 9224371956933029675162) (lf 70926084087873)) (node (lf 53328528777233) (lf 35738221977629) (lf 9445746397716005126304) (lf 3506467))) (node (node (node (lf 9740205143287027277828) (lf 3391845) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26940786647049) (lf 119310502125705) (lf 68726792429613)) (node (node (lf 46731190509587) (lf 94569274638376) (lf 46731190509587) (lf 46731190509587)) (lf 11879702699) (lf 119311307415701) (lf 1056857)) (node (lf 102815008776339) (lf 99517816152213) (lf 123709890978005) (lf 3285391)) (node (lf 106113677893777) (lf 106115691405471) (lf 1603338648727093284) (lf 3309873))) (node (node (node (lf 9887797121270329483268) (lf 3408241) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034107016) (lf 7315497029) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 123156845821996) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446959) (lf 6510288981) (lf 1711438235534327868)) (node (lf 121506572181645) (lf 4362543129) (lf 9298167940976811344076) (lf 3260685)) (node (lf 12013838499) (lf 96718788228421268288241696) (lf 130857454813382) (lf 3408193))) (node (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 837765199746654370) (lf 62128917192781) (lf 1974511)) (node (node (lf 152834129715218) (lf 1736788) (lf 152834129715218) (lf 152834129715218)) (lf 132503030849705) (lf 123709622493337) (lf 140754267521246)) (node (lf 10805829783) (lf 1414164371814563866) (lf 53332555735073) (lf 3408153)) (node (lf 55528894308389) (lf 46734143692805) (lf 13282160193960214593576) (lf 3490121))))) (node (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 11953940561512800755716) (lf 16175145129)) (node (node (lf 5436088337) (lf 3539325) (lf 5436088337) (lf 5436088337)) (lf 59926403964965) (lf 12396716473473078755344) (lf 1958063)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 6376104027) (lf 137454927200446)) (node (lf 12819095703) (lf 1126002723126591642) (lf 106390194929469984315408416) (lf 3277083))) (node (node (node (lf 11074183301) (lf 3162463) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 1646665) (lf 62129722712165)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (lf 1062944631225090188) (lf 1794259) (lf 9445818464107209818288)) (node (node (lf 7969822186296669536392) (lf 138551887888456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286613) (lf 68725718605909) (lf 17248952513)) (node (lf 53330676293649) (lf 33538661785629) (lf 15369789603) (lf 3326247))) (node (node (node (lf 110512261111941) (lf 3228009) (lf 110512261111941) (lf 110512261111941)) (lf 89464347826474012186542088) (lf 745549) (lf 139104396091627)) (node (node (lf 29138736029701) (lf 116559507521576) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 990909030104334484) (lf 16980599003)) (node (lf 1286173) (lf 99517749035156) (lf 139103053766813) (lf 3416479)) (node (lf 123708011454617) (lf 12819325087) (lf 1062977070778040516) (lf 3506485))) (node (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (lf 58827831861283) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 117108257235077) (lf 102266661453876) (lf 117108257235077) (lf 117108257235077)) (lf 62126769446957) (lf 6510288969) (lf 140754468946156)) (node (lf 990879889489035404) (lf 106115288604825) (lf 1826911) (lf 3260687)) (node (lf 15235113123) (lf 106115691323553) (lf 1908841) (lf 3547567)))) (node (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 125908377215173) (lf 128108474212521)) (node (node (lf 11879456909) (lf 94568200896536) (lf 11879456909) (lf 11879456909)) (lf 90673421184014633310388236) (lf 123709085556881) (lf 62129722499121)) (node (node (lf 84626873552489231146975240) (lf 131953878499386) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132504104607913) (lf 14967087323) (lf 8658067521)) (node (lf 35736342749213) (lf 68723839311931) (lf 141302345474265) (lf 3522845))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 161631296610338) (lf 57729259970569) (lf 59930565189677)) (node (node (lf 12013723795) (lf 105563585773596) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 51132995510293) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 138552693194836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674337476644) (lf 53332555767837) (lf 141303419248833)) (node (lf 123705863954589) (lf 95509714830349899516968988) (lf 1876069) (lf 3522857))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160357) (lf 1794253) (lf 139104127639725)) (node (node (lf 46732801122309) (lf 138549740404776) (lf 46732801122309) (lf 46732801122309)) (lf 16040583343) (lf 122060287918278) (lf 2056379)) (node (lf 85837127663781805736280076) (lf 35737953542169) (lf 139103322218701) (lf 3547567)) (node (lf 8265006124671624741008) (lf 35738356260913) (lf 1062975421309026468) (lf 3178813))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (lf 102816082665643) (lf 15906480325) (lf 1957999)) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446929) (lf 15101272277) (lf 17249034479)) (node (lf 4228128799) (lf 105565532782744) (lf 15101321435) (lf 3391763)) (node (lf 29139809902627) (lf 1153027620231119024) (lf 7047258185) (lf 3342661)))) (node (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 117111747289221) (lf 7315742763)) (node (node (lf 14026940553) (lf 105563317338136) (lf 14026940553) (lf 14026940553)) (lf 97318390292621) (lf 132505178546321) (lf 111225898279995991998988336)) (node (node (lf 84628054252200188107194376) (lf 123158187999296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8855301943827497287824) (lf 14967070875) (lf 8657969249)) (node (lf 35736342732825) (lf 68723570860077) (lf 9445746397716005191888) (lf 3326241))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 99135754527527676485861384) (lf 68727060930637)) (node (node (lf 29138736029715) (lf 125354795368476) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 1531272257522401300) (lf 1728691)) (node (node (lf 102814874558611) (lf 131956697071716) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608667668) (lf 68725718556701) (lf 3195139)) (node (lf 88521223381137) (lf 1432179870104141854) (lf 1603340847951945796) (lf 3522861))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 8560081976655523119240) (lf 1679437) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 105564659515436) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622125) (lf 122059885166742) (lf 68726792364093)) (node (lf 121506572230797) (lf 3825639449) (lf 121510330736797) (lf 3326217)) (node (lf 1306066984232058915) (lf 35738356162593) (lf 15637995687) (lf 3309887))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 15906480269) (lf 16175194347)) (node (node (lf 1237015) (lf 1523770) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 15101272217) (lf 16846282943)) (node (lf 6375596055) (lf 1414164371881812010) (lf 1826975) (lf 3293463)) (node (lf 24741763391493) (lf 1153027619828400288) (lf 7584161833) (lf 3408201)))) (node (node (node (node (lf 13221568645) (lf 3178845) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 1026932878649892996) (lf 15906726059)) (node (node (lf 7674638256168252833928) (lf 125354526933016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739076749) (lf 1080978823225868432) (lf 141303419314353)) (node (node (lf 88520954912905) (lf 116561655005256) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 1810525) (lf 17249050865)) (node (lf 53330676293661) (lf 68723839311925) (lf 9445746397715736690848) (lf 3178789))) (node (node (node (lf 9740205152083120300036) (lf 3424613) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 57727649128485) (lf 128107132035269) (lf 59930162339885)) (node (node (lf 46732801122323) (lf 98967321215016) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 121510330671253) (lf 860217)) (node (lf 120409073868947) (lf 101716973625493) (lf 139103322218715) (lf 3293443)) (node (lf 123705863938193) (lf 12953575611) (lf 13134568226422339960868) (lf 3375413))) (node (node (node (lf 86321394720901) (lf 3441009) (lf 86321394720901) (lf 86321394720901)) (lf 1400875) (lf 5167947789) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 125355869110316) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 53332287332377) (lf 1711436585126035516)) (node (lf 720662262378037388) (lf 3825541145) (lf 8265136760400524181660) (lf 3326221)) (node (lf 11476983971) (lf 96718788228421268019740704) (lf 130857454813350) (lf 3440961))) (node (node (node (lf 2214731785) (lf 3416479) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 62128917192777) (lf 16175194287)) (node (node (lf 87421443301523) (lf 1835104) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 119311307448473) (lf 140754267521214)) (node (lf 12819112095) (lf 855786745484361882) (lf 106390194929471084095537232) (lf 3424537)) (node (lf 55528088969221) (lf 55530236715013) (lf 16175145189) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240a49ec2e707b5 0x130249fc9010bd2 0xfec2584941881e 0x25160e083f29287) (w 0x251e0df81af00f5 0x1b2c4a4c6cd08a9 0x1d8443b87b89297 0x253643f87c08f73)) (q (w 0x21fc435494f90d6 0x1aa24a9c87d12a3 0x1f0a4aac4990622 0x219c40149578e92) (w 0x2566001844d0e72 0x256e03a80770791 0x11524aec87f1021 0x1f924afc5430aaa))) (q (q (w 0x218c42047e58e9e 0x16e44b1c7c512c3 0xc39d873892cb 0x1cee43787de8e73) (w 0x12ac35c496790da 0x25ae1b083ee92d3 0x21f24b6c4990b39 0x25c63ee896f90fe)) (q (w 0x25ce0d283dd0dba 0x22024bac74d102d 0x7f4197497792ae 0x25ee32a85c892f3) (w 0x25f632a82210b91 0x1ea4bfc3f9096d 0xfca4c0c1b50392 0x3fc05949838612)))) (q (q (q (w 0xea4100832e930b 0x2626031809e930f 0x16024c5c1f5065d 0x1d143b5498d8a66) (w 0x1dae3fa874580e6 0xd1a4c7c51f0db1 0x21dc3a8499181de 0x264e039803f0ec2)) (q (w 0x1b724cac1c500f5 0x129426149978a6e 0x25d43e3499981ae 0x267631286da9337) (w 0x1f044cfc87f0ef9 0x268e25084ce9343 0x11524d2c74f0f91 0x13424d3c5510a82))) (q (q (w 0x65c1f049a98942 0x60405681049357 0x168c30185de935b 0x26c6437886c935f) (w 0x16024d9c35907bd 0xd0a4dac52f033e 0x21724dbc31d01ba 0x21fc41949b992de)) (q (w 0x16044dec87d1377 0x20de41c8836937f 0x270e2c089c18fc6 0x1b9a4e2c97107c1) (w 0x156437449c78d86 0x272e327895e9393 0x20024e6c6e70dd2 0x1cc226876310f2))))) (q (q (q (q (w 0xd9410d8258939f 0xd9446149d18c1e 0x1c8448b49d386c6 0x275e437883e93ab) (w 0x2a4ecc4a50165 0x124c2d049db81ae 0x277e4ae886a93bb 0x1f724f0c40d0b9d)) (q (w 0x197c37349e3929a 0x235c18788e093cb 0xc04182891a93cf 0xd8412949e793ce) (w 0x20424f4c3010426 0x3541a149bb9376 0x1ed24f6c31d13d7 0x21e43c247b590fe))) (q (q (w 0x12e24f7c7730f0b 0xf7a4f8c52f09ba 0x276c26249f392ce 0x20d24edc6b30b4e) (w 0x1dda4fac5870e92 0x128c26147418e82 0x27de32c86e68eef 0xd024fcc31b0681)) (q (w 0x76411449fb8412 0x20f2114c25d04b6 0xbec03d49fd90fe 0x25464a8883c85f7) (w 0x1f123c7c74f0f1d 0x5fc03d49ff8e96 0x20e44424a018582 0x210443188149407)))) (q (q (q (w 0xef61de807a940b 0xccc503c9630b79 0x282e20785cc9413 0x2732506c8631105) (w 0x259c1f049cd8d86 0x283e21284d292cf 0x1bfa508c74b10e1 0x1b0c3724a138cfa)) (q (w 0x11bc23686e4942b 0x84c182825c942f 0x286e32885c89433 0x28761f089e3066d) (w 0xd023c4c87f0f11 0x197c2e44a1f841a 0xd1a511c2211443 0x168c2e34a25841a))) (q (q (w 0x28a64f183e0944f 0x2a515c2c700f5 0xe0c516c321063e 0xe6c1cf88e2945f) (w 0x28ce4cd84b69463 0x28d6388852d0b0d 0x28de12d81d904b9 0x28e61e083c300f5)) (q (w 0x28ee1cd838911a9 0x28f638d87191265 0x22ec45387211399 0x14242c149cd916a) (w 0x1b1c22a45838a16 0x130a520c6c5147f 0xbd403d4a438d66 0x28ae0bf8a2a948b)))))) (q (q (q (q (q (w 0x5ee0bd8383070e 0x130a1ddc3bb0779 0x38c1dec5590942 0x29261398386948f) (w 0x1ea525c20704a5 0x15c43804a4d8266 0x1ea528c721149f 0x29561e28a53878e)) (q (w 0x295e47b839111a5 0x1f743a38811096d 0xe2c4884a5987c2 0x1d363a6878c94b7) (w 0xdfa3c6c8010899 0x109426b480184e6 0x297e39189c694bb 0x131a530c40f0b8d))) (q (q (w 0x9bc5264a638a3e 0x292e1808a4a949b 0x2204532c86f1025 0x1a0417e86a894cf) (w 0x29ae2fd86c094d3 0x29b62de8963065d 0x28fa537c0cb0661 0x28fe37486470cae)) (q (w 0x21bc4404a718dda 0xbbc240869a94e7 0x29de1c4832e94eb 0x1ffe39a87ff0899) (w 0xb0e04c82c300f5 0x1ea53cc49700f5 0x284a53dc31305fe 0x1ab437f4a7d8d86)))) (q (q (q (w 0x114208844294ff 0x2a0607384c4808b 0x172217ec2fd00f5 0x129c2674a838416) (w 0x9f22b6c56d150b 0x8c411983bf042e 0x177c37f86230b92 0x1b0c2d186830c96)) (q (w 0xf0c2b98704950f 0x2a2633e86a914f6 0x1bf2545c10309a1 0x2a3633e894b0ae2) (w 0x2a3e10e841b0b99 0x168c20786010b99 0x2a4e25184c69523 0x2a56111820f0015))) (q (q (w 0x1b6a54bc21d04b1 0x215c3ea4a9992a6 0x2a6e03983b90ece 0x202c0d480390905) (w 0x1cc3b087350f22 0x21c122824b056e 0x2a7618c83408e6b 0xd9c1fa4a9f86c6)) (q (w 0x50a550c1c3061a 0xcba551c0a90a2a 0x150c5494aa58752 0x2a9e4a7832e9527) (w 0x1c540d289c50db5 0x1b9c2368a409553 0x20f42dc4a4194e2 0x2aae4a7833094e3))))) (q (q (q (q (w 0x168c21286010bc1 0x2abe27686c0955b 0x17e4558c47f0869 0x2ad627386c09567) (w 0x6cc4ca4ab78e1a 0x11bc00f841c932b 0x7e12c85c90b9a 0x2a0a55cca8f043a)) (q (w 0xa9a541c5a30c06 0xe444c54abb84ee 0x1d2444086de8723 0x1cec3bf47498f86) (w 0x2afe20985cc957b 0x21cc560c8390f01 0x2b1636081111587 0x13b45578ac30225))) (q (q (w 0x6040a24ac78072 0xb140ef82809593 0x2b3603482a89597 0x1cf6226873d1009) (w 0x173a402c38b07b5 0x2aac3604acf882a 0x147c31286ec9557 0x32c25b4ad18b72)) (q (w 0x2b56034816695a7 0x58a56bc6030b91 0x45a56cc12d031a 0x2b762718adb8072) (w 0x2b6a56fc3f90965 0xfec2594ae18332 0x2b45644ae389b6 0x137c0d28110815b)))) (q (q (q (w 0x2b96017824a9593 0x2b9e1fd85eb0b7d 0x2ba62df89fd0f51 0x16f2575c99f1021) (w 0x21042de483d907a 0x7ac25b88150e96 0x20f63a3883c902b 0x200c2264aed90d6)) (q (w 0x2bbe23f85869007 0x12d239dc73b0f55 0x2b823d5c7471022 0x259c5354af1818a) (w 0x17fc2e44af386b6 0x2bde23885ce95eb 0xd0257cc221068d 0x92a57dc21b06c2))) (q (q (w 0x14bc25a473b8e76 0x259e4b386c095fb 0x259a57fc71b033e 0x21dc3b04b018e32) (w 0x1eb2581c0731016 0x137457f474b8e96 0x1d1e3a38a70960b 0x28443d64b078fba)) (q (w 0x2c2627286c09423 0x1302585c1850289 0x2c3635785a108ca 0xd0a587c3f90b79) (w 0xb7c5794b1181d2 0x2c5605a8aaa9627 0x13ac1ae82e715fd 0x2c664d08116962f))))))) (q (q (q (q (q (q (w 0x2c6e0fe8353065a 0x2c023b1c76300e5 0x1e0a580c2e706ba 0x21d408b874f8e9e) (w 0xccc4a786c08f07 0x1dfe437877e963b 0x1e0258fc6330db5 0x13a457047819406)) (q (w 0x2c862748aee95c3 0x1b64420ca0d1081 0x2c8e42085b6941b 0x1ea3dcc7b900e5) (w 0x1a6a592c30705ee 0x2ca636d8b279372 0x1eb2533ca670969 0x1f0419947ad93fe))) (q (q (w 0x27fe1a783368f83 0x12d2595c3950661 0x13c2214b2d8a5a 0x37c069800a965f) (w 0xd5c06581169663 0x1b044fa886c9667 0x1b6a4fac71708fe 0x1adc1a34b35871e)) (q (w 0xe5436e4b37898a 0x2cee54c86c09673 0x147259ec5e90c66 0x13c42614b3f8a86) (w 0xe241984b418942 0x2d1631286ea9687 0x2d1e08b89a10661 0x2d2608a8abd07c1)))) (q (q (q (w 0x92a3e0c99f0f81 0xd1a4cfc1fd0bda 0x32c5a34b4b8632 0x26840874b4d89be) (w 0x2024226410f8662 0x2d3e0618b469013 0x1b725a8c3610691 0x12842634b538a66)) (q (w 0x12d25abc55916ab 0x2d6e1988b599336 0x24c00d811f00a5 0x2d762d586b8823f) (w 0x1d525afc67d0bb9 0x21bc42f475590ce 0x13c12d4b6190da 0x1fb643387ec84b7))) (q (q (w 0x1cce43b87330005 0xa825b1c27303d1 0x9fa5b2c20704e6 0x29cc36e4b678c42) (w 0xcc43e1c7c314e7 0x13940658b5896d3 0x32c1ab83310a3e 0x168c5af4b6b8752)) (q (w 0x2a5e0238a9696db 0x15862b2844f0ac1 0x1a9c30584670939 0x159603d86810d46) (w 0xea41aa87c31315 0x1f0c1974b6f8e1a 0x87400547c38e1a 0x48c12e8a370202))))) (q (q (q (q (w 0x177a51bc30d0092 0x1a6a5b8c2330d0e 0x23ec1698b7388fe 0x40c091804f07da) (w 0x28dc5b8807b0786 0x16e448086030b46 0x6e448188c10c72 0x157251bc6d50ac2)) (q (w 0x2dd6239866908a6 0x12c25bbc6031181 0x2de6440886f1026 0x2dee48186390dc2) (w 0x2dd45b78b770b91 0x147c36a84ad0506 0x28de3868a3696fb 0x87400580d30d7e))) (q (q (w 0x20fc2d18b7d0416 0x220443f886f10ba 0x230431c86e110fa 0x15845b7870d1206) (w 0x1f0c1a586d5095a 0x2df628f83a911fe 0x21bc42e883f146d 0xcd4440887f016a)) (q (w 0x18e43a486e114e2 0x1c34481893f1202 0xea43e1834b16de 0x18e449b4a378a3e) (w 0x2df451b4a718c7a 0x12d251bc8ff095a 0x21fc43586c10652 0x2204437881310fa)))) (q (q (q (w 0x29c4370893f0653 0x29c626e870d0752 0x1b82436ca7310d9 0x2dea501c8171406) (w 0x1c341d485d107f2 0x2ddc53881eb09ba 0x23fc51b8a7116de 0x12b41418b750a3e)) (q (w 0xfe42584a378daa 0x29ce2f485b894e3 0x28de5b58a371125 0xfe42d186030b8d) (w 0x2dbc46184dd0962 0x1b84440886f1026 0x2dde1d4870d0c72 0x2ddc48c820114e5))) (q (q (w 0x1b84440886f107e 0x2dd451b891b0c72 0x1c341d482830a3e 0x28de36a84ad11fe) (w 0x21bc41f86bf0b71 0x18f43e186e11102 0x240438683a90402 0x1c0a35fc8ff0a3e)) (q (w 0x194c2ae894b0a1e 0x1ec2b283c10d02 0x6b40dc888d061e 0x15963938561037a) (w 0xd9c381c30f07ed 0x2dbc460483f8e4e 0x2dbc2b28893107e 0x23e436a84ad0a3e)))))) (q (q (q (q (q (w 0x2dac47f8a370d7e 0x1afe1b383f68acb 0x27a41fc67908a9 0x71c35f4a378092) (w 0x2dd636787008d7f 0x1afc1868a3907e1 0x159447c81c706ce 0x1c0235fcb6b1126)) (q (w 0x252c24a8b6b9472 0x2dee18683f696ef 0x159435f872911f1 0xbee18682fa8d7f) (w 0x221c3f387c91315 0x1c124c5c6390dc2 0x162624c85891472 0x17fc544848d1519))) (q (q (w 0x16245444b7d8e52 0x232a2c4c67d0e52 0xcba544c20103ea 0x2a24480863d0e92) (w 0x1d261d4851f16fa 0x1d222c4c6050b11 0x15962b288f90d7e 0x262a3a4c3551181)) (q (w 0xea446089030e16 0x119c5bb498b8e92 0x2a2639485710b3e 0x1afc3a485651315) (w 0x143c26745658a3e 0x61c03d46bf8a22 0x6e40e385609317 0x85c2d185ca96ef)))) (q (q (q (w 0x2dfe08084d08b97 0x19c0ab8a2d070d 0x2e0e36884549703 0xfca5c2c425099d) (w 0x2e1e51c807b05ee 0x28e45c4c6810e09 0x2e2e2c581c91302 0x1a9a544c4f51511)) (q (w 0x2a225c6c6790c92 0x1c2c48188ff1716 0x2e3e47c87090e1a 0x18145c8c67d0d51) (w 0x2e561df83f29727 0x1a9a5cbc3571125 0x125c4c44b998cb6 0x144c28a83829313))) (q (q (w 0x57c0338a2c9737 0xa925cec5151736 0x157423a815f149a 0x1572526c561173a) (w 0x15845ce8a4d08e6 0x2c5168800949b 0x2934069815501be 0x1c9c1f948018ac2)) (q (w 0x26245cfca39149b 0x12b42b08b770612 0x2e8646985890daa 0x2ddc5d1c3091499) (w 0x12c51c86d5095a 0x22725d0c8d31742 0x26225d2c4dd09ca 0x1b624c4c309037a))))) (q (q (q (q (w 0x2ea61548ba78c4a 0xdfe1c286b106fd 0x109433e8a7f16bd 0x29fe30883858e4e) (w 0x29fc1b6872707dd 0xc9418489891472 0x2e8436a84ad0ac2 0x1c9c1fb49898b12)) (q (w 0xc940de804d06da 0x1b5425685610612 0x16245d088d31312 0x18141c245899472) (w 0x13e45c245898b12 0x119c2ae85110a1e 0xc1c0258063013e 0x1b54256856116ee))) (q (q (w 0x1f0a53fca391313 0x17dc1ca8b390652 0x23fc46088f709ba 0x215c3b34ba19206) (w 0x147c4008ba08ecf 0xfb41b3834b1312 0x2e3c2b2858914fe 0x23e436a84ad16ee)) (q (w 0xa5c598815e9003 0x1ec099837f04e6 0xbdc3a48ba1052f 0x29fc4c488010602) (w 0x15945c785890a3e 0x12b447c8b770ac2 0x2ab446f48018daa 0x55406f8a2e9313)))) (q (q (q (w 0x159440088d2945f 0x29fe3ff87e89003 0xaa42ae815d1739 0x28d4180846d031a) (w 0x18940f588c10ba2 0x179c2fb893f0d16 0x1f1c36086d90666 0xefc419886b110a)) (q (w 0x205c47b887f1072 0x2da425a83951022 0x240c47f88930196 0x1b5425685610a3e) (w 0x20044698ba5172e 0x159447c8b8f0b12 0x3d605380f482bb 0x16261d580cd16d1))) (q (q (w 0x2a22345c6830dfd 0x200625686d516ee 0x4cc1bf8277134d 0xc1c17b807b0776) (w 0x16240e088aa9067 0x20045cb851f1512 0x57647c8b8f02ba 0x28b4005898500f5)) (q (w 0x19c13782730a22 0xa8c2ae806302ae 0x55e2b08acd0552 0x1e463b088770f21) (w 0x200627084dd1241 0xfb23c8c79100e5 0x26161b38301077e 0x240454a8b2502ad)))))))) (q (q (q (q (q (q (q (w 0x21fc40884b107f6 0x26144608a6b10d6 0x11d40af8133026e 0x28bc5ce855d08e6) (w 0x12b42b0851f16ee 0x1c9c33e86a282af 0x189448189e7130b 0x1b642f385f51182)) (q (w 0x21ac44286c114d6 0x204440b887f1072 0xefc36781569023 0x174432a890282af) (w 0xca42f385f5102f 0xe5459c87c303d6 0x224c480815711ee 0x12c406583f907f6))) (q (q (w 0x147c36a8811165a 0x23ec47c88010aca 0x126a0abc8ff02ba 0x28e40318a3708ce) (w 0x2ddc1fb83ed0e4e 0xd2c3a48b970602 0x158447c815d02ae 0x23fa0abc6d5095a)) (q (w 0x55e0ab849b8e1a 0x1bfa2b0c51502bd 0xdfc1c1831f16ce 0xbfc3938a7b0266) (w 0x234a3e1c6cf077e 0xa920abc56502ae 0x269c13b86d11702 0xc1c1dd82969003)))) (q (q (q (w 0x2544573429785ee 0x240c49f89010d82 0x1894324864d03d6 0x2e0427088010542) (w 0x20064d386d104ee 0xfdc1dd8591146d 0x20041a5874907da 0x9dc3688b81052e)) (q (w 0x18407a4297934e 0x12451b812b0252 0xfdc1dd85910b1e 0xd2c3a4830107da) (w 0x22ac1d580cd16d2 0x2ddc28f8325052e 0x240a07ac6d5095a 0x1b042fa8729151a))) (q (q (w 0xfda14bc8fb09c2 0xa5c1a587490602 0x240214bc7290aa2 0xfe42f385f5102e) (w 0x12e40f583290b66 0xa5c45580cd066a 0x21bc43587c91026 0x221c440887f0fce)) (q (w 0x23dc1ca8b3910fa 0x2ddc47d84e101ea 0x147c25686d511f2 0x200207ac15702ba) (w 0xe5445588f71066 0x224c0658b690756 0x3d45cb88f911f6 0x3d60ab815d0a3e))))) (q (q (q (q (w 0x2e344a284991471 0xa5e48189a70612 0xca61d583951159 0xcd6270851f16b5) (w 0x78e0f181e10d71 0x33419a834b07ed 0x22ac5c583090756 0x23e414b88fb1206)) (q (w 0x57407a87090e16 0x1f0c5ca40f582ae 0x159407a88d282af 0x5765ac833281eb) (w 0x57214bc1fd126d 0x11cc35343358196 0x254c36c44b988ce 0x163e39286fe8acb))) (q (q (w 0x164636882770701 0x2d41958ae50255 0x1f0e53386dc8b67 0xa9219ac4e50669) (w 0x1c0223ac47308ea 0x21aa3e4c5130a1e 0xe023d5c6c10f56 0x9cc1c048018da2)) (q (w 0xc2c17c807a9023 0x167434e87049027 0x14dc2c448178ae6 0x20ce35685de8b13) (w 0x57243ec0991401 0x1f2a0aec52d09ba 0xde43df87cb9112 0x17c42fb893693cf)))) (q (q (q (w 0x28be2d386b89403 0x23fa51bc6250545 0x1cdc0014a898e52 0x2a363938b948e6f) (w 0x2cba3b3c76700e5 0x10942ee4a95884a 0x2b9e2b8859a95cb 0x17d44814b2f8e52)) (q (w 0x5545514b3191f6 0x2d661648b669547 0x274250fc31b143d 0xc6c51249d1809e) (w 0x2d9e1a88a76944b 0x11255dc64f1575 0x128c59f404589fe 0x172e30185ca967f))) (q (q (w 0x29d2546c3091519 0x15245864a758e3a 0x2cce2728b32961b 0x2c5a563c35f158d) (w 0x17d44fa4b178742 0x2cf63858b3c93eb 0x55a578c4db15e1 0xc9c2d94157951a)) (q (w 0x16ce3a18002864f 0x1ca001c73f0005 0x1d84039473f8eca 0x1ce3b480728e87) (w 0x292045c76d0115 0x1e6c0eb40a58ede 0x1d963cc81d68ec3 0x11320ebc79d03ad)))))) (q (q (q (q (q (w 0x2074286444d900e 0x143640d850c8ed3 0x186a3b6c84d0c35 0x22243b2461b9096) (w 0x186e444861a8ecb 0x21823b7c8630ff5 0x218c3b6479990c6 0x1e6e41c87fc8edb)) (q (w 0x1da2045c8390115 0x21fc05247699072 0x1e7643787f8814b 0x1eda3b0c86f0ec1) (w 0x1f9c3d747b78fce 0x1f9e43b88268f5f 0x1d0a3fcc87710a5 0x21e43ad474390ee))) (q (q (w 0x1fae43c87ea8eb7 0x1cda3fdc8791041 0x21e43c6473790f2 0x1fce43387f28f1b) (w 0x211a3d1c8670f45 0x215c3ae47fd90ce 0xe41780028ebb 0x1132039c82f00e5)) (q (w 0x1f6c3ab444d905e 0x1d7e3ed875e8eaf 0x1e5a3bcc7db0ef1 0x1f6c3d347978fb6) (w 0x1f463ed87d08f4f 0x16ca3ecc7db0fb1 0x1b1c59f45b38fb6 0x201e2fd8ac68fb7)))) (q (q (q (w 0x2a1a40dc4e713e9 0x1c9c0ab481d8c06 0x1cd60b7873482af 0x2086152864908a9) (w 0x22da09fc13f0015 0x131a413c8a503fa 0x1abc262482f8d6e 0x211e18f83869073)) (q (w 0xeec03d813306fd 0x3fc09e80b29097 0x2762059c321094a 0xc1c42540ff8642) (w 0x1b3c1c0413d85ee 0x11cc23784c69097 0x214e2d286b8909b 0x215e27584e71131))) (q (q (w 0x215c44e84ed1241 0x23ec276889290c3 0x219e369851c90c7 0x21be47f84eb1125) (w 0x1646190859108a9 0x2006139880108a9 0x21de180836707d9 0x21e62d086f50b31)) (q (w 0x21fe34185a90c45 0x222616e8629139d 0x23224ecc6af0985 0x5324fac9310be2) (w 0x1772543c533033e 0xe8446a4a8d8d06 0x11bc20e4ac7871a 0x22b259fc5cd0b92))))) (q (q (q (q (w 0x229e56388a70716 0x108a563c2e70d35 0xb8c34d476b8ed6 0x2e0601c8ab296ef) (w 0x1a6a402c2df1009 0x12bc2c34b8b8c4a 0x17e423f8add086e 0x133a5c7c4df0072)) (q (w 0x2e5621285dd0d66 0x59c0b180d90289 0x2e8641b8b8e973b 0x2eae18e80d90685) (w 0x2a5d6c6b30bb9 0x1bc45d64baf8636 0x1152378c4d509a6 0x2ec63318bad8c9e))) (q (q (w 0x23845d9c65708a9 0xe42fc824a976b 0xcc0d18116976f 0x2eee32c86ec9773) (w 0x2ef62f983fb0b79 0xfe45dfc4210861 0x189433785c70bba 0x1dbc3cc869b0d32)) (q (w 0x19bc34a4bc18b46 0x148429588089787 0x2f0e3cc8bc2978b 0x2bf626f80c515f9) (w 0x2bf25e3c83710c9 0x65c45a4bc992ba 0x7e42dc4bcb834a 0x19743258454979b)))) (q (q (q (w 0x1df44ae8ae2979f 0x16f44fe87f697a3 0x2f4457847f78866 0x202a5e8c0c50a5e) (w 0x92a5e9c4850ffe 0xe44cf4bd58f5a 0x2f664f1832e97af 0x2f6e362864b0dd5)) (q (w 0x2f7603c8075062d 0x16e25efc5210969 0x1e8c1174be18c4e 0x2f8e10f83488f47) (w 0x2f842df84010f19 0xbb4240808a97cb 0x1e440d5408b8066 0x12dc22d840697cf))) (q (q (w 0x2fa63a187e9096a 0x12d2045c1a30115 0x5dc0884beb8a0e 0x197c3754bed8322) (w 0x1c8c46b891917df 0x2fc61c8833303fa 0x246a5f9c72311d1 0x17dc5fac7230e3e)) (q (w 0x2fc44a6886b0d82 0xecc1ed4bf197e6 0x3f40894bf785b2 0x1dd420380010062) (w 0x2fe63a187670fd2 0x2fee0c883b507b9 0x12dc22d8bf717f2 0x17ec56089750fba))))))) (q (q (q (q (q (q (w 0x2d6c3e3894d0be2 0x13941c48b431556 0x2b0408b4bfd86be 0x2ff43e380330342) (w 0x13945f888e51686 0x23925f8c6c306be 0x9125f8cbf10196 0x2ff613181d505e6)) (q (w 0x14ac4f884590b0d 0x1dcc3c2878d025e 0x1dce5ef80a301fa 0x116e25a845b096d) (w 0x1e1601880190495 0x27c63388b450d29 0x11fc12482b90d31 0x1e6443a87af0072))) (q (q (w 0xf7a5ffc2db10e2 0xeba600c2d90766 0x300e3e885b304c6 0x1a6c15c85b50489) (w 0x1a52602c2db0d32 0xadc15d82450b6a 0x9841d74c0785b6 0x1dcc603837d06f2)) (q (w 0x101c602857d0222 0x1d8c3e887e917fe 0x2f7c3c688090ffe 0x20dc3d788690f96) (w 0x1d3c438879910e6 0xd7c2fb86c110ea 0x8f4089426189ca 0xde430c80a30d2a)))) (q (q (q (w 0x7e439b83af06ee 0xebe5f0862703e2 0xebc20380391561 0x1f3c3f487d7076e) (w 0x1d0c03987630ed6 0xebc16d89f0875f 0x1f2c361832504c2 0x27f443a874f10d2)) (q (w 0x1e64439879b10d6 0xd7c2fb86c110e2 0xb6c5fc426189ca 0x9843c2840307fa) (w 0x1b0443a87af0e9e 0x12d41af8bf50bee 0x139422d8afd096e 0xebe2ba845484c3))) (q (q (w 0x11dc4538b0b02c5 0x2841d7844f0cc6 0x1e3439b87070c2a 0x1a543b181f10cde) (w 0xec41d98bf90b72 0xf7c3c28add0c4a 0x1d3c4fe87990dd6 0x21ac43887e50f5e)) (q (w 0xbac360896710ea 0x1b0c1af84e50bee 0x12142b585848ee7 0x1d0c3b3880b105a) (w 0x1f9441b87cf9802 0x16123e8c87510e6 0x1f8c2b58485106e 0x1fac1ef87e7101a))))) (q (q (q (q (w 0x2fe420383b30fd2 0x1f4436085f10486 0xd7c2728add022e 0x29ac3e747d1834a) (w 0x1dfc3f18873106a 0xd7c27287d11582 0x20d43e747d1834a 0x45c560877f0fc6)) (q (w 0x1dcc3e8803107fa 0x2f7c1af8261034a 0x986272845b096e 0x17dc17589f30d81) (w 0x1f3e3f684068ee7 0x1214312880f0b72 0x8f412185850dd6 0xf7c56e811717da))) (q (q (w 0x1f943a789fd106e 0x64c43a886b10e6 0x20dc13381d68fa3 0x90411d85850e66) (w 0x2b2408b8bed01f2 0x5dc05241d78326 0xf742c2873306ea 0x186c3f1883504ce)) (q (w 0x1dec3be8ac10efe 0x2034339848503ae 0x1fac31287f90ffe 0x17c420386eb0fd2) (w 0x1b0c3e886c114d6 0x64c1da877300e2 0x24da0ebc4e506be 0x1c7c470823b8cbe)))) (q (q (q (w 0x1f8c40283758dd6 0xc420181171582 0xd7c1da877303ae 0x75e0c984e50d86) (w 0x18645f0823d0d29 0x18943f78809080e 0x45c01886eb1806 0x1e641bc837d15ba)) (q (w 0x5c43e5874f13fa 0x21ac438817501f2 0x1b04562886910ea 0x64c0eb8bf50bee) (w 0x12dc57e845b04c2 0x1b0c192835f17be 0xe2c1ba41d789ca 0x45c121826187c2))) (q (q (w 0x17c42fb8bf5034a 0x1f943a788730d82 0x13940eb881912ea 0x1a6a0ebc6c306be) (w 0x1bac40586250906 0x2b743b983b30e86 0x1d3c438879905d6 0xd7c2fb86c110ea)) (q (w 0xa1c321437589ca 0x1a5434c87350b6a 0x112c284867506f6 0x207c42788590a72) (w 0xecc1e8874300e6 0x19c439e473585d6 0x1f4629c88250ece 0xad403988590ce9)))))) (q (q (q (q (q (w 0x1f44225850906fa 0x1cd437586250d2a 0x12dc22d8375032e 0x1f2c17586c3096a) (w 0x21c43cc87af10d2 0xd7c2fb86c110ea 0x6443b942b589ca 0xad41bac35f076a)) (q (w 0x1c7c49942b589ca 0xad44ea47358e42 0x1b04435872312ba 0x13940eb87350bee) (w 0xba413041d786be 0x1b042f885f717ea 0x2ee456087e310e6 0x1b0c1af84e50346))) (q (q (w 0x1b040d0878284c3 0x1cd439185f713aa 0x13940eb803304c2 0xd220ebcbf106be) (w 0x59c45b426186de 0x236215ac221053e 0x18942dc82b51312 0x914115878383d6)) (q (w 0x1bac5c7826103d6 0x1d3c4fe879b106e 0x21ac439838b0f5e 0xbac360896710ea) (w 0xf2c1af84e50bee 0x1c7c47047d1834a 0xe43c142b5856a 0x7ac122824b0456)))) (q (q (q (w 0x259c1c586eb04c2 0xf2c36180c5016a 0x21ac4fe88750f5e 0x1e0e272835f0d82) (w 0x98431285b90569 0xad437547e78dd6 0x9840f587e6856b 0x21ac4fe878305be)) (q (w 0x6941e5835f0d82 0x31436184e50fa2 0xad41304783816a 0x1fe61e5838b0fcf) (w 0x18940f582950569 0x59c375826100ae 0xf843ee87b51156 0xb7c3f342b58796))) (q (q (w 0xad61e587f9056a 0x1f4415a85f10f05 0x31405a835f034a 0x15a42c042b58d86) (w 0x202439c85210e7e 0xa5430c8c0303aa 0x91446b82b9051e 0x59c0f58057053e)) (q (w 0x189419288af04c2 0x1a6c34a847d0e46 0x1edc36186eb0c4a 0x21cc41b88750f5e) (w 0x17dc36088710f32 0x1c8c130452197ea 0x1484084824b03d6 0x1ebc06480b9016a))))) (q (q (q (q (w 0x2fd42fb86c110ea 0x31415a84e506be 0x235c14f81668a43 0x1e0e39188af04c2) (w 0xb8c34d84810a41 0x1e6437586250f06 0x2fd42fb86c110e2 0xd7c27286c3056a)) (q (w 0x19d215ac0c5016a 0x202c42c84830892 0x91415c874300e6 0x7ac34d8695176e) (w 0x112637582610c4a 0x1aa290c7211169 0xa7c23b802300fa 0x59c37582610892))) (q (q (w 0x21c43d787990a42 0x1b04175837510ea 0x1cd439185f713aa 0x11261af84e50d86) (w 0x148646e82211261 0x2d406282b50891 0x3ea0ebcbf103ae 0xdcc3b380a50eea)) (q (w 0x1dcc4b383b3076a 0x21ac4ae84b50afa 0x1e64175869b14ea 0xd6c2fb86c110e2) (w 0xed40ca877281f7 0x2d1407d419586b6 0x1d8c338880281f7 0x2a15ac7370e72)))) (q (q (q (w 0x112606c837381d6 0x91444781d5051d 0x59c0f58057053e 0x744312844904c2) (w 0x1cd61c68b048afb 0x1e0e122800f0491 0xae439fc7a30e7d 0x1a5423e82b50f06)) (q (w 0x18942be8a750d36 0x2f7c44880fb0dd6 0x26943d787b71686 0x1e64435895d10ea) (w 0x222c0ca86c110e2 0xd6c17585f70e6a 0xe2c14a40fb912e 0x7ac02b829f111e))) (q (q (w 0x1bac13081670c4a 0x69c3b142b5912e 0x2fdc4b381ef0e6e 0xe245b380bf019e) (w 0x3ec05a82b51122 0x26940ca87351116 0x1b0443a87e50f6e 0x22841ad82eb0bee)) (q (w 0x1c7c44b8ba5113a 0x33e36187230e42 0x3ee1068acd08a9 0x1d8a0cec19d0b0d) (w 0x75c06742b597ca 0x2b140ba8a9a819f 0x9aa0ebc4e506be 0x75430c87390f62))))))))) (q (q (q (q (q (q (q (q (w 0x15c14f88d5051e 0x22b40f58167048a 0x31405c80c904c2 0x1a5415d81d7016a) (w 0xf2c375862514ea 0xbac0d287730d86 0x1e6443a87af0f6e 0xd7c2fb86c110e2)) (q (w 0xad20eac89509ca 0x1a5448682bb03fa 0x5d437586250cbe 0x28ec5628bb917be) (w 0x1e640ea88e70196 0x21c43a7895d13fa 0x259c360887510d6 0x6942fb82eb0ee6))) (q (q (w 0x1c8438f890b121e 0x22541af84e50d86 0xcc0d0811683ab 0x64c0ba8ac483af) (w 0xa3e0f885b884d7 0x33c0ea8723120d 0xb8c17588d6819f 0xad62b386fc83ab)) (q (w 0xfda2bec6c30dd1 0x6944b3473586da 0x1e8e2fb835f05d6 0x1f723e8c56f0b39) (w 0x194446f47e79792 0x196411d47f991c2 0x207e27a8b2e8477 0x1152412cbb3126d)))) (q (q (q (w 0x12342ce484f8cba 0x115432b891a911f 0x229e170824a913b 0x1b92412c84f1049) (w 0x33c2be490f8ca2 0x14ec2828454819f 0x1fec38385670b02 0x1a543b1847d0cde)) (q (w 0x198c3278a750d36 0x20dc3cc86eb0c4a 0x21c446d83b10766 0xe2c1c6877310e6) (w 0x1e8c0d281950d82 0x24a449682eb09d6 0x1c8c390871f122a 0x656484835f0d86))) (q (q (w 0x6542fb871f1259 0xf8408686c0832b 0x1d2c3ee886b133e 0x2d9c1c487c5129a) (w 0x14ee0fe835f05d6 0x24a23d1c6c70dd1 0x1364275891f13ba 0x15f23fdc6c1155e)) (q (w 0x33e067889b032a 0x2c18d836f0681 0x65613080eb01b2 0x139405c80f91589) (w 0x2626051837a9213 0x24124cfc0b90226 0x19c434a40cf819e 0x27763b58ab293ab))))) (q (q (q (q (w 0x74e12581d30491 0x10945af49f18e72 0xc40ff824a93e7 0x1ec0318b9c9477) (w 0x16a558c5730ade 0x98c146828b08c6 0x169c2e741ed83da 0xfcc40b8a7a8517)) (q (w 0x1cd61848734902f 0x166a559c4a70d71 0x33c4604b4389ea 0x173c05a897e96bf) (w 0x149c4e7497f84c2 0x1b6c36e86370c52 0x6843f2896f17ee 0xdd44b3887510d6))) (q (q (w 0xbac1af84e50d82 0x2d9e47e8375871e 0x2ece2d186010b91 0x19c43a14be18442) (w 0x202c39c878d01f2 0x1a54241880f101a 0x8f42dc4be58d36 0xc40198be517e3)) (q (w 0x1d3c56e8ac5022e 0x1e6443589fd10ea 0xd7c27286c110e2 0x1e4c338878c9803) (w 0x1ce2601c1ab17ce 0x120c602c80f014a 0x300c0b6816b100e 0x28ec34d8695010e)))) (q (q (q (w 0x1e6443a87af10d6 0xd7c27286c110e2 0x5b45f881129477 0x28ec16d82ed17ce) (w 0x2c0e88c011477 0x1d3c05a80d901d6 0x1b0443589fd10ea 0x2464457835f09ca)) (q (w 0x301e0f585b897e3 0x149c29a8bf104c2 0x27f448c86330db2 0x1394360886b12de) (w 0x12da5f8c39906be 0x16cc3f78c09880e 0x2f9416d8be91212 0x1b5c56f85ce9213))) (q (q (w 0xc46024adf8c4a 0x5ac40381130906 0x1a540438c0302da 0x21d43a7886b0d36) (w 0x139436088710f32 0x8840ca4be586be 0x1cc4457857917e2 0xe5c34486d511ae)) (q (w 0xa3c60041958732 0x1394360886b13fa 0x12bc2db4be986be 0x21ac4fe8be917e3) (w 0x14d41af84e50d82 0x18cc36c852d0a4e 0x1394360886b12de 0x1ca44984be986be)))))) (q (q (q (q (q (w 0x12cc01884069803 0x2402602cadd022e 0x1d3c51d4c0b97d2 0x21ac4fe828f10ea) (w 0x28ee1af84e50d82 0x21ac4fe8bf197e2 0x14d41af84e50d82 0x18cc36c852d0a4e)) (q (w 0x1394360886b12de 0x101a606c39906be 0x303448047858f0a 0x1fa46044c0b9816) (w 0x21ac4ae89089813 0x2b1456e88710f32 0x1d3c08b80330062 0xd7c27286c110ea))) (q (q (w 0x5d40b8837c9213 0x8f411c8764981b 0x1d0c40584830d36 0x99c3b68671181a) (w 0x1e6443487cb1212 0xcc5628add10e2 0x1b0443a874f022e 0x302211cc35f09ca)) (q (w 0x257411c82678ffe 0x45c0188add10d6 0x139436088750e9e 0x207c47d423986be) (w 0x14b4544467191fe 0x1b04435896f0db2 0x30123b6c35f09ca 0x12c240fcbdf14fe)))) (q (q (q (w 0x16bc3ff87e9080e 0x2ab447d49098192 0x1d0c0e882ab046a 0x12c43c287e90e66) (w 0x16bc3d789090ad2 0x1a3c40f80c90172 0x28d42c08b8f0902 0x18a431b874f0b5e)) (q (w 0xc7400549098dae 0x59c1a38067146b 0x74446988ab0442 0x2d440485b3180b) (w 0x1d8c1348c0c9813 0x8145db82db05da 0x1ccc39b87b10f3e 0x1ebc43487cb0e72))) (q (q (w 0xe408a8c0510ea 0x1d3c2d783250ce2 0x2e4272835f10ea 0x242425a80b50192) (w 0x21d43b686290dae 0x20dc3cd886b12ba 0xd7c27286c110e6 0x1e12102c399072e)) (q (w 0x1ffc16d8bff0fd2 0x1db643a87af139e 0x21ac4ae84b317be 0x1d0c16d81d28967) (w 0x2ffc4ee479f8e66 0x12c43cf87e9080e 0x25743cd88750f5e 0x32405c887310d6))))) (q (q (q (q (w 0x139436085af0966 0x18a4259810906be 0x64c0d186d90c6e 0x1b04435896f0a5a) (w 0x1e7e2d7835f09ca 0x18640b7816b06f9 0x21a43e586951806 0x139436088710f32)) (q (w 0x21c34d461986be 0x18dc36c47b185da 0x1e7c54449098a6a 0x6560ca8c0b040a) (w 0x2ee440f81930965 0x21ac4ae88750e9e 0x1b642938a3a840b 0x242448c863317d2))) (q (q (w 0x1394360886b12de 0x2fa411c44b386be 0x25bc36c85271212 0xd7c27286c110d6) (w 0x1e7e60089188473 0x25fa40fc5b71231 0x364075800b0b4e 0x2776110897f84c2)) (q (w 0x22d251dc8d7115e 0x13941334c018892 0x2a2451d42678062 0x1b04435895d0f3e) (w 0x14dc296835f09ca 0x1b6c36e86250c72 0x21ac4b78195167a 0x6561af84e50d82)))) (q (q (q (w 0x247a3cfc7291251 0xe42194a3b89da 0x1b04275879e9807 0x2d9c0ca88fc8f3f) (w 0x1c94498419596be 0x121c21a4b67926e 0x2fe43b5880b0072 0xddc25b83b50e86)) (q (w 0x2fe6272835f03ae 0x1a7c3058acd0839 0x3ac2d385cf0b92 0x148449982611802) (w 0x2382290c8b511ba 0x148439288b913ba 0x1894318862d16ce 0x1a7e0d083e08a43))) (q (q (w 0x2fec4e789dd85d2 0x14b423085270a42 0x2fdc36d86dd0a6e 0x1f94272835f071e) (w 0x21ac4b7895d10ea 0x300611082608a43 0x207e05a84af103e 0x14b4602c725122d)) (q (w 0x21ac4b786d91817 0x246c1af84e50d82 0x2b7c2d3800a981b 0x98405a80d901d6) (w 0x64c2b54c0f8442 0x20a424285870afe 0x2ee4571878d101a 0x257443a874f17be))))))) (q (q (q (q (q (q (w 0x1b04439883710d6 0xdf2414c35f09ca 0x1f5c0f883b717fa 0x1d8c03987370f7a) (w 0x16b431143b78f96 0x2c33c86cb04ea 0x4c609a813108aa 0x1e3401c880d0909)) (q (w 0x161c0bb8569022a 0x21a41db81930b02 0x20dc43a874f0f5e 0xd7c27286c110e6) (w 0xede41480c90172 0x22412585b50961 0xedc01981a30b0e 0x4b4098807b0556))) (q (q (w 0x584031806700d2 0x1ebc41480b502ce 0x20dc435895d10ea 0xd7c27286c110e6) (w 0x18ec60286251236 0x1b5c60789190c5a 0xe6446b88af181a 0x1b04435895d072e)) (q (w 0x4c648d835f09ca 0x246c0988c0b0db9 0x1b04435896f0a42 0x2eba098c35f09ca) (w 0xede1a382ab863a 0xbca290c7271205 0x4c2179c0730f7a 0x1c9449441318a42)))) (q (q (q (w 0x23f2290c6c109d6 0x4c65af81950262 0x6561c7839511d1 0x654537837511d1) (w 0x13943608875134a 0x1ca4477456986be 0x1b643dec52d0b5b 0x21ac4b786291053)) (q (w 0x15a41af84e50d82 0x25bc4144ae3872a 0xd7c27286c110d6 0x101a414c3950ad2) (w 0x1db43f48193171e 0x1e6c43a874f0ffe 0x1c1a3b6c873106e 0x159c3658b8f8d06))) (q (q (w 0x1db4282850d08aa 0x21ac4ae89b10962 0x139436082050192 0x4b40458a3906be) (w 0x58402b806300d2 0x21cc10280b502ce 0x16b41af84e50d82 0x2b8c41486330dae)) (q (w 0xe541cc88d11152 0x21ac4b78909072e 0x15a41af84e50d82 0x29bc3de86dc80af) (w 0x21d44d2856900ae 0x1394360886b12de 0x1c9c479405786be 0x22e02b8395032a))))) (q (q (q (q (w 0x23cc296872511dd 0x15c0458a6f0dba 0x21d443589a512de 0x15e1af84e50d82) (w 0x1d8c045c1ef0e6d 0x1f944d28bfb065e 0x2dc06382e905b2 0x1b04555896710ea)) (q (w 0x8161af84eb034a 0xf84595810b0d81 0x22043f289a51362 0x18a417586db110e) (w 0x24b2085c39506be 0x814494810b0e4a 0x2a643cf410b872a 0x1c9c49645058c52))) (q (q (w 0xd7c08589150a0a 0x31c045410b872a 0x2cac1978763016e 0x26945fb8bfb13ba) (w 0x1152045c3950fca 0x15b454684898912 0x168c21286010b32 0x24a429d892b0ae2)) (q (w 0x247c26c8395040a 0x22c43a86c1155e 0x24b2282c35f122a 0x22c43a85050a42) (w 0x9a2282c35f122a 0x14241bd83790566 0xc39c87b31006 0x2dc06381ef08c2)))) (q (q (q (w 0x2cac1978b390db6 0x1f2c4d2896f0722 0xe54434887510d6 0x42c282879f0567) (w 0xd7c098805711da 0x7fc2de405796be 0x8841a0410b8806 0x15e02b88928263)) (q (w 0x7fe27283fb096d 0x2d0a02bc05711ed 0x201c48983918ae2 0x2f9416d8be702da) (w 0x364075800b03a2 0x8e411087b104c2 0x22bc43887990966 0x207c29689170732))) (q (q (w 0x14d41cb88d70a4e 0x25bc36d838f0db2 0x1394360886b13fa 0x1a45ce44b386be) (w 0x14162b7857308aa 0x129c07b842109ad 0x115401c8807086a 0x11ec249848d1226)) (q (w 0x21cc3cd85050b3a 0x2ac2282c35f0d82 0xbe62ce8b8d05f2 0x246411085a50b9d) (w 0xe421b83f907f6 0xbe423d84931226 0x21cc3cd85050c92 0xbe61af84e50d82)))))) (q (q (q (q (q (w 0x245c40f84b31236 0xe6429688d7115e 0x1b6c36c838f072e 0x25bc4fe8b5f00ae) (w 0xd7c27286c110d6 0x14dc4bf88ae8967 0x1394360886b12ba 0x2464110862506be)) (q (w 0xdd431c88d70c66 0xe6460788ae8a0b 0x246446b85050dba 0x25741ba86330c72) (w 0x1394360886b12de 0x1f2c5fc437586be 0x2e4097837a8a0b 0x185c31687870a0a))) (q (q (w 0x1f2c282c9cf0ece 0x149c29685370dae 0x27745fb8bfb0a6a 0x21d43a787e510d2) (w 0x21cc3cd886b12ba 0xdd41af84e50d82 0x7ac2de45098dae 0x12bc60082611232)) (q (w 0x245c46b82f9016a 0x15c284891b115e 0x1394360886b13fa 0x14dc259837506be) (w 0x273a17ccb5f0a5a 0x1f944ee8bf717f6 0xd7c27286c110ea 0x45c56e826686eb)))) (q (q (q (w 0x1ce2133c4e506be 0x99c05c80c903da 0x200c3a281ab05aa 0x7b640487970ebe) (w 0x5bc0b5c16b06f1 0x5cc1bb42d584ce 0x32439c826306f6 0xb5640182d50172)) (q (w 0xa1c0fb899f0b65 0xcc17081d30496 0xdd440482d503da 0x14d417c863d0c62) (w 0x1b5c29b852d0a4e 0x1ebc3db88690f96 0x21ac4ae88750e9e 0x12cc1af84e50d82))) (q (q (w 0x1b2c37e42f996be 0xe3c47c43758cf2 0x25bc5af82f90dba 0xd7c27286c110d6) (w 0x27f45f88be885f3 0x149c29686db0732 0x21ac4b786d90a6a 0x12ce1af84e50d82)) (q (w 0x2f9c0b688070ce1 0x8e43d8861905b6 0x14b436d83990796 0x25bc36c85350a4e) (w 0x1b04438879910d6 0x2752284c35f09ca 0x8841db450d85b6 0x22ac0b380671202))))) (q (q (q (q (w 0x142405a88d3076f 0xe641cb83cb0966 0x1b04435896f0db6 0x1a4a259c35f09ca) (w 0x5b440384830cea 0x203442a81ab00e2 0x8e43c687b10f26 0x149c29686db0732)) (q (w 0x21ac4b786d90a6a 0x139436088710f32 0x302446f407186be 0x12bc2db80b5076e) (w 0x12cc03880b90192 0xe641cb83cb13fa 0x1b6429a85270db6 0x1394360886b12de))) (q (q (w 0x2df447f407186be 0x2b7211cc9011206 0xede1af880702da 0x12ce25785b70471) (w 0x21ac4ae81ff0ce1 0x7fe1af84e50d82 0x14b403884b30472 0x21ac4b789fd0db2)) (q (w 0x1c61af84e50d82 0x1fa40d583b7080d 0x1e343ff82670f26 0x6ac0b68112876f) (w 0xd7c13383b70062 0x6ae272878d0f26 0x1bc17686750d31 0x99c42a81ab010e)))) (q (q (q (w 0x21c43cc84b70f1a 0x257443a874f0796 0x13941af86c110d6 0x13940d584b680df) (w 0x14b4293806e8357 0x18dc31986290a6e 0x1b04435895d096a 0x19c2037c35f09ca)) (q (w 0x1e343f884231806 0x12bc439879b05db 0x18dc314852d0a4e 0xd7c27286c100de) (w 0x8842d185ce80df 0x12c41fc890111a6 0x1b04435895d076f 0x18e4037835f09ca))) (q (q (w 0x7fa037c6250c66 0x21ac4ae84b50a5a 0x7fe1af84e50d82 0xbb2203c399132d) (w 0x14b429384af09ca 0x1a8a176c63b0c5a 0x234c33e86050612 0x12ce25883fb11f6)) (q (w 0xac615c82b10489 0x7fc17684b31205 0x21cc3cd895d0c7a 0x1b0443580710c4a) (w 0x1ce20ffc35f09ca 0x44c14381f71312 0x21401981d30496 0x1f2c40182670356)))))))) (q (q (q (q (q (q (q (w 0x21d43a787af10d2 0xd7c360886b12ba 0x14b411c41ab89ca 0x7b616a81ec83a7) (w 0x7b401982e113e1 0xeda0f6c35f1006 0x7fc0e986dd072e 0xbe4038862500de)) (q (w 0x1b04435895d12de 0xd7c5af805709ca 0x2cbc494406f91fa 0x260a038c4d909d6) (w 0x18c41bb88db0762 0x5ac1ee41d38c2e 0x1de4418416b876a 0x5b40bb858083ef))) (q (q (w 0x1be037889283ff 0x27745fb8bfb0a09 0x23a429685270a6a 0x29bc20386dd0db6) (w 0x26944ae896f0f36 0x21cc3e587e50e9e 0x1b04434887510d6 0x6541af84e50ad2)) (q (w 0x1b0426c8ae68473 0x814045892910ea 0x65411c88ed122a 0xe54472408b86be) (w 0x28e2102cb5f00de 0x8e61f883f7060e 0x1b6c31c88d106da 0x2694537886b12de)))) (q (q (q (w 0xd7c27286c110ea 0x2e406481ec84cf 0x1f2c31e86310356 0x1d3c3d787b710d2) (w 0x1b6c203895d10ea 0x1b7429a85270a5a 0x1394360886b12de 0x1cd446841ab86be)) (q (w 0x29bc13388f30356 0x1b0443a89a5040a 0x22c1e5835f09ca 0x6ae5af805700de) (w 0x25bc0f6c6290db5 0x8161ca886b0566 0xd7c10280710d81 0x25bc0e986da80e3))) (q (q (w 0x21a443582b30f96 0xe54038892d0ff6 0xd7c04581ab11da 0x224c0378b5f00ae) (w 0x168c2e6405791ee 0x1c62d1897c80df 0x1b62045c42516d9 0x22c47d41ab96f2)) (q (w 0x179c48189010117 0x15c2fb85fb0be2 0x74e31285c680af 0x816255831d0d71) (w 0x25ca133c9c50db9 0x137c59642878a5a 0xae617589aa8567 0x22aa16ac0d9068d))))) (q (q (q (q (w 0x2de436e42e186e6 0xb3411a42ed8a4e 0xbe631e8bcc859b 0x1b744408a651285) (w 0xcba1b9c4db0a5a 0x12ae36d83b792ee 0x1a4a259c63303fa 0x1b6a282c6db1372)) (q (w 0x18f4284c9611106 0x26e434a452185f2 0x15a64e286e08a77 0x268a2d6c6b30989) (w 0x12445cc46198ae2 0x1fac3a946718616 0x13ac26e803d080a 0x1a92216c42d0022))) (q (q (w 0x18bc5e6473588f6 0xc406081168ea7 0x20e423689d88183 0x14f42b7859a8edb) (w 0x1e1e0f082348ef3 0x130a3c9c029083d 0x13f435b854d01c6 0x1e7e0be81048f2f)) (q (w 0xcca3d8c1fd1411 0xd4c3d847bd9466 0x1fee1098a9c8f63 0x9fa17ec31105f9) (w 0x4dc1c1427f83be 0xc7c40843118642 0x3c00887bc9023 0xccc00c8ad2801f)))) (q (q (q (w 0x45c3be894d12ba 0x9fa007c0c7001e 0x25c436d4019858a 0x6941a78b4c84ff) (w 0xe7c1c788e68f7b 0x20a627f84c4903f 0x10da41cc60d1435 0x86c5a848a98072)) (q (w 0x24262738afe91df 0x130a494c6c3121d 0x1cec1f049438d6e 0xd641758bb68e77) (w 0x161c5e3869a92e7 0x290435685c692ef 0x25da4bec6510dce 0x11fc26d871d033e))) (q (q (w 0x32c3d849778a5e 0x16dc50284b08f63 0x26260d289b292ff 0x267e36385430dd1) (w 0xcc24d5c6350d29 0x17e434c49b393c6 0xac20e469988fe 0x27562088a80938b)) (q (w 0x10d24f1c5a90d71 0x13024f8c421005e 0x27142e34a058942 0x2bf44dd8580938b) (w 0x84c1a049bb8a5e 0x28ce4e085849437 0x412520c5591689 0x134c2678189014e)))))) (q (q (q (q (q (w 0x2b8e23f85849563 0x13b4573c3fb15a5 0x2d0e0f58346965b 0x1b025a6c3f90b6d) (w 0x6644c64b5f8aca 0xa8430f8280931b 0x2de610a80670552 0x1b6a4dfc9bf0db9)) (q (w 0x14242df48899112 0xfec3d8450983fa 0x2e360658b688f63 0xcc2593cb270dc1) (w 0x2e663b18737016e 0x2f1e05a851f0985 0x30c0cb8b1913fd 0x148c40149ff869e))) (q (q (w 0x2c6636e86db08c2 0x1cda5f2c7990d29 0x16025f3c0b90192 0x6945f4c4df0a5a) (w 0x1bc621286f097e3 0x12a408281870e01 0x15c426784d50d5e 0x2ff624e86aa97f3)) (q (w 0x1b72600c1eb0b99 0xaca601c331178e 0x1c541f04c0592ba 0x18c436d4c09834a) (w 0x303618286a29817 0x19f437e818b0dfd 0x15c439286fc981f 0x2db62ff8b6c9823)))) (q (q (q (w 0x29e65c98c0f14f1 0x168c55682cd15c9 0x304e0d6807a9727 0x95260ac3051599) (w 0x2b9260bc30f06c2 0x304a60cc6770b52 0x19241404c13837a 0x304260dc2a90542)) (q (w 0x195c3754c1d8cfa 0x17fc0384c1f8ab6 0x30862ff8a2680e3 0x29f2611c1f30e71) (w 0x281c19b4a7d8e3e 0x130c26080b507f2 0x16e422e8404866f 0x5f40934a078b7a))) (q (q (w 0x109430c417d8256 0x1a1c1e086fe8c33 0x309e4a885b8984b 0x2da2294c5290db9) (w 0x1c341d583570186 0x253c5524c298a66 0x12724a7c2010d82 0xfcc12781bd159a)) (q (w 0x18b436d424f87de 0x1a9c308824e9857 0xfcc60986810d46 0x104459b424f8612) (w 0x234c0fa88c0966f 0xc741b189ea83eb 0x27e610889f893d7 0x2aca57bc47715ed))))) (q (q (q (q (w 0x13a408b4ab38d9a 0x279c5524c2d8072 0xbac1a683da93cf 0xcba617c39f154b) (w 0xc641c14c31929a 0x874105800a9867 0x30de1a783dc986b 0x96261cc533137d)) (q (w 0x24ea12ac255012a 0x1ec261dc7150e3a 0xd3447c47b18be6 0xd4c44b4c3d9182) (w 0xd3c4464c3f869a 0x1b7261fcc3f1186 0x1b343804c418a5a 0x13fc2644c438ade))) (q (q (w 0xd646164c4581c6 0xb9c4814c47834a 0xf0434086fe9893 0x130c06e800a9897) (w 0x313e2128442989b 0xb82628c51f0dd1 0x2eac1a083430412 0x1b246194c539156)) (q (w 0x2c06c88b698ab 0x14dc50184b498af 0xc6c4fd4a03818a 0x3b435984c693f7) (w 0x85412e4c59951e 0x106181804118b7 0x26f62c389bd0dc1 0x107a62ec1990a66)))) (q (q (q (w 0x317e26284c308da 0x147c2db88410dc1 0x210626284c307f2 0x31864b7851f0dc1) (w 0x318e2ab854508a9 0x2a3c20d8c590b4a 0x31964b786dc98b3 0x26f6299819f1379)) (q (w 0x319e10482190015 0x129463386b70689 0x31ae59186de98d3 0x13a423f871118b9) (w 0xfbc1e08c1298db 0x26c24e4c6f87ee 0x31c635186a908d2 0x2c62639c0290839))) (q (q (w 0x4dc0b24c759856 0x31e625284c698ef 0x31ee2d582310bbd 0x2392037c02900dd) (w 0x156c3764c7d86ae 0x954029825898ff 0x95632586e680a7 0x1422307c60f152d)) (q (w 0xd6415c45098c66 0x14b41cf8b8c8573 0x80c2de4a978e2a 0x152422a420387fe) (w 0xd1a640c53d171b 0x11fc2184c83844e 0x321e32786e6990b 0x142644c40f0989))))))) (q (q (q (q (q (q (w 0x9dc1c34051812e 0x323604980549917 0x323e07282190689 0xcba1fec3fd0b65) (w 0x35c05947ad8f5a 0x2a362d48a8c8167 0x21fa5ddc72d1775 0x8ec3fc487f8d96)) (q (w 0x1fe63288c208477 0x5ea60cc6051831 0x2ec45da417b80ea 0xb5618e82d4976b) (w 0x312a57ac5a315e9 0x1c8c40e4c218e4e 0x2a1e1d28a86903b 0x27720ebc35903ad))) (q (q (w 0x18045c949dd86b2 0x305632d8c149727 0x2d4a5f8c71517e1 0x183c55c4c4b8732) (w 0x200618f88008c1f 0x1dca067c237019d 0xe744ff477386b6 0x2ae60038b7893ff)) (q (w 0x9aa4dec3a51379 0x17e45ff426b89d6 0xa1e38a828696f3 0x205a284c39f0a11) (w 0xbbc444472f8e5e 0x1994228866c902f 0x19b638c87728ccb 0x14223b9c7151379)))) (q (q (q (w 0x1c4c40b45098e26 0x1b0c2a186e4902f 0x26f635985c69113 0x188a433c13b10cd) (w 0x2ffe13b86490cee 0xc7c2d5820716c5 0x1d3c3cd8ba096c7 0x6a25d0c87510e6)) (q (w 0x13dc2cd47918f22 0x1d5c3fa4c918ae2 0x194c32284548eaf 0x16ac61282349927) (w 0x32562f185dd0d5a 0x325e0fd81ef0e71 0xa9255ac35b1569 0xe7c6184c9980c6))) (q (q (w 0x1d9c3ba80fc9863 0x240c49489049937 0x327638487190e1e 0x15c45bfc4a916fd) (w 0xb0404a898a993f 0x11524c5c3f707e2 0x328e2a38ca18c8e 0x1ba4652c6e7183e)) (q (w 0x151c3744ca78e5a 0x11543628ca69953 0x1cb43768c7f0a8e 0x11543638ca898ff) (w 0x31fe63f86570c8e 0x2d344174ca78e5a 0x147c29688fd1322 0x21ac4fe896f0db2))))) (q (q (q (q (w 0x23fc437870d0d82 0x234c10f8309128a 0x1c0a3800505c2 0x230448087270be2) (w 0x1954163834b06c6 0x306c1a48b510c4a 0x19c17082a90542 0x234c4728309043e)) (q (w 0x51c47b8397072a 0x329c4828007000a 0x6f402f81669953 0x1b4c09d838280bf) (w 0x32b6106800a9957 0x11cc6514caf81b2 0x32ce07a88fc9963 0x19142e44cb598c6))) (q (q (w 0x211e3688846996f 0x304265cc6c508a9 0x1c0c3a44cbb8cf2 0x32e437347038696) (w 0x1cb42a3855b1962 0x1a8c308849c8e93 0x1d244824cb98d4e 0x32f64b786d88e93)) (q (w 0x32d63a483cb1969 0x9ee1dd827b06fd 0x240463885a51415 0x234c0fa8201049a) (w 0x7ac33d82d10542 0x187c65c81f4849b 0xd2c197824d04e2 0x28e433d845107de)))) (q (q (q (w 0x2ce41ca8887134a 0x114c2ae827b11ee 0x1b5428f8cb508a2 0x1c340a9815b037a) (w 0x6b453d81c111fe 0x54e39387491826 0x192413b8c990775 0x23dc46983091306)) (q (w 0x2ada0adc3950752 0x179c44088fb1362 0x1a9c3518b39092e 0xc4c0ab867911ee) (w 0x1d243868c630a3e 0x1c9c381854d11fe 0xf0c1f9424d82a6 0x234a13dc72702a6))) (q (q (w 0xc3c18488c116de 0x23fc3a4851f04f6 0x26944c3427b8a9a 0x1b844698901110e) (w 0x93431286490c8a 0x1c34381827b00f6 0x56c2a688ff0a3e 0x1d240a9872718c6)) (q (w 0x18f41fd8c6a82b7 0x1d241e58cb2849b 0xbfc1e083f284f7 0x54c393827b02b6) (w 0x10fc45488fa82a7 0x56e23d85e707f2 0xfdc1f883131471 0xb466078a7a84f7)))))) (q (q (w 0xbfe5358a7911f5 0x1a9c23d82b50afd 0x25bc41b86d90c4a 0xf0417f886b10e6) (w 0x21bc46082d107e6 0x9ec1a5836306c2 0x147c36586790e1a 0x318c0a988e50e92)) (w 0x30820a9c54d11fe 0x318c0a98c130d96 0x2a7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222653386473476),(7,26599504230245090805882885),(12,128654404575399),(15,4706086072897311371056559204647076),(32,8560118007651766509701),(34,8560248627436069265541),(40,941344691298836612),(41,574464631308560197744541761668),(43,544757697216952384430357348393),(47,8117436673481881297029),(55,1044961018638409861),(56,132506520559789),(57,222654191878160),(69,132506722279496),(82,1878015339741216787),(86,119859250946199),(89,959369535638675603),(96,693273020434064477219677478917),(103,544757697216916351233681227817),(122,995364242830393397),(125,584378428746742609997659922589),(127,7859155233203050152083),(133,13134550210373489074181),(135,148569731631219238543001026568),(143,109961968525449),(152,1031425481885761709),(158,7121285482900595490973),(159,986391133604241540),(169,9445818454759817355421),(171,1085473625619038365),(173,99140514332498570898645017),(174,37782510914144219571716116),(181,792376530542142374160386949151),(189,1126002723126517919),(190,7969822189595405746312),(202,864790092890742843),(206,871548476862218111511825719313),(213,38690238400125904175669316),(233,1044961022799544429),(234,864785694038827049),(235,84628054292737532555853841),(241,137453047701667),(246,14020102025498623565884),(250,94569274712101),(251,2875671),(255,106390194929469984315006999),(257,13134550210372683866117),(258,1126024166354886803),(276,4706083584322330994628697533776004),(284,1153027619828375712),(285,1139541005369638956),(294,309516445619311729872514547757),(295,5192893616968651549730334192246941),(298,1153060609606901989),(301,70125113957525223174881433),(304,7084364968207005712532),(307,316950432383413984063329271840),(309,316944085707319438597301674004),(317,1153054008711512224),(319,1445725857519599676),(323,309514329408709984077557989401),(325,1062975419295498403),(327,13134568226422339739683),(331,8855464037671833509925),(341,12148170884),(344,89464606297072073175277604),(345,12544348973407934816276),(346,140754267521119),(348,792320314938127971691268382745),(353,131403519107230),(358,131402915176610),(362,99516809453715),(368,815240602996326428),(374,38690238323562511285649468),(377,33852284353152725176008720),(380,13134644787616005070889),(381,106114751733918),(382,132503030800542),(392,1126004372997906579),(403,402930215322636887598932415459718156591125),(404,837755300986986549),(410,3394583746320766631961),(411,36558151411985504444145695785744769060),(441,38690238368603455361720380),(442,140753663516894),(447,104466155389082),(450,1085495067035574462),(456,1153045214430568608),(471,15705301196),(475,1715904447135522852),(478,1139529467276009620),(510,15089819498399544918034),(515,14020102025496744124445),(534,3579069212452561485833),(548,99516675235989),(550,222658218901580),(557,1531272257522475028),(570,995408229403304106),(580,1053966022494265545),(589,15033442429),(597,38690238400108309841879076),(601,316950433158339364745715818537),(604,9445818464106203160752),(642,316950433158379923533862666300),(644,309519165813126850280675516457),(646,911162558709718158708312498217),(656,38690238382116451589136425),(660,14020102025497146785821),(669,115154907193743536816980016),(688,8154447256869483479180),(690,1697927436652347484),(692,2596457946921626782605488106635296),(694,123709756735686),(702,17181941980),(705,106390194929469434022330395),(708,4722929479556069236765),(711,1126032413967524030),(712,8043699254927503499411),(726,1022435876964696212),(729,224852409729028),(741,1062975419295572137),(775,70126147164348933305843845),(780,123709555384521),(781,1860047126492176426),(818,1135039063399366828),(822,4169360513163856257056),(824,9445818464105129156753),(837,140754267496638),(844,911162558709727160407928733737),(847,792320313167218020418461048849),(863,121510733480134),(888,1157552662080200854),(919,8892344074403394863264),(921,213857293451268),(922,8892402629997260832849),(923,216056316706820),(924,218255339962372),(925,21269757464107774800830190233114116104),(926,220459195646028),(927,207187025617731600),(928,3318039),(929,213858098855952),(930,224853215133712),(931,1878060425221546020),(932,1085489019184455804),(933,3481897),(934,3514653),(935,3547417),(937,13134563722822712401961),(938,3252489),(939,2679049),(941,3219725),(942,3285261),(943,3350797),(944,1896038535417593891),(945,215507366297616),(946,1860009738398629923),(947,220455168622608),(948,1932095923363209242),(949,39035750039568),(950,1130522268021661844),(951,3481929),(953,37782916796574630708518941),(955,990912329042010260),(956,9445746396066469290144),(959,3449113),(960,3121433),(961,89464347826477860678582277),(962,441055131074998500295708946842028263940121),(963,98417969004711),(964,3416349),(966,216061149134924),(967,3547421),(968,29015916919841163728584720),(969,1026932878649893013),(971,1013427026160492697),(972,3481969),(973,3514697),(974,3449161),(975,88520887820434),(977,140754468700379),(979,3350823),(981,38689463564815015111753748),(982,1337602078436401188),(983,3547433),(984,3726625148993387438105),(986,3416365),(987,3547437),(988,167678610489360),(990,29319587364914252795289608),(992,1265542285173751828),(993,38690238328066110912954388),(996,140752321208510),(997,3383611),(999,14647165196274395291652),(1000,9445746396616426389664),(1004,3350847),(1005,1139532766214004890),(1010,3547457),(1011,1445708812404367385),(1013,3219781),(1014,3252549),(1017,3252551),(1019,257522056795260124798828969992),(1020,139104396026052),(1021,842274297536159913),(1022,3252585),(1023,213862125879372),(1024,8043699254927503499427),(1025,217710416576588),(1026,792320313167227029267520266281),(1027,4722695268184109531156),(1028,224307486343244),(1032,1126004372998037667),(1033,132503030833310),(1034,49872027436782731624218644),(1035,7707625168552931266524532009476126),(1037,4169401060404647886880),(1038,1139539913710510249),(1039,837768495126552637),(1040,72845824331028637758603404),(1042,9335119983066211024996),(1043,8412471988114417819676),(1044,7859258841836089974932),(1047,990909029164671124),(1049,138004683096230),(1051,3514721),(1052,9335137994716478775460),(1054,1878058225996693540),(1055,132507191951564),(1056,35893476559417857852318040332864102460),(1059,1058448728179105946),(1061,104466155454634),(1062,1067470223769706644),(1063,1139541013557977306),(1065,1126029114828538034),(1067,109961364119641),(1072,123158725328985),(1073,13423018073),(1075,8191345281055680061597),(1078,1697927436652216380),(1079,15033630809),(1083,7121298991500185829529),(1084,8302025743848535744672),(1086,12819243169),(1087,15839617194),(1092,1153060608667246805),(1095,77380144799411771899748512),(1102,76473302901278406085574720),(1107,732891937394493123879929782280),(1143,1031430429688012948),(1156,257520847316002153662985404445),(1159,9445872513900143747292),(1172,1153060609002873052),(1182,792320314938127972792055300141),(1183,16107995241),(1184,8449599696438547857609),(1185,990910679572963476),(1186,9445746381771072995485),(1187,123706736386205),(1188,16846241996),(1189,2056396),(1190,3416373),(1191,316950432826297986812106678317),(1192,3088741),(1193,3121529),(1194,77380144857964064948953233),(1195,3449141),(1196,3911115109376611991556),(1197,105565935583377),(1198,3416405),(1199,139103926198485),(1200,3481957),(1201,2924853),(1202,1391671665465532452),(1203,316944085375287054670485651488),(1204,1126024166354862227),(1205,9445602264933125718185),(1206,77380144799411771899379857),(1207,3416445),(1208,3121473),(1209,89464679944441726964629529),(1210,3514709),(1211,2292179711696774761222180664901661),(1212,11363649245956555579433),(1213,8892375604550803234980),(1214,1153060609002897637),(1215,32644834507276465109377092),(1216,123708011561121),(1217,9445818439365110898848),(1218,1085497268139204784),(1219,11363757354887600840749),(1220,792320314347832162432544219161),(1221,9445602261633181343881),(1222,871548477895258300936769216537),(1223,1711489363026616428),(1224,959366238378950813),(1225,21762362033678585266511876),(1226,123706736386201),(1227,14020102025496744132637),(1228,990910679572750483),(1229,2793781),(1230,1711498159119638588),(1231,140754468692181),(1232,2531609),(1233,122060287942854),(1234,3547445),(1235,128657961754781),(1236,122060287942806),(1237,911162558709727164258098479149),(1238,10403119255),(1239,130857253019814),(1240,3449209),(1241,1445688469493293076),(1242,871548476862227118711416299549),(1243,117110337872019),(1244,3121521),(1245,316941969976567254487658635289),(1246,1062977070777917636),(1247,316950432568012046783952158752),(1248,2892097),(1249,97021019827457707991564320),(1250,584377824689863854081204355237),(1251,17181941996),(1252,1153060609606721693),(1253,1139541012685430957),(1254,7859015605118302519324),(1255,3911115109377417396240),(1256,8449514108801221181593),(1257,833265447134036008),(1258,7969952822025367265413),(1259,3449189),(1260,1130524467246309524),(1261,69219378967641615043338372),(1262,96718788228420167501291537),(1263,3088725),(1264,8707894651364149108900),(1265,137454725775538),(1266,1153060609606852781),(1267,2535454723157394452398348460916762),(1268,7121258459103539544200),(1269,106115020038291),(1270,101167217713299),(1271,2318615),(1272,99139259629591258188087369),(1273,132506722255049),(1274,1026943871617933408),(1275,1153060609606951085),(1276,125906430894243),(1277,101167217844387),(1278,3416421),(1279,26598766346961997491544072),(1280,131956697014313),(1281,316950432973813390957628071961),(1282,120960776315076),(1283,881511234799957217769599303684),(1284,31435797858558812415623188),(1285,8560320698775009566884),(1286,1607855444104937564),(1287,118761350307990),(1288,3088681),(1289,140754267545790),(1290,140754468831452),(1291,1153060609606656197),(1292,72846340749793457857699976),(1293,828761849185280169),(1294,2596309379608474481973849087016980),(1295,101167217877155),(1296,9335097462319832473764),(1297,9335097462319832539309),(1298,99517413482644),(1299,129757943210180),(1300,93394242224479938277670944),(1301,105014837387408),(1302,12550824068),(1303,1126025815018324131),(1304,1135001668459929653),(1305,97021019827457707723063328),(1306,99517816127620),(1307,792728653582860397),(1308,12953575568),(1309,954873078138699801),(1310,131956428775489),(1311,1153060609002938588),(1312,1139548158973681773),(1313,1022438076189417620),(1314,797232253143072912),(1315,1139529467276009625),(1316,9224214307853240131738),(1317,58337459977440638203617416),(1318,1085473625820496032),(1319,140754267414718),(1320,139104999973054),(1321,105015911235728),(1322,12819325072),(1323,102266124607541),(1324,21269432995074136129253292100850810900),(1325,9297996750854388424749),(1326,122059885191318),(1327,16980476097),(1328,8707908163813708046537),(1329,959382182505381981),(1330,3449173),(1331,1715922041469313044),(1332,9445818460806795616425),(1333,13872528052565297266729),(1334,31435797858561011640344612),(1335,11363577188362517651481),(1336,1531332181376041045),(1337,1603343596999450660),(1338,111225344855152483302383633),(1339,11363487115820214427684),(1341,132504104607902),(1342,16980517054),(1343,178677753790540),(1344,7969952822025031721093),(1345,129757741392035),(1346,122060489294022),(1347,85838345315541998721253396),(1348,17248559200),(1349,999917878626214041),(1350,15772483782),(1351,8560320698775009304709),(1352,125908377215140),(1353,1139531116543770772),(1354,8560262138234817290393),(1355,37782510914149167575506969),(1356,1697927436652347452),(1357,283758665448800272),(1358,102816686710948),(1359,869297544567750809),(1360,9445602264932320223377),(1361,121506639339669),(1362,792320314938127972792055275561),(1363,1697890048626040868),(1364,309517654397435780977037541401),(1365,38689463546785221493301268),(1366,15369576614),(1367,13872528061361390288921),(1368,972892981521744021),(1369,15168397490),(1370,113643749878685704527552553),(1371,13872514550564118929464),(1372,56221544649715656646959237),(1373,9335110950025413558412),(1374,2629913),(1375,8560320698774203957381),(1376,3514649),(1377,3088665),(1378,316944085375246506878595940372),(1379,911162558709718157057434591277),(1380,693275741587177865995402526740),(1381,128655344099495),(1382,8707786537483153735837),(1383,8707894651364686012580),(1384,107603843818135622947414052),(1385,12544182333623511719961),(1386,8117490725474308169876),(1387,1062975421308805284),(1388,990878239079800859),(1389,693273021061321334668216442900),(1390,693272114366956623696335413268),(1391,56496835052256629158711927204013907988),(1392,693275741144415467583658205204),(1393,871548477452536443167740338208),(1394,130857454813385),(1395,102762421305909870531616793),(1396,10957852425724612870180),(1397,2793753),(1398,1697914240901873700),(1399,871548477452536442068228710432),(1400,693275741587213894793495289881),(1401,316939249118606273941963350048),(1402,132506990715044),(1403,1031448573240443021),(1404,1031423832416952468),(1405,1031430429688086697),(1406,1531277205324406809),(1407,257520847869404475874271952925),(1408,279805884196725646422773596185),(1409,185270796533776),(1410,257520847758724011432014643229),(1411,1445714860993978404),(1412,13872528061362195595289),(1413,1004422576154566802),(1414,77380513734289947086135456),(1415,1603389776219381796),(1416,959367887847833753),(1417,316939249118606273941762023456),(1418,45037209615550550188163125),(1419,34155991763765506775162905),(1420,119697676243873786449633340),(1421,2048741265551575773503484044935176),(1422,38689463546783022268579860),(1423,14020102025498623516732),(1424,871548477452536442067221741593),(1425,1715930838636208196),(1426,106114751766686),(1427,2596457948433374528592112544874544),(1428,316950433158370914133973893168),(1429,11363757331797856657428),(1430,12544240880419003080729),(1431,1013430876934512800),(1432,16107765865),(1433,10330559516384881221640),(1434,14020102025498287677499),(1435,65289853477488417613971589),(1436,14020102025497213886517),(1437,38690238400132501245231160),(1438,4612194980716524044344),(1439,70126147164364328548991108),(1440,120960574890132),(1441,99517748903973),(1442,139104999932013),(1443,217895582867795192449450803208),(1444,21269432945554116374103402128552935432),(1445,102816485245076),(1446,1603389776487841893),(1447,217895582867795192449719279624),(1448,869294245227561108),(1449,14020102025497549439005),(1450,120960574849172),(1451,1139527816867717268),(1452,131403183644834),(1453,27808540860932401333182484),(1454,137453047791779),(1455,38690238400132501513895992),(1456,3088753),(1457,842268249416843427),(1458,6899875012220888047756),(1459,1157550456076796000),(1460,38690238328050715803951124),(1461,1153058958460067984),(1462,16175112390),(1464,127558516859049),(1465,911162558709718157058575507504),(1466,140752388079803),(1467,911162558709718157057434427433),(1468,7646785367382470208435624027168793),(1469,9445602261633785397393),(1470,132506520920257),(1471,122060287451283),(1472,812122821504678280811744927769),(1473,138003340689595),(1474,122060287918281),(1475,9445602255585867448464),(1476,1153054010657718447),(1477,111229919737759704090804272),(1478,1053966022695665877),(1479,137454725873854),(1480,1153054011328954544),(1481,125907571638434),(1482,1071984269562937545),(1483,10201014325),(1484,51176494920960784571348086944098811908),(1485,995415926924337330),(1486,544759510605740353169678114956),(1487,1085473624880840848),(1488,62642465729597196390303055941063671833),(1489,1085473625820471456),(1490,123155503587413),(1491,1711498159119638620),(1492,940887628976264169423820005468),(1493,101167217746067),(1494,1139541012484030637),(1495,99517815996548),(1496,139104127500461),(1497,129757741654180),(1498,9335119983066211024940),(1499,732894658104826098746225098777),(1500,693275741697817789794676277265),(1501,1139543211641413805),(1502,13134536690777708634148),(1503,99139259480963673854910532),(1504,70619943362116930723917523280567279664),(1505,128457186454244464937205808),(1506,1837526928593756245),(1507,972894631594008597),(1508,1878054376631935001),(1509,1008892082800304153),(1510,13134568226422339772457),(1511,139104127590618),(1512,250093207523047756379608817689),(1513,33853834064321745101848592),(1514,93393356740225405496360968),(1515,6003873047657843363565381251047449),(1516,1445688469493293092),(1517,139103993372892),(1518,1080969475564830879),(1519,12544222869320035377172),(1520,1062975419631181997),(1521,828761848849531013),(1522,128453091209504457738747952),(1523,1769961385082691605),(1524,871548477895258300936567914521),(1525,12544213862120780636180),(1526,693275137234948523123475161108),(1527,1139548160047939757),(1528,106390084249006641368277017),(1529,1157564204535250996),(1530,141304223629376),(1531,792320313167218022068265541673),(1532,1153045214162108568),(1533,792320313167218022068265410585),(1534,5192893616968946837254800386949264),(1535,9224457533572756496557),(1536,1044961022799544357),(1537,63144577316795908696809209310506057781),(1538,15385147560759205765140),(1539,1603372184301797477),(1540,792319407653467450361688490009),(1541,14020102025498220527661),(1542,77380144857966264442003625),(1543,140754267545759),(1544,137455128658145),(1545,106114550341789),(1546,8892253976570713374877),(1547,72846340790325854235574436),(1548,16175161545),(1549,596743320480203008157689331852),(1550,16779190497),(1551,1139548160853123229),(1552,137455128289455),(1553,14647169687227289714692),(1554,140754267152559),(1555,1697916440126726180),(1556,563003283292266521),(1557,14020102025498220863548),(1558,693275741144415467583859531796),(1559,792320315381066004992599957545),(1560,15385147543165073793060),(1561,1126004372998103194),(1562,125905424130194),(1563,792320313167227029817074647065),(1564,316950432568012044583049625629),(1565,1135039056150536257),(1566,105564391022645),(1567,864783497632882741),(1568,14020102025497549643836),(1569,140752589643966),(1570,8117526769666905841817),(1571,84628386370172851560062996),(1572,131945757810733),(1573,14020102025497549430813),(1574,66498890031626628634001540),(1575,1044953874296242312),(1576,140754468946013),(1577,828761849185247260),(1578,1139515171880214682),(1579,68915450169053607925415964),(1580,8560320691625230835845),(1581,70124486732196270763475077),(1582,2596457946921811353640012016230425),(1583,68916741670855888258367620),(1584,15385579923368548597820),(1585,128657693253789),(1586,1878071421747036220),(1587,99517145063570),(1588,7859263336088862007444),(1589,37782916828106975731023932),(1590,309519165960682791220285775897),(1591,1153027619828400285),(1592,633898146676441619514149699745),(1593,954875284611965077),(1594,119697676243873786114089020),(1595,8117409651884117090444),(1596,990909029164417171),(1597,130857454346403),(1598,12080062489),(1599,1153060609002578077),(1600,128657961754837),(1601,564555368375286569070513782916),(1602,812122821762973238486863757380),(1603,1153060609606901933),(1604,8449581680390569533588),(1605,9224430485583491866778),(1606,900812295256481924),(1607,6789217068525546578053),(1608,1153045214430232729),(1609,132507057823962),(1610,9445804950007242563752),(1611,1787958191875989522),(1613,207182077077110800),(1614,125908846387265),(1615,123709554892947),(1616,1139543212782469324),(1617,9335137999114190028957),(1618,9445872513900143681693),(1619,139104395731101),(1620,8892199940521204949053),(1621,986392784549593245),(1622,815246651384021124),(1623,6678500568138639384708),(1624,1139543212782493853),(1627,8892389116999154548900),(1628,5192893617573557321014703040045200),(1629,137455128633569),(1630,1878071421747167324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2354810,get4 s2354810 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2354810 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ea168c35f1181 0x1c9c0a942ff8072 0x68c019811482a7 0xeee03382a88347) (w 0x31bc13d81ad14f5 0x19f4382427b8e4e 0x29ec1f18577087f 0x144c37e467b8e4e)) (q (w 0x1b5425c855d0a1e 0x1c9c13d867b0cfa 0x32ea0a9c1530e92 0x54e0a989a70d96) (w 0x144e39386790e09 0x115233dc6470dd9 0x61409a81830a26 0xfca289c15302c2))) (q (q (w 0x29ec5cf47039472 0xb3c35345138a26 0x29ec03d8a4d07ca 0x22a610883468e93) (w 0x6140c18727087d 0x11ac23b81610e92 0x9ec0a981670a26 0x23940708892830b)) (q (w 0xdb223bc35506be 0xdb2069c0d301b2 0x34c00582e101be 0x61413d80d3828e) (w 0x4d40b14513861e 0x19ec32b845500d6 0x1cbc47f406b8dda 0x3bc07080570e1a)))) (q (q (q (w 0xdb209ac8c102a6 0x57447e474981c6 0x7d405a88ff0e92 0x2414187813511ca) (w 0x54c53d800700d6 0x55c39383f30a26 0x1cbc0c2827b0696 0x12da035ca3902a6)) (q (w 0x1a9a09ac3fb09c2 0x179c2dc41858cfa 0x614335861d0d52 0x241446985af0c7a) (w 0x144e2ff8b90830b 0x128c47f852d11f9 0x126a397c51d0b3a 0x1d26366872f0ade))) (q (q (w 0x293632286790d4d 0x1d2636d87490dbd 0x1cbc47f870d0db9 0x189435386fb0b3a) (w 0x293422a86cd0e92 0x240410081848e5f 0x58c03280910e5e 0x25844408379025a)) (q (w 0x1efc3e289570f96 0xfcc47b83b11656 0xc4c0a9872702ae 0x234c1d480b500d6) (w 0xd2c4728ca7120a 0x23fc2b8896c830b 0x1c9c0ab80570e1a 0x3bc07083611182))))) (q (q (q (q (w 0x24140358153030a 0x1bf20c2c27b194e 0x115428b872f8cfa 0x1c9c0a9867b0d86) (w 0x80428989008cf7 0x9ec1a5872713ce 0x2d72289c8d3072e 0x4b428988e50556)) (q (w 0x241418983f30762 0x55c47b80650cf6 0x4e400585190d9a 0x59c048816100be) (w 0x1c9c0358153030a 0xe5c10089e68a27 0x23941b08c828e93 0x2c452689010e92))) (q (q (w 0x144c0a284550012 0x23dc1d8867b120a 0x9ec0ab83f30696 0x194048812d0e4e) (w 0x61402f816702c2 0x234c03580750626 0x25b424d405f82a6 0x2e74077851700ae)) (q (w 0x2e1c460806302ce 0x2eec48283e50306 0xd841b1805f02a6 0x6165d1805e80d7) (w 0x1ac0b180631471 0x9ec02f8153030a 0x616384870280d7 0x260c15287091339)))) (q (q (q (w 0xde41bd83b104be 0x1f2c1848163025a 0xf964ab88810f7e 0x2cac1f28063173d) (w 0xc2405a827b0696 0x241403588e5072a 0x23dc0a9805f1776 0x1b6c0f58a3687cb)) (q (w 0xb1c4ab887b065e 0xde403d87cd0f96 0x4b41ca83b10306 0x1ac47283091746) (w 0x18c47b8bbb120a 0xf940b0805f02ce 0xd2c13d406b82a6 0x59c031818500d6))) (q (q (w 0x54c02f830907ca 0x1b3c610405f82ae 0x1a8c0ad8b5480d7 0x55e43788930d4e) (w 0x1ae02f806b1825 0x56e35484690d45 0x253c1b6860d1201 0x6162f3834b064a)) (q (w 0x30821f2c41b105d 0x3bc234c3470d62 0x159c4df852d11fa 0x1c341cb86810e0a) (w 0x23dc47f8c13031a 0x9ec43783eb00d6 0x126e02f81c10372 0x564069826d0541)))))) (q (q (q (q (q (w 0x241424d88d308d2 0x9ec1b083eb18fe 0x17c60981ad14f6 0x11543668c2081a7) (w 0xb2465c41598c92 0xdb460a81590546 0x6b453d81bd1826 0x9ec1f581c10372)) (q (w 0x1a8a0acc0d300be 0x241438681850cfe 0x1274534426d8dda 0x261c48083850ca6) (w 0x61436d8887134a 0x21bc1a588ff0e1a 0x28fc48241858c4a 0xdb4437826d030a))) (q (q (w 0x295c0c2c8e511fe 0x34c472815911a6 0x29ec0de8c1302a6 0x1ac0e081b9035a) (w 0x34e02f827b07d6 0x171420a840f17f9 0x159c5c4415996aa 0x9b6386852d137e)) (q (w 0x240431e85f11675 0x230413688fd02b2 0xe5c0c28361067e 0x23fc37689050e1a) (w 0x566437834b11ee 0x29ac2f3838511f5 0x1b6c44089b10d82 0x31fc46089050e1a)))) (q (q (q (w 0xd2c47f818506c2 0x34c0ac862510de 0x29ec035827b07d6 0x70460981bd035a) (w 0x54c02f818d0372 0xe5c63f890482b3 0xfac03588f702b2 0x23f20acc05f04f6)) (q (w 0x1b641fc852d18f2 0x19fc35341858b7e 0x1b5c2c3847b070b 0x25bc41b81850c4a) (w 0x1b04435887313fa 0x2c437870d0be2 0x88410688c11202 0xe544728361067e))) (q (q (w 0xd2c47b88ff1952 0x6165dd890503d6 0x1b6c312867f02ad 0x21ac439896f0f36) (w 0x17c413686c111fa 0x2304480886f0e1a 0x23fc1b0833f0442 0x55e5dd89050696)) (q (w 0x1b6c312824f06d9 0xd2c19789571102 0x6140ab88e503d6 0x9ec1f580d300d6) (w 0x70460981ad14f6 0x241402f818d0372 0x54c0ac88d31776 0x234c5dd89050e1a))))) (q (q (q (q (w 0x70447f815302b2 0x17c0de8a3900be 0xd0418d82e080bf 0x5140af406b8692) (w 0x2412069c3e70786 0x1c5c2f687230a42 0xe5c391890482a7 0xb0a0a9c8f702a6)) (q (w 0x1ac437f83f1035a 0x34c2b0816682af 0x54c637815707ce 0x24040118319067a) (w 0x234c10c88c1044a 0x2eac03582ab043e 0x34e02f8903028e 0x1d40c1831507d9))) (q (q (w 0x57c2a0814500f2 0x34c47f81c102ce 0xaac10f80230432 0x1ac02f8319067a) (w 0x2a22069c1471756 0x1c44290415382a6 0x1eaa0abc3970bda 0x1b0c628871708ee)) (q (w 0x2d426f8157120a 0x224c0a988f70bda 0x154c2be415781c2 0x6163e88b9c82b3) (w 0x19940c2887f134d 0x23c0ab88ff02b2 0xb0418a8075013a 0x54c0ed83f707e2)))) (q (q (q (w 0x234c17089f91202 0x314c46080eb195e 0x2eac03580d30686 0x1d602f8903028e) (w 0x1d40e0815711fd 0x1ac0758caf11a6 0x314c460805f1206 0xd0c17089f91202)) (q (w 0x1d60a38bab01a6 0x1d4047c3bf1095 0x34c1a182e103b6 0x1d60a38bab00d6) (w 0x241438883970a41 0x17b42a6855911fe 0x234c480882f1182 0x87c112802b0432))) (q (q (w 0xd0c18c82ab11ee 0x23f44db80ef00d6 0x17c481814700ea 0x34e4eb85b880eb) (w 0x1e8411741538bee 0xa3c16d83ff0e6e 0x27f45db82470b7e 0x2abc43a886b0f5e)) (q (w 0x16da0abc5f70072 0x93e435818593fa 0x17dc5578a11176d 0x2f6c42786ea84db) (w 0x301c1a3427b8d92 0xc5605c84b485b7 0x2e1a1f3c0cb0969 0x29221f6c16300c6))))))) (q (q (q (q (q (q (w 0xffe09d86d3145a 0x11a632f86c70dd5 0x129406d8c63098d 0x11de18c834281b7) (w 0x126e37384730dd1 0x144e06181971439 0x148620880ed0989 0x17cc3198ae9176d)) (q (w 0x247448c88c3187e 0x246c44b891311d2 0x16fe31985be8ac3 0x16fc478839f0659) (w 0x248a2e2c94d13fa 0x1ea44b988eb0a12 0x2f5419645c58b8a 0x23cc492839f0072))) (q (q (w 0x142445045c58b8a 0x1712284c891113e 0x2492284c50906b2 0x248a2e2c9370be6) (w 0x14242e285ed0bf2 0x16fc4b1832c8a13 0x233461f839f0bd6 0x142445f88c51196)) (q (w 0x171633084548a13 0x20822f9c20d1321 0x1baa2fcc2a50cb6 0x1b242ac86659762) (w 0x295233dc00707fe 0x19342e2470380c6 0x211c2ab84548b8b 0x9cc00383ff02c6)))) (q (q (q (w 0x232417589328e6f 0x83c3308ace8e93 0xffc40985f88f43 0xe1c0c18703000e) (w 0x1eae18f82730702 0x1f3610785c5054d 0xa5e466829711e5 0xa941508625180d)) (q (w 0x2d941818a448fa3 0x212e1188b629043 0xffc03487031001 0xe7c47c4703800e) (w 0x23c63678810913f 0x7f412287470f51 0x239461e89010be2 0xa9c169813d0c4a))) (q (q (w 0x1f3411581d90542 0x17cc00383ff04e6 0x212c38188c1063e 0x253e33d89048e8f) (w 0x15824b1c4a10d71 0x11e41fc840b0a12 0x38c551887f08aa 0x16ac0f481eb016a)) (q (w 0xd5447445098306 0x21fc22a456186b6 0x14240b385571307 0x1c4c5838aa48a13) (w 0x253a4c3c39f0bda 0x1ec409809d0a12 0x21f416087370306 0x1f34169813d053a))))) (q (q (q (q (w 0x19ec2f9800707fe 0x7a4478884b0e06 0xc7c13985ab0e8e 0x24044c388f8853b) (w 0xa9431283b1011e 0x1d1c0f481eb053a 0xffc3e688f10b56 0x230418f8273000e)) (q (w 0x17cc472884b0e06 0xa742fc8903063e 0x1c1ff82730e06 0x1c64047891c853b) (w 0x19ec14e89048583 0x156c5878478853b 0x11e62f4887f08aa 0x139419983271125))) (q (q (w 0x1b0447e88e509b2 0xf6c23c89fd10d6 0xec43f289a50f5e 0x154c43c43278bd2) (w 0x23f426c84dd11fe 0x17a419388750d82 0xda4460856111f2 0x834169887d013a)) (q (w 0x2ec415382a503d6 0xa7400383ff120a 0x1c0c1e38821011e 0x9cc367838114aa) (w 0x1c0c3e68901063e 0xc9e00383ff04e6 0x11e636487ab1205 0x24ec284c6cf0f55)))) (q (q (q (w 0x246a193c32708f2 0xa942a9813d147a 0x1c2449d8bb10dda 0x154c09e891688f3) (w 0x1c645d886ed054a 0x142423c82c10e2e 0xffc18f83270e12 0xb063818273000e)) (q (w 0x260a193c7330ea1 0x11e6139800707fe 0x442284c39f0965 0xc7c04745619342) (w 0x34c440408f84e6 0x17ce42588c081a7 0x255c3ef870f07b5 0x2452196c39f065a))) (q (q (w 0x58c05a832d01ea 0xec443e81eb02be 0x4cc32d837f054e 0x1b44169881308aa) (w 0x1c1ff87ab0bf2 0xb0414e870304e6 0xcb6047884b187a 0x1b6a2fcc08f11f1)) (q (w 0x18cc0a9867b9102 0x2404387839f0e67 0x17cc19685f91206 0xffc38187cd0582) (w 0x2402196c273000e 0x1f342f9832d03fa 0x1c1ff82730e06 0x1c0c3e68900865b)))))) (q (q (q (q (q (w 0x17ce00383ff04e6 0x202c3c6850d0e85 0x1a6c01c8483101a 0x32f43cc82490a4e) (w 0x21c40d281910f5e 0x1b04336887510d6 0xd64175871309ca 0x14b426e8b5e8a1b)) (q (w 0x1b0429a85648bf3 0x21e444984d90a1a 0xd6c3898aa301c2 0xd6c2fc88ff068e) (w 0x7a404c809d0456 0x23f4472820d0542 0x1c4c2f6832d0b56 0xa7416085f30c66))) (q (q (w 0x1f41e383870e06 0x9cc367838114aa 0x20041d881e9863e 0x2084460800707fe) (w 0x1c0c13988470266 0x240c00383ff08aa 0x1c1ff84550c92 0x23c19688e88457)) (q (w 0x8ac47c429d8456 0xa7410682a1027a 0x4f623c870304e6 0x8ae409865b0549) (w 0x23cc4508a971265 0x2f641f0429d925a 0xb060ba8110854b 0x23041d881e911f1)))) (q (q (q (w 0x212c04786cf0702 0x8ac481831f04e6 0xc7c3678381078e 0x4f61398703027a) (w 0x7a61d1852d0ad1 0x1152115c36113f5 0xffe2ad832d8a8e 0xeea23cc96f0db5)) (q (w 0xb7c60443bb842a 0x15960c6859c8a1b 0x1b9a2f9c2211695 0x86c41c47038e3e) (w 0x1d1e0cc8b4e8e6f 0x1d4658c80b7192d 0x6aa0efc1df0469 0xd220d5c3fb0c66))) (q (q (w 0x129400547ab81ca 0x200610882250f9b 0x20861aa83931555 0x5260a581490b01) (w 0x2c420a5c51f1689 0x18e436d483986c6 0x21e617583da908f 0x1b82134c26906f5)) (q (w 0xac20f48f18c6e 0x676240819c922b 0x253e0d382ef07c1 0x2c0249ec39b1279) (w 0xfe46004983834a 0x32c5698333130f 0x21ac4ae8875134a 0x24bc63188ba9323))))) (q (q (q (q (w 0x236c5f7892a933b 0x268620784c89257 0x23f44d3c5591155 0x195449d49e7920a) (w 0xae2508c23b11c6 0xd4c061839d1366 0xd4e3d6824a8573 0x2a3d6c7b11259)) (q (w 0x27bc07e44138826 0x2f32097c0a3025e 0x10724f7c6350bda 0x249250ec02515ee) (w 0x219a3d6c9370f5a 0x28fe2a08a37894e 0xcca522c51f0dd5 0x7f42f6863312ca))) (q (q (w 0x2926278894092cb 0x282605a83f91411 0x29362d486d117fd 0x28262608a090985) (w 0xbca3e0c7c115c1 0x44c08b816d010a 0x44e5a285b6810b 0x14a0b6ca2914dd)) (q (w 0x14e2d18c350c1e 0x13042618a170f25 0x130401484c285e7 0x183e1fc8b568983) (w 0x2b223c9c99b15cd 0x29ba1a7c0cb069e 0x2592271c4e30f26 0x240c48088fd0196)))) (q (q (q (w 0x18cc2dc47939182 0x14540a2499b83fa 0x2d72514c15f02ce 0x29e63678a69863e) (w 0x6aa44fc89f1209 0x128452441ab8a5a 0x2d4a567c54d1593 0x168c4bd4ae78e2a)) (q (w 0x7f4152497b842e 0x2ba649d893905d6 0x5b257bc6250b91 0x5b649d892f05d6) (w 0x25344b787510661 0x302415286290fba 0x5b414e82eb1552 0x5b60838325034a))) (q (q (w 0x5b44678a97118d 0xa762128a8c82db 0xf72314c6c31391 0x300a3a8c1a51466) (w 0x1d42519c94d12de 0x24e23a8c6a908f6 0x2c1e0fe88270c52 0x24d258cc54b05e5)) (q (w 0x1b0c4f24b3b94be 0x5b25a7c92f11b6 0x2d4e34485790e3a 0x2d5e0ba82af1325) (w 0xb9c0d2871d07c1 0x2d960ec823496c7 0x14125b7c1390a39 0x2bda5c3c66f0c4a)))))))) (q (q (q (q (q (q (q (w 0x85c2e64af783d6 0x2d40884b898b46 0x2b8a5c8c0f70efa 0x28cc5c84b9d82f2) (w 0x2e7e2a38bac9723 0x12ca577c71d15dd 0x64c3b54ba38e22 0x24e43d8892e8327)) (q (w 0x5b661d816c976f 0x249a58fc713163d 0x23f25dbc8cf176e 0x17c458e4a97952e) (w 0x17dc3604b1d83fa 0x2f56519886a9777 0x259a4bec5ff12f9 0x2a3422a4bd98bee))) (q (q (w 0x2924300855517fb 0x2c3a5ffc4250942 0x13144fe88b7104e 0x2d4061886b077a) (w 0xef62508ac50d82 0xef2600c5f11201 0x300e275871b034a 0x1d7c28982df00b9)) (q (w 0x16e43f786bd08c6 0x2584503811102a2 0xcc0188ac10e9a 0xccc08787c70f8a) (w 0x2f2c45a80c3073a 0x7f4504851f0ab2 0x300447c8c031262 0x268c07b857517fe)))) (q (q (q (w 0x109c2568425141e 0x1a82087c4f10942 0x19f40a8c6570916 0x2a3446684550e3e) (w 0x232c1de85e70bd2 0x133c07b857517fe 0x69425084f109a6 0x232421284eb0e36)) (q (w 0x2492087c10f1186 0x2362231c5fb0bee 0x1bac5f7862516e6 0x156440d88b08a27) (w 0x259c1cd85130a3e 0x1e640d282eb0572 0x240c38d86c110e2 0x144e083886108c6))) (q (q (w 0x1b0c289871f12f9 0x183a289c8ff11f2 0x2c742de88b1016a 0x249449182b903fa) (w 0x2804360886b13fa 0x259a2acc10710c2 0x1ebc17589730656 0x16f235ec6c110ea)) (q (w 0x24dc14b88b90c1e 0x311c05a80c30d7a 0x21ac3a789fd0ab2 0xc9450086c110ea) (w 0x69438d810710c2 0x20dc62885808ab3 0x159c47d8a6b10e6 0x156438f867d0dfa))))) (q (q (q (q (w 0x2184361871b034a 0x29040ab4559820e 0x2c7406180b7115e 0x22720abc1fd0e2e) (w 0x1b9c307c91b0c8e 0x246c33e86fd0aea 0x2464489815717ea 0x41c43086c30ab2)) (q (w 0x24ca0abc10f0a26 0x156651e874904da 0x22d42ac871f1391 0x24840fe803913fe) (w 0x144c0ab8931122e 0x43c361810710c2 0x1894255410f9182 0x168c5488a6103d6))) (q (q (w 0x2d45b441578c02 0x2842255c4c50a3e 0x55c15282eb05be 0x2a4453081eb113e) (w 0x144e2d786010b46 0xfe40ba876b0865 0x1e6c2638c37022a 0x21cc05a87e50e9e)) (q (w 0x2aac17482d910ea 0x17ec01c8af314d6 0x1af620a84548ab3 0x1c6c275855911f5) (w 0x1b022acc4a1034a 0x302411fc32f047e 0x22043f289a51362 0x1c6c27586dd110e)))) (q (q (q (w 0x156428f89050e93 0x1c6c0d28513113e 0x110429080508a27 0x180427884250886) (w 0x23e2028c4a1081e 0x144e08788ff0a26 0x13c4061899d066d 0x17c458e8c190942)) (q (w 0x12b449c8ae903fa 0x14860d2871b09d6 0x30c42acc86b0d81 0x130a3a6c1fd0be2) (w 0x12842788a0f1722 0x13ac29087490a3e 0x27ca290c1a50e36 0x90c60447498c0a))) (q (q (w 0x13ac55589b3168e 0x14823b5c1a50e36 0x2a9c5354521913e 0x1fbe49c892703fa) (w 0x1c6c275874d1245 0x7bc0ba8b988e9b 0x1d3c61b832f022a 0xba416c87e5134a)) (q (w 0xe45358af310ea 0x1fbc3b580c70e9a 0x1c6c0d28521113e 0x144c08788ff09d6) (w 0x308c63a410f91f2 0x230216cc96f1862 0xec453e410f821e 0x26445dd823a8a27)))))) (q (q (q (q (q (w 0x14862d7892b0dd6 0x10942ad854717f9 0x8ec5d9474d9166 0xcd436081eb0bee) (w 0x148428f874d1322 0x16bc36185a30c02 0x8ec5d08a6a8a43 0x24ac5f786eb11b2)) (q (w 0x16bc0d2871b09d6 0x2ccc12086c08477 0x20644ae874f10d6 0x147c47e833507ce) (w 0xe741cd85210476 0x1b0c0d2871b09d6 0xcd61758bd88477 0x1486496842516d9))) (q (q (w 0x26cc3a6c24307c1 0x13ac06587bd1556 0x2d3a3b5c1a50e36 0x148448f871f1626) (w 0x8ec19a876b125a 0x1b540d2871b09d6 0x1fbe58e89008477 0x43c47e889d8196)) (q (w 0x23260658b1c9167 0x13ac087823b1165 0x1cd421a423b8e36 0x236c169879b0caa) (w 0x29ac5898af310e6 0x108448f85fb0072 0x2db433e85ff0a42 0x227c0b68b530ed6)))) (q (q (q (w 0x69438d84eb021e 0x2324497416d8476 0x8ec0b68a971272 0x230438d84eb021e) (w 0x22ea087c8ff11f2 0x2fe20b6c92f159e 0x1c8411dc4f5084a 0x25e20b6c16d0a43)) (q (w 0x21d44d28939113e 0x148438c85f70d82 0xae4087810702da 0x2c54261416d8e32) (w 0x1284277854d113e 0x2732290c92f1176 0xec449e8b4f1392 0x14843618721149e))) (q (q (w 0x21d43f282b90af2 0x148638c85f70d82 0x1cd649c8bd7124d 0x9b4413862911f9) (w 0x148439a872111f6 0xae4175810f02da 0x17dc36088750f5e 0xadc39f416d8e32)) (q (w 0x5bc08481ef0492 0x259c55589dd065e 0x1ebc0b6839f185e 0x1b0443a87e5134a) (w 0x42617587190bee 0x5b639087251275 0x1486361854b0dd1 0x1bf4290867d1259))))) (q (q (q (q (w 0x5b448285710d86 0x186627d86188e6b 0x1cd60848735021d 0xf8230cc6191259) (w 0x1f944d289b1047e 0x63436e88871102 0x13d42cb859f0a3e 0x186439284930ae2)) (q (w 0x23ea11fc39f0e1e 0x28cc30cc86b14d6 0x1c3c47e84a109de 0x42439a823f073e) (w 0x112c3214109821e 0x214424185390d36 0x1fac3f6880d1046 0x2fbc469423f8f0a))) (q (q (w 0x1b3c44f89010897 0x8fc56e818d019e 0xf9c569845b0a3e 0x1ebc4ae879903ae) (w 0x21c41cf839b0e9e 0x1b04555887510d6 0x1c642fb82b9163a 0x32c256810705d6)) (q (w 0x15e40848903019f 0x1b0c37e867d021e 0x5b4482810f0ae2 0x43c2bc8109019e) (w 0x15c427a8b84847f 0xae62bc8b67137a 0xe4229cc74d168d 0x14e40c688fb0572)))) (q (q (q (w 0x2b4c36d83f90c4a 0x179c2fd89751102 0x2aac28f87c712ae 0x2da458e89b314de) (w 0x33c11f870f073e 0x43c2bc81090196 0x4263908520819f 0x23f2067c0cf11f1)) (q (w 0x13642b884251346 0x23ec08780cf09ca 0x33e46080cf09da 0x109433e86051929) (w 0x19842e8410f8e4e 0x1e1c2ef423f882a 0x168c33e85ff0d72 0x64c61642b99842))) (q (q (w 0x117436c41939772 0x31c26384090a3e 0x1fc43f58193016a 0x2e0421b842307f2) (w 0xe42fd847f16f2 0x21ac4b788750e9e 0x1c3453588730f36 0xe4639189c88327)) (q (w 0x150c5ff4409920a 0x23ea22ec4a11492 0x1d3c45580c315c2 0x17dc38b86c110ea) (w 0x14e632e8a148a43 0xae448145d18aaa 0x148415cc4a1019e 0x241447f84eb08ba))))))) (q (q (q (q (q (q (w 0x22aa204c0cf0812 0xe4427583bd0332 0x158419943bd819e 0xa5c45c80c30332) (w 0x280407b83bd0e2e 0x1284278810f141e 0x13ac0678391064a 0x16e43128a5e877b)) (q (w 0x1c8c58388b708bb 0x2b844914521819e 0x27f429080c3163a 0x1b0443a886b0e9e) (w 0x148627585f70e2e 0xc9449282970f81 0xe4c58d45618186 0x240447d88f70072))) (q (q (w 0x6642b08a7d077e 0x158606788ab0186 0xe4427583bd0a42 0x189459d43bd819e) (w 0xccc3e289610b72 0x24c44fa80c303fa 0x33c1c883bd116a 0x64a1dec409120a)) (q (w 0x41c02888fb0942 0xae41de84eb0b5e 0x30a4455419391fe 0x64c204c8ff0573) (w 0x266c4804193877a 0x13ac360886b13fa 0xef40c985f70e1a 0x2034242857e8327)))) (q (q (q (w 0x16e43f5863b0dae 0x20dc19781a3140e 0x31c4d2874f13fa 0x2c7443a886b10e6) (w 0xa5c07b85670d82 0x283c4d18a01126e 0x109c2788425021e 0x1c3427580cf064a)) (q (w 0x17c48141a38942 0x23fc0678193084f 0x21ac4fe899a8327 0x13ac61486c1116e) (w 0x12ca290c70b0bee 0x148445a89310756 0x64c20444b38e16 0x298a0c9c8fd077a))) (q (q (w 0x1abc5958b39016a 0x21ac4b78875134a 0x14447d88f714d6 0x1b3c08384eb0e1a) (w 0x23fc36586cd0d7a 0x1460c986c3120a 0x64c1dec6c31209 0x13c41ca8a328a43)) (q (w 0x21ac4fe899b121a 0x1c340d185f70d82 0x17c449141a389d6 0x155c4a5457f8bf6) (w 0x16f405a83f9098e 0x27f435781fd163a 0x15fc48086c110d6 0x1abc275870d0346))))) (q (q (q (q (w 0x64c29088ff0d9e 0x13c4627405180a2 0xbc01c89270c02 0x22ec27583930e8e) (w 0x1b0c20489351222 0x1b3435e80510d9e 0x24ea0d1c1930d96 0xe438b8927021e)) (q (w 0x17c406187471042 0x24e445d84eb0726 0x1b3c06789351222 0x64c36180510346) (w 0x91c15680848813 0x258401c82f906a6 0x21844908ac10e96 0x7f408787c70f8a))) (q (q (w 0x27d448589331656 0x22ac61480c31262 0x68c20484b30652 0x33c1e5810700a2) (w 0x14647e81930d9e 0x1ba424d864b0659 0x33c482872314be 0x139444e4085877a)) (q (w 0x2b441f3419380a2 0x1f1c3e2897512c2 0x24dc14b81a38666 0x64c38b86bb021e) (w 0x32c06783250e46 0x2140c9c05109ca 0x7f40d14247920a 0x24d449889f50e46)))) (q (q (q (w 0x139406580cf0347 0x1eb214bc08500a2 0x91c3f7871700be 0x21427280cb095a) (w 0x21614b80cf00a2 0x220436c86251765 0x14b415981eb14ca 0x214065870d02ba)) (q (w 0x1862123c8ff00a2 0x139438682b312ba 0x91c14bc0cb11fe 0x1b02123c051010a) (w 0x2574435810f1402 0x1394065870d0566 0x91c0678051010a 0x43c4b28932855b))) (q (q (w 0x21406582ad1262 0xa5c12380cf00a2 0x2eca042c051010a 0x90436087171422) (w 0x1d3c599833303d6 0x2d6c40c83a7134a 0x22ac297819915fa 0x32c2d186011322)) (q (w 0x16bc042805109ca 0x14bc1c98b5a8483 0x147c1f342479222 0x1b04435895d0dd2) (w 0x1394391897d08c6 0x2bac5784297920a 0x25f4455892515fa 0xa5c3848717120a)))))) (q (q (q (q (q (w 0x1b3c12388ba852f 0x33c12082970d86 0x21402884e50196 0x24140c9824191fe) (w 0x1fbc38b85608327 0x32c2568193176e 0x144042824109ca 0x32c06782410346)) (q (w 0x2d6a0c9c05109ca 0xae445a85370756 0x32c27280850326 0x154c374405180a2) (w 0x64e2a78538810b 0x1474058c0b10281 0x115429f84a71566 0xf0c1df85a30d06))) (q (q (w 0x64c2b88a4f0dfa 0x2414042c729010a 0x13d42cf41a3877a 0x260403d88fb092a) (w 0xf0448088fd0f62 0x15c40848a4f0786 0x2c32120c7290d86 0x904482424789de)) (q (w 0x68e02880cf0346 0x2cbc3bc88531719 0xf040828981015e 0x13443948a4f0786) (w 0x293a120c4ef0ae2 0x128412042978e52 0xca608382ad91fa 0xa5e067829700a1)))) (q (q (q (w 0x15c4b6870b1205 0xf042b8898100f6 0x12b414b83c3077e 0x1ca40d181070652) (w 0xab214bc0cf00a2 0xf2c083829701ea 0xa5e06780510346 0xab627786bd1409)) (q (w 0x240c4c0870b00ad 0x41c15686870cfa 0x1b3436586cf0346 0x1ca42b88705052e) (w 0x23f2194c0cf00a2 0xf2c19480f5171a 0x1b2c0d18051019e 0x1672194c2970d9a))) (q (q (w 0x91c24788fd01ea 0xf0422a807b1302 0x1b3419486f90786 0xf2c39482970d96) (w 0xa5e0d18051019e 0x1ca412386871301 0x293c38286cb08aa 0x91e3948c430ae2)) (q (w 0x15c4382867d0f25 0x1ca40d18297048e 0x1e4a123c051019e 0x28e42cd896d09de) (w 0x91c1e085711302 0x14439482970346 0x1a0c37e4247819e 0x14f414bcb8d0d96))))) (q (q (q (q (w 0x91c07a88fd0ae2 0xf2c02881a30e52 0x1ae2028c8c1019e 0x277c59640cf8952) (w 0x91e2ba88668347 0xdea194c6bd0b99 0x2a6c4e7812f0c2e 0x5d415784610a46)) (q (w 0xf7436d86dd15ce 0x1f7c44081111812 0x255c01a87cb1582 0xcc45a387bf0f8e) (w 0x13a438a839f034a 0x17d42f48922825f 0x193c1238454865b 0x234c36186eb0cc6))) (q (q (w 0x241447b88ab13ce 0xe24123c4a1095a 0x2492199c39d0736 0xcb619689370bde) (w 0x1614491868f0b6d 0x2bbc4c943bd95c6 0x15ac07e8507022a 0x5e43b3882d0eea)) (q (w 0x21ac4fe82ef077a 0x21cc41b88750e9e 0xabc0d284eb0d82 0x130c546895e877b) (w 0x13c421286091562 0xef41ee44098942 0x2d543f28bef07f2 0x2d406380b711a6)))) (q (q (q (w 0x259c580851f10ea 0x17d440d8aaf1556 0x240c361840911f6 0x41c27581a5120a) (w 0x23fc51e8051046e 0x1c7c37443bd8666 0x159c17e875088c3 0x29f437e8c0f0762)) (q (w 0x241438d86c30e3e 0x181c33e886f11fe 0xef408380510666 0x178c4f88256877b) (w 0x16e4169866f03d6 0x23e212bc69b0d26 0x2e741ee43bd877a 0x1f944b78837102e))) (q (q (w 0x21ac43985310a46 0x2adc40d896710ea 0x24040ab88fb0bea 0x23fc48181a5167a) (w 0xe7c387810710de 0x318c52144b3877a 0x30642128ae51562 0x9f2274c4a109e2)) (q (w 0x214c322887f0642 0x1b345b745218d96 0x36c26186bd0996 0x8c4005852118c6) (w 0x25ec62c8b710bbe 0x181c25085a316da 0xb6443540db8cfa 0xe7c38785ef0d82))))))))) (q (q (q (q (q (q (q (q (w 0xb6406d890085b3 0x4bc05a80c7016e 0x30a445584e911f6 0x181c33e886f11fe) (w 0xef402881070966 0x60c05840b791f2 0x2ac426240b18e02 0x12842788425081e)) (q (w 0x1f6c51680b0818f 0x174435c84550aea 0x1c8c3618391103a 0x180c2d18a8f120a) (w 0x272c46940b18942 0xe9c06dc6e90dce 0xb661d786fc825f 0x19f44c2815b0c8e))) (q (q (w 0x1c5c481830f0c0e 0x30c2f7812f1556 0xe4420488ab11f6 0x241448087230d86) (w 0x2dc02881070162 0xc4400540b189d6 0x1b3c1df884b075f 0xe541d488f711a6)) (q (w 0xcbc57b86da877b 0x21d443589a512de 0x19144a482d88813 0xc3c33e898502b6) (w 0x17d4259c9030e4e 0x23ec1de84090d82 0x180c2d180c718b2 0x318c6098166818f)))) (q (q (q (w 0x19c150827704de 0x234c0768301042a 0xe541d483bd11ee 0x13a459e842689d3) (w 0x30a445580c71202 0x41c27580b10e1a 0x2c647f80b700a2 0x4cc1bf82990dd5)) (q (w 0x97412c82bf00f6 0x85430480470082 0x297437a86ec808f 0x4dc1c380a70536) (w 0x2de254832118ee 0x23ec59689df0d81 0x2fbc0238901127e 0x19c10a8abb07fe))) (q (q (w 0x23dc42583110016 0xe6c1c488ab11a6 0x23e447e871b073a 0x41c1928a7d06d6) (w 0x11e27580b100a2 0x9741ff80b70015 0x10940268a8d0082 0x18c181884b0c12)) (q (w 0x205412e404d94aa 0x240408f85ef07f6 0xffc5f78c7702c6 0xc8409b838704ee) (w 0x18c18180410016 0x68c480404191f6 0x1042f386030d82 0x212c52a804d11f6))))) (q (q (q (q (w 0x32c45588d311ee 0x1c6c1ce839b0712 0x11c1b588f911fa 0x2c40288107064a) (w 0xe24488404189d6 0x106020889e808f 0x104026c6c3113d 0x10bc0408b568083)) (q (w 0x2aac1f0800f07ba 0x1c6c0d287bd069e 0x2b040658051046e 0x25d456989570fbe) (w 0x23f42758a6f0f8e 0x23fc02080b111f2 0x6344dd88aa801f 0xbec03d83f3037a))) (q (q (w 0x240c2b385770e2e 0x30942758a7d0e02 0xdf2020c6c30e46 0x147c12f83ed025a) (w 0x25744fe83e70fa2 0x1b04434886b0f96 0x18c481893f0e2e 0x22ac480805f1826)) (q (w 0x23dc52b839313ca 0xf0c1df8a3905f6 0x1b0c61280410762 0x3c27588fd0e46) (w 0x2ea2020c0b100a2 0x234c03388810602 0xea41de81eb14ca 0x57429682b30e1a)))) (q (q (q (w 0x32c02089050572 0x3c058805111fa 0x2414391857c8083 0x32c5ad851f0a5a) (w 0x2c4275804111fa 0x2472007c8ff001e 0xe7c4834041808e 0x1061928041032a)) (q (w 0xe74023c1591155 0x227c007872111f2 0x1a0c2d485e48163 0x1c843618a4e816f) (w 0xab208fc00f018f 0x20cc608415d971a 0x139451d41958c0e 0x1db436584548347))) (q (q (w 0x2bc05386b91566 0x2be2508a8f0016 0x24042f78bd50d81 0x8c42eb85db015e) (w 0x109447d89a90942 0x9662b884ef1346 0x168c0298009015d 0x19f40ca40538c06)) (q (w 0x240459e8903032b 0x1094431825900a6 0x26a448289a30e1e 0x23e42b8810909de) (w 0xdac058800f00a2 0x1bf2029c325020e 0x234a12cc6c30e42 0xec45c48903127a)))))) (q (q (q (q (q (w 0x255c3ef811f0ff2 0x1f1c4ba8ad307f2 0x3274028860314de 0x13945ad851f11f2) (w 0x14c47e80cb0162 0x24140e986da823f 0x180c2d18c9d023e 0x2d6c28f88f900a2)) (q (w 0xfe44ab88810196 0x29bc3e3897515a6 0x14c47e84e50162 0x2a3424484408197) (w 0x13d430484250ada 0x32c4808b2d11f6 0x1f1c4ba8ad307f2 0x14c47e84e514de))) (q (q (w 0x14e058800f00a2 0x90436586cd02b9 0x29c0da81048163 0xfe428f84c9165e) (w 0x258444085b70dbe 0x128426887c512ae 0x2cba065c57109de 0x47e27781c10a9a)) (q (w 0x22aa0aec3ab1155 0xefc47b81590726 0x74e39486c3149e 0x22ac1df83011289) (w 0xea41d588f711a6 0x1ca40e98905072a 0x23f4271890083a7 0x23ec3618109010a)))) (q (q (q (w 0x14c0e987290476 0x2160838051001e 0xc3c30386251309 0x2cf419889030196) (w 0x22ac48080c30bde 0x218c250811f0162 0x24140e9823b11f6 0x3c3948107010a)) (q (w 0x2aba058c05100a6 0x2df4481870b0bea 0x25d44358b2d1202 0x23f453787c7129a) (w 0x74c04289050162 0x144083823b11f6 0x3e029800f0e52 0x3a028c5750e01))) (q (q (w 0x2c8c58f400f86ae 0x14e31983fb0bd6 0x2161ce819f0549 0x2c61fd84db0961) (w 0x241447d80531205 0x14e48088fd113e 0x299419789870961 0x30e4438881134a)) (q (w 0x1b6a065c2eb0d31 0x12c03d41098a76 0x7f41fd8a6c8097 0x74e4e083e0823f) (w 0x12aa120c4db0355 0xa662508941081e 0xa6e1cf871506e5 0x273c3ca85290351))))) (q (q (q (q (w 0xadc0b786370ece 0x91461786db03da 0xdc3a587df1102 0xd4c15287c512ae) (w 0xbac1a6800f065e 0x2743514037873e 0x3102152c6a10353 0x2eb446e42ad8e2a)) (q (w 0x22945cf88bc8567 0x19d400188588573 0xafe13b887e8007 0x27f425b832b0b79) (w 0x12403d432b92ba 0x126092812b0206 0x110c11881010825 0x10940278aad0de2))) (q (q (w 0x28821a7c60309f2 0x62c1e44353842e 0x285c04e849c86af 0x1fe457286a10d46) (w 0x1bf204ec5a30bfe 0xdce366836b8aea 0x17721bec6071819 0x266a1bfc6fd0996)) (q (w 0x90447e43bd941a 0x2ef2120c90111f6 0x6c403d43e783fa 0x88c2e743ed8386) (w 0x1b3c18842238836 0x1b342ba87068827 0x122635e84c48883 0x168c3018b710091)))) (q (q (q (w 0x132e2bb807a8957 0x142271c6cb0d15 0x103422140518d9a 0x2a02221c601084a) (w 0x128451945318836 0x14ee2fd8ab48a73 0x158627084090d81 0x224a2bec64d0b9d)) (q (w 0xe7c19945d1801e 0x23ec0f58a908667 0xbac2fb8909010a 0x194404e439f86aa) (w 0x240c33e871f013b 0x291c455839f0bb7 0x14ea1cfc8ff0d86 0xa6451988fb10d6))) (q (q (w 0x12841aa839f120a 0xccc47f871b11fe 0xa6647c88fd0ba2 0x197c5f782bf07fd) (w 0x227c45588d311ee 0x1341ce839b0712 0x2acc4278bb2809b 0x2ab454681e103b2)) (q (w 0x168c2128b930c02 0xcce28f8a7083c3 0x7d432f8bef0b9e 0x26944ae832f03d6) (w 0x17ec55a887510d6 0x8dc36181e111f6 0x137438d85a306aa 0x17dc0458902873f))))))) (q (q (q (q (q (q (w 0x26c43608a6b0bce 0xe7c48282ad1102 0x23fc38d84dd009a 0xa6647c829906aa) (w 0xe6c1c4824711f9 0x240a123c6d5073a 0x1f7c1ee83898a26 0x2144ab819f05d6)) (q (w 0x291c38d832f1156 0x240447e88ff03fa 0xa642e88355048e 0x147c62288fa810b) (w 0x2b9c36e8ab71156 0x25341fc888110d6 0x1c6c1978a6d12ae 0x23fc48285f103fa))) (q (q (w 0x21444f890111fa 0x21614c85d106aa 0x234c15f83ff0dd5 0x16e41cd88f70c4a) (w 0x27f4455832f14ee 0x21d443580cd134a 0x1c6c26e86c1163a 0x240447f85f103fa)) (q (w 0x21414c83550d86 0xe6e4a982ac848f 0x24140fe83b70559 0x91c48088ff113e) (w 0x23e414c8355010a 0xffc4ca859a810b 0x1bf434186871156 0x1c84361839d0ae2)))) (q (q (q (w 0x14fc2a78454848f 0x1a0c34389951922 0x1b0c39085710dfa 0x24ea14cc0850ba2) (w 0x11521dbc70f0e32 0x133c54689bd081a 0x15c421286010ada 0x1c1443e859a8a27)) (q (w 0x19f42ff87250d46 0x23ec2fd80371206 0x1b74312851f0a26 0xcbc4ab88810db6) (w 0x1c3c2b8857906aa 0x144c2b685c4806f 0x320428e4513884a 0x1e5c341814108aa))) (q (q (w 0x178e53c86b90e0e 0x178c48183b11549 0x1f743d0894b183a 0x14c451981030016) (w 0x15c41aa84a11352 0x7d438785a3193e 0x10ca30bc237006e 0xbc3fa84af0846)) (q (w 0x1e6c09585b30dba 0x21cc05a80bf12de 0x1b0455581bb10d6 0x23f42c484e11156) (w 0x144c47d85fb0c2e 0xdc0fa81fb03de 0xc941b489050e1e 0x21444f8355046e))))) (q (q (q (q (w 0x165a01bc5d10532 0x1b7422a851f091a 0x307444083730d96 0x240c4ab867d0e4a) (w 0x1c3c0fe8509065e 0x227c01b89051202 0x2141aa82990ae2 0xd5408f403791f2)) (q (w 0xf9c47d40858bf6 0x21ac4fe890111fa 0x13cc26c83550d82 0x174427c804d0afe) (w 0x1c6c47f40bf806e 0xe7c47e40bf817e 0x3c44988ff09e6 0x23f208fc0bf006e))) (q (q (w 0x13e448088fb010a 0xdc08f85d109e6 0x254c55a411f817e 0x23f447d82ad0bf6) (w 0x23fc48284f309f2 0x2fc01b800f1126 0x1c6c49a40bf823e 0x47c05f81ef8e1e)) (q (w 0x13dc44940bf91f2 0xde0078037017e 0x234c1ff83a71155 0x279437386e90c96) (w 0x291c09788aa817f 0x77c05b411f89e6 0x109437683ff10fe 0x2ef42dc88fb0c4a)))) (q (q (q (w 0x21ac06689fd1156 0x23f426e86c1163a 0x24042f881fd023e 0x8dc2e888ff017e) (w 0x1c8c3618c2506aa 0x27940fa40b7806e 0x29ac43a89a5065e 0x8dc0f088fb09ce)) (q (w 0x1b0c01b872306aa 0x1f144b0845c817f 0x24042f881fd065e 0xd5405b88ff017e) (w 0xe4c47b40b7806e 0x29f402f83bf1156 0x2fe47f87171206 0x21fa014c0290b99))) (q (q (w 0x257c1bb864704be 0x13cc25083370f96 0x21419788fd0f7e 0x23dc04e890103fa) (w 0x43c1d883bf11f6 0x1c5c481867d14fa 0x1aec44980bf11fe 0x3c39186c3016e)) (q (w 0x21601b8355046e 0x14b404ec86d0d81 0x240431283bc816f 0x12846318531057e) (w 0x147c07a88fd09e6 0x17dc06f806702ce 0x17c20989030016 0x234c1df808f0372)))))) (q (q (q (q (q (w 0xeac1d488f71156 0x23e01b83cb072a 0x28cc2fd886b156d 0x13cc250815711f6) (w 0x240a05fc08f06aa 0x220402f89b11776 0x14b42c486dd1156 0x23ea02fc35509ba)) (q (w 0x2534087886b156e 0x7f45d1832f1206 0x23f405f89010be2 0x23fc482808f00be) (w 0xdc1aa82370ba2 0x1c34482405f810a 0x17e042805f11fe 0x119c042c53f08a9))) (q (q (w 0x9642cf859b0d06 0x224c2b884f7038e 0xdc02f8729001e 0x23f43bc8296811f) (w 0x13dc0e38b2f01ea 0x3c44989050ae2 0xdc02f87290796 0x1d5c01d4037811e)) (q (w 0xee21884370846 0x17e3608bc110e1 0x110c546805108a9 0x13e4212804f069e) (w 0x11fc02f40518c06 0x14447d84e70bea 0x180c1a988d305ce 0x14653e89030b46)))) (q (q (q (w 0x119422a85751509 0x182454a8a8d088a 0x17e27c8425009e 0x67c5558bc71035) (w 0x128452388ab073a 0x23e1a884e709e6 0xfec195894f0075 0x80c01dc08f11fa)) (q (w 0x21cc3f289fd0f36 0x11fc360887510d6 0x1444818901127e 0x17c47d84e714fa) (w 0x3c44980371182 0x2f043f0405186a2 0x17d423f82e7127a 0x234c2ed835109ce))) (q (q (w 0x1b0c2d1860306a6 0x11fc01d408f91fe 0x21d43f2800f1126 0x27f410188730f36) (w 0x139c1a886c110d6 0x3284351403b8bde 0x303c17e815b06e6 0x1b0c33e86070e3e)) (q (w 0xec40478900817f 0x23ec47f80510076 0x240c007889300be 0xee01b88c1017e) (w 0x14655084cb0e01 0x1441e182fb07ed 0x1c8c612836707da 0x2304361803b11f2))))) (q (q (q (q (w 0x1c5c0078893006e 0x230447f80bf1206 0x14b4061403b806e 0x1c342044051855a) (w 0x1484244408f86a2 0x14c4005897b01ae 0x180c5b884f30942 0x19f44d782310b46)) (q (w 0x14602888fc817f 0x23f443584f30a71 0x1c342f7829b0d82 0x17c47d84e7120a) (w 0x3c44980371182 0xd4401d889f11fe 0x15d44d440c391f2 0x168c27980af017e))) (q (q (w 0x19f44d782310c06 0x2adc2fa890300a2 0x24042d18603011e 0x23e444f83510186) (w 0x23ec273803b120a 0x224c01b88c100be 0x26ba028c8ff001e 0xeac1188a83170e)) (q (w 0x38c06b88ab0016 0x13cc25085310092 0xd9c01d89050e1a 0x180c2d18b7107da) (w 0x17d447f847f00a2 0xdc460805f11f6 0x234a047c00f1126 0x48a05fc3a910ee)))) (q (q (q (w 0x10842668435005e 0x18e42e588d2805f 0x177433785050c4a 0x12ac25883f9005e) (w 0x220405a879d14ca 0x17c47d86dd0f86 0x23da017c6030b46 0xe5405f80c3877e)) (q (w 0x23f4296802e817f 0x1c3423f85f5011e 0x23fc02f88fb09ce 0x2dc41f680bf06ce) (w 0x241402886030b46 0x224c01b88c10076 0x230430184b3001e 0x572017c051006e))) (q (q (w 0x35c024408f89d2 0x8cc02183ed0016 0xd9c12b825d0462 0x27c42f240bf89e6) (w 0x2a07ac2311496 0x134c024810101ce 0xd9c11985d707da 0x94a073c4a109e6)) (q (w 0x3d407385e513e2 0x46c26940e786ce 0x17542e985ad04a6 0x80446980bf01ce) (w 0x16dc53983f903d6 0xb4c3ce89d70f32 0x2ca444088830cde 0x128404786db0a0a)))))))) (q (q (q (q (q (w 0x904319847f09e6 0x139c01d89050e1a 0x17bc028836711fe 0x17c47d802f1202) (w 0x3c44980371182 0xdfc01380488077 0x19241e0825d0452 0x127404b86cb0b52)) (q (w 0x1aa41b9845507ea 0x181c4c2815b18e2 0x240c393867d061e 0x1441b3802f0076) (w 0xc9444988c100be 0x212017c037001e 0x9640c98c910d06 0x178a01dc5710e42))) (q (q (w 0x17341e484151296 0x2bc081820b14f2 0x327c2b884a11352 0x168c3018b7109ee) (w 0x1442b088fc80a3 0x2dc44ca803b120a 0xbc2d18603009a 0x17c47d85f506a2)) (q (w 0x3c44980371182 0x2c6201dc8f90e32 0xa026c6c30e42 0x22ac22a80bb0c2a) (w 0x15242a6853d05ba 0x10a42648b290a0a 0x16dc05a81f307f2 0x275c198832f0406)))) (q (q (q (w 0x2cf44438881134a 0x241444f8633163e 0xbc27b84a1009a 0x17c47d85f506a2) (w 0x3c44980371182 0xec48088f90e32 0x22ac2a98c908007 0x2aac34380cd132a)) (q (w 0x13843908259048e 0xec00188fd00a6 0x15c434485f50e32 0x17c47d802f09ee) (w 0x3c44980371182 0x1ea001c8f906a2 0x1c1435782cb1516 0x1c9460e819512aa))) (q (q (w 0x13dc2b8867d0c0e 0x119c5bd849e8077 0x1ca40e38b2f0b3e 0xec481800306ce) (w 0x23042b884f700be 0x3c01b802f1126 0x374078800a8007 0xbe36289e2801f)) (q (w 0x2bd201bc01d00a9 0x1fe4328841d0056 0x207c02088f48077 0x23d41d188d08083) (w 0x11b401d404d9462 0x354072800a8077 0xd6c16f83e080a3 0x67c1d28c3880a7))))) (q (q (q (q (w 0xe8416f8afe80ab 0x1fe03f8790810b 0x24ca047c8130551 0x1b9c374849b1946) (w 0x894108800a815f 0x2fe41b88728177 0x21c2066c3a100a5 0xac26240e78ede)) (q (w 0x29142c040f598be 0x46e32788d2821f 0x17842ee81d90599 0x4be1ad88f8823f) (w 0x9420f41579182 0x18042d18a2282bb 0xc6402883428327 0x65610f834680a3))) (q (q (w 0x115201ec7830079 0x76619081371916 0x13520f0c32112d1 0x3945f141f38206) (w 0x60e0c1814283eb 0x1af20fdc4db15dd 0xe3c46a41fd8a86 0xe941ee420191c6)) (q (w 0x60c1c34203833e 0x2eac03541838702 0xe841ee42299156 0x2eac6334241833e) (w 0x2a123c8ab0452 0x27ec1a18c8f01aa 0x2a12bc3650632 0x1eaa103c215040e)))) (w 0x27ec4f6800b18ce 0x21586ca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,53),(7,117110136389781),(12,128654404575399),(15,4706086072897311371056559204647076),(20,8560320698771720806533),(23,139103993217202),(27,900812295524974729),(29,76473450452714648235475141),(30,402938189067800922036604726386664038072329),(32,9298023806544730660925),(34,8560248627436069265541),(35,140754468741148),(36,65288783444728355182813332),(37,905319193217540233),(38,1135006073687121981),(40,842274297536069785),(41,96718788228420167769858080),(42,38690238350587407786057757),(43,544757697216952384430357348393),(47,13490266265),(53,828761848245534748),(55,1044961018638409861),(56,132506520559789),(57,222654191878160),(58,106115221594269),(63,29015916919841163728584713),(66,257520847869404473674510442525),(69,132506722279496),(71,8892393588158826266764),(78,38690238382111505665982520),(82,1878015339741216787),(86,119859250946199),(87,77380587633860626896257120),(88,12544240887017348177993),(89,959369535638675603),(91,316950432826279972415543410744),(93,125906229436562),(95,3088737),(96,693273020434064477219677478917),(97,12953575482),(99,16980385982),(101,911162558709727160407928873001),(102,96718788228411921164140573),(103,137454121533587),(105,1715930838636208164),(109,1153060609606721580),(115,3088713),(122,68916741670855888258506900),(125,584378428746742609997659922589),(127,7859155233203050152083),(132,316950433158379923533862502448),(133,13134550210373489074181),(135,7140034653711837557279730663358496),(137,107603733124224153683796036),(141,139104127639596),(143,1044959371652825253),(151,12885368873),(152,1031425481885761709),(154,1531279404348022804),(158,102815948365981),(159,986391133604241540),(164,871548476862227118709805391893),(165,139104999022685),(168,77380587593335931865243849),(169,15532667476201741557796),(171,12886278201),(172,140754468741277),(173,9445818464106941358256),(174,1026932878649893005),(181,792376530542142374160386949151),(182,141302344679536),(189,1126002723126517919),(190,7969822189595405746312),(193,75565907348601459046580370),(194,1878060425221546052),(201,1139536613296480429),(202,815249400699977861),(206,871548477452536442068228349969),(209,116561655046169),(212,77380144857966264442298513),(213,316950433158339385088828678217),(233,106692426240240859199438880),(234,864785694038827049),(235,84628054292737532555853841),(236,75565907425167600715538579),(239,95668988608679),(240,1126024166354935955),(241,137453047701667),(244,21270183501183478498270957802543751200),(246,14020102025498623565884),(247,138553498542145),(249,999917877820907673),(250,828761848849571973),(251,2875671),(253,871543943390394555002683662368),(254,9335106469518751998149),(255,106390194929469984315006999),(256,9297996777242667491372),(257,792320315380993947398562054173),(258,1126024166354886803),(259,95119098552466),(266,12148088985),(273,8707894651364685750405),(276,101167217803292),(277,106115020169379),(284,1153027619828375712),(285,140752589496472),(287,8560320691627646886052),(288,792320314347832162433081122845),(291,101167217844252),(294,309516445619311729872514547757),(295,1697916440126726212),(298,1153060609606901989),(299,102816485286041),(301,70125113957525223174881433),(304,7084364968207005712532),(307,316950432383413984063329271840),(308,6369414459848786694577464793120794),(309,316944085707319438597301674004),(310,316946804904938326380119359513),(317,1139536614571851963),(319,1445725857519599676),(323,309514329408709984077557989401),(325,1062975419295498403),(327,13134568226422339739683),(334,15772483785),(338,9445818464107210014865),(341,12148170884),(342,14020088499304699273276),(344,89464606297072073175277604),(345,76473302856242410617045036),(346,140754267521119),(348,626469296887594293143093444636),(352,693273020692386448246155976724),(353,131403519107230),(358,131402915176610),(360,11274756121),(362,99516809453715),(364,1153058959534145740),(365,107601076468778784187547749),(368,815240602996326428),(374,38690238323562511285649468),(377,5192923331760982463072209833967816),(380,13134644787616005070889),(381,106114751733918),(382,132503030800542),(383,109953914445833),(392,1126004372997906579),(394,12544200349672429264915),(403,145687572529156),(404,70730720768154582065520804),(406,131956697792617),(409,1531345382562005077),(410,316946805458381187586128683040),(425,9335097462319832473769),(427,1004408282839204014),(437,140754267521243),(441,17181819099),(442,140753663516894),(446,9445818464107209531561),(450,9445818463005818880175),(452,16979460159),(456,1139548158973976733),(461,13909408034862441963580),(471,9224227823599186321540),(475,138554572283969),(477,8707655931444424056965),(498,8449599694786998206597),(502,106114550341785),(510,15089819498399544918034),(511,139103926198429),(515,14020102025496744124445),(521,104466155282579),(531,12953297008),(534,3579069212452561485833),(543,140753663410366),(544,15973703870),(548,99516675235989),(549,1139548160047939628),(550,222658218901580),(557,1531272257522475028),(560,139105000104156),(561,131954817966121),(564,1139536614571860141),(570,995408229403304106),(571,102816686710932),(572,1878071421747167292),(589,140754468946125),(604,9445818464106203160752),(608,990910679573217413),(625,17181794494),(646,6490680587497205353362951908958233),(660,14020102025497146785821),(664,8449581680390569140357),(669,13872528057513099665449),(684,1873567820710346808),(690,9445746397716005126177),(692,2596457946921626782605488106635296),(694,123709756735686),(702,8671001163216125796516),(703,125357748199465),(705,106390194929469434022330395),(711,1126032413967524030),(712,8043699254927503499411),(735,107599010140684363212816420),(738,130307497607341),(761,1031427131153162388),(764,38690238400132501849415736),(775,9335119974268373172288),(781,1860047126492176426),(788,140754468642973),(818,1139548159443943597),(822,4169360513163856257056),(824,9445818464105129156753),(829,1891582220629278780),(847,792320313167218020418461048849),(862,1053968221517553861),(863,121510733480134),(897,139105000104172),(919,140754267545822),(921,38690238422648848235438116),(923,9335137994716478873769),(924,218255339962372),(925,21269757464107774800830190233114116104),(926,220459195646028),(928,3318039),(929,213858098855952),(930,224853215133712),(932,16175087817),(935,3547417),(937,13134563722822712401961),(938,3252489),(941,3219725),(942,3285261),(943,3350797),(944,1896038535417593891),(945,215507366297616),(946,1860009738398629923),(947,220455168622608),(948,1932095923363209242),(953,37782916796574630708518941),(955,990912329042010260),(959,3449113),(960,3121433),(964,3416349),(966,216061149134924),(967,3547421),(968,29015916919841163728584720),(972,3481969),(973,3514697),(975,88520887820434),(977,140754468700379),(979,3350823),(981,828761848245592197),(983,3547433),(986,3416365),(987,3547437),(988,167678610489360),(993,38690238328066110912954388),(996,140752321208510),(997,3383611),(998,117112149655684),(999,14647165196274395291652),(1004,3350847),(1005,1139532766214004890),(1010,3547457),(1011,1445708812404367385),(1014,3252549),(1017,3252551),(1019,257522056795260124798828969992),(1020,139104396026052),(1021,842274297536159913),(1022,3252585),(1023,213862125879372),(1024,1031441426817654949),(1025,217710416576588),(1026,792320313167227029267520266281),(1027,4722695268184109531156),(1028,224307486343244),(1032,1126004372998037667),(1033,132503030833310),(1035,7707625168552931266524532009476126),(1037,4169401060404647886880),(1042,9335119983066211024996),(1044,7859258841836089974932),(1047,990909029164671124),(1051,3514721),(1052,959372835650158745),(1054,1878058225996693540),(1055,132507191951564),(1056,35893476559417857852318040332864102460),(1059,14020102025498623180845),(1062,1067470223769706644),(1067,109961364119641),(1073,13423018073),(1078,1697927436652216380),(1084,792320314938127972792055300137),(1086,12819243169),(1087,15839617194),(1092,1153060608667246805),(1095,77380144799411771899748512),(1107,732891937394493123879929782280),(1108,1031423832416870548),(1143,1031430429688012948),(1144,114852675792884723245228092),(1156,257520847316002153662985404445),(1159,9445872513900143747292),(1162,1026932878649893029),(1172,1153060609002873052),(1183,16107995241),(1185,990910679572963476),(1187,123706736386205),(1189,2056396),(1191,792320314938272089629398597649),(1192,3088741),(1196,3911115109376611991556),(1197,105565935583377),(1198,3416405),(1199,139103926198485),(1200,3481957),(1201,137454121820338),(1203,316944085375287054670485651488),(1205,9445602264933125718185),(1206,77380144799411771899379857),(1207,3416445),(1208,3121473),(1211,2292179711696774761222180664901661),(1215,32644834507276465109377092),(1217,279805884528870625290760855577),(1220,792320314347832162432544219161),(1221,9445602261633181343881),(1222,871548477895258300936769216537),(1223,1711489363026616428),(1225,21762362033678585266511876),(1227,14020102025496744132637),(1228,990910679572750483),(1230,9298212976966775767068),(1231,140754468692181),(1232,8449599696438547783828),(1233,122060287942854),(1235,139103053717532),(1237,911162558709727164258098479149),(1238,10403119255),(1240,3449209),(1242,871548476862227118711416299549),(1243,117110337872019),(1244,3121521),(1247,316950432568012046783952158752),(1248,2892097),(1249,97021019827457707991564320),(1250,584377824689863854081204355237),(1251,17181941996),(1255,3911115109377417396240),(1256,8449514108801221181593),(1257,833265447134036008),(1258,7969952822025367265413),(1259,3449189),(1260,1130524467246309524),(1261,69219378967641615043338372),(1262,96718788228420167501291537),(1264,8707894651364149108900),(1267,121504357056540),(1268,7121258459103539544200),(1269,106115020038291),(1270,101167217713299),(1271,1603343596529229865),(1275,1153060609606951085),(1276,125906430894243),(1278,3416421),(1281,316950432973813390957628071961),(1282,120960776315076),(1285,8560320698775009566884),(1289,140754267545790),(1290,140754468831452),(1291,1153060609606656197),(1292,72846340749793457857699976),(1293,828761849185280169),(1294,69219342056131922356371597),(1295,101167217877155),(1297,9335097462319832539309),(1298,99517413482644),(1299,129757943210180),(1300,56220954281838906400981132),(1301,105014837387408),(1302,12550824068),(1303,1126025815018324131),(1306,99517816127620),(1307,999920078253678749),(1308,12953575568),(1310,131956428775489),(1311,1013431976647418013),(1318,132506923262125),(1319,140754267414718),(1320,139104999973054),(1321,105015911235728),(1322,12819325072),(1324,21269432995074136129253292100850810900),(1325,9297996750854388424749),(1328,8707908163813708046537),(1330,3449173),(1331,1715922041469313044),(1332,137453047865507),(1333,13872528052565297266729),(1338,111225344855152483302383633),(1341,132504104607902),(1342,16980517054),(1343,178677753790540),(1345,129757741392035),(1347,85838345315541998721253396),(1348,17248559200),(1351,8560320698775009304709),(1352,125908377215140),(1353,1139531116543770772),(1354,8560262138234817290393),(1356,1697927436652347452),(1357,283758665448800272),(1358,102816686710948),(1359,869297544567750809),(1361,121506639339669),(1364,309517654397435780977037541401),(1366,15369576614),(1367,13872528061361390288921),(1368,972892981521744021),(1369,15168397490),(1371,13872514550564118929464),(1372,56221544649715656646959237),(1374,2629913),(1375,8560320698774203957381),(1377,3088665),(1378,316944085375246506878595940372),(1379,911162558709718157057434591277),(1380,125908847075529),(1381,128655344099495),(1382,8707786537483153735837),(1386,8117490725474308169876),(1387,1062975421308805284),(1388,990878239079800859),(1389,693273021061321334668216442900),(1391,56496835052256629158711927204013907988),(1393,871548477452536443167740338208),(1394,130857454813385),(1395,14020088499303357055005),(1398,1697914240901873700),(1399,871543943390394556651951104032),(1400,693275741587213894793495289881),(1401,316939249118606273941963350048),(1404,1031423832416952468),(1405,1031430429688086697),(1406,1531277205324406809),(1407,257520847869404475874271952925),(1408,279805884196725646422773596185),(1409,185270796533776),(1410,257520847758724011432014643229),(1412,13872528061362195595289),(1413,1004422576154566802),(1415,1603389776219381796),(1416,959367887847833753),(1419,34155991763765506775162905),(1424,871548477452536442067221741593),(1425,1715930838636208196),(1426,106114751766686),(1427,2596457948433374528592112544874544),(1428,316950433158370914133973893168),(1432,16107765865),(1434,14020102025498287677499),(1435,65289853477488417613971589),(1438,4612194980716524044344),(1439,70126147164364328548991108),(1440,120960574890132),(1441,99517748903973),(1442,139104999932013),(1444,21269432945554116374103402128552935432),(1445,102816485245076),(1446,1603389776487841893),(1448,869294245227561108),(1452,131403183644834),(1454,137453047791779),(1455,38690238400132501513895992),(1456,3088753),(1457,792315780876008606474164346905),(1458,95668787273893),(1459,1157550456076796000),(1461,1153058958460067984),(1465,911162558709718157058575507504),(1466,140752388079803),(1467,911162558709718157057434427433),(1469,9445602261633785397393),(1471,122060287451283),(1473,138003340689595),(1476,1044961020786090153),(1477,111229919737759704090804272),(1479,137454725873854),(1481,125907571638434),(1482,1071984269562937545),(1483,10201014325),(1485,995415926924337330),(1490,123155503587413),(1491,1711498159119638620),(1493,101167217746067),(1495,99517815996548),(1496,139104127500461),(1497,129757741654180),(1498,9335119983066211024940),(1503,99139259480963673854910532),(1504,70619943362116930723917523280567279664),(1505,128457186454244464937205808),(1506,1837526928593756245),(1508,1878054376631935001),(1510,13134568226422339772457),(1511,139104127590618),(1512,250093207523047756379608817689),(1513,33853834064321745101848592),(1517,139103993372892),(1518,1080969475564830879),(1519,12544222869320035377172),(1520,1062975419631181997),(1522,128453091209504457738747952),(1523,1769961385082691605),(1524,871548477895258300936567914521),(1525,12544213862120780636180),(1526,693275137234948523123475161108),(1528,106390084249006641368277017),(1529,1157564204535250996),(1530,141304223629376),(1531,792320313167218022068265541673),(1533,792320313167218022068265410585),(1538,15385147560759205765140),(1540,792319407653467450361688490009),(1541,14020102025498220527661),(1547,72846340790325854235574436),(1548,16175161545),(1549,596743320480203008157689331852),(1550,16779190497),(1551,1139548160853123229),(1555,1697916440126726180),(1557,14020102025498220863548),(1561,1126004372998103194),(1572,131945757810733),(1573,14020102025497549430813),(1574,66498890031626628634001540),(1578,1139515171880214682),(1579,68915450169053607925415964),(1581,70124486732196270763475077),(1582,2596457946921811353640012016230425),(1583,68916741670855888258367620),(1584,15385579923368548597820),(1586,1878071421747036220),(1587,99517145063570),(1588,7859263336088862007444),(1589,37782916828106975731023932),(1590,309519165960682791220285775897),(1593,954875284611965077),(1595,8117409651884117090444),(1597,130857454346403),(1598,12080062489),(1602,812122821762973238486863757380),(1603,1153060609606901933),(1604,8449581680390569533588),(1605,9224430485583491866778),(1606,900812295256481924),(1607,6789217068525546578053),(1609,132507057823962),(1613,207182077077110800),(1616,1139543212782469324),(1618,9445872513900143681693),(1621,986392784549593245),(1622,815246651384021124),(1624,1139543212782493853),(1627,8892389116999154548900),(1630,1878071421747167324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2354810 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ac31a847f158d 0xa5e05a834884b3 0xd1214cc6030b99 0xd2214dc31d01aa) (w 0x200426242bf98ce 0xd22165c40f1522 0xd22190c0e5044a 0x2e9444d432b81c2)) (q (w 0x3e4193432f89d6 0x1baa07cc993007e 0xcde2ad83318cc6 0x161a1a7c5a50b91) (w 0xbc21aac52b08fa 0x2e6c2af43778f72 0x1fe21bfc6e90936 0x1ba201dc90f0076))) (q (q (w 0x197437543938d92 0xe762a38a36872b 0x11221cfc9c107b9 0x156c1ca43a7827a) (w 0x237c09e8c56872b 0xb5417043a9916e 0xd1c46988ab027a 0x9420e43ab8632)) (q (w 0xef61ae88a2804b 0x32b21f3c1a10ec5 0x102663388bd043e 0x2c36481db0701) (w 0x149c36e4429919e 0xa5e0f582968863 0xcaa219c3a5132d 0x323c005432b8426)))) (q (q (q (w 0xb9c4d544358b56 0x11761e581568887 0x442244c9710865 0xb845a544ab8f02) (w 0x762259c8ab05aa 0x15042a881d99706 0x31425584328997 0x1a40ec4433832e)) (q (w 0xcfc00584cb18ee 0x234c09e84b3043e 0x87c5a541d99156 0xe4e2a98392867f) (w 0x14fc22a83a10235 0x1ba4373849b1156 0x16da1c9c6c90726 0x6441f344ab87f6))) (q (q (w 0x14d431d86d88323 0x12ce2a88ad487cf 0x80445683650655 0xcae1e5838f0082) (w 0x132e0d082ef07bd 0x13365f68beb139d 0x13560cb80c50221 0xd4a124c5f70491)) (q (w 0xb140ef44e98b46 0x576238815c83bf 0xcba020c3cb0081 0x151c234432f8af2) (w 0x14163018b8888d3 0x1182284c3a515cd 0x1c6c29d44618d86 0x148627f89d48a27))))) (q (q (q (q (w 0x253a14cc5a30531 0x13e454a452b8e3a 0xae623982b88a73 0x80a065c71d0195) (w 0x8dc02b42038e2a 0x1be10e806e80af 0xcd210ec35f04d9 0x1c5402a426d8e32)) (q (w 0xcae1d2832a80ab 0xe420f4c71503d1 0xc6409843358d86 0x14e630485388723) (w 0xcaa136c35b04d9 0x18cc0a9432b8746 0x10d61b2843482a7 0x2392274c60309d1))) (q (q (w 0xa459f425784ae 0x14ee1098b4a8053 0xfe4158755007d 0x28e0b880a31935) (w 0x317a0b8c7a710b5 0x2a2b0c04f0086 0x169465b402b8056 0x16b62608c4c8b13)) (q (w 0x234a2d9c2df0e75 0x194c2e345cb8746 0x16ce0fc85b28ba3 0x20222e9c5270f85) (w 0x23322eac6410c62 0x16ac2d645d785ce 0x102c22a45db8d66 0x178e109836e8817)))) (q (q (q (w 0xd94308804f1431 0x15b62b684548bd7 0x9230bc9c50b91 0xe8c52d402588e2) (w 0x23a100c20108e3 0x322a047c067043e 0x14ec46946198da2 0x98231bc0b50a77)) (q (w 0x190e45284130812 0xee407e87410fad 0x190c01982e91692 0xec41e581070c6e) (w 0x139405c80b506e2 0x18de29a88f085d3 0xba61b882e91535 0x1a2e18c8af91201))) (q (q (w 0x23843678725149d 0x30ac3c6468f91ba 0xbc43dd868f0d16 0x17a42db42f1846e) (w 0x1a2c46946998c66 0x18cc25786e08d17 0x1a2c21882f10d32 0x14d463242f1816a)) (q (w 0xbc64b789fd05e2 0x2d9c49886cf149d 0x1a2e18c868f15f2 0x8f412185bd04da) (w 0x2d41e584af0c86 0x45417889fd18ca 0x1b0443a886b0e9e 0x190c136868b0be2)))))) (q (q (q (q (q (w 0x2d41e581070a5a 0x90c460423d89ca 0x1d3c4d881150d82 0x8f436e88871102) (w 0x8f605a84e50a76 0x190c13685f10d15 0x1f744b782ad0487 0x14ec11e83e112ce)) (q (w 0x1394174806d02ea 0x2d41d883cb020e 0x41c29d864280db 0x3ec170423d8796) (w 0x36430a88d30c4a 0x22ac39e86db1956 0x25bc63284310a6a 0xb4c04081170efa))) (q (q (w 0x17f207dc4e50632 0x20242d8803503da 0x1dfc29a86db022e 0x1f7c2e987c312de) (w 0xf8452c89670fba 0x8f43b384e501f6 0x1f4c3ea87d90ffa 0x1b41b883b10772)) (q (w 0x75c55e89dc806b 0x1b41b880351536 0xe9c345403589ca 0x12dc34685b10d1e) (w 0x1f7c1f088ab0db6 0x1dfc4ae896f180a 0x5d40888ac50efa 0x1b41d884e5006a)))) (q (q (q (w 0x15ac2238484806b 0x174c22d89ce80db 0x75e293876881f7 0x8f61e5853b0485) (w 0xfe42d88a270751 0x8f405a80eb14b2 0xab436d85e70c4a 0x41c27289671156)) (q (w 0xabc1f087dd12de 0xd61ae83b1006a 0x1df408b80810ecd 0x3141dc87d518ca) (w 0x14dc13380818a6e 0x13941ae843302ea 0x90e24483e0847b 0xd41ae823d055e))) (q (q (w 0x2d0c149403586e2 0x8f618c838104be 0x1ffc3ac826780b6 0x240c2c788fe8527) (w 0x200c39c81d116b2 0x302c14183190702 0x14b421880b90192 0xff42fe42e98a6a)) (q (w 0x8b431e82890eca 0x257436d80a5096e 0x444562877b0efa 0x97c3d2884905d2) (w 0xc641c0844d1012 0x14d4605843109ca 0xec454d817302ea 0x29636e86cf06e2))))) (q (q (q (q (w 0x19cc42a875b04cd 0xe0412f82930c36 0x8b2133c3190d9e 0x17544ac87610f4e) (w 0x97c13386310512 0x8b618c86cf0702 0x1904258845f0479 0x2e4367822d0a6a)) (q (w 0x454088800d016a 0x5cc0ba817903ae 0x1d3c3db8a651536 0x21ec4438881110a) (w 0xb9c17282df014a 0x139401a83710762 0x5d41748110801b 0x1b3c2ea87d90772))) (q (q (w 0x139421883710762 0x1dfc36d86dd0c72 0xf843ee87df12de 0x1f3a006c035001a) (w 0x12dc4018011085e 0x139436782e9022e 0x190431e8c0b0862 0x1dfc36d86dd0c72)) (q (w 0x1f743ef895d12de 0x3415783e112ce 0x3601a83b109ca 0x139421981750101) (w 0x90c0068371055e 0x188400c400d801a 0x361ae800c8033 0xa44146801500b5)))) (q (q (q (w 0x14d422f84b0802b 0x179c59f832c806b 0x5431c890280b7 0x10c460588090ebe) (w 0x21d443587b712de 0x166427a805b0d82 0x1ec22b8551091e 0x1c0ed81e708aa)) (q (w 0x1c94164862116b2 0x12b42b88a4f0e0e 0xe0412f828309ca 0xc641c181331956) (w 0x22ac1d888ff00b7 0x6940d08197031a 0x20600683d507ae 0x3ac052c225068d))) (q (q (w 0x20636780808173 0x23fc22a82e10965 0x234c408827702e7 0x1b3c1c08cab0622) (w 0x65c0d288ab0632 0xec40068081031a 0x9bc4a38172801b 0xe94469881104ee)) (q (w 0xc6465583810746 0xe9445588ff0622 0x20636783b1001a 0x23a0b9c5cb0019) (w 0x20441d7408f8cb6 0x26c449f86c082eb 0x1c042b38bf1106a 0x5d422a808f0e62))))))) (q (q (q (q (q (q (w 0x1b541e582e115f2 0xc4465584df0af2 0x9dc40883830266 0xec40b983190702) (w 0x20400683a5079a 0x3600683a51156 0x32040c0eb0329 0x2172006c70f0d9e)) (q (w 0xb9c31c869708f2 0x2f9c07d408f8746 0x5207dc26504c6 0x1d6c07d8291006a) (w 0x221c3db81a10322 0xe3c36d888114ca 0xd61ac850c802b 0x5207dc00d11ed))) (q (q (w 0x221c3f283e1032e 0x139417386390db6 0x561c7870f06ba 0x103427a84250ad9) (w 0x17d4341850511f6 0x205c34f41739206 0x10c40f68637139e 0x21d443587e512de)) (q (w 0x23020bac70f06ba 0x5d436085f702e6 0x2cf4480801511a6 0xe3c1d983b51206) (w 0x15c4392870701f6 0xd7427283b1149e 0x19f439841918e1e 0x26fc2b387010e0e)))) (q (q (q (w 0xe3c47f81a50a5a 0xec41e5819101f6 0x64638784e50daa 0x6564a3855112d9) (w 0x1c142ce8681128d 0x10fa0d0c48d0aa2 0x240c1d887250ae2 0x10ac57288fa83af)) (q (w 0x299441b84b10b0e 0x220444285e70cfa 0x14b41cd82ad0d82 0x23dc1c788ff034a) (w 0x13940c886ad001a 0x240c0eb870f06ba 0x19842f385c8801b 0x5d446986c10442))) (q (q (w 0x2cf422a8901002a 0x3ec1c783b3076a 0x64436586cd0d5a 0x34387835d09ca) (w 0x5600188e4801b 0x5bc160400d801a 0x1b0c367891081f7 0x5d40b68a4e82eb)) (q (w 0x19e41ff855e82db 0x1bfc230849b0aea 0x12b4482871f0e02 0x5b40ba800d0762) (w 0x5b648183b1001a 0x8720a6c52f0299 0x1c84482419183d6 0x340ba83b1149e))))) (q (q (q (q (w 0x75e006890482eb 0x2a8c580827b127d 0x4cc63383470756 0x1a2445584131956) (w 0x79e1d8831918aa 0x5343c58a6515f9 0x5d40f380c511fe 0x75c1d88c55025a)) (q (w 0x9b421441e782da 0x11dc54e80a9004e 0xf2c08381e706de 0xec4006831918aa) (w 0x23fa006c16d03ae 0x5d4006816d834a 0x1e40e78a28801b 0x5d655c806700ee))) (q (q (w 0xe72006c00d11ed 0x3447241cf8aea 0x7e4122400d89ca 0x29f448141e78bda) (w 0x1bfc3e4883e83db 0x8b638f8c1f08c2 0x8f649f8b0111a5 0x90e34483950cc6)) (q (w 0x1a245ed864f0479 0x26b42ec84d6847b 0x11042538ab30a3a 0x90c11e84550aea) (w 0x23fc0d281070dd6 0x179c14e425f94a2 0xb5413a800a84c7 0x20432782130546)))) (q (q (q (w 0x2c044b388d305a6 0xffc40d88fb04c6 0x230438c825f0a3e 0x294447f81a504da) (w 0xb4033866684bf 0x10ec21e84390b9a 0x26b426884d70a06 0x8f422a85750a3a)) (q (w 0x1a2408386eb0486 0xeea016c8ff034a 0x259c46982d30c9e 0x206c47d82631602) (w 0xcec016851f07fe 0x1ad435b82ab0672 0x1c640a3824704be 0x23fc0d2826d1182))) (q (q (w 0x86c14c402d94a2 0x2c0452c893f07f2 0x230438c868905ce 0x1e3c0a6423d84da) (w 0x2b1417788750146 0x69438c8b050d82 0x13a449f40a3818a 0x31411e88d30146)) (q (w 0x9b4460802d1156 0x294425688ff034a 0x264a051c6890d86 0xe22064c1150192) (w 0x28e1d883b30146 0x15ac64d80c917bd 0x32640d8581062a 0x75c00680a311c9)))))) (q (q (q (q (q (w 0x28e3908158801b 0x1b9a006c4e50019 0x5d208ac49b1942 0x11520a6c2ab0676) (w 0x1b9c2a381598c3a 0x5d637f86e90936 0x56624d81590dcd 0x2f9211ec22113c1)) (q (w 0x9ac54d88710576 0x1ec49f807d0d82 0x55413c827b168a 0x319c1a380b505c2) (w 0x32ac1c081471182 0xec462a81330632 0x76c17041559206 0x8dc1b7806b0686))) (q (q (w 0x1c7c27288ff02aa 0xc641c0841302ea 0xf3c1e983cb020e 0x340eb80c70d86) (w 0x161a0aac1470762 0x52e2408a750296 0x2f7c4c9856b15c5 0x55447b4175822e)) (q (w 0x76e42f844282ab 0x24fc2d183531181 0x90e48185e70bee 0xdbc000823702e9) (w 0xb845628a1f1936 0x51c08380b501b2 0x21ac4ae88750e9e 0x137c3608873106e)))) (q (q (q (w 0xd0a000c7451062 0x40bac3470bc6 0x21c441b87990296 0x240c12186c110e6) (w 0x234c47f822d09be 0xec436183cb020e 0x20c45e280c88003 0x52c34a87450c4e)) (q (w 0x257441b87990cde 0x21cc43887070e9e 0x15dc480887510d6 0x90c03d8a230d82) (w 0x1a2417a830304a2 0x9840f68237029a 0x23fc10f84df0452 0xc7415582e111a6))) (q (q (w 0xed400086b50636 0x5541b8838b0766 0xf4c1e58107028e 0x31c36183d1079e) (w 0x61d8800d03ae 0x2ab42d180190bb9 0x22c445b8019884a 0x237a064c2830742)) (q (w 0x32412188d90032 0x179c0f685f50bd2 0x1b0c1bf871f0702 0x15aa00cc4ad0762) (w 0x2f7c18a80fd03ee 0x14bc26a89b504d6 0x20dc47f88ab018a 0x21ac439874f12ba))))) (q (q (q (q (w 0x139400c86c110ea 0xf4c0eb80c70002 0x6647b83b1001a 0x64063c38d1155) (w 0x21aa00cc001001a 0x23da064c6c11792 0x6418c80c7818e 0x6472800d0002)) (q (w 0x2006c4810b0d 0x289a000c00306ba 0x205a00cca170cba 0x2fa207ec6370862) (w 0x23fc2b381a5073e 0x52e0008a4f0e02 0x9cc46982e700b5 0x1942a8816705c2))) (q (q (w 0x1ec4a3845500fa 0x1c1c48182c90c42 0xe0447f85710e4a 0xe0c09983111956) (w 0xa1c387814b0632 0x16e4558001120a 0x25b42a08195107d 0x15444474065928e)) (q (w 0x1f74630859c8297 0x18e404783db08f6 0x2a047c70f05ce 0x76409e80811756) (w 0x240c047815591a6 0x1bf451f80650cde 0x22ac18c89470ae2 0x23e14388fe80cb)))) (q (q (q (w 0x44828a5500ca 0x9fc1ed4065878a 0x5540cac2e70c72 0xc640008903147e) (w 0x22ac39286f50e12 0x554000808e82ab 0x23dc02d8065120a 0x19636788f680b7)) (q (w 0x8ec598405b80b6 0x240a047c6c1183a 0xf6c07e8155983a 0x21d443587e512de) (w 0xb3c1e48169011e 0x1c3c2b884e50dfa 0x41e58107149e 0xf720b4c05b06e2))) (q (q (w 0x1f2c3f2837915b2 0xdba0ebc87b110e 0xd045668b3f04a2 0x7b611081d9847a) (w 0x2e4110866103b1 0x2cf40ca890111a6 0x15c427281a11206 0x41c38788ab08aa)) (q (w 0x1ab400084ad0796 0x5a436586cd0d62 0x11ac2b283dc8343 0x154444381d70fca) (w 0x123443e86a683af 0x2e40f6414b8296 0x2cf40ca890111a6 0x1b6c312814b1206)))))))) (q (q (q (q (q (q (q (w 0x22ac22a84e503ae 0x68437b86f90e1e 0x1ab435886cd0d96 0x12b41e5810702d2) (w 0xa1c47f805b0002 0x3f205cc9050002 0x1f944b783db17f6 0x3f6000887510d6)) (q (w 0x17d447d84f51729 0x3f436085e702e6 0x88416a806b06de 0x2cf40ca890111a6) (w 0x23fc2b887251206 0x41c14384e51156 0x1c2402d80010796 0x29aa02dc9050172))) (q (q (w 0x182c350406b9362 0x1c4c43c40b98ca6 0x1f7c4d8808e81fb 0x16e02d8014811f) (w 0x11a0a5c00311e9 0xf22023c05b0e42 0x191c49b416982fe 0xffa0b9cbcf104a)) (q (w 0x24ca0bfc9010c96 0x240a0cac4550c8e 0xaca08ac6c3022a 0xf6c1ee82e7034a) (w 0x17a436088750fca 0x151c0bf81150e32 0x437486e70936 0x240a08ac4e50d86)))) (q (q (q (w 0x1bcc572417f8e3e 0x240401685a311f6 0x1b042f385f50bd2 0x6941ee87df1362) (w 0x454384817f11fe 0x16c3618001095a 0x2394455804709ca 0xf72016c35d0006)) (q (w 0x16e38780478912 0xb40cb8001120a 0x4543618154822b 0x556323887e822b) (w 0x438c80471209 0x23c1ee4047832e 0x408384e50e32 0x45402386c3032e))) (q (q (w 0x402d4047805a 0x1f9c1ee405b832e 0x40f78935011f 0x157a08ac05b032e) (w 0x5fe37d850f0972 0x44998a3d011d 0xdcc0ca408f832e 0x1bf40bf8a150cae)) (q (w 0xb4c38d8a7d0cfa 0x425683d907ba 0x4543618197028e 0x23e0168047011e) (w 0x23c08ac7e711fd 0xf72047c047005a 0x11c0478719022a 0xd7401681970002))))) (q (q (q (q (w 0x23e39088fe808f 0x16c1ee87e7120a 0x4023870906ba 0xf72016c02d032e) (w 0x18cc2b440479386 0x45628f8cbc80b7 0x23820bfc71f13ed 0x6565d88bb50c8e)) (q (w 0x24120d0c36f0685 0xeaa0ebc02d0b96 0x76614181470426 0x7640d083a703ad) (w 0xc640eb83cb020e 0x23da0d0c00311ca 0x241401681d7871e 0x7fc64d41a18342))) (q (q (w 0xb41d288aa83b3 0x32920d0c1a1120a 0x7b648184610e3e 0x11520f7c2e711a5) (w 0x73c1ca88fb04c6 0x26c4360893f0bea 0x1a240f783df0fbe 0x68436184e50002)) (q (w 0x73e0d086c303da 0x7be23b85e31695 0x41c0e7813d0892 0x1c6405741cf8796) (w 0x28c0e787090e36 0x2be00a81a10d86 0x6940e7c0a311fd 0xe4a057c0af0342)))) (q (q (q (w 0x7de0d0802d0e42 0xb446983a11155 0x7fc0bf890283ff 0x5fe0d080af0d86) (w 0x7620fbc1f711fd 0x21cc4ae8837062a 0x14bc3608ac510d6 0xbbc0fb88ab0486)) (q (w 0x1c6434484e505ba 0x5fc0ff81ef016a 0x41c1e581a1015e 0x7be12186c083b3) (w 0x7641ef87df1362 0x5fc344871903fe 0x2bc0d084e50002 0x65c455417f802a))) (q (q (w 0x7b2057c0af02fe 0x23da0bfc1a10d86 0xb446981d98716 0x73e0e781a083db) (w 0x185432784cd021d 0x100c07c410f8d86 0x11a44808135096e 0x2c0e8845509ca)) (q (w 0x3640888117021e 0x41c0408175016a 0x1b0c19b866d0796 0x1d3c265886b12ba) (w 0x21d43f283df05ba 0x21cc41b83550002 0x139434481ed03de 0x53411440818e32)))))) (q (q (q (q (q (w 0x20418e84091182 0x51c1e58107039e 0xf7c16981d90cda 0x7b40f788750fca) (w 0x1a24057802d0146 0x1c6400084e50342 0x684051816d02fe 0x31c0164001802a)) (q (w 0x61ae80af0002 0x1742016c4730cd1 0x19341a740818d7a 0x2be38789048147) (w 0x31e17386391551 0x223207cc2ab0d71 0x225a087c35d06b6 0x43e08788c306be))) (q (q (w 0x241a09ac0bb1521 0x80448e88d7072e 0x5b616f85d6829b 0x1b6a0bfc63d0b71) (w 0x25bc28441a18c7a 0x53a0e8c7dd039f 0x15ac285837b050a 0x1e3c3b38a9b105a)) (q (w 0x21ec44381790f96 0x234c172850900aa 0x30241578533034a 0xd741d284eb03a2) (w 0x20b4405806c83b3 0xddc3b3874314d6 0x20dc2c380890d22 0x142402a888502f2)))) (q (q (q (w 0x14cc0d2871b0d82 0x13ac0e88c09055e 0x764141835d074a 0x1c6c1d2853310da) (w 0x1b617181e680ab 0x2204044c9d713dd 0x113c229866683b3 0x7b62f485be83cf)) (q (w 0x128435c831b0b59 0x7de36886b883df 0x203a0ffc4970d51 0x18b436c42018fda) (w 0x18e41d686e08453 0x8ee2508840845b 0x16ea11eccb1115d 0x90e31f829508be))) (q (q (w 0x29e08c80a70f3d 0x8b208cc1c307ed 0x134a0e1c5330e22 0x2c2a128c4a90202) (w 0x168c56b425f8a2e 0x9964fe82f884c7 0x92c0b782b700fd 0x1ebc3f283db048a)) (q (w 0x5be2e2828a80ff 0x99e2f882650ab1 0xd7402a81d10405 0x159c1d8804680ab) (w 0x6861d181a0808f 0xa2135c0f10691 0xa61a483410d6a 0x27a13ac397108d))))) (q (q (q (q (w 0x18e45bb4277803a 0x9ee29186d884f3 0x130a13fc0e5068d 0xa1e250828589e6) (w 0xa26027836704b9 0x74e38e81d315dd 0x97a0b8c1710ce9 0x16942be40a98152)) (q (w 0x11ac24f428b8442 0xfc4180836c851b 0x1c440d5429187e6 0xb8c34a41ab89b6) (w 0xa5627884ce8527 0x23e414ec4271155 0xace00188f2855f 0x24139813d0305))) (q (q (w 0x60e0748286827b 0x292160c3a11601 0x168c35c40a581ca 0xb562fd8aae8593) (w 0x9fa128c42504a1 0x2c3c263427f843e 0xb860d88a7a85bb 0xba609a80dd0595)) (q (w 0x96a126c5370499 0x13fc165425b86ce 0x18e4044867a8597 0x80424142ef8e16) (w 0x305a100c459080a 0xbc610482310c0e 0x25aa17ac4251561 0x1c9c50942f98602)))) (q (q (q (w 0xc4636783bf0607 0xcfa18ac36303e9 0x147c5d3433781e2 0x1ad420d882f0b9e) (w 0x103c27f89da8673 0x85e10b82628677 0x23fa19fc4250bc1 0x70447f434f89f6)) (q (w 0xd4e39588fe8383 0x23fa1aac54b11fd 0x154c47f435989fa 0x6fe0df88fe86e3) (w 0x23fa0ddc1bb11fd 0x1c9447f43738a9a 0xde62a788fe86ef 0x23fa1bdc55111fd))) (q (q (w 0x123447f437f8a92 0xe4e2b888fe8713 0x23fa1cac56f11fd 0x162c47f439b8ae6) (w 0xe7e24988fe873b 0x23fa1d3c49511fd 0x126447f43a98b1a 0xee62ca88fe875f)) (q (w 0x23fa1ddc50111fd 0x13dc47f43cd89ea 0xf4627788fe879f 0x23fa0e3c1c711fd) (w 0x164c47f43d38a7a 0xf5e29f88fe87ab 0x23fa1ecc54111fd 0x6cc47f41b5836a))))))) (q (q (q (q (q (q (w 0x6be0d788fe8367 0x23fa0e4c1c911fd 0x168447f41c5838a 0xff62cb88fe87bf) (w 0x23fa1ffc59b11fd 0x166447f440d8b3a 0x109e2cf88fe8827 0x1cc2214c5790939)) (q (w 0x15e42ae442b8af2 0x10c62bc855e885f 0x732219c5790ac5 0x15e428141cd8af2) (w 0xcae36a832a8873 0x94205cc48b0171 0x1c7412c425189f2 0xd61d1803484b3))) (q (q (w 0x31a040c44f0101 0xd5437440c78746 0x10f61c986fc8877 0x10fe38c82eb0439) (w 0xff2220c39f0d55 0xa5204dc3ff0136 0x168c5304295884a 0xd3c17444438c02)) (q (w 0xe241bf83fc85d3 0x111e1af8ada8713 0x109460c86bf0815 0x116e27885db0893) (w 0xa6a16ac35f05a9 0x724213429b8436 0x2fc2c043a7874e 0x117e0008892817f)))) (q (q (q (w 0x11a628c851b0d71 0xf7a235c3930e5d 0x17d44624479831a 0x121633785dc8903) (w 0x2d72244c71d16e5 0x20f43ee448b8636 0xbac38c83e0891b 0xdfc1e98454891f)) (q (w 0xe8c31c8a9886ff 0x176c0f744938e32 0xe4c1bb837483df 0x125612388e486eb) (w 0x101224bc0e91449 0xcd4455449994fe 0x159c2508294866b 0x127661386c0852b))) (q (q (w 0x1b02194c5890651 0x2b92257c70f06b6 0x184422044b18cde 0x12ce1d784268883) (w 0x86c30189d1003d 0x195c650401f8b46 0x2fe05f86c0896f 0x18cc0a988810db1)) (q (w 0x6d40e4807a8973 0x132e40986a6836b 0x28aa266c4250c25 0xa8e15482a3011a) (w 0x173a267c393099d 0x134e2d18bb3143a 0x2a6a26ac38b1305 0x1b6a26dc6950576))))) (q (q (q (q (w 0xde422a44df872e 0x143c25b44ef87ae 0x1b0c230872f0dce 0x12de1ca872e88c3) (w 0x13d62e384650d41 0x27e44f683210015 0x1b0c12a432186c6 0x16ec100869a84ab)) (q (w 0xa6a100c79912c2 0x17bc255429b86ca 0x13de27985308957 0x22aa067c31d019d) (w 0x13ee472807580ea 0x26dc005821f04d5 0x71c1fa426b943e 0x17fc46644fd8e4e))) (q (q (w 0x168c2e445018c06 0x225c1b0888c8a07 0xe7c350450593a6 0x14361cf83de8a17) (w 0x8c419f4517869e 0x6cc03d433f8b56 0x128426741b3838a 0xeec09444cf87a2)) (q (w 0x10c62d4129809e 0xb2636182c88a33 0x147228dc3d103dd 0x128c17941818302) (w 0x7ea179c5430d8e 0x16a40fb41fb833e 0xcfe304833e83ef 0x170c2e084850d25)))) (q (q (q (w 0x2ec1a344858c4a 0x213448a83468a47 0x86c5484527898e 0x5c00881168a77) (w 0xf41244017880a 0x360d3800c807b 0x69e25083d10985 0x92620880f10989)) (q (w 0x10161dd81c70255 0x199a12dc23304b5 0x1ab42d486e70936 0xd0c18e84088a7b) (w 0x14fe11b836116a2 0x2242129c23304a5 0x49a2a0cb9718fa 0x10a2093c125191a))) (q (q (w 0x125446041a98352 0x222c38f8628892b 0x152645088a31136 0x141e2c385070b09) (w 0x224c24a836511c9 0x9f416285de892b 0x14b465e42c596b2 0xe061e283808a97)) (q (w 0x1b62184c30911a5 0x1b0c01d43c58a5a 0xe4c21289a28077 0x13b447584eb09b2) (w 0x69a2a6c4e511da 0x18e434a454f8a3e 0xeb450145518e16 0x8b44dc85508aa7)))))) (q (q (q (q (q (w 0x23022acc5f70e16 0x26e437042ff85fe 0x11522aec63904f2 0x32244d084a308e6) (w 0x83e10788d28abf 0x15fa2b1cbe111a5 0x7f401d4565884a 0xc8a01dc7f91252)) (q (w 0x13342ef41fd8156 0x16a4323861d0bca 0x1b0c1a9846a8647 0x133632a88d286a7) (w 0xf9a2b6ca1f11a5 0x2240ed43e792de 0x180455f41db8e32 0x2d84065456f844a))) (q (q (w 0x88446940cb8a26 0x189431c85cf0ae3 0x15de3028ae48ae7 0x234a235c37708d5) (w 0x194c27a45798ce2 0xade15b8a9a89eb 0xa4a2bec2e31355 0xc6c45442938e2e)) (q (w 0x120e58184828aff 0xcea0b7c16f11a5 0x8e219dc6b30a42 0x1534448423986c6) (w 0xa2c2af85ce8b13 0x884074840f0676 0xcfc022800a8443 0x11612884250c12)))) (q (q (q (w 0x12e2145c2a111a5 0x9bc46942a18e16 0x1e40d8804884df 0x1ad421a404986ce) (w 0x26dc00782be80f3 0x1bb436284ee8363 0x127c21342bf8dce 0xd9e01988a68677)) (q (w 0x13bc21ac61d0879 0x23c36182bf0dd2 0xc5450f800a857f 0xb6a24fc36313d6) (w 0x99a16dc31d01aa 0xc1c469426786b6 0x84e10988d2860f 0x234a182c30511a5))) (q (q (w 0x834469421f843e 0x12e632f88d2841b 0x234a277c65911a5 0x1924469455f8cb6) (w 0xaa615488d28b17 0x234a2c6c66111a5 0xa9c469406980d2 0x9f6141827c854f)) (q (w 0x234a113c283044d 0x9cc46943018602 0x19e03388d284e7 0x19aa2c7c2830ccd) (w 0xa7c46945938506 0x16561418668853f 0x234a17bc2f711a5 0x9c4469430b8616))))) (q (q (q (q (w 0x18603088d284e3 0x234a031c06311a5 0x2894469459793d2 0x166e40988d28b33) (w 0x234a2cec28316b1 0x2c94469447588ea 0x16462c888d28b3f 0x234a0eac28303a9)) (q (w 0x1fec46941318262 0x169660d88d28b43 0x234a2d5ca1b11a5 0x2be446945ad8b8a) (w 0x16f62f988d28b63 0x13211fc23f11a5 0x81c469404d8506 0xe461c888d2840f))) (q (q (w 0x234a274c4e911a5 0x186446945bf8bd6 0x28e05188d28b83 0x5320bac17511a5) (w 0x1994469414d8506 0xb6141802c8b87 0x234a148c29111a5 0x64c469437d86fa)) (q (w 0x1c603888d28327 0x234a2e2ca4d11a5 0x85c46945c7990e 0xbe617c88d2842f) (w 0x234a09ec13d11a5 0xc544694337866e 0x7d60fa88d2862b 0x234a13fc27f11a5)))) (q (q (q (w 0x125c46942a38546 0x88e11188d2892f 0x234a135c26b11a5 0x132c46943318662) (w 0x14f6141853c8997 0xb120f3c28303cd 0x146446942838506 0x8e611c88d2858b)) (q (w 0x234a110c22111a5 0x834015449f893e 0x14662d685c8841b 0x1f322e3c6c50b8d) (w 0x87c00545c9843e 0xbac02d45cb863a 0x16642e4834680b7 0xcdc09e87cc8b93))) (q (q (w 0x87c59b45d18d5e 0x12ec2e145d381e2 0x172426344bb8946 0x117c47e45c3905e) (w 0x224a2ebc8f90bab 0x173a2ecc2ab01ca 0x12d22edc5710972 0x449740bd817a)) (q (w 0xe8c02945e39146 0x5dc2b540538e1e 0xc7406e85b082ef 0x5be107816e8ad7) (w 0x6ca2f5c4ef138d 0x143c65045f3859e 0x394021812a8bfb 0x182e1cd859e8087))))))))) (q (q (q (q (q (q (q (q (w 0xcfc30ac2510015 0x186631c83c4867f 0x8e654481c70471 0x186e25f85990015) (w 0x10da2f5c71f0bd5 0x12ea310c47f09ce 0x128c2e844bb8d5e 0x189e18d8a2e8ba3)) (q (w 0x21cc3cd8bbf0909 0x12161fc88710f32 0x1b72314c3990db5 0x5c411746318732) (w 0x1b41588753051e 0x21d443587af13fa 0x22aa036c63503f2 0x15b400741718382))) (q (q (w 0x15720e0c17506de 0xdcc455422f88fe 0xac623d8478851f 0x22aa1b9c6c30895) (w 0x262c09240e381c6 0x6ee0dd88aa824b 0x3222225ca7b09f9 0x2a23cc4a109e2)) (q (w 0x189e298855d8c4e 0x22aa31bc425099d 0x181c2ef40ef81de 0x8ce33f86b50466) (w 0x75616f81d51235 0x19064618001118d 0x922053c0a7034d 0x190e47d800b0942)))) (q (q (q (w 0xa2a324c10710c5 0x165e2cb83011596 0x87c29f801b0042 0x862a288aa8037) (w 0x49a29fc5471155 0x324c49d41018202 0x77c311412782e6 0x169c1088a0a82e7)) (q (w 0xab61c782ac8a8b 0xe1a0b3c1671155 0x28a4218454784e6 0xa0404c845108a6) (w 0xaa45ee82bd062e 0xaf635883468133 0xc5e26189430b91 0x1a822d3c6b70b91))) (q (q (w 0xc0414541a98352 0x193610c8b508b93 0x1d0c3f480170b6d 0x12241da83b308fa) (w 0x69417589890d36 0x27f443a874f0fca 0x21c43cc8a7510d6 0xd7438c84eb0d82)) (q (w 0x52407d40178bd2 0x181c16240fb82f2 0x221c2844149860a 0x9be1378380858b) (w 0x1e612880790aed 0x2392128c4690a8d 0x11bc2ca435186a2 0x20622880808703))))) (q (q (q (q (w 0x249a1d9c7230f45 0x1554198447d887e 0x23f42d682228663 0x100424145478002) (w 0x120e007884c8803 0x23e2048c0910519 0xc642e8428d86ba 0x49e2d781268b5b)) (q (w 0xa8a1d9c3d70765 0x168c2b742a390fa 0x4f618f813c8adf 0x1722021c3650085) (w 0x1b4c0f045af8426 0x1126278844883c3 0x7a223c4ed088d 0xd6c247401f86ca))) (q (q (w 0x13b635b8522891f 0x3224ac4951181 0x14bc0fd400d8e3a 0x83e107851883f7) (w 0x15f2133c70f04cd 0x13fc11045198bda 0x148e2f888c08443 0x31a2bec5f50c41)) (q (w 0x65c16040c786ba 0x135627584d48583 0xc8a149c5f70525 0xb8c2ac43238c96) (w 0x9361d6824c8ab3 0xf202dc71300b5 0x4dc455403d8bee 0x4e609c88aa826f)))) (q (q (q (w 0x22aa099c1331155 0x156c455413b8276 0x155e2ab88aa8ab7 0x22aa034c0691155) (w 0x36445540e181c2 0x6e60dc88aa81b3 0x22aa0dbc1b71155 0x3ac45541bd837a)) (q (w 0x3b607688aa81d7 0x22aa06fc0df1155 0x18c455406780ce 0x6b60d688aa80c7) (w 0x22aa1ecc3d91155 0xdc4455437b86f6 0x6fe0df88aa86e3 0x22aa0d7c1af1155))) (q (q (w 0x594455416182c2 0x58e0b188aa82cb 0x5020afc15f1155 0x51c0a14141828e) (w 0x3ce0a380f28287 0x10ca0e5c1470395 0x51c2184433828e 0x51e0a381cc8863)) (q (w 0x132a0e6c6070d51 0x364005458b8b16 0x1a1437e45c981d6 0x27e031809e8ba3) (w 0x1702310c6830879 0x19bc38245c1826e 0xad633782b48c9f 0x9cc09e813b070d)))))) (q (q (q (q (q (w 0x194e30f82a8870f 0xa1a32ac0210eed 0x181428540e381c6 0x142e0318162850f) (w 0x12841e8839309a1 0x7fe30281fe8cb3 0x17fc00c86770351 0xd4c361803b0ca2)) (q (w 0x1ce03988588077 0x1a9a0c0c1890301 0x1b9a0c4c6570922 0x1ec0c486e90bfa) (w 0x1bf41e183c114f6 0x1cb4361867d0dfe 0x6a616888928313 0x1342168c3bd1239))) (q (q (w 0x224a1dec4550a22 0xf3c0954491851a 0x19460b883f68bfb 0x226227ec36309f9) (w 0x25fa0d1c1a309c2 0x17bc270865787f6 0x196e4938939125e 0xa3a32bc65711f9)) (q (w 0x252c21e465f832e 0x198633e837708e6 0x1a9a310c6cb0c41 0x198e33084270df6) (w 0x59a25fc4bf18e5 0xa3c18b466582ba 0xa3c5a0466781de 0x8241a3466981de)))) (q (q (q (w 0xd4c62442098636 0xf6e1d0824107b6 0xfb222cc4590931 0x1174360425b84b6) (w 0x37c0b3466b8e32 0x9dc15440df80ce 0x186030847308ce 0x9de28186210b29)) (q (w 0x1a0c36581730bc9 0x15f407382d482e7 0x20ba073c0390e2e 0x1ba216ac0ed0822) (w 0x68448044678d62 0xd74360886b12de 0x24042f788fa8a07 0xf9448285030afb))) (q (q (w 0x104435b84c109b2 0x447e800f105e 0x5418d831d0016 0x8cc2d2450388ce) (w 0x2cf448183050467 0x13641ae831904c2 0x10440ae86b70982 0xac083800b07ca)) (q (w 0x447e800f105e 0x140c18e831b0796 0xf94480838f002a 0xc6c18e800b001e) (w 0x140e00a800111fa 0x16560c6819702cd 0xc1418d83190465 0x5418c88f68467))))) (q (q (q (q (w 0xc6428188f68b4b 0x119e2338905002a 0x2bc281c3531205 0x2be23387190e36) (w 0x240a089c6b10225 0x248a233c32d09aa 0x135c2108113190a 0x11542ba851d135a)) (q (w 0x119c375811b1206 0x21ac43989fd0f36 0x23c38f832d0d82 0x13641f2835d0d62) (w 0x10441fc86b70982 0x2c007882f082e 0x41c00a831b063a 0x2bc384800111fa))) (q (q (w 0x10ac1e841138b4a 0x8cc130432d8796 0x8ce18c83cb08e2 0x241459a86250551) (w 0xd742ca83e105a6 0x25bc43a87e50e12 0x684482441790d6 0xac0ae8233082e)) (q (w 0x10442d28113065a 0x25bc00783e5105e 0x2bc38486c110d6 0x2c35b84c109b2) (w 0x23f4083831b063a 0x240400a835d0002 0x3c18e800b07ca 0x5418d800111fa)))) (q (q (q (w 0x20bc20883e50afa 0xc6c18e800b001e 0xae00088fd002a 0x984229860d0059) (w 0x173c2e684830866 0x1adc35a841b044a 0xb1c37f402d8636 0xc64358827d0b3a)) (q (w 0x9c41ab40af8636 0x19dc31186ff0dfa 0x25bc36e89048227 0x198408942338fba) (w 0xf2c35886b5076e 0x136412486488227 0x23f40d2865e84e3 0x13c4321432d8002))) (q (q (w 0x2742f7835791f6 0xd741dbc9051202 0xc7400582710a3e 0x447e80150636) (w 0xa2a1f2c02b0d6e 0x75c482428b8ca6 0xf9600a831907ca 0x1c2438d811306fd)) (q (w 0xc6400088fd07ca 0xd5a089c02b002a 0x1b9c38f89031036 0x15542a184550236) (w 0x23f4358811306aa 0xcb428f835d0002 0x5418d831d0056 0xf4c02a89048227))))))) (q (q (q (q (q (q (w 0x106c2a385db0042 0x2c01586b50226 0x23f400a831b063a 0x324c48141138002) (w 0x173c007802d0042 0x2c11286b50836 0x861e5831b063a 0x2c0401086611205)) (q (w 0x1adc1388319029a 0x173c089802b065a 0x23f420d85cd0bce 0x89435a83cb0002) (w 0x41c18d831d0016 0x150c5e74021802a 0x106c11285cf0042 0x2c00088fd0d6a))) (q (q (w 0xac00a831b063a 0x1bfc02386fc8043 0x147c35886e30c3a 0x1f945b18902805b) (w 0x1c1c2b385811076 0x9f405782c70e3e 0xe8401686830c46 0x150c4d3871b08aa)) (q (w 0x1ac435a83550aaa 0x9c428f835d0632 0x5418d831d0016 0xcb435b800111fa) (w 0xeda016c1130056 0x24141e5814d0e1e 0x9c40898021005a 0x2c1ae802b0a3e)))) (q (q (q (w 0x5418c831d0636 0x8635b800111fa 0xae482839711ed 0xb60608ac30d81) (w 0x7ca023c0e10691 0xc0a060c3cf0736 0x2fa089ca391296 0x1c0a05fc7170332)) (q (w 0x114421986470d8a 0x1c9c21341f388a6 0x4cc1c14271838e 0x4e609c81648267) (w 0x4ca137c6cf04dd 0x153a099c6cf078e 0x1924562809d016a 0x19642b2842501ee))) (q (q (w 0x166c1c2427d899e 0x102c62f42c780f6 0x170408e8655098a 0x3fe002813701fe) (w 0x4761b282190691 0x10c205bc4dd016d 0x7245bd41e783ce 0xcb60de807a8607)) (q (w 0x1aa40ad83af0225 0x1a40b343558cfa 0xd3c33240698aae 0x3bc333828f0b86) (w 0xe1618c826e86af 0x1a9a1cbc3a90d4d 0x112a1dbc40d0cc2 0xf1e39387050736))))) (q (q (q (q (w 0x10121f2c66307bd 0x4960e383bb024a 0x46201bc095006d 0xefc37f409594f6) (w 0xc7e18f83868233 0x2a1c3c3c30b3d 0x10bc23a806104e6 0x59c0af813b026e)) (q (w 0x2a241aa406180c6 0xd56187860704e7 0x44a202c66107f9 0x1c9c30281ff02b6) (w 0x10461678a528817 0x1fe3f2807f07c1 0x12ba20bc39307fd 0x93e1fd84e1049e))) (q (q (w 0x106e1c2813300f5 0x23ec31985f1049d 0x4dc005424f9202 0x104a09bc6cf063e) (w 0x1a6c209c47b0726 0xa840a9851f10be 0x18cc17585f10e1e 0x10ae0708b4a8843)) (q (w 0x21c5fb816b0f21 0x221c2b487cb0fca 0x2cd41c78b2910f6 0x41c28f842b11ee) (w 0x18cc17585f10e1e 0xe3c2098b28810f 0x19c155841b11ee 0x7ac043816700c6)))) (q (q (q (w 0xeec00a80e10842 0x240c1758633049e 0x17c447c870f0376 0x2bb425740879202) (w 0x11520b5c3fb09c2 0x171420d84b70af2 0x19f41bb83190d9e 0x23ec2f8816a849f)) (q (w 0x93c47b416b9202 0x12bc435896f166a 0x17c438788fb09c2 0x4b413444139202) (w 0x1f940b087b317ee 0x21d428f844d0f96 0x12bc43682ed10d2 0x23ec47b84e1071e))) (q (q (w 0x18b431d85b5049e 0x3840b581f10826 0x17c438781bb002a 0x27c03d41619202) (w 0x166c265867f0096 0xf7c21386610736 0xddc0b083bb073e 0x230447c81bb010e)) (q (w 0x21e4c781668097 0x198422a86770995 0xf7c1cd839506f6 0x27e1bb839f084e) (w 0x23f41ac86670029 0x21140bf404b8096 0xe8c0fc82df00fe 0x12c29188c100ff)))))) (q (q (q (q (q (w 0x240408388f90e1e 0x5864b781a08097 0x5ca0b5c6830c45 0x1ba20b9c5a9084a) (w 0x5fe361808f06e2 0x10ea025c04b120a 0x1b433541a1811e 0x9a629382c6849f)) (q (w 0x11520f6c95103d9 0x19fc2c584cb0abe 0xff403d8395058f 0xe7c1a781af037e) (w 0xbb614783770a2e 0xdc636586770879 0x6bc0df85cb04d1 0x169c2cc82610772))) (q (q (w 0x3bc18b82ed06ae 0x12b42eb4269851e 0x7ac0f684ae85db 0x170c13084d907f2) (w 0x228444880ef062e 0x4da0f6c0030be2 0x6fc285816701da 0x9bc099807b00c6)) (q (w 0x21ac4b78b3511ce 0xacc2a68633095e 0xc387828f0be2 0x7b401081c10042) (w 0x23e417688fd051e 0x11f2076c9010096 0xc5c130834f03d6 0xa3c49d88f501de)))) (q (q (q (w 0x682099c89311fa 0xc09941378d86 0xbb447e813701da 0x9a2076c04b11f2) (w 0xf44264413386ee 0x686147816702ba 0x2d440380f70cb1 0x23ac38781a11122)) (q (w 0x23f414783770a2e 0x1c1207bc2ed0006 0x2cd41d88625072e 0x9bc02088e707ba) (w 0x6fc2cd807b0cfe 0x4dc07b818d035e 0x84387837711fa 0x21ac4b788750fca))) (q (q (w 0xc448854d095e 0x52c48085f105da 0x23f409b80ed0266 0x10602588f905da) (w 0x1394076c06d0d81 0x54c42f85510e16 0x23f207bc5f103f2 0x23a448980f70cd2)) (q (w 0x246c001870b043a 0x121a07bc1f903aa 0xd9c21b87f3101e 0x14d43d7879b0846) (w 0x195c42288430fee 0x7e401c83fb0b76 0x4ce31e84e50be2 0x18141e683931729))))) (q (q (q (q (w 0x23f433e81331226 0x3bc0d341338d12 0xa3c00188e90297 0x10444b80f70266) (w 0x247207bc04b1202 0x92a07bc0f702fe 0x1f743d48053021a 0x99c387807f04ca)) (q (w 0x14e16f85f103f2 0xc159843f11d5 0x23f414781f90296 0x19a400a407f8002) (w 0x224c00088fd00fe 0x3dc02589010082 0xd4c0a588f480ff 0x447e828f00fe))) (q (q (w 0x3dc02988930006 0x10602589010082 0x190445f828f0295 0x12c020888d0006) (w 0x1432025c12f0083 0x117446140538776 0x1c02020c0410096 0xe4c21e83ff0be6)) (q (w 0x241a025c08f0d86 0x18cc5af407f8732 0x26c0e540f78e16 0x1b341e9818107fe) (w 0xf441c4837108aa 0x26e1c986590942 0x239204ec4e10139 0xaec200410d869a)))) (q (q (q (w 0x1f944eb80fd0b6e 0x63c44388810212 0x16c3708b270336 0x17c404e82eb0c66) (w 0x3f61d2870f0a6e 0x17c4099c09d11f5 0x5fe1d2870f0a6e 0xb4c2b4818d00a5)) (q (w 0xa1c35486250cc2 0x5fc1cf867d0c0a 0x14dc38780fd1206 0x23f447c8041074a) (w 0xf5c0ac40539202 0x2414361804b0dfa 0x14e02983cf0726 0x240c48080fd1209))) (q (q (w 0x104029808f06ee 0x23e41ad88fd11f2 0x23e447e80011126 0x18cc2f8823a80a7) (w 0x60a07ec70f074a 0x3f4481837506fe 0x240400a80e906b2 0x3f602988f90082)) (q (w 0x14c07e81371209 0x22442a68b3c81fb 0x4361d2810d0006 0xacc04dc3770135) (w 0x4dc47a410d821a 0x9f2086c10d0006 0x1c3c1d28893032e 0x23e402980fd06b6)))))))) (q (q (q (q (q (q (q (w 0x8043f041598082 0xf8401980390062 0x17b416f81f90b66 0x840e040318c6a) (w 0xc201cc8930067 0x140c48240318e32 0x224c0cb83a10062 0xe448084ad06b6)) (q (w 0x3f40ac8053021a 0xc6480804111f2 0x230201cc11b08a9 0x18dc32440318062) (w 0x163a029cb3d0083 0xc6420d40fd886a 0x56633e837c821b 0x3142728a670db1))) (q (q (w 0x5fe38586330a6e 0x5a41e481870251 0xe4c21e8701059e 0x10c06082c28253) (w 0xcfc2128b9504ba 0xe4c02783bb0c12 0x10f420887008087 0xcea060c3930d9e)) (q (w 0xde4167816912b6 0xf3c025843d0e02 0xd4c04786c30726 0x5a634387048097) (w 0x11a0c0c4e50aa5 0x27a0c3c21306ca 0x5204fc1bb0776 0xd94021418f830e)))) (q (q (q (w 0x66e47d80150087 0xe4c1e78b7f040e 0x63c29b86568343 0x17a431981a109c2) (w 0x27c47d41a191fa 0x1014220409f9206 0x71425941af873e 0x17bc28f809c837f)) (q (w 0x61c04f83ff06a2 0x304195870f0376 0xe4c1e78903037e 0x195c3128158813f) (w 0x14dc47d85ef09c2 0x240c18281af013e 0xf3c1c988fd0342 0x81c255819a813f))) (q (q (w 0x14dc370888113ae 0x240c319818f074a 0x23f4387809f06ee 0x24141c983cf16fe) (w 0x224c480803111f2 0x27e47c88fd0002 0x1b6a060c67d0399 0x18f42f783fb1646)) (q (w 0x10a0acc70f0746 0xe4c5bf88fb18ce 0x5640188015079e 0x23f4482890111f2) (w 0x10e47c85d5013e 0x239402583650251 0x23c361800304ae 0x23e447e80011126))))) (q (q (q (q (w 0x5d2021c0310086 0x1b2c2e8404b81de 0xdfc0d983d5073a 0x31a42b084c30256) (w 0xd64018836501d2 0xc644980150086 0x52047c04b11c9 0x27e021828f0296)) (q (w 0x2cf204dc09b1205 0x26c02083a506ba 0x2404021809f020e 0x4dc48288f90062) (w 0xd6420b40318086 0xa3c01881711512 0xa441c383f68083 0xd5c544804106da))) (q (q (w 0x17f2020c03102e2 0xd243288125006e 0xde0b880e106c6 0x6d41f9860b16e9) (w 0x10e54483bf070a 0xe4c32c80a707fd 0xdfc4ec409b87a2 0x27e07483590d96)) (q (w 0xe6c1ca84a50285 0xc6438086b90706 0xf92053ca890d9e 0x71c5448a39075e) (w 0x52092c3c314f6 0x422094c0310472 0xfca084c39b0c9e 0x4a4449414382e2)))) (q (q (q (w 0x52e38587328253 0xeec47e824d11f5 0x52c481419b86b2 0x5401b819b024a) (w 0xc454483bf0056 0x240409481f90be2 0xc01b88e48057 0xbba01bc0311512)) (q (w 0x1a741384125875a 0x13f422583c70736 0x2394481819b06c6 0xac01b81250006) (w 0xc409489010be2 0xae48288931182 0x1c2c020811500ad 0xc451c81c9077e))) (q (q (w 0x3da01bc9010c66 0xd7c2f884e50a6e 0x13641d3864880af 0x23f44358b0881ef) (w 0x17c40838041006e 0xde385835f1202 0xe6459e839301ed 0xefc51c88f7006e)) (q (w 0xd7c0188a891202 0x2f0c43840378056 0x13941cd86c10e0a 0x50c47e82d30b3e) (w 0x17c40188a890082 0x14a020c35f1202 0x239402188f70732 0xdc020805711fa)))))) (q (q (q (q (q (w 0xac1af80310006 0xae48086330e16 0x1bec2bc858b08a9 0xeda01bc3af072a) (w 0x240c1d780370cfa 0xf0c51c859f0392 0x240a01bc0311512 0xfcc0da83a9058e)) (q (w 0x2a241cd83950b3e 0xfcc18489028083 0x1043828687036a 0xac0188a89006e) (w 0x137c061402b9182 0x1c2c0fc81531102 0x19437f40378c7a 0x137c28c866f006e))) (q (q (w 0x1c2c0a9888110be 0xde0fc863d1512 0xebc33e8a7b076d 0x28e40e483931206) (w 0x10601b8a890786 0xc448080371205 0x2a241c987050cfa 0xac48080310082)) (q (w 0x59a015c9051182 0xde031850b0152 0xc0c020c3610029 0xc4544802b1472) (w 0x1961aa890280a7 0x2a240b8804107e1 0x30e17c80148153 0xfd4169810905f5)))) (q (q (q (w 0x14c01580311512 0x240431985e90e16 0xe4c0b440f7875a 0x10406180f7036a) (w 0xac0188a890152 0xac018806500a6 0x171c22a402b920a 0x1b9c24d80fd1512)) (q (w 0x1b0c0188a890766 0x163a015c02b06a6 0xc6373849b0c3a 0x21aa020c6870dfd) (w 0x18cc26e866b0a96 0x2414029c5ed0e3a 0xac46088f911fa 0x172403040659202))) (q (q (w 0x1b3c086831f0616 0x2a615688f680c3 0x182061c86b12de 0x21ac4b780c30a12) (w 0x13742f882670d82 0x241448188fd0e2a 0x5447c80651182 0x23e422e89010056)) (q (w 0xb7c31e81e880c3 0x14a404e8bd280cb 0x8a403e81b7074a 0x4340bd8146813b) (w 0x27447b86cf0632 0x25bc15683e700ca 0x21cc41b858710d6 0x14b426e85f10d82))))) (q (q (q (q (w 0x14c2eb818d0e2a 0x240447e802b002a 0x4bc48288f900c2 0xcdc00540539182) (w 0x1d743b84061892e 0x4c22b80d100ba 0x4fc543814f0b22 0x80c1d88c33025a)) (q (w 0x1ec3f2878f00fa 0x14cc0cf83a5058a 0x18405080ff0166 0x16b4588849704de) (w 0xc94256802b066e 0x4e18c86cf01d2 0xe8c13384d90475 0x107a02ec5f10c7a))) (q (q (w 0x2c4413f812100d2 0xc5c27f85a7098e 0x484023406181d2 0x57403081670b96) (w 0x169c18b84c709fe 0x1b72023c49701d2 0x92430a40618e2a 0x144c25788fb09b2)) (q (w 0x147c03088811362 0x169c24b81d7008e 0x1c54074805d0be2 0x20a2032c9010056) (w 0x23ec0c184a10892 0x220448189b10a26 0x67c1d2806100b6 0x17400980650a66)))) (q (q (q (w 0x3a401587151202 0x5447c8053025e 0x267416e40139126 0x2412029c4ad03ee) (w 0x4ec1c140138026 0x4e00988c080b7 0x161c11484590b6d 0x12c00a405d84f6)) (q (w 0x240408384eb04ce 0x447e802b0042 0xaa025c01311f2 0x4c47c804b00aa) (w 0x12e2f8849c8027 0x4e46080131209 0x2fd4374823d0dcd 0x258a030c6c31236))) (q (q (w 0x1b0c0aa85a9015e 0x1ba429f819480cb 0x14fc01c40698dce 0xe637486e70936) (w 0x97c33683b10e0d 0x59c0b28b4b031a 0xb6c0058067043e 0x189437186950cde)) (q (w 0xbac2f8871b0d86 0x184a03dc0e10b32 0x188c0ef85df02e6 0x156c22a85a90d06) (w 0x1e6403d86eb0a7e 0x21ac4fe803910e2 0x17ac48188f90cd6 0x1b0c00a84dd0be2))))))) (q (q (q (q (q (w 0x1ee480802b0026 0x172413085cb02e9 0x5403d836f0ada 0xf40f8832680f7) (w 0xe340bc82b7048a 0x7ec336800d0216 0x14bc57f89b5017a 0x27f441b807b033e)) (q (w 0x21ac43987af12ba 0x240c33582eb10ea 0x117438d85f109ba 0x4c01589010bd6) (w 0x7cc22a400d91f2 0x4e422a403d8aaa 0x98408d829f041a 0x3bc02385c30dd6))) (q (q (w 0x1152023c331134e 0x1f6198807b933e 0x46c03e86e30305 0x2c18e802e80fb) (w 0x115447d84ff0ba6 0x1bac28f85431036 0x3a424b85a700fa 0xac0cf86c30662)) (q (w 0x54023845d1126 0x1b0c47c800d11fa 0x4c2f589030026 0x19f43028150801b) (w 0x117412781da805f 0x279c0f7407d8be2 0x1f426c84dd11fa 0x309a03ec6c30daa)))) (q (q (q (w 0x1c7c36086e70c4a 0x1b0c47e890309ba 0x60c2a4409d8be2 0x1f404e84ad134e) (w 0x1b54015845d0e36 0x240400681f911f2 0x1ba203ec013002a 0x27624d86e703ce)) (q (w 0x20c2928583029d 0x1d4c216849900b2 0x27f441b80110486 0x1f8c24687890f6a) (w 0x2c14066873b0fba 0x1c6c2f880851212 0x1f40cf83a108ba 0x23e400682df03f2))) (q (q (w 0x239a006c02b1202 0x46c00b845500b6 0x11c4d386eb0c4a 0x19b41d880210006) (w 0x13ac48081a50662 0x447e86c30056 0x46009800d11f2 0x2fc22a8567171d)) (q (w 0x13ac361851f0a86 0x29d426d40178762 0xe3400b86eb0c4a 0x23f4198801101f6) (w 0x69433682eb07c2 0x20dc3cc88f90002 0x21cc43887e50e9e 0x1b0c38b86c110ea))))) (q (q (q (q (w 0x43c48085f10026 0x3401584eb020e 0x5e2f5891a8023 0x2224372803d00d1) (w 0x1b0c15984ef0e3e 0x401088fd0382 0x4c0158011002e 0x1a52008c00d020e)) (q (w 0x18d4360885f00da 0x1c5c00bc2e30112 0xbc16c403d8be2 0x2f44489867d1832) (w 0x2fd448d86c300c2 0x183c33e836a805f 0x11e5fa891b0d86 0x11c372806512bd))) (q (q (w 0xbc47e800311d2 0xbe361891b17ea 0x1bac4fe86251799 0x23f436089a710d6) (w 0xbc000871b010a 0x43c2758011007a 0x240400681070be2 0x3600986c30056)) (q (w 0x4637382b90dd1 0x1a4a006c00d1181 0x4e23f8ae3056a 0xbe1048a35068d) (w 0xf638a85f911f9 0x1112023c04511f5 0x1094027860909f2 0x6ac3b988fb08f6)))) (q (q (w 0x8ea02cc63309ba 0x16447e80e909e6 0xc4728187074a 0x224c2f486330e2a) (w 0x23e4015800d1202 0x16e29c88fa80b3 0x25fc1fc83fb0922 0x23f426e852d007a)) (w 0x1862df88fa807b 0x5448180659126 0xf601e80698bde 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,53),(6,15302394024),(7,117110136389781),(8,77380587633829832986787868),(9,4103816276642626123864155640568986451625713696),(10,180),(11,316946806048839142924582494249),(12,9445872513899539767501),(13,70729281728437306442948652),(15,8449563648397122257049),(16,12013019161),(18,116561655931021),(20,70126147101307335622434980),(21,1867872),(22,2596405947394019424885703350362117),(23,815244452293673092),(24,77380587633869428493156397),(25,527420491853391542294914891801),(26,96718677692073662367473689),(27,67405731848665510044860444),(28,1153060609605337116),(29,1153060609002873032),(30,288591352048891396878752906033827615703064),(31,12949938620908582281220),(32,140754267127983),(33,869297544567193644),(34,117111478624409),(35,117109331009608),(36,7969862727490012913812),(37,38689611179299999488221220),(38,1135006066506440749),(40,842274297536069785),(41,3969875685359262381998058253488414636906938396),(42,563003284097572889),(43,37783101282028114428534809),(44,8412580057467071070232),(45,107763482173512),(46,2329659645097054082173094611705443510693317063935667732484),(47,13490266265),(48,8892145887979558731820),(49,79724055724060),(50,8892145887974122684440),(51,77524495597596),(52,6235503957803232755736),(53,15532735019199156912169),(55,1044961018973954181),(56,132506520559660),(57,201763470950416),(58,106115221594140),(60,8892402610752384737433),(61,1153060608532979916),(63,7084387462558930935837),(64,8892375604550803562701),(66,257520847869404473674510442525),(67,940882792350540414233315475484),(68,1896077572308312105),(69,132506722279496),(71,64382384245927608066605084),(72,131955422724237),(74,77380144655275688941789329),(76,1471372335586450777677332152342182011702638740046726570028),(77,140752254050400),(78,5192923331761425220956569072934941),(79,1130520616606310496),(81,1058473471150161964),(82,1031423832416788613),(83,559613280178185362455529259037),(84,14020363234275937132609),(86,119859250946199),(88,12544240887017348177993),(91,38690238382114254243725368),(92,9445818464106740031689),(93,125906229436562),(95,2292169806060729644923381283528729),(96,1153054009718079657),(99,4612194978515957162009),(100,316944085707432044532582293529),(101,4169459609948582846505),(102,96718788228411921164140573),(103,137454121558163),(105,1715930838636208164),(108,99515802738716),(109,1153060609606721580),(111,8117288052494147354652),(112,99516071190556),(113,120960574496796),(115,4169401049958951755801),(117,99515802624028),(118,2596428237267821182192611186024489),(119,117110136283164),(121,7822104116319625445405),(122,68916741670855888258506900),(124,1126024165750907012),(128,534850550051423518200243052676),(134,842272645784633372),(137,132504842936464),(140,1153058959533809851),(142,815244451555475589),(143,1044959371652825253),(147,1067479020398936176),(151,12885368873),(152,1031425481885761580),(153,495214705952534221465114345528),(154,1031441426146566290),(155,16980287584),(158,1126019766160744492),(160,837756402512576541),(161,9445602264932789518364),(164,8892159398778441343020),(166,1135012671696379949),(171,12886278201),(172,4612140928723895984173),(173,9445818464106941358256),(175,720660612707876892),(176,15385161086952324735021),(177,990879889287643164),(179,990879888884989980),(181,1126029664987136170),(182,1080956273908129837),(183,1031444174589943852),(184,106113677393948),(187,192420910940183),(190,7969822189595405746312),(191,4612194980716322463769),(192,38690238400122052998832153),(194,1878060425221546052),(195,815244451554623516),(196,16980517057),(199,92919000563740),(200,49872912934533216390684697),(201,1139536613296480300),(206,871548477452536442068228349969),(209,954873082366599253),(211,120960574455904),(212,11275534393),(213,4612194980717128228937),(214,106113677910044),(216,959367887847760034),(220,106113677860892),(221,88520954478620),(222,106113677795356),(225,14020088508101597437981),(231,1878069770600325149),(232,1445724206372757533),(233,18777313062001057206856291759597944864),(236,1715933587213492265),(240,124259512311955),(241,137453047701667),(250,828761847507230764),(254,837768498751226005),(255,9445818464104860745873),(258,1126024166354886803),(260,99517145047188),(263,8560320698775344799788),(265,99517145063468),(266,12148088985),(267,129757741391916),(272,8449568162992671105068),(273,8707894651364685422636),(275,8412471993069535789101),(277,106115020169379),(278,114852675792884723244965917),(279,21270183513564994954152550458213113897),(281,1445794027441717308),(287,8560320691627646812204),(288,792320314347832162433081122845),(291,101167217844252),(296,75566202640626774814515244),(297,6789194548878142374024),(298,140754468823269),(300,111225344823623436009480237),(301,70125113998057619821174937),(304,7084364968207005712532),(305,129757741392036),(309,117110337871916),(310,4169360513163722039328),(313,1085495066498564192),(314,14020102025498623172653),(315,5192920852858736957753473062666285),(316,911162559152462532824600518697),(319,815249399357677612),(321,8560307165983076007981),(322,990909030103982228),(324,70125113998057619821199513),(325,1058442680462311468),(326,12885368857),(327,121510329843740),(329,111225344864161881580216361),(330,14295834719),(331,101167216762901),(332,125907236102308),(333,1031423831812808851),(334,12952928284),(336,4612194980716792324132),(337,1062954526427062316),(338,9445818464107210014865),(339,1062942981554798636),(340,1062946280089681964),(341,12148170884),(342,14020088499304699273275),(343,7516717084),(344,9445723876411010850849),(350,138000857333908),(351,2072672),(352,34155991723233110128828441),(356,139103590564018),(357,8449568162992671105172),(358,131402915176610),(360,1135012669415194681),(362,8117526769665764794396),(364,1153058959534145740),(368,1085473624947957913),(372,1031441426146566240),(374,12886147157),(376,1085473625216458915),(377,77380587534778690275287240),(378,972892981723070613),(379,106114751782956),(380,9445602264933125660716),(381,106114751733918),(382,132503030800542),(383,109962437271561),(384,106114751733804),(386,132503030800428),(387,106114751537196),(392,16174817467),(394,869294244153565228),(400,125907034874009),(401,1139541013624586406),(404,72846340952480183121256612),(406,869290396399943708),(407,116558433886297),(409,1531345382562005077),(410,139102516682780),(412,7707882690307532032794962535907453),(415,110512261243012),(424,12080128057),(428,119311307055200),(441,139103590645804),(443,17248952416),(445,121509792972828),(448,9298240007368015913005),(456,1031427131354554412),(458,14967070816),(461,14966579296),(469,842272647126810652),(478,8634076147123878461590),(482,14020102025498287939669),(492,121510732496924),(493,792358094423393252164782891037),(502,106114550341785),(515,14020102025496744124445),(516,815242252061605928),(517,1085498365570457776),(518,9445732885816805687392),(532,941364485729419361),(536,8154442781860312129565),(540,977397680794959969),(545,129757741752521),(547,10330505466592283009044),(557,8892353077754895835317),(558,11274821689),(559,10201243713),(560,17181942001),(561,131954817966121),(564,124259512238235),(565,16779190368),(571,102816686710932),(572,125908377215124),(576,900812292034994216),(578,62644676799476308268678016412968157257),(580,911158025053409143213663985712),(581,137453047816355),(583,11806425149670160670752),(584,12886147129),(585,1697925786579247149),(586,28589986906136),(589,140754468946125),(591,106115020038188),(600,127558517071983),(604,139104127590444),(605,1139527817874284588),(607,995407681258299541),(614,132507057823788),(617,1062975420369240205),(618,34155991763765507714818073),(625,17181794494),(628,139103590228012),(630,1031440325292490898),(634,77380144857964065217855693),(635,1031441426750316677),(637,106115220537372),(640,128108473483304),(642,833265441161150488),(643,106390194929469434559594528),(644,1711436584387616797),(645,8117288053044708474908),(649,1693406791104733225),(653,1126020867417350240),(656,959382182840967301),(661,96718234970215894344990737),(664,8449581680390569140357),(668,110514073313433),(669,1031441426146566313),(670,9445872508401713176621),(671,139103053766684),(672,12080840761),(674,8560320691627378516131),(677,15385161086952794759253),(680,111225787599531549472981037),(684,37783101322564359634100253),(686,9224403476630312468612),(688,564565947767651419570452988041),(689,1062975419631181868),(693,1031441424804110380),(694,101167217795116),(695,125907571744901),(696,125906229436460),(697,69219341984063878125723757),(699,132507124908233),(703,125906229420180),(708,98966247776308),(710,130307497500716),(711,8855504637150434525229),(713,9298226494919463764013),(715,4746561748331384130623213719846956),(716,99516742271020),(719,106114751643692),(720,842274297536127020),(725,828761849185247276),(727,7121258457454271889452),(728,1031423832416747564),(734,1031427131152957484),(739,140754468823084),(740,99516675170332),(746,14228324417),(747,14228652184),(748,99517816021016),(749,9335083949869669720108),(753,1135023664531472449),(757,16980516908),(779,71335183677961896250147016),(780,114852675792884723580837933),(781,66801010733992304364781612),(784,17181794400),(787,619039238615815896993839128722),(788,14020102025498287628317),(792,14020102025497213886493),(804,13422501913),(806,869294245227430021),(813,76170739305892330049732700),(862,1053968221517553861),(923,9335137994716478873769),(932,16175087817),(935,3547417),(972,3481969),(973,3514697),(981,828761848245592197),(998,117112149655684),(1005,1139532766214004890),(1010,3547457),(1024,1031441426817654949),(1026,792320313167227029267520266281),(1037,4169401060404647886880),(1051,3514721),(1052,959372835650158745),(1056,35893476559417857852318040332864102460),(1067,109961364119641),(1092,1153060608667246805),(1143,1031430429688012948),(1156,257520847316002153662985404445),(1183,16107995241),(1189,2056396),(1197,105565935583377),(1198,3416405),(1199,139103926198485),(1201,137454121820338),(1207,3416445),(1211,2292179711696774761222180664901661),(1215,32644834507276465109377092),(1217,279805884528870625290760855577),(1222,871548477895258300936769216537),(1228,990910679572750483),(1235,139103053717532),(1240,3449209),(1243,117110337872019),(1255,3911115109377417396240),(1259,3449189),(1269,106115020038291),(1278,3416421),(1282,120960776315076),(1289,140754267545790),(1299,129757943210180),(1302,12550824068),(1306,99517816127620),(1308,12953575568),(1330,3449173),(1332,137453047865507),(1333,13872528052565297266729),(1345,129757741392035),(1348,17248559200),(1351,8560320698775009304709),(1352,125908377215140),(1353,1139531116543770772),(1359,869297544567750809),(1367,13872528061361390288921),(1371,13872514550564118929464),(1380,125908847075529),(1391,56496835052256629158711927204013907988),(1394,130857454813385),(1399,871543943390394556651951104032),(1400,693275741587213894793495289881),(1401,316939249118606273941963350048),(1405,1031430429688086697),(1407,257520847869404475874271952925),(1416,959367887847833753),(1419,34155991763765506775162905),(1424,871548477452536442067221741593),(1434,14020102025498287677499),(1445,102816485245076),(1446,1603389776487841893),(1454,137453047791779),(1458,95668787273893),(1461,1153058958460067984),(1477,111229919737759704090804272),(1481,125907571638434),(1495,99517815996548),(1497,129757741654180),(1504,70619943362116930723917523280567279664),(1511,139104127590618),(1517,139103993372892),(1518,1080969475564830879),(1519,12544222869320035377172),(1529,1157564204535250996),(1531,792320313167218022068265541673),(1573,14020102025497549430813),(1582,2596457946921811353640012016230425),(1583,68916741670855888258367620),(1586,1878071421747036220),(1588,7859263336088862007444),(1589,37782916828106975731023932),(1590,309519165960682791220285775897),(1597,130857454346403),(1616,1139543212782469324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2354810 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b04036c1cf10d5 0x43203ec4dd0e2a 0x61c44a82a900c6 0x21ac4b782ad00fa) (w 0x240c18287150d82 0x61a031c21309ba 0x299444988810a12 0x124203ec52d0162)) (q (w 0x192030c07d00c2 0x189403080630bde 0x240c47e8015007a 0x14cc1d286e0807b) (w 0x1b455b40618e2a 0x224a031c893031e 0xaaa023c063008e 0x84c07483450292))) (q (q (w 0x11c1a583510922 0x164034803d1206 0x23e4006802b1202 0x154047403d920a) (w 0x23f40108003020e 0x23e4015803d0002 0x2d342634001920a 0x16ac2ec8348807b)) (q (w 0x41c00a821306ca 0x3c25d8b5c808f 0x224c2eb8021068e 0x3402380150426) (w 0x647c80010d86 0x384279811d18bd 0x31ac1fc805a808f 0xe8c0ac852d00b3)))) (q (q (q (w 0x241447e85e90c6a 0x11e634804680b7 0x2c42031c0e106ca 0x18c032c5210556) (w 0x16c070836518d2 0x3447c800311ca 0x16e01580011202 0x13444885891305)) (q (w 0x18e0638892809b 0x7ac10c87cd00a5 0x21ac1a3820913fa 0x135407786c11222) (w 0x178c168802109d6 0xc02680631146 0x1c5c2f4805b11f2 0x2404000800d0056))) (q (q (w 0x14e33e8078809b 0x23f202dc15911f6 0x3841b2805b008e 0x13448188f9002a) (w 0x19400689010002 0x38402d88fd18d2 0x240c47c801506ca 0x344808001009a)) (q (w 0x116c2624047920a 0x16e25084f10aee 0x5844358491156d 0x18e47d871b0bde) (w 0x1754077867d00b5 0x11c482801500c6 0x2404026890311f2 0x91a023c0010056))))) (q (q (q (q (w 0x136006801506ca 0x126c373853f1941 0x18e361871f0dd2 0x21ac3e689fd0079) (w 0x13ac1a386c10432 0x82424884950042 0x18d42ea89a701de 0xc940318903127e)) (q (w 0x8dc015871b002a 0x24040238001001a 0x224a01ec8f9009a 0x3c02d404786ba) (w 0x240a007c67d18f6 0x18f4482404d80a6 0x34026801480a7 0xbb400788fc809b))) (q (q (w 0x34481804d0c22 0xfe429c400f802a 0x18d429784dd12fe 0x11447e404d8bd2) (w 0x40158901009a 0x224c006800f007a 0x400785e9162e 0x3e0158901007a)) (q (w 0x3040ad895b0851 0x1bf4028818b05fa 0x181c33e8a1318f6 0x1361b286c30e3e) (w 0x13432d815911f5 0x340008015001e 0xac29784ad1202 0x13cc4204051807a)))) (q (q (q (w 0x31a447d89050bde 0x1c6c02888fd01d2 0x54007804d06ca 0x34000803d0742) (w 0x13402989010056 0x240400a8001001a 0xbca026c00f0056 0x11ec22a858509b2)) (q (w 0x3040ad88370c8e 0xf6c17e87e30d46 0xec42b3818b11fa 0x19f450986fd08be) (w 0xf40cf80010c0e 0x1b0c007802b0e36 0x240c02680470e3e 0x15444c4047801a))) (q (q (w 0x1844824051924e 0x1c6c360886b12de 0x14e24884e70bde 0x16142838179139d) (w 0x20dc352824108f6 0xb4c16b82e50fca 0x2abc484887510e6 0x18f431788a305a2)) (q (w 0x19f402986250c7e 0x1442f784e70c0e 0x2404481804d008e 0x41d0819f001a) (w 0x3c015871b007a 0x31a428f8284808f 0x23f441b80e915de 0x139c12c897710ca)))))) (q (q (q (q (q (w 0x18d40cf836511f6 0x2c5c44982e70bd2 0x5400780470bd2 0x4006802b1202) (w 0x322000c8f9007a 0x25451c400d8e2e 0x3945d7400f8786 0x27ac1b183490682)) (q (w 0x11e1b18074807b 0x3c1f782e107e1 0xd0c3268a34801f 0x1361b0822b0b92) (w 0xfbc1fb81bd1471 0x28e40d683f080a3 0x14418682fb00a7 0xbec12d405b86c2))) (q (q (w 0x1c9c007406182fa 0xfcc0d6832c80c7 0x104337855105a6 0x1061df86cf0232) (w 0x9e4149857b01d9 0x18f404482a110be 0x1962f881f90e1a 0xc8a034c04d1181)) (q (w 0x3c4326806d846a 0x2744b1831b0016 0x1bfc1e080cf00d2 0x11cc29e80310b1e) (w 0x1b0c37386e90312 0x54000802b0e46 0x4026801480eb 0x41b08062809b)))) (q (q (q (w 0x6ac02c4079802a 0x1f6072833e80b3 0x13c30480610255 0x13e1b0807d09f2) (w 0x4ac17d825307d9 0x13cc07a85610092 0x13c47e80e918d2 0x24141d6853300b2)) (q (w 0x1e4481893f0c6a 0xd8448080750056 0x1260268001002a 0x864027c0cf0015) (w 0x252c04b85a904ba 0x56c35485930226 0x19f4303830f0d46 0x41b0872705e2))) (q (q (w 0x6044494059802a 0x13ac14a898c80c3 0x23ea03cc89311fa 0x18403c889318da) (w 0xeb40e18885106e 0x1340158049120a 0x1d402c89030c6a 0x16448187171202)) (q (w 0x2232024c0750056 0x124460400f801e 0x40c489048093 0x34c36e404d9206) (w 0x414e83ad0a66 0x18f402485f103f2 0xac026870d1202 0x57c28a80ac809b))))) (q (q (q (q (w 0x74011812302ce 0x11dc1a4831b044e 0xd8c0dc80e10686 0xac361809c803b) (w 0x1b2011c04d0d12 0x1bfc1e089630636 0x14f424d80310b1e 0x5400086c30dce)) (q (w 0x1343448049046e 0x5400e80008063 0x5a00ec049046e 0x1242f6889306be) (w 0xac02687171202 0x5e00e802b065e 0x400b83351209 0x43918022802f))) (q (q (w 0xc200bc017120a 0x5c48280010e46 0xc9427d8000802f 0x5c032834b002a) (w 0x124480802b009a 0x740ec81c2803b 0x2404024804d002e 0x1b0c06d40178056)) (q (w 0x7600b80010e46 0x224a011c6090511 0x27f42dc81eb007a 0x23f426e86c110d6) (w 0x27ac00540318c4a 0xf62b68893062a 0x42024c3cb0a0a 0x46361872300b6)))) (q (q (q (w 0x45c201803f02ed 0x3140c28bdf0222 0xfe4ae819909d6 0x206c01f80db11f9) (w 0x1d3c41b80bf033a 0x1b0443a886b10e6 0x1ba428f86e70c4a 0x17ac48187170d86)) (q (w 0x440cc872309d6 0x6c15540118092 0xd2c46085ab0b42 0xac480893f0022) (w 0x439185c70bd6 0x14fc22a4011802e 0x1b0c39180388037 0x240c38b80308073))) (q (q (w 0x1c8c36186e70bd6 0xc41a5803c8063 0x40158901003a 0x7600b85eb127e) (w 0x13ac47e800d1205 0x7401c895f06be 0x171c3748011127e 0xac39186c30bd6)) (q (w 0x165a006c001002e 0x23404985af0c3e 0xfdc1df8a390546 0x84c180836105f2) (w 0x5400689048023 0xc1c029859e801b 0x127c450401d80a2 0xe614e80008063))))))) (q (q (q (q (q (q (w 0x224c00080470029 0x1c9c008800e807b 0x20e2007c3cb0a0a 0x23ea01fc8fd0556) (w 0x230418082130046 0x224c18a803f0356 0x2404000800f1206 0x340158017002a)) (q (w 0xc5426e803e801f 0x12d414b85b88047 0x1b644408a6513ae 0x18cc011803f0e1a) (w 0xd8c18a80630062 0x3c44985f10a66 0x2404006802b007a 0x3e0008017002a))) (q (q (w 0x52011c3611181 0x2302018c00100d2 0xfe393803d8022 0xfc481817f11f9) (w 0xd0407882aa807f 0xfc4db84090692 0x3448080230062 0x3c0008017002a)) (q (w 0xfe319804a8063 0x18cc2a580ef11f9 0x13ac1af86c110d6 0x23ea023c70d0be2) (w 0xb540c683eb0026 0x1b64033851f02ce 0x7ac15e83470556 0x11c27d88fd007e)))) (q (q (q (w 0xc9401c86330a96 0x25bc0008017002a 0x1e64439883710d6 0x1c341af86c110e2) (w 0xc448085f1001a 0x4e007802b09d6 0x18c4481831111ed 0x1b04435896f0a66)) (q (w 0x13ac2f8870d06be 0x15c590805c802f 0x66401680170c66 0x25bc41b80130a66) (w 0x1b04435887313fa 0x1c34275835f0be2 0x4006800f0062 0x47a000c9010056))) (q (q (w 0x6c447e400d884a 0x1fa007c3610456 0xd7c4494013874a 0x23941b184fa802f) (w 0x2392015c8f91126 0xb627d88c106c2 0x22fa007c00f1181 0x4266821700e2)) (q (w 0x1c3423d8c5c8063 0x9cc35486250c92 0x44c18982a503fe 0xb41d6867d0e4e) (w 0xc42d185010102 0x23ea018c0011206 0xeb463688c10a76 0x2394011826b0c72))))) (q (q (q (q (w 0x2a2401e40238002 0x173420a82768073 0x42d186030436 0xfe1df80a6807b) (w 0x239401c803d1181 0x1a2401680231512 0x15d419440238062 0x177c37e807716ca)) (q (w 0x19f439381131296 0x42d185ff0102 0x16c419c800a8063 0xe62bf85710ad6) (w 0x3bc01c403d8002 0x200435c40398002 0x418c86cf068e 0x25bc01c827511ee))) (q (q (w 0xa742fb86c110d6 0x5c2d184eb0e1a 0x11e00080ef020e 0x11c024c28f034d) (w 0xc4481404781de 0x15c454888fa8063 0x1b04435896f0386 0x14cc01885f71036)) (q (w 0x8dc275870d0332 0x12e0008107002e 0x111a018c2370061 0x12f405a84370562) (w 0x15cc28f803d07f2 0x23dc13a86290c62 0x2a2401f88fb05fe 0x21cc3a7896f0f36)))) (q (q (q (w 0x1c2c360887510d6 0xba432480310bee 0x5c47280470096 0x8c11b81070b46) (w 0x3bc13040238002 0xba018c0010ae2 0x168c3018a8f0436 0xd447c402f8002)) (q (w 0x41c0178030806b 0x252c4b1403181de 0x173420a82ab007b 0x168c3018a8f0436) (w 0x23ea01fc8c10002 0x8cc579851f1592 0x23e401a82df034a 0x12400084eb0e1a))) (q (q (w 0x8dc1b78477029a 0x41c0778031007e 0x128c102855c8063 0x8fc05184550d9a) (w 0x15c42d18603151e 0xcc46140358002 0x9b44814033820e 0xe4400988f9032e)) (q (w 0x192401a836f0066 0x41c03885711522 0x15447c40338002 0x26c3778c7a806b) (w 0x37425f800b0a36 0x86c2e68415005e 0xba42d18603151e 0xbe01a88c10002)))))) (q (q (q (q (q (w 0xb7c0cb8af311f5 0xba432488f90e1e 0xcc1d6802f006a 0x401188e50062) (w 0x17fc040803c8047 0x2412017c0010b46 0xc8400040238046 0xce27981008063)) (q (w 0x239401183211125 0x2ebc1a240358002 0x2a3c1b2821b0536 0x407485a30c06) (w 0x2bfc4b78038807b 0x139c175838f10d6 0x23dc22e84630a26 0x23e446088fb1206))) (q (q (w 0x33c31340398e1a 0xfe04f83590942 0x1c42de82210072 0x224c01e80e90b46) (w 0x44728023006a 0xc6c27b800a8073 0x401786b7063a 0x407482ca805f)) (q (w 0x240c2498512808f 0xfc47c88c111f6 0x11c017803d0b46 0xd444980390002) (w 0x8e482802311ca 0xbe00089b70175 0x201ac40f0001 0x173c00040398436)))) (q (q (q (w 0xfe32e8000807b 0x2023c58d0001 0x84400040498832 0x13611280008097) (w 0x2028c20b0001 0x192c00040538b9a 0x15e322800080ab 0x202cca8f0001)) (q (w 0x2f04000405b95f6 0x1865e7800080bb 0x2031cadf0001 0x2f6c00040658116) (w 0x1b6477800080d3 0x203ac7370001 0x16f4000406f80de 0x1e635e800080ef))) (q (q (w 0x203ec5310001 0x185c000407f8176 0x20e05180008103 0x2044c0b90001) (w 0xa64000408b826a 0x23e0b78000811b 0x2049c5ff0001 0x2a4400040959726)) (q (w 0x26e3008000812f 0x2038c0710001 0x64000409d9766 0x27e54180008033) (w 0x2014c0290001 0x168c00040a1944e 0x29e13180008147 0x2056c6030001))))) (q (q (q (q (w 0x7c00040a5814a 0x2be2b18000803f 0x2058c29b0001 0x13d400040b389a6) (w 0x2e612a8000816b 0x205dc4430001 0x13b400040bd8592 0x3062b78000817f)) (q (w 0x2061c1310001 0x15cc00040c786e6 0x33e10780008193 0x2068c2230001) (w 0x15c400040d389d2 0x37625c800081b7 0x2072c1930001 0x176c00040e98b62))) (q (q (w 0x3c623c800081db 0x207ac56b0001 0x121400040f78afe 0x3f62a2800081f7) (w 0x207fc1270001 0xec000410184ee 0xee245800a8003 0x29a2084c4630901)) (q (w 0x3ec029410b8da6 0x424481410d814e 0x128417a80f08213 0x8a078c4d910ae) (w 0x43e36a80238006 0x224447580e711e5 0x186c3754111917e 0x3d606e86c301ea)))) (q (q (q (w 0x11fc08acb8b0079 0x23cc45f83f905c6 0x446084811111d6 0x39c17183f90229) (w 0x3bc1a3411588fe 0x432010c0210582 0x3b2077c0ad0146 0x239406e80d101ea)) (q (w 0x7f2068c0030146 0x77419e80f5945a 0x128c54980bd004e 0xd405d809701fe) (w 0x240c38f800081ff 0x3d2000c10f01fe 0x2a4c05e802703ba 0x2ec01a80610946))) (q (q (w 0xc740454027812e 0x30407e87cd017a 0x1152013c09b004e 0x1b0c051888902d6) (w 0x3ec5498060806b 0x2ac00c8283006a 0xb9c05e8bf3145a 0x14402e87cd0016)) (q (w 0x28c056805901de 0x64200cc8710d86 0x6445f811105c6 0x17d436088710f32) (w 0x28c2a088eb08fe 0x1c5c34480d101e2 0xea00cc0270002 0x15403c84a3040a)))))))) (q (q (q (q (q (q (w 0x16401c80a7011a 0xd636180a3015a 0x1c8c05c849b00f5 0x454489403b8d86) (w 0x21c43cc803b1186 0x1a2408480210e2e 0xa3400b800e8043 0x841b7802e801f)) (q (w 0x42400786c10076 0x28c0138019006a 0x1a2406880f1095a 0x224c00180010e2e) (w 0x1772000c023026e 0xe05185e1059a 0x784085807d0015 0x344011400f8946))) (q (q (w 0x662718454802f 0x28c04d800d012d 0x17840f18002801b 0x8601d80228007) (w 0x9e26881030281 0x3600080450019 0x38c4cc80270fb5 0x13cc2a18575001e)) (q (w 0x1a403c400f8942 0x27c1414027940a 0xca017c0a3015a 0x7941b4800b01ae) (w 0x1543418623005e 0x28b4013855508aa 0x1b0c4b18021002e 0x3427984a100fa)))) (q (q (q (w 0x401180a3001e 0x13cc250807d01f2 0x8c36180010146 0xe05180028003) (w 0x1bac034803f08a9 0x47c04e400d8d86 0x3e051809b084a 0xa9c00382f70501)) (q (w 0x113c012841d0552 0x4051803d08a6 0x5e01c80a6800f 0x1b418e806f0015) (w 0x86056805b0456 0x8e1b1804d0f55 0x102c04483130225 0x52012c67d0e4e))) (q (q (w 0x12400c40218042 0x1c00583e907c6 0x189406480b30552 0x1e06d80010146) (w 0x1c3405786250789 0x1b04435896f0c32 0x1374482870d0bee 0xf1200cc00111fa)) (q (w 0x23ec07383f90192 0x1b04435896f0032 0x137438685f70696 0xb427d802b055e) (w 0x405188fd120a 0x9e00a83250796 0x6601280191205 0x23dc54f89eb00fd))))) (q (q (q (q (w 0x25bc5788c4b1126 0x29ac43a886b0e9e 0x23f426e801911f6 0x66482870d0002) (w 0x240c06184b10ab1 0x26c06080250556 0x7d415540258146 0x15c16c402d8186)) (q (w 0x1c9c05a80811296 0x4051867d0126 0xbc1178902805f 0x23ec2fd802d075a) (w 0x641a581a9004a 0x2414460852f0e1a 0x4010802711fa 0x10e41de4019802a))) (q (q (w 0xf0c0608023020a 0x143c24587010016 0x6c21882050a22 0x1c8c37480b90936) (w 0x28c00a80190d86 0x42eb40198002 0x2c06080288037 0xd9400f80b10462)) (q (w 0x6410a801a803f 0xaac0744021802a 0x6e060801b01c2 0x25bc48283ab0151) (w 0x6c08486c110d6 0x23f426e807101b6 0x23e438d80150002 0x2fa00dc0210032)))) (q (q (q (w 0x28c3a440238952 0x9e2fb80b6804b 0x9447d85fb016d 0x23041d180271206) (w 0x23e438d801b120a 0x84000801911fa 0x123c03889028037 0xe940e8819f019a)) (q (w 0x241447c88c10e2a 0x8400a80190036 0x6e00c802102ae 0x8dc2eb81070929) (w 0x262012c3250002 0xa9c2cc8077000a 0x2cc23684bf083a 0x36c07680e5018e))) (q (q (w 0x1c400080a301ba 0x9e38f8460800b 0x18400683330141 0xaac05e80bf040a) (w 0x1b0c051809b0182 0xc64052804e801b 0xa607b86c30146 0x2fdc33a852b00e5)) (q (w 0x18ac1c58805076a 0xa4065848911ee 0x25743cc800d11f6 0x21d443588710fca) (w 0x3840b685f70d82 0x1c5c2eb88f91182 0x9400280271206 0x400c88fd09ba)))))) (q (q (q (q (q (w 0x23ea006c01b002a 0xe84173805f03a6 0x240c2eb88f9033e 0x137405180d300ea) (w 0x9600088fd0a5e 0x2bcc2f380651205 0xe8404282df04da 0x23e4460871b033e)) (q (w 0x13740068025000a 0x54000801911fa 0x8446040058036 0x1600c8005025e) (w 0x12c341838100a5 0x28c04a8ae5001e 0x384011400d8136 0x3e05186cf0d72))) (q (q (w 0x26c21284a70005 0xddc05a894a8007 0x6623580a30cfa 0xdc2cf8a390285) (w 0x6e0b88a890736 0x62010c4e111f5 0x40400840198126 0x14c23780191512)) (q (w 0x5c05680a30072 0x400280150bae 0x40568039003e 0x1b341024011802a) (w 0x20c060800b08aa 0x11c04d80a301b6 0x142c5b54017815e 0x11a4366839507b2)))) (q (q (q (w 0x28c00b831b019e 0x3404d81711512 0x364074401f8032 0x19c0434023863a) (w 0x1c011800b01d6 0x5c400c89030e16 0x8c544801d0086 0x23c2328454800f)) (q (w 0x1034048816308d2 0x6e0b88a890036 0xf641bd84bf011d 0x1c18d85990036) (w 0x25bc05180430c42 0x1c2c08486c110d6 0x23f40d180191206 0x1e0d480011512))) (q (q (w 0x1c13a804111ed 0x21ac438896f0f32 0x7c08481a30d82 0x6a400c89030e16) (w 0x1e0008a8911fa 0x5c00480f30b31 0x3192004c0010182 0x225406286d900c6)) (q (w 0x21ac4ae896f080e 0x2408481a30d82 0x1c2c05180db0086 0x14dc0d480191206) (w 0x1b02004c00111fa 0x26c400681090346 0x14dc004822d1102 0x240c38588fd000e))))) (q (q (q (q (w 0x175c0d480010032 0x440008015000a 0x11545ee828a800f 0x57c1ec837b028a) (w 0xaac0dd806701be 0x36c03b802301d2 0x34004c0e10032 0x6400880070062)) (q (w 0x3a00dc015000a 0x1ac440400f8632 0x23ec0978b3509c2 0xc94460802b11ee) (w 0x18e447e81070e16 0x4400380310012 0x5400280191206 0x1c007801b0002))) (q (q (w 0x1b340014009802a 0x28c04d8017019e 0x4f2001c0150022 0x9fc06a800b04a2) (w 0x36c36783191696 0x14dc38581328017 0xc00580130212 0x23f400c89030146)) (q (w 0xc40ab80090002 0x440028015000e 0x42401086c08007 0x8b444089b1001a) (w 0x2429b81570006 0x44003803111fa 0x1400c89030e16 0xafc4828001002a)))) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h59 h60 h91 h94 h122
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u107 := (R (R (R Z4042 u27 27) u43 43) u91 91)
  have u115 := (R (R (R Z4045 u27 27) u51 51) u91 91)
  have u127 := (R (R (R Z4049 u27 27) u63 63) u91 91)
  have good : Claims4 f s2354810 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,Z882,Z1729,(R u115 Z2676 115)⟩,⟨⟨(R u7 Z340 7),Z3876,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),Z2031,(R u127 Z2841 127)⟩,⟨⟨(R u107 Z523 107),(R (R Z4044 u27 27) u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,Z1219,Z2267,(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u71 Z742 71),(R Z1495 u94 94),Z2458,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3743,(R u65 Z66 65),(R u65 Z66 65)⟩,Z908,Z1765,(R u101 Z2742 101)⟩,⟨⟨Z387,Z3956,Z387,Z387⟩,(R Z1123 u94 94),(R u121 (R u107 Z2093 107) 121),Z2906⟩,⟨⟨Z591,Z4107,Z591,Z591⟩,(R u121 Z1280 121),Z2330,(R u127 Z3293 127)⟩,⟨Z775,Z1514,Z2487,Z3500⟩⟩,⟨⟨⟨Z179,Z3780,Z179,Z179⟩,Z986,Z1865,Z2773⟩,⟨⟨Z451,(R (R Z3982 u27 27) u91 91),Z451,Z451⟩,(R u71 Z1163 71),(R Z2164 u122 122),(R u60 (R Z3078 u58 58) 60)⟩,⟨(R Z646 u69 69),(R (R Z1336 u94 94) u122 122),Z2359,Z3326⟩,⟨Z800,(R u127 Z1588 127),Z2573,Z3564⟩⟩,⟨⟨⟨Z285,Z3829,Z285,Z285⟩,Z1025,(R u37 Z1913 37),Z2798⟩,⟨⟨Z478,Z4013,Z478,Z478⟩,Z1194,(R u60 Z2237 60),(R Z3184 u58 58)⟩,⟨(R Z701 u94 94),Z1431,Z2378,Z3382⟩,⟨(R u65 Z851 65),Z1632,(R (R u115 Z2644 115) u123 123),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,Z892,(R Z1737 u33 33),(R u115 Z2683 115)⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1089,Z2048,Z2859⟩,⟨⟨Z557,Z4056,Z557,Z557⟩,Z1223,(R u37 Z2285 37),Z3264⟩,⟨(R u71 Z749 71),Z1501,Z2463,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,Z915,Z1829,Z2755⟩,⟨⟨(R u65 Z418 65),Z3962,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1128 u94 94),(R u121 (R u107 Z2106 107) 121),Z2910⟩,⟨⟨Z597,Z4133,Z597,Z597⟩,Z1302,Z2339,(R u127 Z3300 127)⟩,⟨Z780,Z1518,(R u121 (R u115 Z2525 115) 121),Z3509⟩⟩,⟨⟨⟨Z184,Z3799,Z184,Z184⟩,Z995,(R u37 Z1876 37),Z2783⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,(R u71 Z1171 71),(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨Z664,(R (R Z1340 u94 94) u122 122),Z2366,Z3333⟩,⟨Z804,(R Z1600 u91 91),(R Z2589 u122 122),Z3570⟩⟩,⟨⟨⟨Z293,Z3858,Z293,Z293⟩,(R Z1046 u5 5),(R u101 Z1934 101),Z2803⟩,⟨⟨Z482,Z4019,Z482,Z482⟩,Z1199,Z2241,(R (R Z3207 u94 94) u122 122)⟩,⟨Z705,(R (R Z1442 u91 91) u124 124),Z2386,Z3388⟩,⟨Z859,Z1650,(R u60 Z2658 60),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,Z1753,Z2692⟩,⟨⟨(R u71 Z364 71),Z3942,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1100,Z2053,Z2878⟩,⟨⟨Z569,Z4063,Z569,Z569⟩,Z1227,(R u101 Z2307 101),Z3278⟩,⟨Z764,Z1505,Z2475,Z3469⟩⟩,⟨⟨⟨Z155,Z3757,Z155,Z155⟩,(R u115 Z947 115),Z1839,Z2762⟩,⟨⟨(R u65 Z430 65),Z3968,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1139 7),(R (R Z2138 u41 41) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z626,Z4147,Z626,Z626⟩,(R (R Z1311 u25 25) u58 58),Z2343,(R Z3316 u124 124)⟩,⟨Z790,Z1553,Z2553,Z3521⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3813,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1014,(R u101 Z1892 101),Z2790⟩,⟨⟨Z464,Z3999,Z464,Z464⟩,Z1177,(R (R u107 Z2219 107) u123 123),(R u121 Z3149 121)⟩,⟨Z678,(R u60 Z1407 60),Z2370,Z3351⟩,⟨Z811,Z1609,(R Z2593 u122 122),Z3604⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3862,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1053,(R u101 Z1938 101),Z2810⟩,⟨⟨Z486,Z4028,Z486,Z486⟩,Z1205,(R u107 Z2251 107),(R u127 Z3245 127)⟩,⟨(R u7 Z716 7),Z1447,(R u127 (R u107 Z2414 107) 127),Z3417⟩,⟨Z868,(R Z1655 u94 94),(R u60 Z2662 60),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,Z904,Z1757,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z368 71),Z3948,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1106,Z2057,Z2884⟩,⟨⟨Z573,Z4073,Z573,Z573⟩,(R u121 Z1268 121),(R u101 Z2320 101),(R u60 Z3282 60)⟩,⟨Z771,Z1510,Z2483,Z3477⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,Z976,Z1846,Z2768⟩,⟨⟨Z444,Z3976,Z444,Z444⟩,(R u7 Z1148 7),(R Z2143 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z632,Z4156,Z632,Z632⟩,Z1316,Z2353,Z3321⟩,⟨Z796,(R (R Z1579 u27 27) u63 63),(R (R Z2563 u49 49) u58 58),Z3545⟩⟩,⟨⟨⟨Z261,Z3824,Z261,Z261⟩,Z1020,(R u37 Z1906 37),Z2794⟩,⟨⟨Z472,Z4005,Z472,Z472⟩,Z1187,Z2223,(R (R Z3179 u58 58) u61 61)⟩,⟨Z689,Z1411,Z2374,Z3372⟩,⟨(R u65 Z840 65),Z1627,(R u115 Z2632 115),Z3612⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,Z1957,(R u127 Z2834 127)⟩,⟨⟨Z494,(R (R Z4035 u27 27) u91 91),Z494,Z494⟩,Z1212,(R u107 Z2258 107),(R u127 Z3253 127)⟩,⟨(R u7 Z725 7),(R (R Z1470 u25 25) u61 61),Z2435,Z3430⟩,⟨Z877,Z1712,Z2666,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3665,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z884,Z1732,(R u115 Z2677 115)⟩,⟨⟨(R u7 Z341 7),Z3877,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R Z2033 u39 39),(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨(R u107 Z526 107),(R (R Z4046 u27 27) u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,Z1220,(R Z2275 u124 124),(R u127 Z3261 127)⟩,⟨(R u71 Z745 71),(R Z1496 u94 94),Z2459,Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R u65 Z67 65),(R u65 Z67 65)⟩,Z909,(R (R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43) u51 51),Z2748⟩,⟨⟨(R u1 Z398 1),Z3958,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1124 u94 94),(R u121 Z2096 121),Z2907⟩,⟨⟨Z593,Z4108,Z593,Z593⟩,(R Z1282 u91 91),Z2332,(R u127 Z3294 127)⟩,⟨Z776,Z1515,(R u121 (R u115 Z2516 115) 121),Z3501⟩⟩,⟨⟨⟨Z181,Z3782,Z181,Z181⟩,Z989,Z1868,Z2778⟩,⟨⟨Z452,Z3984,Z452,Z452⟩,(R u71 Z1165 71),(R Z2166 u122 122),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R Z647 u69 69),(R (R Z1337 u94 94) u122 122),Z2361,Z3327⟩,⟨Z801,(R u127 Z1589 127),Z2579,Z3566⟩⟩,⟨⟨⟨Z287,Z3830,Z287,Z287⟩,Z1028,(R u37 Z1915 37),Z2799⟩,⟨⟨Z479,Z4015,Z479,Z479⟩,Z1195,Z2238,Z3198⟩,⟨(R Z702 u94 94),Z1432,Z2379,Z3384⟩,⟨(R u65 Z853 65),Z1637,(R (R u115 Z2645 115) u123 123),Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3689,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z894,Z1749,Z2685⟩,⟨⟨Z360,Z3939,Z360,Z360⟩,Z1097,Z2049,Z2871⟩,⟨⟨Z559,Z4058,Z559,Z559⟩,Z1224,(R u37 Z2291 37),(R u60 Z3275 60)⟩,⟨(R u71 Z751 71),Z1502,Z2465,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,Z1830,Z2757⟩,⟨⟨(R u65 Z421 65),(R (R Z3963 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1129,(R u121 Z2109 121),Z2911⟩,⟨⟨Z598,Z4134,Z598,Z598⟩,Z1305,Z2340,Z3304⟩,⟨Z782,Z1519,(R u121 (R u115 Z2529 115) 121),Z3510⟩⟩,⟨⟨⟨Z185,Z3801,Z185,Z185⟩,Z996,(R u37 Z1885 37),Z2784⟩,⟨⟨Z456,Z3993,Z456,Z456⟩,(R u71 Z1172 71),(R u107 Z2201 107),(R u127 (R u121 Z3142 121) 127)⟩,⟨Z671,Z1394,Z2367,Z3335⟩,⟨Z805,Z1606,Z2590,Z3589⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3859,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1049 u5 5),(R u101 Z1935 101),Z2804⟩,⟨⟨Z483,Z4022,Z483,Z483⟩,Z1200,(R u60 Z2242 60),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u7 Z707 7),(R (R Z1443 u91 91) u124 124),(R (R (R Z2408 u39 39) u43 43) u63 63),Z3390⟩,⟨Z864,Z1651,Z2659,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,Z901,Z1754,(R Z2699 u124 124)⟩,⟨⟨(R u71 Z365 71),(R (R Z3943 u27 27) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1101,Z2054,Z2880⟩,⟨⟨Z570,Z4067,Z570,Z570⟩,Z1228,(R u101 Z2310 101),Z3279⟩,⟨Z765,Z1506,Z2477,Z3470⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,(R u115 Z950 115),Z1842,Z2764⟩,⟨⟨Z436,Z3971,Z436,Z436⟩,(R u7 Z1143 7),(R Z2139 u41 41),(R u121 Z2942 121)⟩,⟨⟨Z628,Z4149,Z628,Z628⟩,(R (R Z1312 u25 25) u58 58),Z2345,Z3317⟩,⟨Z791,Z1555,Z2557,Z3524⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3818,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1017,(R u101 Z1901 101),Z2791⟩,⟨⟨Z467,(R (R Z4000 u27 27) u91 91),Z467,Z467⟩,Z1182,(R (R u107 Z2220 107) u123 123),(R u121 Z3150 121)⟩,⟨Z682,Z1408,Z2371,Z3352⟩,⟨(R u1 Z814 1),Z1610,(R u115 Z2623 115),Z3609⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3863,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1054,(R u101 Z1939 101),(R (R (R Z2831 u39 39) u51 51) u63 63)⟩,⟨⟨Z488,Z4030,Z488,Z488⟩,Z1206,(R u107 Z2253 107),(R u127 Z3246 127)⟩,⟨(R u7 Z719 7),Z1450,(R u127 Z2418 127),Z3424⟩,⟨Z873,(R Z1656 u94 94),Z2663,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3737,(R u65 Z63 65),(R u65 Z63 65)⟩,Z905,Z1758,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z369 71),Z3951,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,(R Z2058 u103 103),Z2885⟩,⟨⟨Z574,Z4075,Z574,Z574⟩,(R u121 Z1270 121),(R u101 Z2322 101),(R u60 Z3283 60)⟩,⟨Z772,Z1511,Z2484,Z3481⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3764,(R Z162 u3 3),(R Z162 u3 3)⟩,Z980,Z1852,Z2770⟩,⟨⟨Z446,Z3978,Z446,Z446⟩,(R u7 Z1149 7),Z2150,(R u60 (R u59 Z3057 59) 60)⟩,⟨⟨Z635,Z4163,Z635,Z635⟩,Z1317,Z2354,Z3322⟩,⟨Z797,Z1581,(R Z2564 u49 49),Z3546⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3825,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1021,(R u37 Z1910 37),Z2795⟩,⟨⟨Z473,Z4008,Z473,Z473⟩,Z1189,Z2234,(R (R Z3180 u58 58) u61 61)⟩,⟨Z693,(R u60 Z1412 60),Z2375,Z3373⟩,⟨(R u65 Z843 65),Z1628,(R u115 Z2636 115),Z3613⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3873,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1064,Z2011,Z2836⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),(R (R Z4038 u27 27) u91 91),(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,Z1213,Z2260,(R u127 Z3257 127)⟩,⟨(R u71 Z733 71),(R (R Z1472 u25 25) u61 61),Z2446,Z3432⟩,⟨Z878,Z1726,(R u60 Z2667 60),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z889,(R Z1734 u33 33),(R u115 Z2679 115)⟩,⟨⟨(R u7 Z342 7),Z3878,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1079,(R Z2034 u39 39),(R u115 Z2845 115)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z4048 u27 27) u91 91),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,Z1221,Z2276,(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u71 Z746 71),(R Z1497 u94 94),Z2460,Z3443⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,(R u115 (R u107 Z1799 107) 115),Z2753⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3960,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R Z1126 u94 94),(R u121 Z2100 121),Z2908⟩,⟨⟨Z595,Z4110,Z595,Z595⟩,Z1288,Z2333,(R u127 Z3298 127)⟩,⟨Z777,Z1516,(R u121 Z2519 121),Z3505⟩⟩,⟨⟨⟨Z182,Z3783,Z182,Z182⟩,Z992,Z1869,Z2780⟩,⟨⟨Z453,Z3987,Z453,Z453⟩,(R u71 Z1167 71),(R Z2167 u122 122),(R u121 Z3136 121)⟩,⟨(R Z651 u69 69),(R Z1338 u122 122),Z2362,Z3328⟩,⟨Z802,(R u127 Z1594 127),Z2583,Z3568⟩⟩,⟨⟨⟨Z288,Z3831,Z288,Z288⟩,Z1032,(R u101 Z1932 101),Z2801⟩,⟨⟨Z480,(R (R Z4017 u27 27) u91 91),Z480,Z480⟩,Z1196,(R u60 Z2239 60),(R Z3205 u122 122)⟩,⟨(R Z703 u94 94),Z1434,Z2381,Z3385⟩,⟨(R u65 Z854 65),Z1639,(R (R u115 Z2646 115) u123 123),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,Z1750,Z2686⟩,⟨⟨(R u71 Z362 71),Z3940,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1098,Z2051,Z2872⟩,⟨⟨Z564,Z4059,Z564,Z564⟩,Z1225,(R (R Z2299 u41 41) u61 61),(R u60 Z3276 60)⟩,⟨Z758,Z1503,Z2470,Z3456⟩⟩,⟨⟨⟨Z87,Z3754,Z87,Z87⟩,(R (R (R Z942 u3 3) u27 27) u51 51),Z1833,Z2758⟩,⟨⟨(R u65 Z424 65),Z3964,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),Z2117,(R u121 Z2939 121)⟩,⟨⟨Z599,Z4136,Z599,Z599⟩,(R Z1309 u25 25),Z2341,Z3305⟩,⟨Z787,Z1520,(R u121 Z2532 121),Z3512⟩⟩,⟨⟨⟨Z186,Z3806,Z186,Z186⟩,Z1005,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2786⟩,⟨⟨Z459,Z3995,Z459,Z459⟩,(R u71 Z1174 71),(R u107 Z2205 107),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z675,Z1405,Z2368,Z3337⟩,⟨Z808,Z1607,(R Z2591 u122 122),Z3593⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3860,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1050,(R u101 Z1936 101),Z2805⟩,⟨⟨Z484,Z4025,Z484,Z484⟩,Z1201,(R u60 Z2243 60),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z710 7),(R (R Z1444 u91 91) u124 124),(R u107 Z2409 107),Z3397⟩,⟨Z865,(R Z1653 u94 94),Z2660,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,Z902,Z1755,Z2700⟩,⟨⟨(R u71 Z366 71),Z3944,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1102,Z2055,Z2881⟩,⟨⟨Z571,Z4070,Z571,Z571⟩,Z1231,(R u101 Z2311 101),Z3280⟩,⟨Z768,Z1507,Z2479,Z3472⟩⟩,⟨⟨⟨Z159,Z3760,Z159,Z159⟩,(R (R Z964 u67 67) u91 91),Z1843,Z2766⟩,⟨⟨Z440,Z3973,Z440,Z440⟩,(R u7 Z1145 7),(R (R Z2140 u41 41) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z629,Z4151,Z629,Z629⟩,(R (R Z1313 u25 25) u58 58),Z2346,Z3318⟩,⟨Z794,Z1556,Z2560,Z3528⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3820,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1018,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2792⟩,⟨⟨Z469,Z4001,Z469,Z469⟩,Z1183,(R (R u107 Z2221 107) u123 123),Z3158⟩,⟨Z685,(R u60 Z1409 60),Z2372,Z3353⟩,⟨(R u1 Z823 1),Z1612,(R u115 Z2624 115),Z3610⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3864,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,(R u101 Z1940 101),(R (R (R Z2832 u39 39) u51 51) u63 63)⟩,⟨⟨Z491,Z4032,Z491,Z491⟩,Z1209,(R u107 Z2254 107),(R u127 Z3247 127)⟩,⟨(R u7 Z722 7),Z1455,(R u127 (R u107 Z2420 107) 127),Z3427⟩,⟨Z875,Z1657,(R u60 Z2664 60),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,(R Z1760 u97 97),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z370 71),Z3953,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1115,(R Z2059 u103 103),Z2895⟩,⟨⟨Z582,Z4077,Z582,Z582⟩,(R u121 Z1271 121),Z2325,Z3284⟩,⟨Z773,Z1512,Z2485,Z3485⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3776,(R Z163 u3 3),(R Z163 u3 3)⟩,Z982,Z1853,Z2771⟩,⟨⟨Z447,Z3980,Z447,Z447⟩,(R u71 Z1158 71),Z2158,(R u60 (R u59 Z3058 59) 60)⟩,⟨Z637,Z1322,Z2356,Z3324⟩,⟨Z798,Z1582,(R (R Z2565 u49 49) u58 58),Z3550⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3827,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1022,(R u37 Z1911 37),Z2796⟩,⟨⟨Z476,Z4010,Z476,Z476⟩,Z1191,(R u60 Z2235 60),(R (R Z3181 u58 58) u61 61)⟩,⟨Z696,(R u60 Z1413 60),Z2376,Z3376⟩,⟨(R u65 Z845 65),Z1629,(R (R u115 Z2641 115) u123 123),Z3615⟩⟩,⟨⟨⟨Z334,Z3874,Z334,Z334⟩,(R Z1070 u69 69),Z2025,(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R (R Z4041 u27 27) u91 91),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,Z1215,Z2262,(R u127 (R Z3258 u123 123) 127)⟩,⟨(R u71 Z736 71),(R (R Z1473 u25 25) u61 61),Z2450,Z3433⟩,⟨Z879,Z1727,(R Z2670 u51 51),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,(R Z1735 u33 33),(R u115 Z2680 115)⟩,⟨⟨(R u7 Z343 7),Z3879,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1083,(R Z2035 u39 39),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z546,Z4050,Z546,Z546⟩,Z1222,(R u37 Z2278 37),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u71 Z748 71),(R Z1498 u94 94),Z2461,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R u65 Z69 65),(R u65 Z69 65)⟩,Z913,Z1818,Z2754⟩,⟨⟨(R u65 Z415 65),Z3961,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1127 u94 94),(R u121 (R u107 Z2102 107) 121),Z2909⟩,⟨⟨Z596,Z4112,Z596,Z596⟩,Z1300,Z2335,(R u127 Z3299 127)⟩,⟨Z778,Z1517,(R u121 Z2523 121),Z3506⟩⟩,⟨⟨⟨Z183,Z3795,Z183,Z183⟩,Z994,(R u37 Z1875 37),Z2781⟩,⟨⟨Z454,Z3990,Z454,Z454⟩,(R u71 Z1169 71),(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨Z652,(R (R Z1339 u94 94) u122 122),Z2365,Z3331⟩,⟨Z803,(R u127 Z1595 127),(R Z2588 u122 122),Z3569⟩⟩,⟨⟨⟨Z290,Z3854,Z290,Z290⟩,Z1041,(R u101 Z1933 101),Z2802⟩,⟨⟨Z481,Z4018,Z481,Z481⟩,Z1197,(R u60 Z2240 60),(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z704 u94 94),Z1437,Z2382,Z3386⟩,⟨(R u65 Z856 65),Z1640,Z2647,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,Z1752,Z2689⟩,⟨⟨(R u71 Z363 71),Z3941,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1099,Z2052,Z2875⟩,⟨⟨Z567,Z4061,Z567,Z567⟩,Z1226,(R u101 Z2304 101),(R u60 Z3277 60)⟩,⟨Z761,Z1504,Z2473,Z3458⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,(R (R (R Z943 u3 3) u27 27) u51 51),Z1834,Z2760⟩,⟨⟨(R u65 Z427 65),Z3965,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1137 7),Z2135,(R u121 Z2940 121)⟩,⟨⟨(R Z621 u5 5),Z4138,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1310 u25 25) u58 58),Z2342,Z3310⟩,⟨Z788,Z1526,Z2541,Z3515⟩⟩,⟨⟨⟨Z187,Z3810,Z187,Z187⟩,Z1011,(R u101 Z1891 101),Z2788⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,(R u71 Z1175 71),(R (R u107 Z2217 107) u123 123),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z676,Z1406,Z2369,Z3339⟩,⟨Z809,Z1608,(R Z2592 u122 122),Z3598⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3861,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1051,(R u101 Z1937 101),Z2806⟩,⟨⟨Z485,Z4027,Z485,Z485⟩,Z1202,(R u107 Z2250 107),(R u127 Z3239 127)⟩,⟨(R u7 Z713 7),(R (R Z1445 u91 91) u124 124),(R u127 Z2411 127),Z3403⟩,⟨Z866,(R Z1654 u94 94),(R u60 Z2661 60),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,Z1756,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z367 71),Z3945,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1105,Z2056,Z2883⟩,⟨⟨Z572,Z4072,Z572,Z572⟩,Z1233,(R u101 Z2317 101),(R u60 Z3281 60)⟩,⟨Z770,Z1509,Z2482,Z3475⟩⟩,⟨⟨⟨Z160,Z3762,Z160,Z160⟩,Z970,Z1844,Z2767⟩,⟨⟨Z443,Z3974,Z443,Z443⟩,(R u7 Z1146 7),(R (R Z2141 u41 41) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z631,Z4154,Z631,Z631⟩,(R Z1314 u58 58),Z2348,Z3319⟩,⟨Z795,(R (R Z1578 u27 27) u63 63),(R (R Z2562 u49 49) u58 58),Z3534⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,Z1019,Z1905,Z2793⟩,⟨⟨Z470,Z4002,Z470,Z470⟩,Z1184,(R (R u107 Z2222 107) u123 123),Z3178⟩,⟨Z687,(R u60 Z1410 60),Z2373,Z3359⟩,⟨(R (R Z833 u25 25) u49 49),Z1614,(R u115 Z2630 115),Z3611⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,(R u101 Z1941 101),(R u115 Z2833 115)⟩,⟨⟨Z493,(R (R Z4034 u27 27) u91 91),Z493,Z493⟩,Z1210,(R u107 Z2256 107),(R u127 Z3252 127)⟩,⟨(R u7 Z723 7),(R (R Z1469 u25 25) u61 61),(R u127 (R u107 Z2427 107) 127),Z3428⟩,⟨Z876,(R Z1658 u94 94),(R u60 Z2665 60),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3742,(R u65 Z65 65),(R u65 Z65 65)⟩,Z907,(R Z1761 u97 97),(R u101 Z2736 101)⟩,⟨⟨Z386,Z3954,Z386,Z386⟩,Z1121,(R Z2060 u103 103),Z2903⟩,⟨⟨Z583,Z4105,Z583,Z583⟩,(R u121 Z1279 121),Z2329,(R u127 Z3292 127)⟩,⟨Z774,Z1513,Z2486,Z3488⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3778,(R Z164 u3 3),(R Z164 u3 3)⟩,Z983,Z1856,Z2772⟩,⟨⟨Z450,Z3981,Z450,Z450⟩,(R u71 Z1161 71),Z2161,(R u60 (R u59 Z3061 59) 60)⟩,⟨Z644,Z1328,Z2358,Z3325⟩,⟨Z799,(R u127 Z1583 127),(R Z2567 u58 58),Z3563⟩⟩,⟨⟨⟨Z284,Z3828,Z284,Z284⟩,Z1023,(R u37 Z1912 37),Z2797⟩,⟨⟨Z477,Z4011,Z477,Z477⟩,Z1193,Z2236,(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z699 u94 94),(R u60 Z1414 60),Z2377,Z3380⟩,⟨(R u65 Z849 65),Z1631,(R (R u115 Z2642 115) u123 123),Z3616⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3875,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),Z2028,(R u115 Z2839 115)⟩,⟨⟨Z520,(R (R Z4043 u27 27) u91 91),Z520,Z520⟩,Z1217,Z2264,(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u71 Z739 71),(R Z1494 u94 94),Z2456,Z3434⟩,⟨Z880,Z1728,(R u115 Z2674 115),Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
