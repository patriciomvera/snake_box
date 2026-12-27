import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131953610063926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826474012186542088) (lf 7315529805) (lf 1859763)) (node (node (lf 1433745) (lf 2064591) (lf 1433745) (lf 1433745)) (lf 62125695639569) (lf 972895731106496662) (lf 3260687)) (node (lf 7895918115861830975622) (lf 1414164371881811994) (lf 12986944728738600517712) (lf 3440993)) (node (lf 53330676293657) (lf 11806208975238511067168) (lf 8855486620552901755048) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (lf 10994736874783114616866) (lf 909391) (lf 16846119099)) (node (node (lf 11879587985) (lf 15302656096) (lf 11879587985) (lf 11879587985)) (lf 12282388627) (lf 14564368585) (lf 3326247)) (node (lf 119309428072601) (lf 4362575917) (lf 130307497681061) (lf 3482023)) (node (lf 11476967587) (lf 125908377215173) (lf 132507057873069) (lf 13892812828))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 103915460059301) (lf 8855446076609906966672) (lf 17114816735)) (node (lf 1220629) (lf 105015777091751) (lf 14698569883) (lf 3506487)) (node (lf 85837127663781805736280084) (lf 35738356244535) (lf 128108608413863) (lf 10470088732)) (node (lf 95119098552453) (lf 7896134315035445444742) (lf 1957999) (lf 14228455464))) (node (node (node (lf 6198790635083801870468) (lf 123158724870216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 119311307415701) (lf 3162371)) (node (lf 30238247673875) (lf 35737953558553) (lf 139103053652125) (lf 3457353)) (node (lf 10805829783) (lf 140200686117051) (lf 128108608659625) (lf 16107044871)) (node (lf 100616656707747) (lf 8560262142083443769480) (lf 9372026984762097385646) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 13087752250) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 14832771277) (lf 1908921)) (node (node (lf 1433759) (lf 15034122336) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 53332287348761) (lf 3375385)) (node (lf 18143619768329) (lf 7010609527555859234970) (lf 12986944727638820388896) (lf 3539297)) (node (lf 123705863954589) (lf 12953575585) (lf 16040960235) (lf 131951596797976))) (node (node (node (lf 13221601413) (lf 14228652096) (lf 13221601413) (lf 13221601413)) (lf 129205167038635) (lf 1958095) (lf 16980598973)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 466965) (lf 15101272217) (lf 3522857)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 128108474179749) (lf 3449251)) (node (lf 12013854883) (lf 117111747289221) (lf 139104396091621) (lf 15302098972))) (node (node (node (lf 40133852274697) (lf 1867843) (lf 40133852274697) (lf 40133852274697)) (lf 130304812884133) (lf 14698602707) (lf 1148555359906676926)) (node (lf 10182728842672787832836) (lf 105015642742935) (lf 53332555702301) (lf 3350935)) (node (lf 121506840682651) (lf 35738356211759) (lf 1071984270166999206) (lf 12214919222)) (node (lf 774711505958748292) (lf 57729796874249) (lf 69826438324327) (lf 126455112319016))) (node (node (node (lf 1155085) (lf 16913072200) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 990909030104334484) (lf 3285391)) (node (lf 47832447000599) (lf 3825541145) (lf 53332690034775) (lf 3244363)) (node (lf 12819095707) (lf 105015911309471) (lf 15638257865) (lf 17046683655)) (node (lf 127005875314855) (lf 1695949) (lf 13577312605488510992432) (lf 16912842796)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 13758931085) (lf 17114833147)) (node (node (lf 1187857) (lf 2064596) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 119311441764553) (lf 3490073)) (node (lf 84628054252200188107210772) (lf 9224218816401005428890) (lf 15772459235) (lf 3506535)) (node (lf 8265006124671624773784) (lf 1614019) (lf 16040943787) (lf 94568469331996))) (node (node (node (lf 7231862348606289805445) (lf 126456722931776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053937981860438178) (lf 62128917192777) (lf 1139548160517701820)) (node (node (lf 12013707411) (lf 17047519358) (lf 12013707411) (lf 12013707411)) (lf 1387141674337337364) (lf 6376087579) (lf 3391797)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 1062975421309026468) (lf 3359103)) (node (lf 1351717) (lf 8412634141899923931268) (lf 132507057627309) (lf 139648446742556))) (node (node (node (lf 92918464454789) (lf 2064451) (lf 92918464454789) (lf 92918464454789)) (lf 8707655931444491223180) (lf 121510599237843) (lf 2089153)) (node (lf 86321931657349) (lf 828762948696850582) (lf 121510733455517) (lf 3473729)) (node (lf 121508719730837) (lf 69823350956063) (lf 1908841) (lf 13422878792)) (node (lf 30239321546787) (lf 99135754527527676485877768) (lf 132507192090855) (lf 100067101294636))) (node (node (node (lf 95118293082253) (lf 14362992726) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 1540282755513507862) (lf 3449251)) (node (lf 118207768879251) (lf 12416639145) (lf 69825498701855) (lf 3359063)) (node (lf 14966841503) (lf 140200551833775) (lf 132506789388489) (lf 94568200896536)) (node (lf 6715398561535624495238) (lf 1794255) (lf 132507192107185) (lf 13087719478)))) (node (node (node (node (lf 2483101701) (lf 131953878499386) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 17114816747)) (node (node (lf 11879456909) (lf 126458199326806) (lf 11879456909) (lf 11879456909)) (lf 8855301943827497320592) (lf 14564384969) (lf 3375389)) (node (lf 101715094462613) (lf 35738222026797) (lf 15772442787) (lf 3342703)) (node (lf 2617548835) (lf 1613893) (lf 62129722712109) (lf 10469531676))) (node (node (node (lf 1122439) (lf 13422362691) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651620) (lf 101553310987325458780586000) (lf 210015244632126)) (node (node (lf 14161207443) (lf 16913399920) (lf 14161207443) (lf 14161207443)) (lf 1396149973103861782) (lf 14832853147) (lf 3522869)) (node (lf 120407060603027) (lf 1135012671898730668) (lf 1612349146718330950) (lf 3506559)) (node (lf 2751766533) (lf 56630687899719) (lf 139104127393965) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 13422420040) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 121510330785941) (lf 1974497)) (node (lf 702645114753925252) (lf 4362543159) (lf 123709890928797) (lf 3227973)) (node (lf 8117414157133615939724) (lf 69823216672799) (lf 62129453998121) (lf 14362001415)) (node (lf 56628540137507) (lf 128106595131529) (lf 140203773452463) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 15436734566) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672361) (lf 119311441748119) (lf 3178765)) (node (lf 100615985488019) (lf 12416524441) (lf 9371954918371161129118) (lf 3539287)) (node (lf 53328528777241) (lf 1581121) (lf 128108474212521) (lf 13087473688)) (node (lf 26940786663461) (lf 1925339) (lf 2056419) (lf 117659958689846))))) (node (node (node (node (node (lf 1106053) (lf 16912924726) (lf 1106053) (lf 1106053)) (lf 89464347826477860678582280) (lf 7315497029) (lf 1728691)) (node (node (lf 1695889) (lf 17046683727) (lf 1695889) (lf 1695889)) (lf 62126769446929) (lf 999917878962077846) (lf 3293455)) (node (lf 7896026205551489900678) (lf 105015911211163) (lf 12986944728738600517664) (lf 3473761)) (node (lf 53330676293649) (lf 11806208974138999439392) (lf 1925227) (lf 123155503644696))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 1712335) (lf 9372081034554964132026)) (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (lf 12550824099) (lf 119311307448473) (lf 3375401)) (node (lf 6789122479188201341064) (lf 4362575901) (lf 125909316706469) (lf 3506545)) (node (lf 12013838499) (lf 117111478853765) (lf 139104127639781) (lf 14228357148))) (node (node (node (lf 40133852209157) (lf 14362894422) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125925) (lf 14430150867) (lf 17114718431)) (node (lf 1677893651) (lf 105015777091735) (lf 9224371956933029675162) (lf 3522871)) (node (lf 85837127663781805736230924) (lf 35738356244527) (lf 131407143526599) (lf 11275395112)) (node (lf 125905692598437) (lf 8486430125394151096454) (lf 62129856929895) (lf 117659019165736))) (node (node (node (lf 7379382255801213173892) (lf 15302459464) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 990910679573217476) (lf 3195139)) (node (lf 47830433718291) (lf 31339772715033) (lf 9298167940976811344076) (lf 3539273)) (node (lf 12819112095) (lf 106115691372719) (lf 16175145191) (lf 16107233392)) (node (lf 127004935774371) (lf 8560262142083443753096) (lf 1974385) (lf 15302230060)))) (node (node (node (node (lf 1204359) (lf 109963645616186) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 15906513101) (lf 1777849)) (node (node (lf 1695903) (lf 1867988) (lf 1695903) (lf 1695903)) (lf 106114751783081) (lf 48934106505241) (lf 3408153)) (node (lf 48929945346057) (lf 9224227824150620029098) (lf 15101321437) (lf 3359079)) (node (lf 88521223381137) (lf 7121298999747529801888) (lf 15906726115) (lf 16912678936))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (lf 102816082649251) (lf 1712209) (lf 16980484317)) (node (node (lf 1543675923) (lf 15436906598) (lf 1543675923) (lf 1543675923)) (lf 4093943829) (lf 14564270233) (lf 3309867)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 1062977070778040516) (lf 3187075)) (node (lf 15235080355) (lf 125907840311429) (lf 132507057823949) (lf 126454307012636))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 130303739076749) (lf 14430134419) (lf 2089213)) (node (lf 86321931657363) (lf 7010591510958326464662) (lf 1567303803656044572) (lf 3375425)) (node (lf 86322065875085) (lf 35738356211743) (lf 1044962122311188646) (lf 12483354682)) (node (lf 1026913085091496068) (lf 99135754527527676485877828) (lf 69826438324271) (lf 131952670539816))) (node (node (node (lf 9887797112474236461060) (lf 139651399532616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040583343) (lf 990910679573102740) (lf 3326211)) (node (lf 47832447049751) (lf 35737953443865) (lf 69825498701915) (lf 3260747)) (node (lf 14966579355) (lf 140200551866551) (lf 15638257833) (lf 17046757502)) (node (lf 100617059360931) (lf 1679555) (lf 13577312605488242360368) (lf 139649520484396)))) (node (node (node (node (lf 1597603) (lf 123157785346106) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 15906611405) (lf 16980599019)) (node (node (lf 5435957257) (lf 17047388286) (lf 5435957257) (lf 5435957257)) (lf 132503030833297) (lf 14564384981) (lf 3522841)) (node (lf 84628054252196339615170568) (lf 9224227823600260169882) (lf 15369789603) (lf 3539303)) (node (lf 8265006124671624773776) (lf 1630403) (lf 15772442795) (lf 100066027552796))) (node (node (node (lf 188423) (lf 131954281152576) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 53331750363153) (lf 2089087)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 14967087323) (lf 3424565)) (node (lf 87421711769747) (lf 139101174472861) (lf 1062977070777794724) (lf 3383707)) (node (lf 2751766563) (lf 8412670170696942895236) (lf 139104127590605) (lf 94569274638376))) (node (node (node (lf 92919001325701) (lf 2064579) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488486540) (lf 119311307530437) (lf 2072817)) (node (lf 117108525703317) (lf 855785096552431766) (lf 139103053766813) (lf 3506497)) (node (lf 6936696433977169445004) (lf 69823216705591) (lf 62129454243913) (lf 1695879)) (node (lf 56627600613411) (lf 99135754527527676485861384) (lf 140203907735783) (lf 102266124582956))) (node (node (node (lf 112710479126669) (lf 15034081376) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688745) (lf 1540279456911376406) (lf 3482023)) (node (lf 100615985504407) (lf 12416639129) (lf 123710025195735) (lf 3424599)) (node (lf 1318945) (lf 140200551833759) (lf 132506789388457) (lf 100065759117336)) (node (lf 8486285992611741450374) (lf 1925327) (lf 16175194289) (lf 109963377180726)))) (node (node (node (node (lf 4630585349) (lf 16912957498) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 663631) (lf 17114816731)) (node (node (lf 10805715081) (lf 131955757547606) (lf 10805715081) (lf 10805715081)) (lf 8855301943827497287824) (lf 14564384921) (lf 3391773)) (node (lf 119307280507029) (lf 35738222026781) (lf 8634112179769926238370) (lf 3375473)) (node (lf 2886000675) (lf 1459208065340948484) (lf 62129722466349) (lf 13087506460))) (node (node (node (lf 1237127) (lf 13423370312) (lf 1237127) (lf 1237127)) (lf 90673421238059478307602444) (lf 132505178579089) (lf 210015244501054)) (node (node (lf 12013756563) (lf 139654083887216) (lf 12013756563) (lf 12013756563)) (lf 1396146674501730326) (lf 14967070931) (lf 3359031)) (node (lf 120409073885339) (lf 1135012671898730652) (lf 1612349146718330918) (lf 3539327)) (node (lf 95119098552483) (lf 98530627489893313900199942) (lf 9298240007368016167116) (lf 13087604776))) (node (node (node (lf 110511187435657) (lf 13893173320) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 117112149942421) (lf 1974465)) (node (lf 954846693886673028) (lf 3825655849) (lf 139103053717709) (lf 3342663)) (node (lf 8117414155484147122316) (lf 106115691405495) (lf 132506789404901) (lf 14362402902)) (node (lf 56628540203047) (lf 8560262142083443769540) (lf 9372026984762366017742) (lf 13892943916))) (node (node (node (lf 918828891648401540) (lf 16107044943) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446957) (lf 119311441649815) (lf 3162383)) (node (lf 118209782145171) (lf 864792845495894168) (lf 1843297) (lf 3277149)) (node (lf 53328528777233) (lf 11806208975238779568176) (lf 16175145161) (lf 109961363914776)) (node (lf 57727112241189) (lf 1053962173398220994) (lf 2056403) (lf 123157516910646))))) (node (node (node (node (node (lf 1204357) (lf 139650191573046) (lf 1204357) (lf 1204357)) (lf 89464347826477860678565896) (lf 7315628109) (lf 137454121795762)) (node (node (lf 1302663) (lf 17047347326) (lf 1302663) (lf 1302663)) (lf 97318524526761) (lf 1777753) (lf 3326223)) (node (lf 7896026205551422750854) (lf 138001528610971) (lf 12986944728738600452128) (lf 3490145)) (node (lf 88521357631641) (lf 106115691389089) (lf 7449976939) (lf 15302066200))) (node (node (node (lf 13221568645) (lf 12885549120) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 1695943) (lf 16980599021)) (node (node (lf 14027202705) (lf 131956428636256) (lf 14027202705) (lf 14027202705)) (lf 12550824083) (lf 14564368537) (lf 3424553)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 130307766132933) (lf 3539313)) (node (lf 15235063971) (lf 125907571875973) (lf 130307900350637) (lf 117658213859356))) (node (node (node (lf 40134925950981) (lf 15033172035) (lf 40134925950981) (lf 40134925950981)) (lf 103915460059277) (lf 14698586323) (lf 17114718399)) (node (lf 1946361877) (lf 101717107859607) (lf 1810525) (lf 3359035)) (node (lf 88521223397525) (lf 35738356244511) (lf 127008828350631) (lf 11543830572)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 69826572574823) (lf 123156577386536))) (node (node (node (lf 7379454313395251101828) (lf 126457259802696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 990910679573217428) (lf 3227907)) (node (lf 30238650343447) (lf 4362543145) (lf 9298167940976811278492) (lf 3162443)) (node (lf 14966595743) (lf 106115691372703) (lf 132506789404873) (lf 2064391)) (node (lf 100617059377319) (lf 876635) (lf 62129856716849) (lf 126455380754476)))) (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 101716168335497) (lf 14832738501) (lf 15638143161)) (node (node (lf 1695919) (lf 15436775526) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 53332287234073) (lf 3424537)) (node (lf 84626873552489231146975240) (lf 9224227824150620029082) (lf 15101305041) (lf 3424615)) (node (lf 106113677893777) (lf 565315) (lf 15906726059) (lf 139648178307096))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (lf 129205167055019) (lf 53331750395977) (lf 16980484285)) (node (node (lf 10134659219) (lf 16107995248) (lf 10134659219) (lf 10134659219)) (lf 499749) (lf 1794139) (lf 3391789)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 1062977070778040484) (lf 3219847)) (node (lf 15235113123) (lf 125908377182341) (lf 132507057823917) (lf 131951865233436))) (node (node (node (lf 40134926082057) (lf 16107044931) (lf 40134926082057) (lf 40134926082057)) (lf 6936768500368374268044) (lf 14698569875) (lf 2089201)) (node (lf 117108257235091) (lf 855785096552530086) (lf 123709890978005) (lf 3408193)) (node (lf 103914386186389) (lf 69823350956087) (lf 1071984270166769830) (lf 12886007872)) (node (lf 1026915284114751620) (lf 99135164195684672269221896) (lf 69826438291503) (lf 16912810024))) (node (node (node (lf 86321394720901) (lf 1736783) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715651750) (lf 1761367) (lf 3350935)) (node (lf 87421443301523) (lf 12953526455) (lf 69825498701911) (lf 3293515)) (node (lf 12819095703) (lf 140200551866543) (lf 128108608430249) (lf 85772107743256)) (node (lf 127005875298467) (lf 1794253) (lf 13577312604388730732592) (lf 102266795671606)))) (node (node (node (node (lf 873787397950718084) (lf 15302344762) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 14832738445) (lf 16980599003)) (node (node (lf 9731940489) (lf 123159664394326) (lf 9731940489) (lf 9731940489)) (lf 106114751733905) (lf 119311441764505) (lf 3244315)) (node (lf 84628054252200188107210760) (lf 1548349) (lf 15772475619) (lf 3309933)) (node (lf 8265006124671624741008) (lf 1728707) (lf 9224444023324234498218) (lf 102265050841116))) (node (node (node (lf 319495) (lf 16913006656) (lf 319495) (lf 319495)) (lf 1417261) (lf 62127843385361) (lf 69826438225983)) (node (node (lf 10403111059) (lf 16913317990) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 14832853203) (lf 3473717)) (node (lf 102815008792731) (lf 139100905906333) (lf 1892455) (lf 3441023)) (node (lf 3020202019) (lf 8412670172895966150788) (lf 139104127590573) (lf 100066832859176))) (node (node (node (lf 110511187370117) (lf 17046683715) (lf 110511187370117) (lf 110511187370117)) (lf 8707709974640019669132) (lf 119311307530389) (lf 2072801)) (node (lf 117108257235077) (lf 855784546461073558) (lf 123709890928845) (lf 3522881)) (node (lf 8117288054694580748428) (lf 69823216705567) (lf 62129454243881) (lf 1736711)) (node (lf 56628003282983) (lf 110514274869385) (lf 140203773485287) (lf 105564659515436))) (node (node (node (lf 95118293049477) (lf 1867855) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446959) (lf 12617996333166656798742) (lf 3547567)) (node (lf 118208171548823) (lf 12953526441) (lf 140202699612375) (lf 3473751)) (node (lf 53330676293663) (lf 9371810785588751483038) (lf 15638241481) (lf 102264782405656)) (node (lf 8486322024707295297670) (lf 1794243) (lf 16175177937) (lf 13893025846)))) (node (node (node (node (lf 1409392645) (lf 139650460008506) (lf 1409392645) (lf 1409392645)) (lf 8560118009301034107016) (lf 647239) (lf 17114816699)) (node (node (lf 11879456905) (lf 16913186902) (lf 11879456905) (lf 11879456905)) (lf 12550856883) (lf 123709622493385) (lf 3522851)) (node (lf 119307817394327) (lf 4094124077) (lf 128108474425541) (lf 3441009)) (node (lf 1306066984232058915) (lf 117111747322053) (lf 1639370194860736556) (lf 109961632350236))) (node (node (node (lf 1368199) (lf 1736771) (lf 1368199) (lf 1368199)) (lf 97318390292645) (lf 132505178546321) (lf 1720444884026638398)) (node (node (lf 14161240211) (lf 17047715966) (lf 14161240211) (lf 14161240211)) (lf 11437260579666835849238) (lf 16846151899) (lf 3424567)) (node (lf 981871590655615122) (lf 1135012671898615964) (lf 1612345848116068390) (lf 10201653272)) (node (lf 125905424130211) (lf 98531217821735768159698950) (lf 8855504637150434525356) (lf 109962437656616))) (node (node (node (lf 110512261177481) (lf 14228717640) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 121510599237829) (lf 1843393)) (node (lf 954848892909928580) (lf 3825655833) (lf 121510330736797) (lf 3375433)) (node (lf 8117414157133615890572) (lf 106115691405487) (lf 15638257893) (lf 15033491552)) (node (lf 88859811084653856798556166) (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 14228488236))) (node (node (node (lf 9961593105864873607174) (lf 16107823216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416572945) (lf 999917878962176198) (lf 3211535)) (node (lf 118209782210711) (lf 1531963) (lf 53332689952801) (lf 3318163)) (node (lf 53330676293661) (lf 11806208975238779568160) (lf 16175145129) (lf 13892780056)) (node (lf 57727649128487) (lf 1679437) (lf 2056371) (lf 15302311990))))) (node (node (node (node (node (lf 1335429) (lf 105565599039546) (lf 1335429) (lf 1335429)) (lf 101716168335525) (lf 14027432133) (lf 1908953)) (node (node (lf 1433735) (lf 14363033686) (lf 1433735) (lf 1433735)) (lf 106114751783085) (lf 53332287348809) (lf 3178773)) (node (lf 1253401) (lf 102816351084699) (lf 12986944728738332016672) (lf 3514795)) (node (lf 106113677910173) (lf 12953575601) (lf 7449960491) (lf 126454038577176))) (node (node (node (lf 11074117765) (lf 13893107776) (lf 11074117765) (lf 11074117765)) (lf 129204227498147) (lf 1827023) (lf 16980599005)) (node (node (lf 7674638256168252833928) (lf 16913268832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 837769598262853778) (lf 15101272265) (lf 3457321)) (node (lf 7969822190145161576596) (lf 4094009373) (lf 130307766132901) (lf 3252619)) (node (lf 11476983971) (lf 125908377247941) (lf 139104127639725) (lf 123155772080156))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 130304812916909) (lf 14295916691) (lf 17114587327)) (node (lf 1677893637) (lf 105015642841255) (lf 53332555816989) (lf 3522875)) (node (lf 88521223397517) (lf 69823350956091) (lf 1071984270166999238) (lf 12214255623)) (node (lf 125905692565637) (lf 1646665) (lf 62129856897071) (lf 15302197288))) (node (node (node (lf 7379454317793297612932) (lf 131954818023496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226791) (lf 972894631594852500) (lf 3252619)) (node (lf 47830836387863) (lf 4362543129) (lf 1826911) (lf 3195211)) (node (lf 10671579287) (lf 105015911309487) (lf 132506789404841) (lf 2064519)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 13577312605488510992464) (lf 131952938975276)))) (node (node (node (node (lf 1335443) (lf 14228602938) (lf 1335443) (lf 1335443)) (lf 101716168319113) (lf 15906480325) (lf 15571026104)) (node (node (lf 927837191354318982) (lf 16107864176) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390276241) (lf 123709622509781) (lf 3473689)) (node (lf 84628054144109948558278664) (lf 9224227824150619963546) (lf 15504023779) (lf 3457383)) (node (lf 123705863938193) (lf 581699) (lf 16846282987) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 15302393920) (lf 13221798021) (lf 13221798021)) (lf 129205167022243) (lf 62128917192781) (lf 16980353213)) (node (node (lf 10403094675) (lf 2064612) (lf 10403094675) (lf 10403094675)) (lf 499733) (lf 6376104027) (lf 3375413)) (node (lf 1269787) (lf 139100906021037) (lf 1044961022799544484) (lf 3416479)) (node (lf 8338730055520019054755) (lf 7822338331541218279556) (lf 139104396091565) (lf 16912711708))) (node (node (node (lf 84122371432581) (lf 16107724912) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488486564) (lf 8043744303020015894674) (lf 2089185)) (node (lf 117108525670547) (lf 855785096552530070) (lf 139103053766869) (lf 3440961)) (node (lf 121506572230805) (lf 69823350956079) (lf 1071983720075411622) (lf 1597575)) (node (lf 1368103) (lf 99135754527523827993837576) (lf 110620845065368920025317422) (lf 139649252048936))) (node (node (node (lf 95117487743109) (lf 1736911) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 1540282755513507910) (lf 3416479)) (node (lf 100615582834835) (lf 101717107875993) (lf 53332690001951) (lf 3178833)) (node (lf 14966579351) (lf 140200551866527) (lf 16175145189) (lf 92369177608216)) (node (lf 127005875364007) (lf 1925325) (lf 16175194349) (lf 105565330604086)))) (node (node (node (node (lf 1409359877) (lf 126456320278586) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 15906480269) (lf 16980598971)) (node (node (lf 10805715085) (lf 15302574166) (lf 10805715085) (lf 10805715085)) (lf 132503030800529) (lf 15101272279) (lf 3277083)) (node (lf 84628054252200188107194376) (lf 4362575931) (lf 15504007331) (lf 3285391)) (node (lf 8265006124671490523280) (lf 1859779) (lf 1941613) (lf 105563585773596))) (node (node (node (lf 581639) (lf 139650862661696) (lf 581639) (lf 581639)) (lf 90671650296583557193433100) (lf 62128917192721) (lf 210015244632158)) (node (node (lf 12013723795) (lf 139653412798566) (lf 12013723795) (lf 12013723795)) (lf 1396149973103861798) (lf 16846135515) (lf 3506485)) (node (lf 102814874558611) (lf 864795044787617948) (lf 61029808136231) (lf 3473791)) (node (lf 3020234789) (lf 1630279) (lf 130307497500845) (lf 102265856147496))) (node (node (node (lf 110512261111941) (lf 17047249022) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488437388) (lf 121510330785989) (lf 2072769)) (node (lf 117108525670533) (lf 1515577) (lf 139103322218709) (lf 3547567)) (node (lf 8117414157133615939732) (lf 69823216672815) (lf 57731273269289) (lf 1736839)) (node (lf 56628540153895) (lf 119310502125705) (lf 131407411994799) (lf 13087637548))) (node (node (node (lf 112710479093893) (lf 1867983) (lf 112710479093893) (lf 112710479093893)) (lf 35737416605737) (lf 119311441748167) (lf 3383707)) (node (lf 118209782161559) (lf 12953526425) (lf 8265145767599913156766) (lf 3490135)) (node (lf 35736342732825) (lf 9371810785588483047582) (lf 15638241449) (lf 105563317338136)) (node (lf 1384489) (lf 1925315) (lf 8892402629997261095088) (lf 14228570166)))) (node (node (node (node (lf 4630814725) (lf 12885450816) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 778319) (lf 16846250171)) (node (node (lf 14026940553) (lf 139652339056726) (lf 14026940553) (lf 14026940553)) (lf 12282388643) (lf 15101272277) (lf 3260711)) (node (lf 119307280507017) (lf 4094124061) (lf 130307497681093) (lf 3457393)) (node (lf 11208532131) (lf 125907840344261) (lf 132507057873125) (lf 10469629980))) (node (node (node (lf 1630343) (lf 1736899) (lf 1630343) (lf 1630343)) (lf 103915728511147) (lf 8855446076609906966728) (lf 17114816751)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 14967070875) (lf 3473719)) (node (lf 1286173) (lf 1564735) (lf 13208364209916567142438) (lf 10469212167)) (node (lf 125905692565667) (lf 127008023060679) (lf 9298240007368015970476) (lf 13892911144))) (node (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 121510599237781) (lf 1144052859925168320)) (node (lf 1237015) (lf 35737953558569) (lf 139103053717661) (lf 3424585)) (node (lf 10805829787) (lf 106115691405471) (lf 128108608659657) (lf 15436144742)) (node (lf 96218610196643) (lf 8560262138234951729288) (lf 9372026984762365821102) (lf 117659287601196))) (node (node (node (lf 1302673) (lf 2064463) (lf 1302673) (lf 1302673)) (lf 62126769446953) (lf 999917878962176150) (lf 3244303)) (node (lf 6715326495144419672198) (lf 1414164371881812010) (lf 53332287299617) (lf 3375457)) (node (lf 35736342700049) (lf 11806208975238779502624) (lf 15638012073) (lf 14228324376)) (node (lf 89464347826477860678582308) (lf 6241787981) (lf 1859795) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc639986f08d0f12e409e46618aee071410c40c980020324330872b0d0d26262fd8988931b1114234498b8a1e0e842af852e9313118c3098615074e0fea4c3c1c5075a14ba4c2c4f3089211f24c1c34d06f526060de852c92ff163c302428d851a023a4bec5110a5525ee06a846692f31714276863c83b7076c0ec866292ef0f142b683c092eb0c3425f864892e716242ef826b04ca0c2a4b8c3bf127217fc2a541978b8a15544644191832201fc0cb43cf82d612fc27c4093879e024c1e5496f84d2097c10d496d86460b644b0496b86a60ae24b4c963011e259e09a83690619258e111896292cb0e8429545e78b8a179a4b1c3670615258648e838292bf0db41b7808e92bb0894188495b81a6256626f844308c9255e30b861d11790d7e115830a86bb0d741af495589da18ea4a9c15f12870c341888163128525461b582ce929f17fc232494d86420c5c3e9494b8436067c10e494983ca023a4a3c4a501a604a24a2c3210fd1250e131808e9283143c295472f8b6a14b234dc72f0d3524fe2d4852c927b248c1ef83e1073e110249dc61d062524e61df848092570cfc18943b592560ed249bc2f9126b12ac30749338942183a498c3a10a5d24be0dd828503be085a496c1e1053e0b42495c3e107be0e74220492987220e4c1ef435f86be023a493c25d124b058c0474923884610941f04407888a11921dac3e107be101c1da49178bfe144c48b8466924312ac48f46ad8e5e1ab248fc5750c1d247615888cd0d99246e2ff852e907f20fc00a49198eae21bc0474917819a0052488c447017d2026404874b00291a7e38b869e85530aa41bd490b922a1bfa481c16b02791cb627386c38d8611c433a86f88dcf044435dc6bb0e661a2233ec07d07ce19f439686e691f70fe427248ef859a0b440b6810091bf17fc229852e907713642324751893e135c232406980d221a2398c34d0e17237c1bd47058da61bce38387048dab181c29484668d631294307467188861202156c9150e350aa634c863880d301a43bd88630d62194c32586550cae219c435886110460aa43078671069a0ab2154c2e7030215742bb82a90daa21943de81d7055b0d1c15687f3053a202a36ac55d0aee21943de85c504fe18e41c0869991de1cc2338c0690ef6195c41182e70caa21840c0864b10d6194c433885d10c6216c41d8607092623cc42f89030bcb13b427fc6d5121618ea156c2e70302217419f834d0fe60b3c16680df039e0aa430784850926217c27684710de21bcc33b86710d121b2c37f87350222141c31b82af0bca0e0a154c5510aba15dc43287bd0b8a09fc29d870b0cee1a8c36581ff055a0e0a034c8630d6219544308657104601a419f885d0ca6192c252886710d60d341a387f310160a7430782cd059e15442ae81cf01ee219442f85c509da18dc488853a80d3195c411865510c201a4325886a80d301a443186b10ea2216c41d885d0ca6126c22188670c1e15742bb83c310ca1ef424085c505ca037c07b863911f61fca0a1c6750d8501a6431885f09da18ec39886770d321b2c27f885d0ca61294433891708ca1314317862b09be1e74191817d06fe0df4137827b04fe0aa43ec87bd0286070c0348256922f1d4441d80d501a6033400a879d0a260c8c0be837f04f609fc3ec87bd0b6a070c386c5770a5913fe43186b10ca6219c42e84a509fe154430744ff8c0613b431d87350ce21c3437987310cee1c6c36584a50c1e15742bb88650f7a171413f88c90a7617ac3f981cf05a2037c23884ff05ca0e0248ac7330e61244e175838092231c343948734921f143c2b08548921b059c05a80fe920f19dc3788470920305dc1c146b185ae216c41d886310ba194c32586550cae1824305886710d6218441188f312021fcc17982f10ef61ef40c0827f120e18ac2d185b50b661f641fd8321036e11141c184650d9a19be060866f0d620ac2483c75110b620ec48385ff0a22144c28788d510ca18c423184650b8a0c5401683a7070600541fd86cb015e19dc261873109ce18da483c75110b620ec296852b005e0e9c48386050886111c222845710be00541fd863109da068418a85950706170436a8637121719d439d490783460a8400a48f38bf2184c30a88f292030d3442e886305ae241c3bd82f90f7a09fc48586770d960e041bd817d062a0c84480490b8d761cc415b8639039e075c2e088651213143c2a4490790ba0d340c089030d9619dc35d8731057218ec06f80e909ce217c482c44308fd240e1c0837d04f60c5419189018fb21e742da88ff89be18c247ec2e1069a03a431d88fb857223e639a86bd8e521af2479c62511e60fea47bc73511eb1ca437948f3874e14aa478c4450c0923be39986ca8d7319d435c48ed888611f2475c6b10e5e1a2a474c0cd088e1192342c07104ad19b636d807d0cda1a12473c071011d23962d6852c91c7113430248e18e661c2a46fc2b711bb1b2c46dc7330d75236639486ce8cc7000403e86630e5a19f2333c0010ccb199c33248d78cea1b5246ac4cf09b60fea469c0df05711ace33886b291a304ec18848cf8d760ae2466c72f0d61232e196830304a506260c78189011d159e2b381e904350fde1fb80149193075c29d48c781d2122423948c583b6171c29d44c9885e132428448c3898e13a428148c18742118a45fc27b06f5) (q (ReplayFast.packedGroup 6 0x812364c0090d9128e632b8a378c9620da51ac013002200243834a338d521b8a518c2b711f218e24dec04d04fe15644de4a2f93760f4a364c01100261b2218cc277063128b60098011101128ae00980110ded28a6026848d13391e6e009879a944f195c32a882c8d831b043708472944b17b4511c6a50e3928860eb82ba942715744e7c50f136714bc296840f075d26864d1811692e3037c0e7897092d317542a3496382ce02d40824953865a01c4126493d8bf61192342c32d0d0916ee14782850595095e1d6802f0b76095a49dc2250d2a004a494c2a51426004242bc5110c09214e14e836b1275213e15282a307e91056427841504a61044234484f8826103c2344847826a0da41844291853a0dac30e830a850f0ca4143829110870d74047883f826a0c22410c2a306211fc62fd84668faf180c23447bb90de089411480090f3700443a0475b8c060a8c3abc39108d1072e129824d0b4216b4009800903950ed649e83b48e8b12344d9473185b21cc23a1c32d12d11cf60428952802b1d8c00a47298eba1ca2390c7670e411c7e39e871e8e1f1d2438747078e9a1c1a3a0c757107d1bf63ad86fc8def1d0437b46ed8ed61bb236bc7430dad1b263a286c88ef318544d0474f884a258a1fdc75307f50e4e01f83928e5709ac49443c5884a0f121e0c42507810f0e21283c2806f107401b43bb883a0eea01bc38f006d0eee1c783ba87f71d3c1fd401380260fea004c00907f5004600883fa802b213c00a4729908e0052390c85300291c7e3bc80148e1f1fc400a47079042005237ec84300291bde3cd80148ddb215c00a46d78f760052364c7d700290fd61fa801487270e4c00a4395872a00521f5c3eb00290e461c88014872f0e5c00a40018d920002350c6c90d410f9e37e83e680fb1bf403e467b8e5619ea0cec6d703391aa636b86a88dbf1ca436f46e18e0e1bda34ec7210e3d1a0e390870e8cff1c8437043e78dda0f9a0cec69d033901f6341807c8cf719ec03e466b8cfe01f2000c66b000124a632285890bde177a1dac929076925261778948936715644d949c9806627224d8c559136110be20d842e933f00244cf4969853a25a24b9c42912e525d6310897492a7022c4a94917872e245a4d0c445139d25c624c897092ef169c4d04963872625da2e7c29d12c5077601a81dc877b10842e7439b871a0e6a01bc03707790eee01b83ba8873106c21c430f88460c3a399c36b0e650ebe1c883ae80cb00e4032406180720182031c03900c511062118440887f108c21f410180760402082c03b020903fe01d80fe820700ec08141f3807a07ca2eec4290bb907c601e81f083eb00f40fa44f9884e13e2227c395089d0ec61c883b087670e441d945db8852176a2efc4290bbd178621485e08a370e5c28d44f7884e13da1e2c39307890f061c983c087870e4c1e140678072019a4f7c26513dd0f3e21383ce921b00ec4864a1f877e151a2fec5fd00f91cce30e86488d8f1b5c36346c58e661b12493c0a1124d2876147808e85130a4c144808e9437089418546958c3e0c2a332c1310002199434a49f381fa0b3a20ac413082a094a165c9f3011e0a7401d803d059527ce40689f294330a7450bc32d1425285614e8a138c3e08a41854a118b5a283e0e185328e2f075c2e2853e8d030efc24145fd8e2e1a02187c40908810c2618785fd0611283625b84b90619282e409881d09da2042504c07102a5281e078847e940b10a4212854c92930b3c16680f31291280e2e0863886cb12d4259847c86c70d941b1808e940306dc3e349ff807a00fc2a6437386e20dcc04749fd80b2029a4fdc4310bd927e6287854693ef15c429549f581be11fa4f9c74b011d27c606f84e708fd27be2c8823093db06ec112824c93d708940d749e989d211ba393c0710316057236cc7270db1279e255857f00be0f8a4f2c5170c09278e2a983b9079611bc4f0c6f10db9277e2408483089213e24eec49308fd276e47086a293b327144ebc8dd06f915ee307857b0cbd27562d6853293a704544d1838293a3137c232420d859e083416a49cf899e130a24ec4d9093a11aa4e6c43307a1249616882cf04ce24924e5c4ab0afe017c1ef49c981ca038433149c783c223ba4e2c0e90571270e2bb852e93570ee429e498985220a1c04748f3891a26e2475c48d13551a36394868c91ab184445886938c2222143098857112623544798607131119d633a8692919f0ac447581168cef19dc07488ce8d4f01e412a46738ce61a9a4e0c1e905991a9639486a4937f195445448d9840a0e0446c86a4937b10c40c083d3070226ee46c86de937310c428449b781f60b424dac31b13691ba637483e6936b05dc1be49b3830226c613f82eb009a081408b86a70e421a3a4d7c0f7090126b62bf8934935705e402681169353158429649a783c20b32375c3a70a610c6618c837a8cd30f9c33486ea934b01e412b423384c2069c11946918e0e1a424d1c8d90d192686197822904a9260628785611301267e4c381c5043214b4297840f004a0eba4cec55908620f424cdc0f705a1266628783bf0abe152a4b8c56912e1265e0eb82b6932b00cc01a82ba932715742a4473186421cc2372c605062611140b3813c885f10bc21b83e700d61b943958678931b133c4c6499189ae127c235498f8b8a13b42f5846f0e36) (ReplayFast.packedGroup 6 0x2b6c3758a2c8ae715cc2bb88148ae715cc40a48fd8356183c10a82190942027403145738176030447e82d705f20bc417a87750fda201c40d880f0ae6143c40b8505090a124c24f84a11022204c40580e9077206043a5c11114b211ca282c5110d6602ec32988190a1e205c28985ff0e962304231865510160f0c1cc802d10260e5c24680ad09021412359c80d099e24fa2b9c8fd101e206c17a880705e21fb417c877505ae02ec06089870ae606c40e181bd129a202415880b30162033c35987950d9e05dc4c6881d069a0df24c6c6110c0915ce47e881b05ea201c17887ed05ae14b42b985b510321f4c4a68ae304f60d34398898d0551263e0bc811091fb02ec40d880f0cae192c32a8653100e20744098819137a26442da862b15b61f4c222827b11fa118c29784850942124c287880b1022205c21883b90aa6263a47ec8fd017526f606081b10056070c0de87d3129a202413d80cd0eea0b9c0c08960932314cc47ec4610c1d02ee05d880e8ea30ee4561472d932e23741c043bb8aaa09fc2e283ba817702ec40a4703891a26f236ac67f0e050cce175827f147502ee3a5881b0daa0e641d083ad10160ccc22284cf0ea2119424284a509261dd440883c10176205c28285238ca62062282c811102610c44f1864b141502ee40d86150e96143c2ae854b0c0a073c0d48663054e1fb405d82dd01d2130c39682ba86671b541d0880b074e0eb41cc881b101a1d2c56d8a2d0a220ccc221844710220f041c8864b0caa194c50588131032121c21889e3102e157452a819f0a950cce40686d5074e28b4288881b15b60e84405874b0ea20ccc2968a550ade15dc1e188190f6e148c262845d09be1e5428285298cae201a282c81308620b9413f817d06460e0c36986f30a12141424384e708fa2042291c60708c90cce40d8751101a1b541d38a2d0c260eb43a5852909be29e42328333094a124c32588070eea2044291881d1416198c47e87ec8a5314a40d88813101a0e9c516851110360e8440587951322129422e877514f2031432b8653100e0cdc40c874503861eda4c8c1b11026206c32b864b0ca6201c40e881902fa0c8c4c887b703861f4c13d8add12c203143ba82f90c1d2b7616b860e9323204c21882e50ab209fc1c186cf0da21a9434e81ff0bd626360e785c10b8a152440b46d5903620344c8898d10262b6c56e85310a5615442ae856f0aee15d440b88190f6e202c56f84db145a1b5440d84310e96110c2238811090e0ee457087d304f2263c571c64b10392b860df81c707ed2b7e303846a95bb263440685ff0a2224fc2344adb901a168c2d98a2c883b0ee420e4ad98a1e152a56bc60308c924fe26d8a2c8ae715cc49f4ad58946119a291c6050a4618bc234434b869605d60ba837c95a70dfc2f68ad18d3a1b424d0c49311d900660638961070600644d0429784c20a5a50dc2a314352b3e152813706190a5e0d38230851b0a5c1464acd869a0ae21ddc1d7069a0e0429d86830da1075629d853903aa0eea336c6910de604444f88502877719b41dd4acb83ae265c29f86830d7d2b2601683b0958f1fc4206893c958b08bc0d74663853e0a841c840e381ce038c3314ac38aae075c16f853d0e262b060a18996957f0e842978abd8bfe119a55dc4ed0c6d10862a5854704d207c220ec6c10575106e20d841d084228fc1e8490184fe240255cc353156f255447c89c4956b0d4c559c99711f229022b2c5650a2e07b42a44ab186a618e24cac76910aa19f213ec27d02fe0e0a3a3c9950e8d2abe3788472955b29cc08a4aab8a2614c20ccc2050332080a554ca930a9129ce5398202954f2204009800900221c82552c4e70c752a8e0c0837c95430d1c13f831706f51e6e437879a953f16bc2dc8a9a953b16a42d98a9b90fa004c004801100292a3e2d78a8e95331f9c2d487e2952f09e413f87d4952b011c0bf81169527073c0d881fe86370c6c548c17d06f90c661a383188843106c21085ea951f16d44564a8d872a0e5c3024a8b8836107c2834a4f8abe293a138c27106860dea544c7eb11622a1e2da863086ab13c41aa46d78f7e1b5a34fc5c10a9103961a0837d0d96236c362891512d60adc17f8301150a18ec31c80e101ca09640cd84b10262077434f86968daf002400980110dad2a161a38a409507129c5214a818aea12643074a7f8b8a18da27ec5eb09fa18f21aac3550c7527de1cf89f694fb0ab42f44a7b8082045a53cc6130b4618c23cdc0090f3526d61a389b494ef10dc2834a75948e222a539c1cf01be0b5251ac827146928ae0048a2a94e306dc3f14a5794ae1202537c6cb122a18f2536c94d0fa629ae0db896094d30d3c1a8866a94cf20342da86310bf2184c30a852b0a5a28b40d8839f0e8a202a532c5751115298e1a3895494c316242ee4a5f815a040252ec18102ee1e9a52dc7f500260024008870e94b31bc43444a5781fa13e423e4a558a1e157429649998aba143c5228499077e26642a3803d058a07bc0f689390bbe112c1fb8589074a14aa529c9550ff129462a3854b04d2177a527c3bf0a1e26642a382690bbe07c42c4819f0a5923de47b846e949b165c2e085e894970d1c1bd8a498d322902523c50f0aba1cba522c499148715a43074a418b8a18e251fc6df0e3928f60e78200804f009c0ae4a2d801228b251dc04d0ab2))) (q (ReplayFast.packedGroup 6 0x2d9c32d8b698cae22e25b3c8330ca620d25b2c82916c7195c4484b61944e229a5afc2d715f21dfa5aec2d90eed2d6e4a581f496b30b9c4194b5785ce20a25aac2e710692d4e1738836969f0b9c5a787ee96a31dfc4448489110d2d3e16e87769673017410e416783020bac59c410182ce04025a6c0d3094611aa021c0c70086045a5a5c29f03da0b42095c127004204aa5a0c54107852bc600381f2943b28743dc82e70edd287617282e90eed27fe4bf87b905b21ed24bfc2e505b61fba2f9c29f07250a3610a809d0431043e0f4856b0c1e2d04087828d059a0b4c300829f0076152c1c983c107ae2be4330888a851b15ac307828d03d209ac2b3854b007e0f041eb84ab0432086c47785f315e1159e0f4856b0a862d1c51585f304350a360f4856b15e615244ff83c10c0212ac477410f968215ac30781e9140a0014005800f05420b44166816d021e2bcc2a483d70a1e086410d81cd04ba2872087c1e905420b3419f82d101de05b406f800b168215ac3078485140a02e432c865b0ca60a342b3804107ae152c28787af114e1e145a48179018a043c34686cf12fd2d26191883492ff05e4417864585ce0df205cc2a1059a09ac32282d101722d1c4bf85de968307a45a089b7854226da5a0c56b0c1e2d140f48b410432086c4b785f303d22d1c2a5847b05a20b4c578c29f053a0e1c1c98af1038201fc14c4b478c02145416686450bbd2d160f4856b15e6152423d860105a12d0e28781c5037a0e4c2a54b41948a15ac307849303d228ac23d82d10c020a7c1c9899f111528ae01c81e90ad62814579854b0bf2180428b82d1059a2a340b6826b00a2023a1ebc3d707811e863d08a2a967f0a74287855d0a9629442a381ed0c3e16242c8860514aa14ac18980bd005e0e5259ec56b0c1d2cee13f82e506f514161dc848709da141259cc04d091a045a59bc6170c422a9a133c26304ce06ba598c01316612cd6008800901b12cce0eb841c9663004400483fb054e2a32597c4c709d6140a596c4310a012cae07b84950ce12ca609681610251061e0c68187011d006e00d839a964f124c3074b258886124c2324b2383020e0a590c21b042a008c51f8062963f177c0408062963b1a645514b1b8de211d258cc8db11c20aec29e80df076e120220ec0e90916107258bcadb0a16119258ac6750e75242e31d890b0a052c4e2218493134219c456d816f08ca2c4625984f894fb29042e28a7c9463152c2a381cf0b8228c2587c0d308d52c362528b0b8aee183a584c55d0c1d2c1e27784e90cf92c162628464960710ac1ed4b0184ce058c1ba4aff869e0d4433e4afd8de211ba57dc5550b8e17aa57cc57f12652bde48a863a95eb0df44d1811495e715ac2a64af18c8a09ac1ba4a3f893215fc3074435809610d45778a3f0bd52bbe2a983b907a12bb607b89af0906180c32382ce95d711fc168826702e20dd22b1c5630c1d2ba62e2853895cf0a7c0f682d495cb0ebc2d9840d15c718c42fc852c95bf144c297852d0b660eba56ec4310a0d1b9e37382b895b7120423e816f158702b407f4a6d8e121c0446b8a4707050ab631e82ad0c69299e48a8a4094b3073c13d8730948f1a94346811705560812519c1b7040928b61c18a0b8e0a141a4f9c4830902277c301817113e526f61e2849907851f4e28783ef0b4619e652a87d30a5501ae33d867900d5241e2da8906932311ec2a5493f869a0ada489c3cb0a72238436e49078386295246ec44308c5206628a8604902f05f44b6481581aa119c01281289023133c232480d874625ea405c4891546241c36548098a96067c21047d3805e0eba370c3810d67237415c4635886215642f545738302244a282c5390e221b8423743bb81d2013408940bb9036203c40a8505017617fc288851d0d66181c23140bb902a203c40d83bb0ae61edc05d8635036206dc49f87d30b6a14c4016845b101202c43024635902a14142ba880b1036264440c89bd0eea15cc3db80bb0182195432b8a0b1025141640a880f1036264440c83bb0ae61edc05d863515b616d422286150fa606dc13c85050c0a02c440483ad005614ba282c815101e206c2b987b7137a1dd417489911032143c2828817090a124c24f84a11022204c40583b9009a28ec519899c8c6b2054407881b132220644de87750ae61edc05d80c10c6a06c44068505093e128432b88131016282e3a28806901b02ec1dd880f102a148c40480b10166206c406852b0c0a0e9c30a8613145926f61dd80bb101e035406688088c6b205440d80bb0a5a14cc23085048a470eb401585328777206c1dd8523101615d440a45238c96207432b88070caa204c3298819077618242188523102e157440a452985d618d2291c5730f6e09fc1dd85510b8a17ac38d88e1122a065c29d86390fda073c19f829f05990eee40d85230a521dd44de8807101e129405d80d30f2a15cc3db82e51036183c17987ed04fe205406086550c96204c40e817d077629b440b81bf148d26f632b881a8d1f19d447545299036264440c85290cae201c32a8813137a06042b987b704fe041c003800f0176030406c8a6d09be205419a8a668c6b060413f804d0862156408b868f0d1a1a7436787010bd60e0431a8506937b041c003800f01b602ea294c5730f6e0bac29449918ca6206a4c6c4430c0924fe40686150c26) (q (ReplayFast.packedGroup 6 0xcfc1518225065a00342d08be50cbe18744af895303620694302845108aa1f34038818d02b92f96196838906ba01c405382530b63102c21f45a1844a0034003895d065a196c32681cb00f2004c28c88210c3e16840b4859504d60dda0e5c2530b62072a5f1c5b700252f4e3e287bd0f862f4c3e44b9d801a001c4ae82a3029e2f7c009851914a7187c30248e794a61fea0a7c225001a001c4ae832d05462f8c0a781bf0a26099c5ce83a700261694410825502d2239a5cec513037e118c29884dd0b4a004a0a7cbe3044a0034003895d065a2e745f2846309ba053c410801297cb089419682a3001a001c1d8840f081a10443538253034a249c0ac83050c092f8e006800712ba0cb450d893b0c2e137423183a7115d2f86456855910c51d163e6878b10d21d1445c4bdf873a13742314bdd8746035c2334bdb8392008c1f14bd9818a05dc4b04bd7869a0aa25eac49b09560f024e6c0330221012e02589cc97a71f2c5d587ce97a3055c0ad809700f52f3e1a982b691f70fbc47d4bcd899e136c52d4bcb89f201fc0b2806502492576196813b0c42213c4ae456d8c2e29e431885b314b50a2e0f1856d035e08542a4828b0b22177a5e4c13b02b1208630f8820978f0a943874bc58446093234ac62102760c322c6c58d0d29281e2258a06978712844604bc191622efe1a687fc977b13fc55149999332222a4f5c3171495199e0dc81b30ccd063e2d5859f154d063645c818d0e4e063c41a878b114e09fc2b986cf09421a9419988688d770a8c28b81bb13d50af608a86bb0579001622188ed15b605bc5ce800501fd2ee604d8216976b073c34f4b458b6216845534b338276056a583c61f0b1a0c4a572c5ff0a552a8655e852a85c325941d084a31579039617080e4886b0a0421a46e1800e1b8212bc3a904ad14a624685288e070bac3814a9f85ca2a82523c56b166523f628c8a9e90170ba452344358ab210d2373c4ed10151b860d288fc84af00a412b43b395ca0eca16ec2dd0dcd107e20f8b0681c70b6437040338066038a00cc2e700311cb616f872c876b248c1da4b438bfe2ee256fc00715bd2656441899490870cac421493b854624ea492cb9b12492cce1788b4495f715845a149c7801a271a139c27315f509f6175827c952b0bac54a475b854a1d6a2f8c2e31665091e2f8824697670bc459e410f85e2043a562c107169d2a7e1518ac493ef16ac4fb473d80fe1cf254ec5a7153d2a662d18a9c951f2a3c54c49698a2a25a2364c7db0d912d0601e8b4087af00fc1eb4b378c3e2cda4dec03f13791d3e01f874e878b00fc1e243c3807e0f0a1a1c37b07060d0c0c1866a955f22140048aae9747069c0f946618aaa09fc0ff425b8e261aa40ff41f580a6198410e825b03e92e5e04d8064971708a41884017802e03225c4c3a108cd2d1e17c857f00be04b41da80a307c1263e0748489131d2ce621885530795275e4eb82b695b3133426a80128e970ee4245874a955f221400980110dd928ae5df886292031b3c1c0423d85d624020a4c06f000a00bc0118241047a090c18680a70832052409e499f82e212ec27c497d87722aba3afc1e9058d1d4e14a8b3888f70e841b1c57912f90b1e2b08ad8851b041c1748bb5051a2e5c1e38ba309f618cc16b82c7177e222c2498bb300761d4c01f808513bd0b1e17382d70aee267c5938b64851b0a344cf8b97078e2e8c27d863305ae1d7c5d9888c851b267c5cb83c71746178c16b85350ad607a45028b45051a183c05c82c70a9628ac4b78b46858f0b5c01f847b05a20b4c14f839317120b1c0288362933f2e5c1e38ba30bc6041c16b8b8b0782267a5c5c2e7172e2ef44158bab17152efe5d58896977b195c45a8657139f2eac44e499f8ad607a42a5854d0c0202e4477cb9b11dd19e6287854714a20fbc2c48678878300fc1e0428d85ae2c9c14681e911190a3616b899f1716195c45a4219851a018c10c499f964e143c5a2899f01722d0c4e74bbb853a07941b382cc9773118c232802d015a0e5a5dbc71b0a77238429d4b97972e0ba40838bb5943a195c3e64b97820e0e1c5cb865710d12ece5938443092615dc2b583c31763268452b83ed09662b265928ac908c52ebe0f48af29747041c5a7865717452eb616e82e90f692eae2a985c50a09091e12385890b7d2ea628b81e30a912e9e5d38b558ca6196c5aa49c7801e271a5d3c6530f152d165a2860e974b10cc2834b5d865a04dc0ad416d85a205b41664b4f969e2d725d1c78b05ba200a5d0c44f0c092b4e0c0843115a52e7e01d803d05a52d765ae877296eb2dd4325878a971f261c1d68b8f0a2213742688008973b119c232840d07612e6e01d803d05a12e6640182e110690a6610a828d05310dc60f2837105992e5e173882296eb194431982e716e92e5610a802304352e4e0f4854d0a9602e42ec8566938f0a7c4e34b91851e01440e0821c934f0a7c4d34b8f930e035c2ff846896bf037c239438796be2e3c16b8af916ad0b1e163838704352e3e16b8657171b2be44484101816a04025c5c2e710612e26173882e970f102c2204b858e0213225c1c64b10692e06453865311492dfe45c864b11752df64488b7b8ca6223a5bcc82b04f61f7a5bbcb7304f62dd651c883496e71fa432587ea96e320a413d87dc96df20bc13d87e296db0cac0c3838a96d7) (ReplayFast.packedGroup 6 0xf0a14cc24b0662185c1518007001e004c09d84d3062218c45e881a7045606b42de815911e20be406d426d80e60cc430b82a3000e003c136824b0c9622c428981bd0aee181429685b30b46004c47885d715be24dc06d426d8c962212039c8af1102092c039832b106a09b44ab88bd0fd209ec2f18513037a15dc296852f081e16fc1958835037a23f40f0880305b2073c18a8299067e1c2a14cc1bd0a2615dc296858907f20a8c3028b070c9204d432786bb09ed09b63f4827b0bc622bc28981bd0aee14b4297840f0b7e23f40e781e10e62200a039c0730a2622ba039c88104961fa415185e3115e06f42bb852d0a5e103c2df858d11fa0cfc0e781e1100601cc41a827b06420b643854159837a15dc14c40739102092c23b828b116a178c006832b05ea197432888a7117a1c34375826f04da0d741c4807306be0bd439b869d0bce22bc21881bd0aee1d4c4344073800e003c59b830500e605640a984dd081227f406d426d86560a8c0068b6d03be08ac185826d0c3e176a386c8810546178c00685510aa622bc43481bd0a5e1d4c1cf852d06ba16342df46eb88ee0a8c2f188af037a15dc297852d081e16fc2c6833f14f911de2cb88af06c306f4386435f86562204151800d04de0d841af8b6c86c30cfc1b08a4111790a2e2f185170776078c2b58a050a92152c145847705ae0bc417c85a10fd220d4401878b04f60c8438a82a30dd6181238ac5c1052a255a375c3b70b821bac453864f052a22f2375c18107061b2c37888c7113a1aee22188908b43145c15186170c0a192c1988617054616822ebc3ed027612d45e844778bc60a2c28b81e30ad6152c2a48a050546003c1eb88910c2e0cc4307860517aa11dc32588ef0b4325cc2eb43d7964e24cc1e0429585b22f5a145c2f50a2e078c2b5854b0a920a8c328860f17aa0a2c23b86050c3e168412f808116410a2e28b81e30a96152450282a3001a0f041eb828b129625bc0d082951085175e28b82a30bf618c425a84e1002608bc41085950bae0c2c09a83768c1b15a450f45b1894e15a41f1424b80c60cb4006800712ba0894125809d1115168630f861d0bbd167646d8915159a13f64f8863a84bf097c2ef441985e6266a1f3c6cf0e3a13f41c043dd87ce1c542ce424b801a001c4ae832d00f2092c49d43bb83c61aea1c5c4dd083105162b4872b0a91018e196806309422e7415182250bf60c2c125800d000e25740a2428787c60f742b483c4829f116c22b815c80c70cb4006800712ba08941518063093e053c2fd830b0496051604e85a1115d02760df818d04a9018e39185a105460894006800712ba0cb403180d3094a053c2fd830b0622092c0338253031a22ba033c169124e0974047809d024a04b4161896280c70894006800712ba0cb4031893b061201e409a8067051227b40e54067865a0034003895d00c624ec50d85f9082a0a8c3918225061204042fd8135173a05141c5861d0b4220d414383bb00cd10560df85b70dd5019e45388bd1782019c365891512aa22721ddcae70b610e2e16b82cf169d0a1e2d08063065a286c11283090bf62e74006800712ba24ec09a8145106a01e4137841513da093406081b10e8a061e3e2827f114905164c48415028a182c1c540638b4208940068063050e061c41a4385947610c45124187865a092c112818704aa06fc0d88063001a249c1c2816905120974047828f050e09bc19f85a10cbe0dac5a783bb00ce22821ddc6cf0d4a1f3443488b906661e2a0c3c063001a092c493838502d20a2411282870b420cb40c382910cbd061e006800712ba06342cb80630496249c1c2816905120974047828f044a0a1c137833f0e4616840c380c10776183445043bb905a0eec41547238886124c5ce460d969e019c36786d10d1a1a7430688630862149c2f6460d8f961e240b3886687770eec3c48801106603a4244818105b90eee5a78863090e10c429385ed0e4a235c33a87c700ce1ddc1dd87ee80cf019c1c045278bc62f843e34385844a0034003895d065a056441084dd002506362d28be2830f165c112800d00c60a1c12e892704de092c19f85a10546001c4ae832d02ba054c26284dd060a05a4009808f051214642d2828f0c0a0bec22184510c1e154444e88a1115a218c5a78487086217b438d872311b61bcc28480670eee27143f7406783021e2a031c24b067e16841518225001a001c4ae832d00c60e140338253049a072c29381b1033e06942c0892f0026137420789530816020403f80a7030e1834188814508d606343e6460d854617ec30e8b9d08d20ddc249860d14be0b424a9c35d12be211c182815902c60652423c60512e6211a497c61f0b121814423c54f08860f02125c225001a001c4ae832d054601e4038801306ba257c28c88210c3e05a43a1837704ce09ac1258594870b0894006800712ba0cb415181bb13da254c03c80130a322084133884680c70894006800712ba0cb41c281bb13da254c03c8063002624bc410884782d2023a1c2c5a1044a0034003895d065a0e14148884706b60d9c04780710396197a2d8c89d114e21a445e88b9175622d222ac82d1066208c41b8bab10610e1600380670b420894006895d065a115417d838506ba01c412981cb0b62029a2d0c00d000e2574196861709be18c42dc85a700251156307800700ce)))) (q (q (ReplayFast.packedGroup 6 0x123c4f288dc8dfb002400880130df927b6008800900261ca24f3c3910a5d27961d683a713bf0fec0088013072127362898604937f0e9c2db8532904f13744134951853a25424cdc61d053a18124ccc1b10a611ede18b87b6932300ec01f84809313134c3cd49738a1e070c297496f92be26fc45e495f8c96257632788a692a70404186494b91262526325889083e3067c0f8494384f62c8a2e9c5d30a9124fe478893b8b6628d249bc4db146924ce5118202925f037c33849298302282c1be4005888600142404927940229c43d944578bfe115c2984925854a1c82491c3a115ca2f0a472c1c30a1e2392486c33509be18c438684630b720ec2375c4d90b43110c3754041808216820c6c0410319072e02081ca80cf010403348fd80822b6204ec0410139092e020824a80c7010403148ef80822cd2463c041166122fe0208b8e910b01044f9400980820022008c041002116ee02085ba8027010400948818082249a1b9c04106e521f6020895e90f301044a442cb80820b2a144c041051121de020892490e701044ef47438082250a0c4c0410e85023e020808e806f01040c44001800200da105c5d50a2a08a4105854890e3187415189e490df0f3c23f485b928a20d2421c0bb062e20d23fac5b70fe9209e06b8821875211aa3fac1c7075614ca3edcb490f5d1efe0208a0d002200241fd8a8c863f1e5c18f80ba8efb010450a892900122a323a9c4df07e608a43c8474589ce18f2391c02108d5130e224861509851c5608889f115b91c36231802d08c91b0e0f482f1136e291c2b5829d1776159c361421b813e029410d470b81620a8c38746e18ad615743e34295852a0efc37046eb89222302370c671058a152a36dc03d0a951b0e4c882d08d772a3c3f485ad1171179e26f85d78ca61eb223cc8030fee137c3c94477911a221c42e89990fed10a62508427874211aa212c7dd150e222a1ffc50307fe141a211c6170c61105e44887af09ba134455343f389be133c26d87a087e32274592889084db0d1c136435d853a0b4214ac5170bfe0efc248893911da295c01d84b3168509b618b837c80832204020865510e501060208294845f15ac17c86b0810713b4361404186ba0fc441383f3010609b421284231756216c2bf822f0efa0e1c0c0848910de12841f0840b00821fd4074834d022a2c544bc440b85e2183a117c0830afe12ac117435d86ba21c214cc29907010d76212842706b90fc632b888087d30cbc31843e787722ce21b0c321117d0d7e0c182830705000600086da85d3126c585420b84160932041c0830f7d0a2e2508abe8107020c3fa88810cae192c413888505160a52041c425084e0d740418870842b060413f82e90ab201345368adc810721dc1f481f704da10940418423042a21e41b0840b10e60fc44428bab07ce0d7c42d436186c221cc205c65511010d8613683f1110a2eac1b043e987d2129443743e987d20fce44283f18c9622021f4c2f311021954307887310ee0f9e13682150aea21e45d5885a876b111c1ca43898e6a0f9a1b0c85b094221ba1afc3db12460e94030435d934221ba0a7c2e5029d0c16190859b02b10a6656885ea852b21e443b82158aba0852145c34d04da0b9413f85550b8a08e444086bd0caa1cd41f3887284db21f4329888084cf0c8c548423985b6265a117c05f12450856212842913f108360208b0b090a045406f820c834b0b6449f415984ee06dc11c414b85e2085206dc0e10575022e54a89cc80e70a2c039808b01b6195c41340db8cae28dc32b824b0bc6036c17881e11776056441740db8cae185c19885e30296069406d8298834b185c15185190c0a110c414414b8cae18cc30b83310caa0a8c2f18007001e0f1441584550afe036c14c83f90a3208bc4108605061604d4227837715f212840408267041e0ed206dc4e10c6216cc417408b80e60a2c136863306f2185c19882a30bc6022c31884e1011a21dc14c8519045e16540a3830a811b144c1b0408b8caa036c43c85c50c2e0cc41f8808d01160fcc1f4863306f2052c52d8377069a0b6450d87db04f6053e19082a88297178c1f483f3011a052c2da88768297078417881590b79051e13585e081b70a8c30b83310bc60de406d8299045e0c2c19f85190c0a0fe4125800f0b2e168c0a3844f02960de43f18b6f11561ff419085c50529052e1bc82f103c20b4420c8a3f08f2183c2a887e316de2284431878506422b4a0a3c5e306f2036c14c85a3045e0cc441081350546185c18585190c0a0fe41258633000e003c26f8443029e01ec04a8147029602041bb82f103c223bc252812c829f110c1e285970bc606945c3843f00ba028c2bf84a1029e0f7a0d2c443078a092c1bc85e3000e0c141d8845b029e114c2bf83e1168e01740ca40db849618cc198861705460fb427086550c62165c2d98417081e102c1828605035606940d6830b062204d41e780db08c6182c30384a50dc1036e19f837901b60f0c3f18b6f11562284431832b0642154c569847d09361e1206dc00d000e003c2bf89e701b605740ca892717710c16007830506ba2be451f844e86bb18cc1bc8b6f1156218c2a98a7d067e269c5e043058c660de417882f90c12182c1828443078a0f6c195c8ab14562282182c2a3000e003c06d844f02ba056c39e8195079e243404d848307c6) (q (ReplayFast.packedGroup 6 0x4b412588f6807f016c3e2882d05ca0bcc33c860f110a00fc1e1405b80b620d402d82f30cf204ac584882e8257016c33c82f30c1e194c09581658aea20ba095c3c308aa2214415405b85e604ac358805b0cbe15bc457405b8256016c0b282f30dc21ac20b2c12b0ca6016c33c816505e61ac45e985750f8d016e33c82f30256059402d8b090ca605ec05d83470d76225a18cc0d309be11942228a9d0a8105ee179812b0cf2059402d8b090ca622b433c817b02ca0bcc58486b10ad2225c27682e504fe0c6443187a9090e158a0bdc33102f50c661798b09062a0c8c3d4817b85e60a745cd86170d6215a4584865301a6137c548896708ca253c2118bf7088a103c42383b105921634004405b8ca60bcc35882e502f615d402d80bb068e0c5c18c86bb92aa1cec46b8a9f11590c6644c8b6f1135016e17986b102f615d41728653112e13b402d82d3115622b43d4827f14fe05f434c838285a70c8c3d4405b853a2e6c30b80d30662259c02d8ba306ce023a0bdc2e50ca60bcc358858105a605ec05d834712aa1cec46b8319153e0c6c3f386bb0f5a15060698c0282f713b417286170a821064034848702f622cc53687aa8ac710c40be8a2c82f72eac3b0884d10f605ec3d644198c2e0cc420c4541862a0c8c20c85258f561eb45d5879c8833137c54885250c610b4e172865305e6226444d890d10be09fc5b785c50176289430b872511ae2cec1c1833f02fa2e8c19887a482cb0bcc07b84430832059440a80cd180e2baa0c9c5630cbd04ae33c82f314ca2c24445403f8ad20bcc33c80f70a8222145a5803f168204ac16982d106ba0cfc0c981630c0603441ba847f0252139c31d80230e76235c4404a6594ca2234179860f111615d40348b7d181b2eac4434b6f84fe292a532c2f30c1e221453283c2910b0bcc07b8884825b0cd414e86170496259c2e78b9b1746023c0c58b6f02591f663ef87d917561f9a605c0c1056124de2678936898313042274c0985ca0c840db891d17d92d2e07b888516960e4a2a7c33f0a9e30162e0863c97ff20645ff846497e7267c1864be9826a2fca43bc0f7110a21dc0948c0507852bae07b844317d22bac1674c078c2e0a7407b844306ba2e6c54681ab180115c61d0857107b5019607b8065110a21dc0948c0580aa17ca5fbc29d0252049c5fb809b011d21de07b8129024e026c43b4c0389be0cd449e863082cb03dc0b2417b890e05ea1eac57105c105963388443078611fc232846709660f5427c81650249300630b860497ff0fcc3d14beb853a2faa5f4c6030be626ba578cb370e8522060b9833f1102098c1b3837d062a253403a824c90e70c845f4406581ee0f0c4d788730906180c044807f030a267c09282d515e20192574c55315d1064e0b1819306e92cbe19187a486570cac4564abb83ca084a47bc0d111ed11be5ef846e91ef032c394412380a603445ef812308df0614047417b89da0ee447b84ed077211bc0be84ed0df21bc446b86ff06fa2f94597817b07fe0d3c33e85c915751d5e1ca875697bf01640c5812295bf061456f467997be19e4252889297fb1a6413646798cf2126c5fe84ab094a223442e8bab16f92ff6252888697470a7418582cd04c309845d14bfb845216525f9c18502a52fae5f98bea97f31eac1dc879c82b30c840ac4bf786ce0b4c130830a9413002c09b8a09011d2fd62d485710a592fce16a81a706152e965d28bed17e30c8c3c84bef89a6055a5f6c32104ee0dea5f5c2d5061609840f94be984ee0e0a5d2c37b06fa09dc0be879082f705ec5d24121823a04825f3c32f150d2f961a8817497c724544aa884088a3133c26d8451103218141fd8009002600441cb4be1913a298c40d4bb581a62ed25b7c3690c2e023c027809516de2a322a6c07f00c9097e2a5854d0a2a097a135c2ef03d22f542b5826a8cf312944488653094a2f54255867894db05f413f8a6c97bf12944444bd78ca619e6445855d0cf12f4654f888e9773032c0688720976b032c0688740973b0c6c5c7c69914c52dbe09b815294d709dc5354b6d875600c253ec1ef06ce0b52090c121031621da437c2a1089603ec43780be9033184c40c49b78a2e29f22a0c0fb0a8226da5a4c137017d2d1e07b8495165620541c94b0f8012004c5874b358c32186c0094b318b2e16d454b85ec8efb0fec3be497b875a25ea590c61b09ea192258ac3ad038e14c2397c1c30e5d2c3e008871e86930d2413a837a85d30be41744adf8316023a56cc4d113c92b462d388c6952b09fc2ac86730d3a07fc5da8a248e9f170451245d98bb21d3a548c4df161d29f60f6854a90f32e6c1b98878832702040c94a7190ae2792536cadd14bf1c141c14a5b910e121c42e4a2b97360dcc16682cf03de03cc047405b80b6062c0964a2584fe18d22b3c56b0afe0f0a135c54b0a9a180416882cd01de09ac2b3441981ee10645934a2393ca25022a0c541110910662218b2b102a15042f98418921b0c54415832306420c5c3d287df0176034c26f87270c2e0a745cd81888f2b110c486474f8a9e1d3c2a4448f899a123a18fc31f06460c5c3ca480f90520c5c4074a0b95b6119a502c61910ad27f61f9841693f3186c4f2852e82c3055c0ad8161012e06524f9c331061923f6221849117bd17ce15085f2891f135424788fd001200441c988ec93e3) (ReplayFast.packedGroup 6 0x236c48a81a5132e255431c81cf11321cdc44b41698ca60d343d287ad09da09fc0cb87ab02d21de43d084650e1a033437b47a182d21de430b83f30ea6145440c85a70b2a0a942e086f7055a20343ce4169865e185c3018445088e03243a982290c6216e43d040c9861605a4188403593160f0443b401d8c2e0d34083813f010e2a4426f8331088a18c42cb840f0ada1b2413b81b717da0c8460487310d961b3401a81d111b624543568acd12aa08ec0558841003a0322364c6c914f21f8a2b6ca910c2e0cc426f8631081e021c22288f70b4e0fea20cc287004e1b8401f87ed067e10642b6879302fa0c8c48487ff0ca6200413f87fd10ee157428783c1126225941d081b10c56243623580c112c124260be832312121b2c48a87f909da29fc3a44909870609fc3a4c653100115b630b8749010e2a4426f88f70662180c22286310ca615b42c688f9881e16f23f6c7490fda1f4447c879308f2034c043854111ee24f422285b915a123e6385826691ef021c2a0806311ee11141ca85b90b4e00223f6cbed0e171b2c48a88e6850f00fc4bf828689fb13f44b54287804e1b844ad8443007e1c2c1a682870b3a1b2c5f682670fda194c05d8a9f0f5916761a6859c850f0d34221853503ae0a1c4cb86bf11b61af434186cb0e6a2fb431d8a8f09ce268423f83b7078614f42a88b270232194c17088ac8fdb256c22187910f561de43f680cd01aa1bda3f6c4430ef22c942338bff07e60a9437b8029005e25da3bcc517111d1c2e4ad84430f260c8c3fe897b0e1602ec20c87ed0d961b1448a83010c7218ec09785c109ce268423f8a070ef21c3c28988f90ffe2c242ae81190a922c940cf862b0a5923e629a8a4107862a64471c57512c91c2e30b844312f6238c5e68b25019a1c2c4e6870e91c7185c2888857178e223e1518c009103236c48a84fd05711fb620c831b0fd921de2ae850f1012205652885a314a914ee2e2853a8fb325e4560873a8ea3073c50185488e9f020c15c4027804e20a239bc5c10d03157448444ff94920c6a013c0270f8110de56689710349009e370802710ee224421b84e709da221c16f834d0fb21b4434e86cb11b62b344cb81a501be22340e7888b0d02194c2ae850f10ba223c3a78548886f0b7c1a684ff0fb105a60b4813c83ab171413f84ed09e20e0414c86cb086210dc47081d48bc309fc2e28a6f0701009e01387a28a6f157428785b5150e1f94296852b081a1782013c02711210e265e788f90c75010615288e2804f21dc1a686e1004e02ec020873b0c76298c31c84e7110e2df416f8ab5111a170416f834d153e1b2c44588db102a1d42020c8d70ca62f42013c877007e009c276888716fa019416f834d050e14dc446402796f621dc16f834d0dc200fc2f1827f11022234486888b06620d3439b850f0aba009c02085490a8e073c39887dd11ee0e22020c5c10082053c3a088f70fb924361a682df1102223403285379116143c2ae87e50a6e21741c487dd036e2fb454a86d08ea325ac5e780df039e120c23f83c30bfe264a1d2c65311590e26125888507250a1e13f82df069a265c2e285550d7a0e22013c55d0a1e03441d2805512820a1c297862b170e028c013473787821d420cbc34d0b8a18f439b8683032d23de30b833101960a9409b8acf062208a4111816302a6055c03c84d30021234e152813717160042440c881132d221630b8331150e134c2708075038e25dc00448818b8a1af439a863c90ef00fc3fb481591b62052423c60313ea0ae240ac8d30d01204e3408939079e180c5f947e5877e157c2878a4f10122fd2032c0cb00c91f660be838104fe2dea370c4a50f8200fc41486e111211d462ae85368dc31fdc5ea84ab09360d34443885d0ea21aee5eb888c80cb0a9407880648cf30a94032416382c60dda2f0c1c7075d160609d8bee8a6f143c210854b000e067c5094419869a0d1c3f6406588962d2201fc03f0cf201941778375961622c2032c03f0cf20bcc0328b091161019601f837505e61ac43e780650d7600fc41b87b1064622a445b837505e61ac42a8867905ca21543b4886b0786221444f804b07b322ec139c6531179012e1dc848702fa09fc21883830d9e1b4436986df0d3a1bcc02586350bda09cc56e84c90b0a107a032c03f116e0dd417986b10cf2034c032889f0bc210642bd83d91521106601f867905e60dd40698065113e22a445e886b01a622dc17986b1010e194c29b86030b02037c16782d108322c0409345e186ea00fc17986b10bc221ac35dc57511611786179837501a619e409480df007e22a445e85378772121c5488653073222ec23989e116710dd601f8892825b14dc2f5403f8cf200fc5d9812c86bb2c2c450412d807e0bbc33c8b0b06ba1ac457c812d06e9158e2b3860e86eb15f4195435d8cf200fc177817b9616222a096c2ef01ee21dc221892d019a2d1a095c3a10af20f7a043c0d313a1021601d803d010a021c5cf835d06e9016e3ec87e4807f016c453805b05e619e4307803f0aea228201fc05b105a19e4179803f112a04ac58488a0825721843e282e505e62e0413f860f0aa2194c45185810b8a0ee40958b6f10260a74444812d0fc206dc0a7833f059a073c33089db0a7d04b630b832f0b6a2a1c2e784cf09b617844f682290a221652095c3230f4e0c5c19088130fc2))) (q (ReplayFast.packedGroup 6 0x12c32988ba80971f3c25281df100a20dc16c876b025a1fac0f187b1116216d4025886b0aea0e844b282e103eb035448b404b84fe05f41c186cf0d4a1b2c46d86d110aa1da41e3855903ea06c452a88b70786075c02582bb125e227a0fac105116e15742878a9483c71fac06984df066a24f4544412d8f9e09fc252880505b206dc458812d0f6205f44b6838301821b3c36886a5020a22dc2ae850f152a21ac03e8b88825b12940698a9112b606bc44f839909be1f3c13f85e3100a0e844f2886b078229e42188559090e21dc19888b7103a0d0409641df906e0c8c19083170f621fac2b6881c830b00e4449412d85b20dec36586cf0da2236c36f869d056e04b41e540958ad6145c04a410583ae198202fc00700bd00e60828039003a129417c835c82f706ec0f18216820b00e4444405f8aee0be40fa4039803a05ec17c8af902f600e402f801d05f2021c415822f020a115202fc03902f6007401f81851056129417c822f0ca6158c02f8454835f1114408418582f6007424a82f9050d00e60bd801d00720be432f81058afa1ac2043c21b164d01ee29287a4807305ec00e803f094a0be411786530ac60a1c02f80a5069a0b6418c803900f6099c365891512aa0d3416c82670d96245432988991482226a03dc653045e14941c4403985f2129406980871522137c01c844712c6041403f81851652055c0aa805300f500e617c84a501a6021c26f8947024e17fc30184470072014c0b9846f0d621d5c1be81df042206bc365821f04561b1417f80ba8713129417c8b0b112d0c66252832306420c5c02d80bb0ada149459740a58ffe20043fc8bab0fe5017e17c84a500be15fc4e583e1073a0292143c563088628fc4d08671161605bc27c83ed099e2b220bdc17b1121086e2be865e82f7086c0bd801c843712ac42e849b110e2f545bd8bab0d7502962208081014a2d6c10d417b85f205ea138c6170902120c30183cf133e27ca110c5770b6a070c44283b30a6507e628885a30a59069613d89b90e0a0dfa0c1c3310b0104c617c8b0a812b078c2a54027850a2f1200ec01d114e009c00e882d0f8a00fc3fd82df069a1b8404a88a30ca6061c09887e1114216d42ae850f10ee15044b287a707820c8c221806506f504c61a68731029e073c2e086811141025616f834d15662e02033c2df069a2aca013c889003b00740138834806b2c9423383a107862684240816f1621009e0988067003a00fc3f780270dc200d41a98807012a185c3bc882f12f6143c3838125854a181204ac01d007e1fbc370802700ce04c401a8353100e025400e86e1004e019c098882b105e119c41883a110462eac5b5403593fe021c41587b90fde060c32981250182033406a87070ef20c7c4aa873b0d720ac441781b10069060e41588310fb22daa098c027088a007403387b9007e1fbc370818308b2116c0d28131105d06964158831078a075c4178b6b0bc6155429d84550e3615d44918b031661060e0c1882e832f13b42438b2c830720ac5b585e300fa0f0443b845480fb17fc1d0857500fa2592098c55d1282168c49d4125905e27fc3dc87ef16d6178c55988310aba21dc1e083a105c201f6315846a80cf009c00e803f0fde1b84221807d06a6201c0338095819a0354098870680cf110c5928467099e136c51a8067105e110c4bd83a1012a1c1a03ec01d0f7200fc370802712fe256c22187ef00fa030406680d50e0e060c18f88810d5e0ac441781b1036e144c3ea85b50249060e2218131911e144c417407d803a1ee401f86e1004e25fc22187ef164a119c26784db146a184c03e882f12f60e8428888570b46025415381a3024b295429688310ade2acc419409581e22f2c503407d964a133c26d8a350c26110c033882f12f6215c152870680cf1464447402589ce241200ec025003a1f32012c03f12fe0092032c8810d95009600e803f10060d3401f801d004a200c01386e100ca1b2c0cb84430b39019613387ae804b007401f80950049018e031832d0c0617ec2228447072a0c2c4138229001100960328027003a1b8401f8803004a065c3654025827e2fb43b2887f113a009427680bb10862f841c4827104da0dec5f2873b03a207e40c186b902861b1c15885fd00fa2b3417f830101561a5c355813107ca0882012c02500c60cb4069876700ce119423384dd09a22cdc46981a480cf1d9c031832d01a6180c2fd8445088e0e544138075001208a4185831100ce232c2d288ae80cb007401f8065012b0d344014065804e034c59284d10dc2110c2338991027e007401f8803012a019405d88430b3a1b2c54f837d02e6105c45788b9031e15bc1ea83ad0a2214b457080f1140e04942a684f880cb034c22184671322019403181a5872205a64bd88ae812b05a4012cbed0fd1007601f89ff007e00743da80270dc206943e187b5069a00943c785e504cd00963da834d01a62a4426f828701761edc531873b11ae050c363826d159a0c040b980df025e04940ab8155004a025403dc335082201ea143c087088a17ec26f8a91066218c420786d714f21f1a0d2c34d0886256c3c7826702d31674365401d807e25fc14380270dc200fc20c834d003a02ec0b481970d96099c54f85d682d302ec1a681970d962fb454f83190ca61f9a00ec34d003a065c3658bed174a099c0b44197869a) (q (ReplayFast.packedGroup 6 0xb9443943d585ca2fb21e5c2ef10f103e615080f883bf0cd40ef43b3853a259a1c4c4a31019099e196826686eb185c4f9435d8ab623921a5c57512450c6e2b089728633144c20a403b80762d0a182c29d14f90b861e38526842716bc5a2418f8b52063a02cc0590425084633d86ef0b8a08442f485eb080210e2157c5970bd10aa61bc88428537129c11542938b461b5a13ec7890ee6019c3c3425b839e096c29f41dd94aa29342a4419b85fe066c0ee417f8aba143c5548a54821b05fc13e80470d9e1a343528a73021909c6111829a84cf234c30f801084a705fc02489d28267129c48f40f981f204cc05f422d85ca1f32110c4a91611086e2548655161222d2108c3b915d107e6044823083ab236c48a8751179d058609b816116ba02fc03c85fb089a234a070c0e10cc9062624c857a82b3112c07d847e827b138409e414b8d1a24020a0c5770b6a283a097c1c3025d012e0258828827b16cc318412f8aee16d457140e38aee07e2048c777051a2e9c5ac404b80962242035c56f0b5a14b42fc818905261a12025cb7d111200e43bf818116ae012c03580bb068e09b43658915150a18e444685c101c60cdc048888b120e1f02071c889068e1dfc0c08b5704da1b2c48a8955110e2a1436786a5062a04fc19a87dd16e20d2a035c31503022d5c197833100d61f745b887a3067e0d344a18bd9018a1fdc36781b7053a1a3444587c105e20b3c58580df090a0442025c88900721dfc0c08b5700961e8c062832301c602ec1a3831b09fe2e7444586cb0d9a1b4c44688870aba1b1448a88cd0de6143c18086390c760ac409785c109ce06c43068a5510ba284c3e985b3091a26e400484c50985038e3d181910bc622243bf818105fa185c035833f069a1fdc14e830d025e038c11a8a1b0b9e05043e082f1059e040407d80fd147e1d0448c813d0b76014403780a707da10fa0a0c323018a08f4366869b0282131421240e38c2e0a74186812f06160c8c062818116ae1f744a18a6b0d9a1f0434d82f1111605045dd89a7098a29e4118406b8f460c8c062818116ae099c36586cd122a2334158806b01c61f044458a41120e2232071c86d0eaa038c44681590bc101ae5ab87a304ce1b2c48a8323018a06043ee8b7114d61f0403587f713ae073c154406b8f46099c36589150631012e035804b067e0d341a387f7042e02ea025c06b027e222401c877f03022d5c02580bb101e09b4365891512aa2a1431c8887111a170404887c101ca291c3fb4091911206045ab826d0d962454542888d12aa221c36786a511b6038c1998091086e2172071c1b114e90246444818116ae09b43658915150a1b3c35285e306b9012e09f888900721dfc0c0886d107a1d545ab804b15461b4c379809116a2221c2768a77007d024604880390efe2d5c035861703be086c071814b0fee084442e409180721dfc5ab888900962a8c36786a50d962454035861703be1f0404882b3053a173c4b3891900e2075419985e30459012e44480390efe2d5c02587f704422d44443823781d21d3a110c039111201ac30b804b01221fdc0ef877f16ae038c10dc26f0c2e08d444584250b6a070c26987bb049d038e44481810702038c36580df11b624540a5885d0afe10dc24c888d0b8a18f4273888b08fe17fc397414b878e088444540918fee1dfc0c087c104fe1cb4071888d01d2221c29b888a809701ac30b81df11120a7410b85cf12ce246403880910f820bc4147804b0c62169c3cd813b04360c4404d8243043a052c10985670afe181c44682c910ba09c4606409180d60acc2f1888900721dfc5ab827f0ae61b2c48a8091091a08b6520825283ab185c11a81b112ee2624212409184fe22242b986cf0d1a185c14e89670b9e2464048813f030221b441e8755007e13b444382af022214a406f885d0932204c44681598aaa075201fc6d30de61b2c48a83ff007e140a035c88900721dfc0c08b570fba2dc419089430da61bcc170833f069a0d1c1a8834f0fee02ec14e861712ce0c34185813b00d61f0403982f117760b3c11881010b1a28fc211885d098a23ca035c21f16ae0c8444489430d9a1ab409f818110da1d540db8a6b02b20c1411b80c70b2e01ac211809109c22464116879a85c300e43bf8b570fba0c8444489430d9e1a94365891516e204fc0c082e10176292c4aa8639110e17041a5c3750fee0d2c0fb80e486eb22245ab832112861b2c48a8955110e223436786a50bc60acc52387c1036e0d76199825285c300e43bf8b570fba0c8444489430d9e1a94365891511b62dc40c082e10fee27144eb8887039e0d2c154c88b055229042e0890f11190d2e3fb877f0f8206dc199872d10ba22343f2888a85c300e43bf8b570fba0c8444489430d96245415982e10f820c66178888b12aa290458588870d862232170cb570fba0c8444489430d9e1a94365891516e2178c0db8333029e1714129c88912aa11da115c57f0815086e2698bc8842f185c0ef824b053a28644f9813b0ef9052e2b581e9029508461788a3e83c7144429641df89c216e431841858e7618ea096c61704962a1c44284e109a6234c38f403f807e132c37d86690c7618e427885cb0bf9012e27084d30f361eec2d38252807f13ac31d4039807222f401f803911520614252804b05f20dd2075c34b01d613bc58d86ca8097) (ReplayFast.packedGroup 6 0x772089c891093e196445c82eb09f618cc089814f116a157428782c11611053e13f83790b8a299c0a786cb0fd20dec01bc0370fb5044e24588b90ab209fc02682eb0eca214443f8633067e0d441a7844d116a171421a8a6904220ccc0cc81b90cce00cc061897d0d12044a108c6a30d4a238438e821089c30d3411b406b838601aa1b3c177018a0fa41be81b106cd03ee22189910ce2268452b80fb096612f446e870d0722198c4e6422d962608b41e144d38886264414e83c3006a19c44d08a57015a12cc31088dd0e1a1814289839089870a742ae850f0a8e197c2f785d11282279431088f083a7074c43081d30912217a260c62113c912a61e08483054a0a8c1c94125812a2944387861f0249123e24f8443162e2682160c54b05821132241c4430c0a187c12f850b091d1136287855d089911de221898510ae27c2237c46f0f921564432446f8aa615543de4125888e04920eec27f0a1e157402685590666080c0d881cf03b90da627389a086cf1b3c10e868d14f50d8e319865e855b0ab4232403789b21d9c1b1824b065a0da41b382bf006e023c22380710e42116606b815c88ab1f1445182f1138110e61a782e700661d2a1b1c06306c50fc606780d70e510fa61738177018a24741be43d1922a236c27e414b82960452041c08313890d8e12582be863309fc51489bb0ae50bfe28386d507a10afe26c883b055b118c38680cf0721096e1a680e90dcd08b617d81928443124c2218bb083eb13b45de41d3891a122c44a417f8402074c0194147926207d455f412d8c2e0fa208cc61717cd02e61d680d508d50216017839080fb18cc1bc807d010a05fc098817f01720de4319807d007204b40a381190caa1f3208cc3790c6600e432c83790c6600e432a88b906f227fc3198039010a09fc08c8575074222d4401850f131625040d88221099a13542868aa707c616942c480230392067c2a4422186f22d3423587db018224744c1411984fe18cc1bc8039023213643ed88b510061574287834d1306142c36588db056e0ae40e780df0a9624141e041198c660de401c88b510061574287834d023211b41e0822c823308843b388e9113a0fc422188dd0182035408c8391181211fc3f484f3037e063452a422d94a2151c404821b8b1229520a3c63306f200e4179821a825b01f431983790072195403e80b902fe18cc1bc8039010a08b43e6812d1006019c099c659117104b63b385350c660de401c82f30266196435883c310d222e42a88b2b0b8a09fc44e89eb077202ec14e825b0fd204b426684d5166e051c553425b836e053c19f825b0599051e42b85a5088e2b8422b412d91d20a7412f82ad04fa176c0a38591025a0b3a156c8e9053a097c13e85ff055a16945fd42ad888a279423580d5072a0c64009427d88c61474302425f8bf6187c310825993ca118a0bfc07d0c660de401c8655115d04b62ff85fb00c61b9205cc3790c6601f401c865511210216254803880fb0de43bf807d0ede02143c580b9169e1dcc1a68785025a1e040bf87870ca6241c3c487710caa09ec1b087830e621b2c27681cf122a3014487417f825a1e043bf80b90ee60d3432a878308721dfc5d589790ef61cec1d088d702820d843b8412d8efe02e43b9834d0c66110c32a865316261e2409683c3120e1dc4032c06506c104b62d083a109b6133c3158363161d02e6319822b08162ecc17886550ef615f43c38783050e0bfc3c4408580fa1dbc3c5878508721dfc0428773093e1e0c2508493078209643c38907058e29643b840858942124c1e0849f0f0618cc1788653138e1e2412c87870ad607a4579825f01722e5438f407d86f207dc042878b00fa0bec3c28b090ca609f203ec2e50efe19543c187850ca61e2413f812d00fa136c26784df161e1db42d1851102fa0e0c36786d10d4a1a74471877b144a15642e085c502fe1e1a03ec785025a1dfc329878904fe19543c182e508de1e1c584845502fa1db415686cd057e23342ac877b13162f0c03e81b118150ab60968a9f16761dd419f829d0c2e0ab222acb09025a194c3c4827f05ca0e0c15f85590ef6262c1d081b112190afe368869d0d9e1a94287855d08aa17040bf85490c4a16cc2d182bf08b104b618b832106461dd43b8812d0ed911be172877f04fe15542e28b6f0eea0a7430b84550e4a235c59d8383067e05f43b682ad866229e409e82ac88ab18d422a85e888b323c458744558ef6165c1a540858c160212226c6db167d0ab634a8b0e810b1dfc3c2878b03ee124c25083c1010a0ab421cc6530f110ab624f878309261e0427684a10ef60f0413f8259055a1e1c2e0850f0aba151a042c63306f20cfc1a3834d0eea1dcc14e8617010a0b341678101062609843298b3e82c3058421bc4dd077b134413342ff97561e0212cc49309421e045d5877a8337236c3628915179e0bfc31c82590b0e066c1de86a10e3110962c981ad0a3502f605e84c0883300240098a8c84d709ac5d9419b83362f3a0c1c0c10305105616c859c82930fb40a44215891a0852208c2d913ad017e0e2805e88030b9420042df85ce0b7a0a4c07f02910836178820c852b124414a428789260a1a200c32114d50ffe1968a08829f09dc0a742df86462f62096c3350259085e198821680fb128403e410585be04121f2c3471739048e001812287c3))))) (q (q (q (ReplayFast.packedGroup 6 0x194c32a81d3014a226c452818109da00fc0db87e702321314485403f90f61d84426803f0fce046410a85e6807f0604175832107c224a41f48433007d029632a8617014a05cc0c08a5d09be0cc409e811914f21f844f6818318110296000827f0ab201340e982eb0c2e23640a58381036206dc07486cf0da21a34352869d022e0774062801f053a016c2da811908ae215c1f9401f814a1fea000c27f0ab2013417588410eb222540c0843106321c0c29488d90532007c06181b30b8a000207ec033004a01f407e80bb04de218a155cb1d14c50aa6319804a84df194c17380fd0caa074c456826f0f861f143db8277886213b4494426f912e2a7c365891514c6228207ec65301f9085619183e881fb222c32a81d310c622b430b80fd0f8e0b84173821509be18c42cb826f03022282137c04d04fe0e04367880b15a6228210ac04d04fe0b841738a5d07022364367868d022e0aac11640fd85ce0c54198822d0f8d00ce012807d020e18cc19f8347069a02ec17380fd006615dc10a82170caa110c0868b130786143c3bc8987044330041528392842b0de410882150caa1fec32983c10aee18cc052850f130e049210ac379042215dc30b810705e20a7404389a71776102c32982cf0caa2974110848502fe037c08082350642031408883130d1608c446680e303620ac2108c633042100ce03e8025068e02ec07e81070c660de401982170926043417d8655022b2c241e18b12821b110c2498617053a300428783c309a6135c23b403380fa00941a380bb069a00cc3da87f30ff201ec3fd84ed042a1d2203dc655004900ce19f80fd042e0b9c08380870caa194c52e81d3053a0f0419f8633089a2f4c0198867113622cc3d688a5009a13b41dc80c5022e2bf434440338c662f4c52e81d3069e0cfc13f846f00f6216441c885f0f3a0c8c06282df047a006408681b30d9e00cc346811080f709fc0e9804d0836045403d80c50a51045613f8a5d112a21143d388a30646031416f85c5086a00640d984388227031420040fd869a18cc07e8113042e195414382f10ff9044e43180fd069a0cfc083888b02260c8c32a81150ca605fa089c33f069a222c0838113022b021c3fe4113867e0d3407e82e7069e1954329811311362e0440082f1053a043c08a88b282271954329817f14ba074c08381130ffa088632986550c2e0bc414e810f059e0404186832f00b7016c3f0411384f60e0c00c86cf0d1a044a0bfc7a50f261e9c08785248227031416f8117022206d4024884910ea00cc44b40fd90c605fc173834d067e085c249865304360b4c10b84930c66194c10d811301f9086e22189910c2e137c3ca8331055a18c410d88dc81fb195407e822d074903f630b8493088619543da87b3053a08841978a1b18020c341e18545079e0b540ac80fd0d0e00ea116c27f14ba0e0c36787a90d1a228406281668227124c22189910c2e08d408984df06620ab431888dd0ca6086e447851911f1085e319837904231954025417f90c605ec3e3889709da08541d2417b8caa2282043c217010d044e50087c70f5209dc16f4087853a185c26f833106ea18c418581010b1a0a5c16a406b8c3e215a012c07d06f222bc4348113114e0604012806b01760d1c0bd808710062e64448849308860f4436582a906f9021e319837905e2021c448417b868e12340c08107113a2f84276873b0e72235c3798add11722e9c0bf406b914e0604083863306f201ac0bd880317320d34448849308862c4c1e1865f06ba25141be8199882a1b2a0bdc57708161b0c0cc406b90d2229c2468379113a01ac4018b9909c101ae453889d09da0f044348767020e0de4178875f053a0d8c45a8ba7022a2bdc3658aa310b601ac3ed4115877213b42468181067e0b3416781cf01be11d437c86f50de219d434186ff022a141c1e4853c804b044c457807d0f9a05ec10880bb068e21a402682eb114e12340c0863306f20c5c1be8af50d96037c48a804b0c76124c0124211820e18cc1bc82111122124c11642118c660de414e81990aba143c44884430c0a197c30f8621031e288a0ccc6331122124c269417b80fa0bac08988a7115e05ec05d8be1068e1cec46b817f862e2a8a0bdc6331122229c44e83c110d20134175848d030205ec45a855d0a1e152c0e7817f10060d3407482bc82ff0de4261417b913a13b4434804d05d612340c0876510a221fc1dc8557175617c417f85051172200c215842d086617042e485cd0ade0a740bd8af70d121a8c3658167022a010c55182ab02fd05ee1758181067e2bfc25689e9031e1be42fb86750d5209bc55641138ece22bc03e81070c660de4448849f022615dc205880317320d340cc84430cb2123c45c83c30a1e261c25480bb05520f4436589b506c2260c3d787e904de0afc0468ba902f6169458f4199915e044c448807d0c660f0444e81b9033222d20dcc577093e143c32c8b3d058e29442a3820704350666434848b07720de4448849f0aee102c5cc8803069a03a436082b88227224424f88af00fa041c1bc87cd0226200c32c88b900ce22d417d8b088227224424f8869115e01f432c88b9033202ec14e811303720f0c28784828373110c4c281b909aa2a9c59b88568373097c23b411390d20f04089889c833309fc1758347062e2dbc1bd88b5029f1b3c36886a50d3a) (q (ReplayFast.packedGroup 6 0x36400782a5015e02b4302847f0a360fe42c984f902e20c4a019c00100ca00941bc82a902260004032807b06f2009424c82a90ca6038403e82e7062a00cc05d8347115a2a8c3658915150a18ec27388ed077e22aa019c07d030200cc3e340e18002019401281190226222203dc065004a0c54000807d020e01ec1c380e1014a044c450889704b61ff2070c00100f6009411584a1014901ee032800101c201ec089c62d0c5e0d2a03dc07b00ca046432987c700fa060418a80330176007c44b4033865e0cc449380330fce044c3d64119804a228203dc2e700f901960128315000201f408380650afe0e1c45388910942102c401834d04b62a8c44e86cb08861052032c065004a0c54000807d020e0de4457857500f6229c45c889109420e8408c8a810b42110c233815105f60cec19e87af053a16b44ea88e30a4606c412085f901b20fa4057892a823300041d084a10aea01f4083889d003e096c05d8803053a04641e2850f128227dc0c78b3711e104661d0857107be10f42fa80610a462a8203dc06500fa0bac03d87ca81cb15a414a40e1804a02963198379009501ee5aa807c80cb18cc01283790bc6197a01fc7cd116a019c40140258caa0092019c27f05be1ea2012c00106f2224401288af007e00cc099403f8afe0ce419d81c309b224c42ff8bc280670de43198001112200944578767006622d414d8803069a0c5403e803f0f5e05dc5248644807f0e842bf84d9117e12740398bc3019e0e52012c65911720004457857511220de43e6802509b22f0c1a585ff126200fc1248338807f13645e18603074212740608767065a1fa4604833f007d009613f800107420c5403e8379067a1ebc012823d05be22d436881b10b8a155434e82af0a6500fe1d08575094e136424e8bc304be035c0a680cf0bfe0c4c54681a1126100ce1d084a713160c6c0dc81c5037a0cf41c98447057d00961d0898b0492250200fc34705550006012807d020e18cc0198001014a007c24984430caa0a1c17382f116260f0c2b38653007e143c483898700d22534032818115461b2c48a84150c7218ec3f988010fa21704273848d034a2ea423f84c5072602b4592406597021fec03287e080d31de4110403f80fa041c0128001014a007c32a84930c660a1c1788b130786194c1738443006600fc05d831711422a8c02dc6cb082a1ff201fc2e70436297445087fd007e1234034403f8886086c30b807b06460c843d6879d0f2200fc262862b0ea60fcc4dc85150b2a206402d86fe80f7110c0cc864480b7236c48a85c10e8a211a01fc44311ba04b4386840f0761007e05280010066009403e80e100f6007c05d865305ce074c1e0814b062e016c0a7803f04ee1fec4e288db0d7a1b2c39a8361150a1f8448388a2807f0c5c44a87f9007e060420881cf058d016e18b81d30aee0f04159875f081600fc0ee805b02821174097833514ba05fc13683e503b21b2a01fc89511322a8c34c8a84803f194c07282e703a6066c10b8577078218cc00f850f130e28c4092401f8336074c00f81dd046e03a43f0803f0386046407183f283370f041bc889b0ff207d43ef819b16f20b1c0e7873083eb05040e18119074e038c26786fc81cb0b9c0e9857707821d7c205865301ca016c190819b03ba07d445241dd86c21b2c36989150de607640c084ed12f22b7443241d994ce228a0cdc37910be225444d889916f2060421885530b8a0a62072c14108ba0462070c0a5000207dc019802500fa01ec0ee80bb045a03942f182e703a6053c18b8215027e22840c08aa30d961b3c46d86c5122a2f8c34687470602239c1aa863b008612c4208819b12d6076407040e585ce074c0fb814b062e085409f88a103022a8c072870a845b0b9c1e0865302960c5c4508aa30d9624545428a630c7222642e08bae83bb194c0ee421585ce1ff444b80e9046e00fc3d341dd85ce074c1e0832b03ba053c10a889b042f229411b8800829f053c3f9421583ba0b9c44b88a1030213b456e86ff122a19dc47341dd8c2e0bc414e81e9021e2ecc4e0845115e60cc43958630829f074c42f823710c100fe0bb80c505b90006019802500fa041c3198379000200fc0a787bd0f82124c22186550ca61f143e58181091a10c41738115021a03ec05d87b7078609b4494855d0a1e2c2436584e7122a11fc31c82c50d3d053e01f80010066009403e81070c660de405284930886195408a810d01f602ec1e180690ca60bac026814f114a0604246831704da2bd436580df122a2a9423f414f85d6053c54f411589260bec08a418396120f0a07ec50f0785029610b8024807f1f1c012865300fa0004019802500f622b44458863092600fc4ac80c10a52228201fca5d05d609fc1c086d30de600fc246831915ba0edc1b4403f85d61e9c191822c800300cc012807d01fa00fc05d8653000219543e187bd09161f140c080a48003195432982eb0296000442f8861171e2a7a0a5c89b114a0c5c155400185d60c5c54f800116de1b2c36786d1122a1a9434e895503ba228a09ec5fb0c26185412c403f807e1ef43e1848b0caa1f140c08653014b1f0c3e284ed0f7a0f0431987cb17a62b742ae850f0a8e029437f403f8782085c32a803f10be2184276813d0ca6219a09ec18105d609fc2f0857310ca1b2c2ae850f0a8e029648a8c04807f) (ReplayFast.packedGroup 6 0x124c221864d024a22e44fe8073124a215a092c5a1088611941568adb10e20f0a08cc6b306c10396359837c81c30c845f840b5831a14c204bc15b012e055a052c44909ea11fa028c051038200c2045c36b0599021e18681350616088c047869504260a2421d81491349020e0ef806480f7164413285dc80cb0fec0324079801e06ac30284bb089d019e0d5800f17410196008841880c3184430e881a806b1a540044033897e240a012c61f171500860ad815700f201c4578401f96ba01e41334001800201f40838633003e009424c8033088608ac010865516260efc03085a1006a136c26784df0c5611ec47740618002009403e8107003e126401980210ca6110c4c8838700ca01840338317064602ec45687a909be01cc15640678886019a030c17b0041016e3c9847905590086000801f0afe0094019844315f2126403e8107070e18cc1bc88af0742168401080610cbe229c02d8067869a066455140618742133426a850d154e0f8c23d858b041e24c202dca11128900ce1bc821111210096000801f0afe00cc0128af900b601841d0898b1282081c3158afb088e2f0a030c00100b6195400f807d020e0e1c032834d00ce228202dc01f006600040128af900fa041c1c386330042016c45388af074206e44c581c5037a083c1c985b1088e14345e140218042200a019c001003e15fc1e28025094200cc32a80610742194c09583db00ba0c3c5c3834a80c301941a68061000201f4083801f070e019e55b889680cb00843fe406182f600ce000802100fa041c00f83870066229c401805b869a2adc44e40338002009425083c5003e15fc45783a102560f6c1d084a10afe183c286820f12362f0a012c021000201f4083801f070e1fdc443834d01d2224432a888916a2020a010c001003e0bc457c829b0149007e000807d020e0de400f802500421f1c17d8a808043000400f807d020e00cc0308633004a2c4c1df80210ca60de402d82fb150222b43198bc104fe15cc3658a671155016e03288a4804b018400f84430002008432984a10066009403e8633011601ec3e287c90f960604173805b0aea168407d803509b6133c31586270a46021c36b405b8886000403e81070c66016c03380bb17fa2902045c0e5148901ee030801f088600042508033004201f4083863300f615d42d080fb006a136c26784df0c56189c29188ef010f17cc42b407b80fa00cc0008021003e194c030844309420094083863300b6228403380bb115a09fc2b986cb122a2a1445540678886264414e8c0100ce137c47e8423055a162c12585bc80cf0a7430b80670a36003c00381ad01b206bc0644067853a0fe42c980c9062202bc437405b867e0d1c05d8617053a3004212830a803f000403084a100fa041c1bc801f05f6290c000802100c201f4083801f0ca600cc1738067078a00dc5df80b4803f01840198021000201ec2b4805b0f8a1f0c00f8617053a1f1c1d0850f128223c42d98292803f01f417380bb0f6e007a02dc061000201ec2b480210942009402d80870742250431585b30b6a2f0c23584450182302436440878042194c456807d010e016c13f85730d9624544aa8896810f00cc450405b800201ec2b480610042009403e8107067e0d1c05d8617010e0e844c5805b1281021e03e800100660184010865300f6041c19f83470176021c0708a5d05ce22b41a7827f112e122442488750f520c8c06282df047a00640d986cf0d1a022a070c1870f4e0b7c0d8898b114101ee019800100420184329807d004a041c1e2803700f61f1c05ac8a1115a01f413f85730d9624544aa8a41113101ee03e8107067e0d1c05d8617053a0c340808bea80cf1f143e187b50912138201bc4a10aea00da032c8a300ce1fea030c033014900fe3868463073a277a019c65500430094000807d020e18cc1bc803309321d9c44884430042062417d803f10860c8c42d87db00c2092c5ee82c300f61c8201fc633000200cc010889106f2062403e810705f6039401f8065115d00fe3198001006600844488379031201f408382fb01ca229c0c084430f9a126401287af018a10043f488af0aea0e842d080350cbe275401f81b107d10086448807d000200cc0838379004222ba03dc0cf0cf10196221849917ba23f42d080fb006a197c26880cf0726144c009859f11c500fe000807d020e0cfc1a380bb053a283427289f70b5617e4291830d17d602d406c4021888612642ba8a810742168437582fb08ce142c286815907c6008406c4033800201f4083863306f200cc052803f115d01861258a1500c627f4156403f894215d41d08037078a0f5c4c5894105f6197c2f785ad0bea15945ed403787420f7c1ed809f00c2008c0108abe806701f4000810706f2196401b82fb150600ca01bc8910002129c1bc803f108600dc42d403f8f9a000403e81071122196445c827f094e0b9c01288af0aea0e8401f83c5131625040d8806505be0dec3d786cd0cde1272032c00113160e8403e8107067e0d1c05d829d0b1a016c12f87f10c42135426c88ee80b70a742c6830d061604040d08243060a08c201fc3df07b6027c030850d0e4500ce01f88b8804b000403e81070c660de4012806500f61264019857f070e102c314862d0c5e0aa41a58b2511ba110c58983a3077e22840c080e10176016c13640e18662))) (q (ReplayFast.packedGroup 6 0x14624484ed09f611b438486f90dc618cc41183c1032e10c45d58add098a20c40bc879708e203a408480510fde03fc5d987b90ab20f4c025839901f1014627687090912208c56e81790f2e2eac4188197098a10c423683c109f61cec37180df01d204243f78051067e18ea028c63300a22b9c3dc855900960f4c1cc846901ae033c38340ff89da122437c860308e2037c07487ef030a0cfc30582ce81f31cec37c846308d617fc22380d708e21c1c06f80e90fde07b42a78ae681cb18cc01c8777098a1c24416817911e6208c31985e30cbe18ac26d84cf146a0594417851112c90386067814c81b3000432b87d4818f079c2ec40c38682265a038c36b06b622f4000883480d717ac2f6858507b90186324864f09ed00163258004807b070c071403b81d20232013c45315c9005614e824b065a286415684dd0f7d00163e68891002a0de4083800505e2193c57c8027108600ec4e381d3114e22744348181007a043c3d788b5018a1d2c06f88af05e21d9c0e18577137e03945538061059e0cfc1b9828f06cd018630082a1130e0fd201ec767020e22bc2bb803d019e04ba028c2f10ad607a44e086010a9500f61788af9038615dc4df88bf161604bc072821911be0a8407c801100c208cc0f2860509a2023c234828f00e2147c128403b91220014178812c804f224400282f10c9a2be4327801506f2041c17e861d053a0dac5dd8951059a27044d381cf004e074c070810103222974429830d045208fc12285dd0e66139c0b782cb09ee0fb4478843f0a36029c10686890d1a2384380803b11722b74434403b88aa225445288610aa626aa013c2f106d6269c14e89c112a2193c24984431616266c01d851b143223ea002c379000a009c05d88430c9e200c1a088a700d62272013c0051122005430e8027018612841e0864d1006014401e88ae80a32244250849f00a2257a061c0270c3a001444880150c66193406c864f115e070c2bb8abf078225bc01e8051100500f62bb81c301ca0c6c287854b13ca23c401e83ad109d01460e98a5d06f21f6c02880c5018e030c3cc873f0f3e1e943d68bf90f3a1eac07480eb083a052c0ed40d991221934013861d000a005408380c10c9e22bc0e18577137e03fc07288ef130e23c415280d881ff29740e185770a1e0f1407f8051100503fe1d0812b0a660f6c02e8b8680a3227443488b501d21d2a013c61d112200541bc810704960cb407f849f01fa05343908003038201d4013813700a20024114824d051e21f441f808e80a30cb40e08075004e000c1d484dd00a21f5c0ae873d011d053619682a502c1052e1418252826f134459940ff912203fc00a4133865a01d401882570452093207ec0d701f903fe457824b0c3a070c2bb89bf117e039407e80ff0c06111403240ff88ce2b6423240fd819e1c82002c8910c6600541bc8493000a02ec421896f030222bc0e18577137e039403088c7014a037c046880281cb16940f14005820e224400a80fd115e15fc002864f0926193422181c3137e2f0c4988abf09ca23ec3008adb014a12e405680e506de03fa07ec10711220054457857701f90496379810281fb001430e864f0886124c0e189bf01fa2b6c09283bb078503f630e844309262644592846709ca0eb427a884f11e203f44d040e58c3a0394590412593222b6c1e1831b0a1e00b430282a50721001622184931322092c15684dd077a00145ee83910726282a002c493024a110c249899104960ab426e83bd09a20cb4304812f000a0e4c1e181c1001201d4105412f838622fc1cb89e6824b2c9c58585670009039630283130a86088c2ee40e18c3a0a741b58951065a254a046c34101c9005632587cd002a193c52e864d0c962524046863305e2043c57c813701c204943d787e903a609ec1c186cf0da61a3436f86f312de04cc0978a8b0992227445a88690b32230c1dc80430dd22ce436c839a826f0bc4325812d89262c2c45741258c9a192c45c408d811a192c3e6408d8c96005404685e312ba13ec0c087af11221fa4401832504f6250c36786d30d1a1bcc06282df115e263c0d88577113a124c221810310d216841d088fb0a66046620985be8207123438a408d8c9a22e2030c5f913f1005632587e90f9a018408188af0b2e0bc42bb808d0c9a193c4488af9117e00542fc861b0c3227942954015928a04fc1bc812d002a250c2cc859b10fe214443486d30de6046200ac763002a111c06782a101f20dc442b808f0462049426e84d11535040e030889105e2193457c895d128a22e408183c1026615ac5c9410392861b4434e827b09262ecc0814133917209ec4a186d10d3a040e4348103116904be1c7838d10722ce4425412d8eba0fc43948447054203e442b8371011e08c409284dd09a227b2092c44708d2279409c88530672025a08cc181091a2b744dc84af0cd21bec26541038862154c2f640618c960182035c18113b1018640187e912be1f3403088af112225140c0810700d6276444e406b8aee251409f84930886193445c81190822037c0e7848108fe1904321864700d6243c1e185a1074227f4233851110ae033c49881a3054d01864488107067e0d0405d8061115e01ae2bb88bf024a01ac03982a3011a144c45c88f1031d01ae3908447019e0a9409b891100d60c4c0fc8102824b15dc45f8767027e) (q (ReplayFast.packedGroup 6 0x1de408b4095812a045a101c877022d017e29a805e83f3202408b41f59456045a0f9c31b022d07be4db811683db08bc08b41e98a6a09820a2c145022d079e509811683cb14d44de41e39462045a0eeca1f022d076e528811683b3250408b41d39612045a0e6c421022d06e652a8116836b25a408b41b39302045a0d7c98b022d06b649c8116835707bc08b41a183da045a0cec3bf022d066e2ea81168333145c08b41978aba045a0c9c569022d06462af8116831f14d40f941898a6a17720c3c549022d06162a5811682ff151c08b417b8a2a045a0bbc50f022d059e29a83c4801b14d41e1400b8ab6045a001c7670cae0034001800b0e0e000400680030016059c37641718c961bb20b3c64b0ecd059606a882082c3154449a846e822f045c45a414d94be26e20a5c33511fd020e19a80830b4e23fa087c27f021d051e13f8b22827b09fc59189a302cd045e32b88310002192c45b41118742128c0a340b5888a116c05a410f82fa0c8c1c1405985de0a7c0f080590795042617780ef05422f7c1e5410380ea116207fc657029503ee17c8b0c81e315d414540e3831a2aaa05ac5ff088e02d41ca40ad8a1e26a2039c44b01e21202034c13b02b6008403a884e80a30fec009800900220e441ca8462809313ec319804b0942208c5b5814d10562eac41883c10eee178c3a686070cbe20bc2878a510b46009c4a08819075a117423086630eb6043c40340438502080a00ec6550c9600742ae85770aea0124034401d96d6178c3258837003a010c3dc8655105a00e4034877700920a3428780ad00a20f040d8881480870074325840b008601cc27d8a26803b00742ff8511126e2f0a00ec3a112ca24c42d1801d126e11aa021c40b0fde192c5b585e30e9a08bc2878777144e195409e804301fe18ac4b2406980e62dac2f187b910ee02b41e040439612143c411848d16d610c41598ac5106e178c4c380e3076e0f0422180430c0a01a4403835302a21a2436e81030d7a0ae442384e70a022b74262810911ba0e641e640e38a1e0b1c528820701c501ce4118039106e20b45b5883107862eac589882a80a3208c01c8777009a20b45b58559106e012428780ad10560f04028854b0d5228f2024c82d106e208c5b5883107862eac07d882a80870acc31984fb00722c4c1e180ad0f722dac2f184930cbe159c3bb8ac5104612342218825103e1bfc384891502a21ae433a8073100e1e5c0bc80c50222010c08b80df009211fc1e78881067e0d5c15a89c902c20ac418a8309043e06720b0c1b5105e241c3ea415186a60f42081cb6b0926110c380873500e61e5c0bc80c5020501ce5b5874d09be0ab40398ba9100e170455840ad905a208c01c8777091a20dc5b584930886178c026816105660b8c0568b13100e0edc4ce86e30dbe19d4380816502e21e5c10d8151032505c6475817901822c1447941658072058415981f702290586249844316d6178c3f7882f0a1e157407d81610cbe18142f9870d075a18ac29540f785e603dc4a8416196d6178c09e415981f62c4a09ec65f0c4e04f20a8c10703ee0acc17d40ad86a613ec15981071626124c22183b7015905362498497009504be186823f062502ce0db80b28097012c41b412d91e22792087c7ef158a2ae2086c61f098104061d58247043903fe287898b1182261c0de83b481cb170c29c40b3809a233a057c51111c502b61e880918dba28a2015c001112500764178091015e00ac05680cd01a61c1c0df833d0caa192c00e8a38815b2dac41780910f7202bc18a80c103621ddc50e82b10d6e1ad43488673015a208c097879711d6289c41a40ad815e20bc0898834812304040158707015a033405880b305ae2d3c5ba82d1106e0824048840b093e20b2059c8350166070c41740b3815e00ac38380cf0166073419b8653106618bc5e180c1015e0c540d882b10d6e1bcc34886b9019e1e5c0668777016602b44118a39144e192c028812d105604343f740af96ce043c411882f0aea20bc05781a30a26043c4118965106a03fc2d1893e815f05343ea882f021e208c05782d7005603040d887070166033c3cb832705621ae45e188350caa03920a6c10f104620bc1d080af0056070c0df87070166033405882fb094215d401b8bc3029a0f140ac84b3029e238c2888a3509b620d20a7c5b70b4a00420a6c50f128218142db85a5096e0042072c0e5146d043e0878834825f00ac0d880d3019e1ddc3838a3b037e2a5a087c82f015e0b5c01580c10362043c17c82f1038606f43bb87ef0faa1c1c05680b3019e1e5c19382b10d6e1a44379812d144d043e41780af05ae00ac06087b901fe19544168a3902961ddc087812f09be039434787968297192c32a8038825b05e4246898f15ba20ac27389dc815f00ac057882f037a1c1c059857701622c2c230845f025a17e42908631106904b6302852b0c4a20d2080c1bd105d02be015874d105e040441a812d025e137c26784db0f2e0c7c51a83270faa2b8405780b1004904be53c8a870c621f540e485b3063a0c9c0d081a3146a201c4688796825b20d4080882f0caa20b451c864b003a1ddc146810f8362030432a802b05621ae40728a79150e18c40e485b30a42068c4788a3481cb137c0728796820320bc41a80ff8bf2184c30a89e5146a136c2d9813d0c0e14aa07cc49311b9) (ReplayFast.packedGroup 6 0x17fc1c4821681c7038c06c407b892a110c3388b89001901ae186830b00f625d4035864882e309a40c7403986be05c401c82750281066e45785770f99061e4588001105d002e4af864b00162242092c1bf01b1002e2a881d7039e04940bb818703ee0acc0c2823106f218fc325819b001618cc0fe81fb07ae182c17d8b7f0ab221a408982410182034c40b87ae84832e242138603088e11142098240846319445c1422f802600240088392824b192c45740e990d21284074880305da183c2ba88ae81d321a4250810701d204940b38037115d03a644e8063091203a443481070c1222bc2768037076e059c23a81770df223d40a187350576073c0c385c10c6d08b61bc80630ca22dac45e8bab171a21a20e1c1c301b108962b38b2684431234175818104fe053210dc58902fd08460238a93037108360bb819702fd081e2ac8177032e05fc0c285c1039e24cc512401586d60052101c32901b1045604183ed096604520e5c21b0395076e1a481db0d9507be11082cc83bf0db418541bd92c6054a0a3c38d028e0e6a094c127172e04a20bac1bd02e900fe250803e82d712fc035c16b00d5076e47088c483b3066c32441d58a260a8c30241ad853e27320bac51302e905ee0bd8a52834b155438b419d832e076206cc7e901b22dca0ccc3f903110656177822483270a1455d4051845e08c411580ad00a106463028649088a01aa0c5c02d047d027e223822c80630cb41d68075006204dc10680090b6e084435389a5013e09c2065c61d065a032c567821f06da0dbc0c583fe808f065c0bb81868087011c02141758af224c20b8c34502e9025e310813b012d051e36c814682b300045b2403980720d0a0a5c0390cf9051e01c86e8828300e433541258326183a08ac4431591044e0c8817712c9043e328817081cf0b9408740e185d6051a057c4fb032902b627d84e4812b13ec271409389f61102046c4fb087d020e27d84f880d713ec27b406989b202ba031c65d015d012624f80ae807b06740c2403b838602b2015c655005500e643f80390caa02ba01cc87f09f600ae32b864b0092000445e8069007a00e401580af0f1a2d4c04187b1018a00ec22188d500d622c4000802b0926235422186531176018c0cb8177131a0234376870d075a18ac0ec408d80021e34057886b091a060401582a1054a02c4402811501762c943978341098a06943f5403b80021e340c088b10d2605dc000889f00561e34046809502c2111c01d86048107012400088bd00d200f401c802b0f1a2d4c05784df01062c9446a8093116202563298063032e05dc1d683c102fe076c2c481d88127000401588bd09be2c9446a889f0ca61e340c0809302c2111c23484650942181c1e08095007629c4458403b80020a9415080bb0076201204ac3ed07f20ec40bb81da812722f426f8b2511aa22f4458808d8ca6018c0cb83c1012a07bc1014083800222f432988bb03022d4c06088d501ae033c376819900d6180c222845b01061fac5bb840112c21f3c0d889c3116101ae00086531176060410382470176201401d8341011a227c32280df092606b436786d310d61a34092406980720124015800100d100f601c80490056000401e8069862a0c8418b8323117a2dcc05d87b10c2e091426f81df049603842d38aaf0dda035c034403d809200041ec8049000200e4015803d10d6178c32f88d51162018e250811300c601ac31585b317861114028406b80c60e842ba84a106962a8447f84db099e23ba01ec0af009200e4000878d030200ac42a876916a6220c1e3848d001a22f432988bb0862154c01e827b1286053400c86cf0da21b4c36f869d0de617b42f58add0b3616642e384e7095e1ba44d086d9113e0e6c1dc8093083d00f600088bd0ca622ec2a980af08621e34246818110aa220c5b9803d029a0e0c36886d30d3a1bcc2f68add080a12bc035403d878e003405780010f1a0604015828304fe09d43e788b10d2616d401e814102960e644f287b1095a039c44f849302b1039e0628553086212341dc874b1672244c07386df0b862e144ca4049809220d2025c35303a9012602580af007220dc024801d105d086606b85fb166e13741d48468842f0e84251821682af0a3c142808e812f025c10c8156842b03bc4a8420d8452169412a418385e6126c0c18214836b0a7404541a9881a10241f1400b801605dc106410185d2017c2bb805313860f04056810102fd03260cc88f1019104b60bb819702fe07e40da8185039a18fc29781a90259091e0cc829f0c09091619888fe844b048c079808e815f25bc0008b6080c7168c057401580c600520b2c493164e159c33840c9801e089412580c88223104c0b240038006044205ac003016901a600180688487000c56f408580060212043c003010d005600180148043000c01042418006106202dc00300b5018e0018062847f000c331423d80062a3211bc003072108ce00183968463000c1fa422f80060fda116c003072908ae00183ea8443000c1b9421f800621f210dc003051108660018742842f000c48b408f8006023a10ac2f309362bb2109c177032e14ba108c3a90715083e250846682e3196c30381da82c31c840008170822f14d40b0407b8a6a01ea063c0c7022d02b60568116841b174c08b420b8a6a29820eac1d5022d08261358116840f)))) (q (q (ReplayFast.packedGroup 6 0xb64159803500420024002800100fa089c00f876510a21f340cd82f905d204c40e189ad0d62227452d88690052154c02f83b903b626cc07585ff0c02144c1198bb9005a14cc0a78139017e03b408f8157043900b61dc85530862007c1cc83af07ce278c48983fd0dc613a42e188d7029500a617c89ad03860ba40f98177018e079c014802d0202048a024c34105b20acc01a8021000201f4113801f04fe2cec36586cd0d9e1b4446d88cd0d4a1a743a380c3056e073c00581d1008e17042f48597037206740d88125010a0ac410280a910a2005a01ac0210033058445c4009800201f44b7400580421e2c000c021115e058445c800103760b9c1138005003e00241cc83a110d225bc026855901c212342188a2e8013058445c81bb05ce00041138005003e00d42628009003221a4110804900d2119c1308443018a01c444e4019801200d426282e70002089c0028161117209fc42881f70376041c00f803701e203d42ba820f076e25bc0d8889d02ce2b940c080e105be12240d7859702321b2c36686d30032160c37886ad0de627a411d842f0a11002601a82e70002089c0028161117209fc0fb81bb020e007c1bc80c108be01fc43480370aea25bc307818101c20bec20089610da206bc0d8869d0aaa059c2998597001217a405285c105862c8203fc4c502c222e400082e7044e001400f822112dd00d60b088b903760b9c0008227000a007c01a80c100fe118c5e18049027a21a203fc01f05ce00041138005006a03040dd80f9113a058445c844500e221a41a5800912de060420040718002122c038818112dd01c60dd84450bfe0b9c0008227000a007c05989b10012266201ac1bb01f222740b088b904fe10a42358869078212140248431009a081c07089bb15dd002612382490011009624389b8804300043258226803f0564325837910860c8c130801f01fe0c841258bb9062a00941268021026a023c000801d12ae05b2012c323082e0de4421832304c2007c07f8321046a00940388802804b0de4190832304c2210c12583ef07f2095c390807504520c5400f80ff004a04d40b280351772093404081cb046a0acc1bb807f012a257a03fc24b07de0fe412b87211772021a01ac32304c20c841bc8843003e03fc11a821f0039007e191826106420de4421824b062a224407e801f0e4201d410c8035082e08a404d808900fe04d41d9830902a6087c0b1409b86f20c8419182611086224412580fd062a007c3908035082e08a403a8165026e072c043c031115d00d6190832304c20de4421824b062a224407e801f0e4201d4081815b010e026c05180a1015e092c07e801f0e42086403a813704520c1c1818aa7006a052409940af8646098419083791086092c18a889101fa007c3908103010e028403a80af03f5021e125889101fa007c390807502b6040c0af808f010e2b5c08a4031838e00c2057c32304c20c841bc88430496224407e8315003e1c840e388ae810f22441bc80af0091007e152801e806b021c11a8034832b07640b58b0683270d0415b405385f215dc0e1805f00a6094c0c981948247048c12181bc837700044a5416d83fa077a02cc2ef03760a7c0f0805902da055a0c3c64b030d07be1fc8094835306d4128885280ab2b542358445013e02b402a81a8835f0e8401b8177035e044c09281c7048e092404f8393045e2f0c10780b1096e23c20f6c4d104c103fe15282a301fe180c0e0c2370e822ed4252846682d328cc3e640ff81fe224407f8603094a05a20b2c157038207ea03bc07716d905660008226822b07f449e846b0616021412e401f84b2007a077c0ef025103d622184911711025e04781eb03dd01ce4e78868803b0564252801d0cae05941e38159094a045400e806305ee058411388b9115e074c5d5800d113a110c4d0867100e626bc07a897b010612f4390880303aa0b6c04b416582b2129400e82f70cae21a449088ae803b089c0008835003a061a0acc159044d0456113800116ca089c000811501fe20d208ac6570f9a07b417b84a500c608b444e82e9147e059411280f50229089611289a08267035c0994227805622f204ec2270139038e2338abd088a111c05680e3048e096c115414b86be052a0f2c1e50c1d098e0bb81d3021e086c0dc426180561eba0bdc3f9089e05ea071c12501c5058632685e316d60004139401383ae2c62004c013001104064908577020226ca008c3b70dba2672004c0110012058212fc61b11e10976131825d03f5025e55a80ba803f025c00f418d831a14b206cc40f0826118a00ac01501b1072e0e580d88327064c06c40cb8196036212dcb1501b1007e00f80d8806300c406c40c981920362097c12f01b1055e0ab80d8807700ec06c41f383e6036211aca1701b102d605a80d88207040c06c4119846a04620a7c14f01b1021e04380d8826704cc06c4259886e0362010c02101b1009601280d884af099c06c424b8496036212ac7f501b106360c680d88293052406c409d813a0362129cb9101b1094611a8296849f08d44f7424d8e4e0362037c06f01b108a611480d8844f089c06c42498b4a036203ac07501b1072611a81c8848f16dc06c4245849e03620e0c1c101b106ee0dd80d8838f071c06c4231865a0362111c2350679085e5b4883300022dfa0fec22301b107ee12680d8837f) (q (ReplayFast.packedGroup 6 0x1fc01d807b00fa07e45d68055010a027c1db83d70782182c012898d00d202ec00c8029100500965d680b1016e0a9456b847f017612cc012805b003200a643487cd02a20242000c001005100d603a818502fe06ac2c78016805b00b401a4001800200d2045c1af0069003e0078034810f03d401a4083838e00d2040c1c3006900ee01d803480ff096c01a400b801600d203ec125006901ee0ce803480f305d401a4077822600d2023c047006901d60bb803480e306cc01a406f837200d2036c197006901ae109803480d3043401a406794e200d2013c027006900de01b803480c309f401a405f825600d202ec24900690166123803480ab0e9c01a4053875a00d2028c5330069013e2888034809b0e7c01a404b874200d2024c579006901162ba80348023078c025848d009a0042020c2f515f100fe04f803e807b2b5c0c588dc80730d9400dc01b08f900ce0ee8033007a09a400b4035915e195c0c340338b1616240ee403182fe1624087402d832e086c0ce402b87be0f6c02e8092805300ac41a401b890205bc00d4025827e02b2011c0d704c100860678260803f1374130401d8c66188a00dc6330105005e31985de802b1944113401385460322007c19704c5002e092818c80131884020400785b62882002c6510039000e0b08216800300140008577002d00060028001095615d40038009001609840be80350042200c3e6827f03760e840df80030a5606c44b680c100aa1fc423581a311e2104c0564001800e0de44ff800b04c200d40108009000a000424d880310d21f34218827f01ce15640dd86cb0d9e1b4422186a50d3a17ac4fd85c10b2e004c10840018782001c1bc89ff0012002c130817d006a0084000807d044e007c434889d0f9a121c13f80e70376053446b84c7005a04b2003c009001609840be803500420014000807d044e007c1798921030606ec25280fb0d62154400380b9075a03544bd84c5096a02b40718ac7022209ec01484570b82008c5948061067e0dfc36986f310d2009444e4007800a000403e82f30042002401a800b1242089c0c18379000e02ec0dd86b10aa212940e980fb002a0144007829f05a2037c434889d090e007c3b28869113a1f341dc82e504fe006c239400f80420024005800505e624840dd84a501f6005402881d303d2003a00ac0cd01dd003e000807d044e0014289819f001e17ec30c861b166a06ec25289e501b214c2007c19f03c20084002800900160bcc490826102fa06b400a82c9001e129409480c1016a10043e6400f85e62484164819f03c2144c00780dd1366181c0944015806a000403e800505e607840d0811703d6067c14f851300420de400582270012001c19d8921030609840b082cf01e6025c00a819104be170410581890052027404c8244805309ec014872511ae039c3e6401580f2019c0cc8648800f0bcc49081830c3a0a741b581b512a20854003823d0a2607540d386e5017a0c4a003c2f3002a00cc04081b51242060c1e080070062063c111820d049e0a42019c95101e608540da836b053a18740fa808f03d209a418980330e6500c600382f312a206d41b5829d0c3a24840c181610102013c037818f032e05dc0e986b104aa266c08e808d017a04bc053401585e608541b5829d0c3a24840c181610aee08241e589a700d608f41118252801700240028021000201f4113800b0c3a03fc01882f301ee0dac4a88215002a00e409880fb0796269c090811b023e08f40e2807700da01140d481ef02a9011630e813b017a28140324039800201f41138021000a00240058031002a0bcc10a80ff01160dac07b8039094a01140bb817b133602f40d440458c3a07a4189813b02d6019c0b88648807300d4000807d044e00840028009001600c400a827b05e6254407980ff0116073c490836b01ee18740e9811703d20c4c09d80610b822edc014c5eb086221a200ac61d0052129400a403180160014000807d044e05841bc81bb094a034c09880390196092c018809f038100e601c800100fa089c0028009001603fc0dd80d3008a0de4252813113fe187401a802110061f340db8555047204140eb8a21067e1a8c06f88e100f6232429e889d0b820ee4324886902d606fc4718b070481011625281310c3a065c0bb812d131a0f0400188e3048206541b681f1028900e601a8379000a000403e81bb094a04c44ff80d3001603fc113861d0042002435f88db0ce61b2c1b0833f10061f340db810502ee04b44c683c111c60654120402981fe187411880cb049605b411e8243038e01d40688be902a60574047813b009e01dc04a400b8042001400587cd0336005e17c86b10375002e01088510eca00d4014827b017604fc000807d044e07dc172803910060d041ea8c090d961b3c46d86a503260ae400581d10156005c0b4403985ca00843b28005000201f411382f3124221a40c18039113900a605d80050042000403e822700521d9440182f3124221a40c1889d008a1f341728038808b082402c8053177204243904039801200d4002801f04fe15640dd84a501a6074c022801b890e10c437c86f511ae19fc34e803915de0f9c4fd86d90806006a022c3b904fe121c00f89e9005a235c1c1817316be049a016c3b90ab209fc24384310dc61c4c3928aef07ce03944fd80450806051a014c13f0092) (ReplayFast.packedGroup 4 0x2400c878b051a003c0f2800b1121003e001801905da0bd440187cd03ae06dc13c855503fe14ec351400b808a058402584a1006e017c015807900ae0fb41f7801f007d0026448804502c2012c250800b006e0024015400b8006012c022816701f2021c00f81ed00460084007800b07250026040804900b20022007c5f90c02013c03240038002195c00188908013013402840038006001400040038002195c000800900061e2a004c06d02c201d417683d70c1e0054007817f021e00d41fc8589005a009c017823f00cd000e0008015000200240018011175a0004008859700da018c0b0807500321f340db8279002621a401980e8802715641c2401180da01d417a83d70062183a001c00900da058403a807700de01ec0178003039207e40cf81a307ae0f04023860b08862634034858f003a005c25b84bd080e0224561847e800701bc03d802f00da0004031807505ea000c0388b2707ae183c146809f010a05fc08783f90b1e019c15280bb10062ae444e400980da000403a802500b20174014808b00220024034862100d608bc0fc4011817600040148bad00da018c03a8803003221a43e683530021002601d802900da01d41018013039a0e4c004822e8077014c041806a805301b404082f507ae003a012c06d0002018c03a807700de))) (q (ReplayFast.packedGroup 2 0x26221849300722b6c23240078cae018c0028891000600243c58179003221443b280450096128400583b702ce0f5c22180f9010e0b5c17682f5002a131406088030f9a17140eb81a50aaa2b2c389871106ae0d640a186a90cda001c06d80430216050433382008017010401b4009800a018c00a8003008a) (q (ReplayFast.packedGroup 1 0x54002806316c6000c003800d00120bb4005865700e60062005c9a10886124c593801b007212f401e80608013000c0038161001a002410b865700e5) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h26 h58 h90 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u58 (R u57 (R u26 Z2953 26) 57) 58)
  have u50 := (R u58 (R u57 (R u26 Z2955 26) 57) 58)
  have u42 := (R u58 (R u57 (R u26 Z2956 26) 57) 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4046,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z994,(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z321 71),(R Z4129 u62 62),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1201,(R Z2220 u123 123),Z3386⟩,⟨Z541,(R (R Z1470 u25 25) u61 61),(R Z2456 u64 64),Z3760⟩,⟨Z777,(R Z1631 u64 64),Z2696,Z3952⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z368 71),(R Z4147 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1277 121),(R u124 Z2263 124),Z3506⟩,⟨Z591,(R u26 Z1511 26),Z2574,Z3830⟩,⟨(R u65 Z843 65),Z1752,Z2783,Z3970⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,Z1107,Z2061,(R u128 Z3240 128)⟩,⟨Z440,Z1372,(R u101 Z2320 101),Z3578⟩,⟨Z675,Z1554,Z2630,Z3898⟩,⟨Z902,Z1813,Z2806,(R Z3990 u42 42)⟩⟩,⟨⟨⟨Z188,Z4107,Z188,Z188⟩,(R u71 Z1167 71),Z2158,Z3317⟩,⟨Z496,Z1400,Z2375,Z3656⟩,⟨(R u71 Z736 71),Z1583,Z2677,Z3931⟩,⟨Z945,Z1869,Z2857,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1000,(R u101 Z1933 101),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u71 Z330 71),(R Z4133 u42 42),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1212,Z2230,Z3432⟩,⟨Z551,Z1494,(R Z2461 u64 64),Z3764⟩,⟨Z788,(R u128 Z1642 128),(R u101 Z2729 101),Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4070 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R u128 Z3188 128)⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,(R u58 (R u26 Z1304 26) 58),(R u124 Z2268 124),Z3515⟩,⟨Z596,Z1528,Z2583,Z3861⟩,⟨(R u65 Z851 65),Z1756,Z2790,(R Z3974 u50 50)⟩⟩,⟨⟨⟨Z159,(R Z4091 u50 50),Z159,Z159⟩,Z1120,(R u121 Z2102 121),(R Z3263 u123 123)⟩,⟨(R Z462 u42 42),Z1384,Z2344,Z3613⟩,⟨Z682,Z1558,(R Z2642 u123 123),Z3906⟩,⟨(R Z911 u90 90),Z1837,Z2817,Z3994⟩⟩,⟨⟨⟨Z247,(R Z4112 u62 62),Z247,Z247⟩,(R u71 Z1174 71),(R Z2168 u122 122),Z3324⟩,⟨Z503,(R u26 Z1408 26),Z2383,Z3665⟩,⟨(R u71 Z745 71),Z1591,(R u124 Z2681 124),Z3937⟩,⟨Z952,(R u101 Z1889 101),(R Z2881 u64 64),(R Z4015 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1012,(R u101 Z1938 101),(R u121 Z3132 121)⟩,⟨⟨Z334,(R (R Z4138 u42 42) u62 62),Z334,Z334⟩,Z1222,Z2251,Z3437⟩,⟨Z569,Z1498,(R u121 Z2519 121),Z3791⟩,⟨Z807,(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3961⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,(R Z1072 u69 69),Z2028,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z421 65),(R Z4157 u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u26 (R Z1309 u25 25) 26),(R u37 Z2291 37),Z3564⟩,⟨(R Z621 u5 5),Z1536,(R Z2592 u122 122),Z3880⟩,⟨Z864,Z1761,Z2795,Z3979⟩⟩,⟨⟨⟨Z179,(R Z4099 u62 62),Z179,Z179⟩,Z1125,Z2144,(R u128 (R u124 Z3297 124) 128)⟩,⟨Z477,(R Z1391 u123 123),Z2362,Z3617⟩,⟨Z697,Z1563,Z2647,Z3916⟩,⟨Z919,Z1843,Z2833,Z4000⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,Z1187,(R (R Z2193 u41 41) u59 59),Z3333⟩,⟨Z523,(R u124 Z1429 124),Z2392,Z3716⟩,⟨(R u71 Z751 71),Z1597,Z2685,Z3941⟩,⟨Z964,(R u101 Z1895 101),Z2889,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4061,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,Z1957,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z363 71),Z4142,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1232,(R u124 Z2257 124),Z3451⟩,⟨Z575,Z1502,(R u121 Z2532 121),Z3825⟩,⟨(R u1 Z814 1),Z1712,Z2757,Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4079,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1098,Z2033,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4163 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1364 u25 25) u59 59),(R u101 Z2311 101),Z3570⟩,⟨Z632,(R Z1548 u90 90),(R (R Z2615 u49 49) u59 59),Z3885⟩,⟨(R u26 Z878 26),Z1773,Z2799,Z3984⟩⟩,⟨⟨⟨Z184,Z4103,Z184,Z184⟩,(R u7 Z1148 7),Z2150,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R Z487 u90 90),(R u26 Z1395 26),Z2368,Z3635⟩,⟨Z702,Z1572,Z2666,Z3923⟩,⟨Z932,Z1860,Z2850,Z4005⟩⟩,⟨⟨⟨Z293,Z4123,Z293,Z293⟩,Z1195,Z2200,Z3372⟩,⟨Z531,(R u124 Z1440 124),Z2432,Z3724⟩,⟨Z771,Z1606,Z2689,Z3947⟩,⟨Z971,(R u101 Z1901 101),(R u121 Z2939 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4048 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z322 71),Z4130,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1202,(R Z2221 u123 123),Z3388⟩,⟨Z544,Z1487,(R Z2458 u64 64),Z3761⟩,⟨Z778,(R Z1632 u64 64),Z2700,Z3953⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),Z3155⟩,⟨⟨(R u71 Z369 71),Z4148,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1279 121),Z2264,Z3508⟩,⟨Z593,(R u26 Z1512 26),Z2577,Z3831⟩,⟨(R u65 Z845 65),Z1753,Z2784,(R Z3971 u42 42)⟩⟩,⟨⟨⟨Z156,Z4088,Z156,Z156⟩,Z1109,(R u121 Z2093 121),(R u128 Z3245 128)⟩,⟨(R u26 Z443 26),Z1373,Z2325,Z3579⟩,⟨Z678,Z1555,Z2632,Z3900⟩,⟨Z903,Z1814,Z2807,Z3991⟩⟩,⟨⟨⟨Z189,(R Z4108 u50 50),Z189,Z189⟩,(R u71 Z1169 71),(R Z2164 u122 122),Z3319⟩,⟨Z497,Z1402,Z2376,Z3660⟩,⟨(R u71 Z739 71),Z1584,(R u124 Z2678 124),Z3932⟩,⟨Z947,Z1870,Z2859,(R Z4011 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u101 Z1934 101),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u71 Z331 71),(R (R Z4134 u42 42) u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1213,Z2232,Z3433⟩,⟨Z555,Z1495,(R u128 Z2464 128),Z3784⟩,⟨Z795,Z1653,(R u101 Z2732 101),(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1060,Z2011,(R u128 Z3198 128)⟩,⟨⟨(R u1 Z389 1),(R Z4153 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u26 Z1305 26),(R u124 Z2269 124),Z3524⟩,⟨Z597,Z1529,(R Z2588 u122 122),Z3866⟩,⟨(R u65 Z853 65),Z1757,Z2791,Z3975⟩⟩,⟨⟨⟨Z160,Z4093,Z160,Z160⟩,Z1121,(R u121 Z2106 121),(R u128 (R u124 Z3291 124) 128)⟩,⟨Z467,Z1388,(R (R Z2354 u42 42) u62 62),Z3614⟩,⟨Z683,Z1559,(R Z2644 u123 123),Z3908⟩,⟨(R Z914 u90 90),Z1839,Z2821,Z3995⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4113,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1175 71),(R Z2169 u122 122),Z3327⟩,⟨Z512,Z1411,Z2385,Z3666⟩,⟨(R u71 Z746 71),Z1592,(R u124 Z2682 124),Z3938⟩,⟨Z954,(R u101 Z1890 101),(R Z2884 u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4058,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1017,(R u101 Z1939 101),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z341 7),(R Z4139 u42 42),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1224,(R u124 Z2252 124),Z3439⟩,⟨Z570,Z1499,(R u121 Z2523 121),Z3792⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),(R u101 Z2745 101),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4075,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),Z2029,Z3211⟩,⟨⟨(R u65 Z422 65),Z4158,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1341,(R u101 Z2304 101),Z3566⟩,⟨Z626,Z1542,(R Z2593 u122 122),Z3881⟩,⟨(R u26 Z866 26),Z1762,Z2796,Z3980⟩⟩,⟨⟨⟨Z181,(R Z4100 u62 62),Z181,Z181⟩,Z1126,Z2145,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z479,(R Z1392 u123 123),Z2365,Z3618⟩,⟨Z699,Z1566,Z2653,Z3920⟩,⟨Z921,Z1844,Z2837,Z4001⟩⟩,⟨⟨⟨Z288,Z4119,Z288,Z288⟩,Z1189,(R (R Z2194 u41 41) u59 59),Z3335⟩,⟨Z525,(R u124 Z1430 124),Z2409,Z3719⟩,⟨Z758,Z1598,Z2686,Z3943⟩,⟨Z966,(R u101 Z1896 101),(R u128 Z2894 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4063 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R u37 (R u7 Z1962 7) 37),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z365 71),Z4143,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1233,(R u124 Z2259 124),Z3452⟩,⟨Z576,Z1503,Z2537,Z3826⟩,⟨(R u1 Z823 1),(R (R Z1737 u42 42) u50 50),Z2769,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1102,Z2053,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4164,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1365 u25 25) u59 59),(R u101 Z2313 101),Z3572⟩,⟨Z635,(R Z1549 u90 90),(R (R Z2616 u49 49) u59 59),Z3886⟩,⟨Z891,Z1787,Z2800,Z3986⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,(R u71 Z1161 71),Z2152,(R u128 (R u124 Z3308 124) 128)⟩,⟨(R Z490 u90 90),(R u26 Z1396 26),Z2372,Z3651⟩,⟨Z703,Z1580,Z2674,Z3924⟩,⟨Z935,Z1865,Z2853,Z4007⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1197,Z2205,Z3382⟩,⟨Z535,(R Z1441 u90 90),Z2435,Z3746⟩,⟨Z773,(R Z1628 u64 64),(R u124 Z2690 124),Z3948⟩,⟨Z974,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4049,(R u65 Z21 65),(R u65 Z21 65)⟩,Z996,(R u37 Z1913 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z327 71),Z4131,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1209,Z2223,Z3390⟩,⟨Z545,Z1489,(R Z2459 u64 64),Z3762⟩,⟨Z785,Z1638,(R u37 Z2703 37),(R Z3954 u50 50)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),(R u128 Z3186 128)⟩,⟨⟨(R u71 Z370 71),Z4149,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1280 121),(R u124 Z2265 124),Z3510⟩,⟨Z594,Z1514,Z2579,Z3832⟩,⟨(R u65 Z847 65),Z1754,Z2786,Z3972⟩⟩,⟨⟨⟨Z157,Z4089,Z157,Z157⟩,Z1110,(R u121 Z2096 121),(R u128 Z3246 128)⟩,⟨(R u26 Z452 26),Z1375,Z2329,Z3589⟩,⟨Z679,Z1556,Z2636,Z3902⟩,⟨Z906,Z1817,Z2811,Z3992⟩⟩,⟨⟨⟨Z190,Z4109,Z190,Z190⟩,(R u71 Z1171 71),(R Z2166 u122 122),Z3321⟩,⟨Z499,(R u26 Z1405 26),Z2379,Z3661⟩,⟨(R u71 Z740 71),Z1585,Z2679,(R Z3935 u62 62)⟩,⟨Z948,(R u37 Z1885 37),Z2869,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1004,(R u101 Z1936 101),(R u124 Z3098 124)⟩,⟨⟨(R u71 Z332 71),(R Z4135 u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1215,Z2241,Z3434⟩,⟨Z567,Z1496,(R u128 Z2475 128),Z3787⟩,⟨Z798,(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1064,Z2022,(R u128 Z3199 128)⟩,⟨⟨(R u65 Z415 65),(R Z4154 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u58 (R u26 Z1306 26) 58),Z2276,Z3528⟩,⟨Z598,Z1534,(R Z2589 u122 122),Z3868⟩,⟨(R u65 Z856 65),Z1758,Z2792,Z3976⟩⟩,⟨⟨⟨Z161,Z4095,Z161,Z161⟩,Z1123,(R u121 Z2109 121),(R u128 (R u124 Z3295 124) 128)⟩,⟨Z470,(R Z1389 u123 123),Z2356,Z3615⟩,⟨Z684,Z1560,(R Z2645 u123 123),Z3910⟩,⟨(R Z915 u90 90),Z1840,Z2824,(R Z3997 u62 62)⟩⟩,⟨⟨⟨Z284,(R Z4114 u42 42),Z284,Z284⟩,Z1177,Z2170,Z3328⟩,⟨Z520,(R u124 Z1427 124),Z2388,Z3668⟩,⟨(R u71 Z748 71),Z1594,Z2683,Z3939⟩,⟨Z958,(R u101 Z1891 101),(R Z2885 u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4059 u50 50),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1018,(R u101 Z1940 101),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z361 71),Z4140,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1225,Z2253,Z3445⟩,⟨Z571,Z1500,(R u121 Z2525 121),Z3816⟩,⟨Z809,(R u101 (R u65 Z1703 65) 101),Z2748,Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4077 u62 62),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,Z2030,Z3231⟩,⟨⟨(R u65 Z424 65),(R Z4160 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1358,(R u101 Z2307 101),Z3568⟩,⟨Z628,Z1546,Z2594,Z3883⟩,⟨(R u26 Z869 26),Z1763,Z2797,Z3982⟩⟩,⟨⟨⟨Z182,Z4101,Z182,Z182⟩,Z1127,Z2147,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z481,(R Z1393 u123 123),Z2366,Z3619⟩,⟨Z700,Z1569,Z2654,(R Z3921 u42 42)⟩,⟨Z924,Z1848,Z2843,Z4002⟩⟩,⟨⟨⟨Z290,(R Z4120 u50 50),Z290,Z290⟩,Z1191,(R Z2195 u59 59),Z3339⟩,⟨Z526,(R u124 Z1438 124),Z2420,Z3721⟩,⟨Z768,Z1603,(R u124 Z2687 124),Z3944⟩,⟨Z969,(R u101 Z1898 101),(R u128 Z2899 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4064,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1022,(R u37 (R u7 Z1971 7) 37),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z366 71),(R Z4145 u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1274 121),Z2260,Z3486⟩,⟨Z579,(R u26 Z1505 26),Z2570,Z3828⟩,⟨(R (R Z833 u25 25) u49 49),Z1749,(R (R Z2778 u50 50) u62 62),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4085 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1103,Z2056,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4167 u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1366 u59 59),(R u101 Z2316 101),Z3575⟩,⟨(R Z647 u69 69),(R Z1552 u90 90),(R (R Z2618 u49 49) u59 59),Z3896⟩,⟨Z894,Z1791,Z2802,Z3987⟩⟩,⟨⟨⟨Z186,(R Z4105 u42 42),Z186,Z186⟩,(R u71 Z1163 71),Z2154,(R u128 (R u124 Z3309 124) 128)⟩,⟨(R Z491 u90 90),(R u26 Z1397 26),Z2373,Z3652⟩,⟨Z704,Z1581,(R u124 Z2675 124),Z3926⟩,⟨Z940,Z1866,Z2855,(R Z4008 u42 42)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4125,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1199,(R Z2217 u123 123),Z3384⟩,⟨Z538,Z1447,Z2444,Z3756⟩,⟨Z774,(R Z1629 u64 64),(R u124 Z2691 124),Z3950⟩,⟨Z977,Z1905,(R u121 Z2941 121),(R Z4044 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R u101 Z1932 101),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u71 Z328 71),(R Z4132 u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1210,Z2228,Z3412⟩,⟨Z546,Z1490,(R Z2460 u64 64),Z3763⟩,⟨Z787,(R u128 Z1641 128),(R u37 Z2716 37),Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R u128 Z3187 128)⟩,⟨⟨Z386,(R Z4151 u62 62),Z386,Z386⟩,(R Z1282 u90 90),(R u124 Z2266 124),Z3512⟩,⟨Z595,(R u26 Z1517 26),Z2580,Z3854⟩,⟨(R u65 Z849 65),Z1755,Z2788,Z3973⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,Z1117,(R u121 Z2100 121),(R u128 Z3247 128)⟩,⟨(R u26 Z454 26),Z1378,Z2333,Z3596⟩,⟨Z680,Z1557,(R Z2641 u123 123),Z3905⟩,⟨Z909,Z1818,Z2813,(R Z3993 u50 50)⟩⟩,⟨⟨⟨Z191,Z4110,Z191,Z191⟩,(R u71 Z1172 71),(R Z2167 u122 122),Z3322⟩,⟨Z500,(R u26 Z1406 26),Z2382,Z3663⟩,⟨(R u71 Z742 71),Z1590,Z2680,(R Z3936 u62 62)⟩,⟨Z950,(R u37 (R Z1888 u5 5) 37),(R Z2880 u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4056 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1010,(R u101 Z1937 101),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4136 u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1220,Z2250,Z3436⟩,⟨Z568,Z1497,(R u121 Z2516 121),Z3789⟩,⟨Z799,(R u37 (R u1 Z1672 1) 37),(R u101 Z2740 101),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4073 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1067,Z2025,(R u128 Z3200 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z4156 u50 50) u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u58 (R u26 Z1307 26) 58),(R u37 Z2278 37),Z3563⟩,⟨Z599,Z1535,(R Z2591 u122 122),Z3875⟩,⟨Z859,Z1760,Z2794,(R Z3978 u62 62)⟩⟩,⟨⟨⟨Z178,Z4096,Z178,Z178⟩,Z1124,Z2112,(R u128 (R u124 Z3296 124) 128)⟩,⟨Z473,(R Z1390 u123 123),Z2361,Z3616⟩,⟨Z685,Z1562,(R Z2646 u123 123),Z3914⟩,⟨Z917,Z1842,Z2829,Z3998⟩⟩,⟨⟨⟨Z285,(R Z4115 u42 42),Z285,Z285⟩,Z1182,(R (R Z2191 u41 41) u59 59),Z3331⟩,⟨Z522,Z1428,Z2389,Z3689⟩,⟨(R u71 Z749 71),Z1595,(R u124 Z2684 124),Z3940⟩,⟨Z961,(R u101 Z1892 101),(R u128 Z2887 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,(R u101 Z1941 101),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z362 71),(R Z4141 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1227,(R u124 Z2255 124),Z3446⟩,⟨Z572,(R u26 Z1501 26),(R u121 Z2529 121),Z3823⟩,⟨Z810,(R u101 (R u65 Z1704 65) 101),Z2753,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4078,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1097,Z2031,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4161,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1363 u25 25) u59 59),(R u101 Z2310 101),Z3569⟩,⟨Z631,(R Z1547 u90 90),Z2613,Z3884⟩,⟨(R u26 Z875 26),Z1765,Z2798,Z3983⟩⟩,⟨⟨⟨Z183,Z4102,Z183,Z183⟩,Z1128,Z2148,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z484,Z1394,Z2367,Z3620⟩,⟨Z701,Z1571,Z2657,(R Z3922 u42 42)⟩,⟨Z926,Z1853,Z2845,Z4004⟩⟩,⟨⟨⟨Z291,(R Z4121 u50 50),Z291,Z291⟩,Z1193,Z2198,Z3341⟩,⟨Z529,(R u124 Z1439 124),Z2430,Z3722⟩,⟨Z770,Z1604,(R u124 Z2688 124),Z3945⟩,⟨Z970,(R u101 Z1899 101),Z2908,(R Z4041 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4065,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z367 71),Z4146,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1276 121),(R u124 Z2261 124),Z3503⟩,⟨Z581,(R u26 Z1506 26),Z2573,Z3829⟩,⟨(R u65 Z840 65),Z1750,Z2780,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4086 u42 42),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1104,Z2058,(R u128 Z3239 128)⟩,⟨Z436,Z1369,(R u101 Z2317 101),Z3577⟩,⟨Z652,Z1553,(R Z2619 u59 59),Z3897⟩,⟨Z897,Z1799,Z2803,Z3989⟩⟩,⟨⟨⟨Z187,Z4106,Z187,Z187⟩,(R u71 Z1165 71),Z2156,(R u128 Z3314 128)⟩,⟨Z493,Z1399,Z2374,Z3654⟩,⟨(R u71 Z733 71),Z1582,Z2676,Z3930⟩,⟨Z944,Z1868,Z2856,Z4009⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4128 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1200,(R Z2219 u123 123),Z3385⟩,⟨Z540,(R (R Z1469 u25 25) u61 61),Z2453,Z3758⟩,⟨Z775,(R Z1630 u64 64),(R u124 Z2693 124),(R Z3951 u42 42)⟩,⟨Z992,(R u37 Z1907 37),(R u121 Z2942 121),Z4045⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
