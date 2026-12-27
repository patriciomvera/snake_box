import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s1717932 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1032276) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 103367511432038939215052822) (lf 3342667)) (node (lf 1187975) (lf 11879653521) (lf 59930162274341) (lf 3441021)) (node (lf 118208171548823) (lf 35738356244527) (lf 8523800679) (lf 13087506460)) (node (lf 53328528793625) (lf 99135754527523827993837576) (lf 3195163) (lf 12214845494))) (node (node (lf 4630585349) (lf 10994736881380318601250) (lf 6376104027) (lf 3473751)) (node (lf 11879456905) (lf 11363464594523139899412) (lf 15973802150) (lf 11275395112)) (node (lf 84628054144109948558278664) (lf 105015844126878) (lf 14020088513050138345532) (lf 109962437656616)) (node (lf 88521290481808) (lf 1053962173398220994) (lf 3457325) (lf 1695808))) (node (node (lf 319495) (lf 3288719403) (lf 68725987057693) (lf 3457381)) (node (lf 29139004465171) (lf 31339772813353) (lf 1941613) (lf 1106016)) (node (lf 120409073885339) (lf 11806208974138999439392) (lf 3285391) (lf 11543511084)) (node (lf 29139809902597) (lf 909391) (lf 3473719) (lf 15435874371))) (node (node (lf 92919001325701) (lf 35737416622125) (lf 53332689952801) (lf 3285391)) (node (lf 85772108734610) (lf 1548349) (lf 1076488969238724782) (lf 10201194520)) (node (lf 6375612447) (lf 1630279) (lf 3293455) (lf 15435874356)) (node (lf 56628540153895) (lf 102157552558725185994768402) (lf 3547567) (lf 14362001487)))) (node (node (node (node (lf 1106053) (lf 14362312790) (lf 1106053) (lf 1106053)) (lf 89462576903014139050622984) (lf 14430027926) (lf 3260753)) (node (lf 927837191354318982) (lf 3557187603) (lf 13134568224772871192612) (lf 3359103)) (node (lf 118209782210711) (lf 35738356211743) (lf 7986798647) (lf 117658213859356)) (node (lf 35736342732817) (lf 114362699792580) (lf 3522845) (lf 12482895930))) (node (node (lf 4630814725) (lf 1417261) (lf 14832853147) (lf 3277149)) (node (lf 1204243) (lf 93696104730989123407855654) (lf 57731273498697) (lf 12214919222)) (node (lf 84628054252200188107194376) (lf 35738356260897) (lf 69826438225983) (lf 117659019165736)) (node (lf 87650737709102135901454371) (lf 6241755205) (lf 3244337) (lf 819264))) (node (node (lf 1368199) (lf 4228243499) (lf 14832845004) (lf 3408231)) (node (lf 46731190542357) (lf 31339772715033) (lf 68726792429613) (lf 1106044)) (node (lf 103914654638235) (lf 811075) (lf 3482023) (lf 12214255668)) (node (lf 55528894341157) (lf 1958095) (lf 3391803) (lf 1032259))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 12986944728738600452128) (lf 3359091)) (node (lf 1237015) (lf 68723570860085) (lf 130857723101360) (lf 10201333784)) (node (lf 6375858207) (lf 98531217821735768159698950) (lf 3195157) (lf 12214337590)) (node (lf 100616656707747) (lf 46734814781461) (lf 3227975) (lf 1695844)))) (node (node (node (node (lf 1204359) (lf 1015904) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 48934106603545) (lf 3391829)) (node (lf 3288473609) (lf 33538930286643) (lf 61029808365639) (lf 3473791)) (node (lf 18143619768341) (lf 69823216705591) (lf 8389615707) (lf 10470015004)) (node (lf 53328528744465) (lf 114362699776136) (lf 3211559) (lf 12483067962))) (node (node (lf 13221568645) (lf 103915460059301) (lf 68725987057755) (lf 3408225)) (node (lf 1812127763) (lf 93696104730988573316399126) (lf 1621353597059760200) (lf 1105984)) (node (lf 87971199107208) (lf 35738222010417) (lf 14093884496544365527102) (lf 11275305000)) (node (lf 1351717) (lf 14027432133) (lf 3391797) (lf 13423370312))) (node (node (lf 22541666230281) (lf 7449600047) (lf 69825498701911) (lf 3539303)) (node (lf 29139004465157) (lf 35737953443865) (lf 15906480301) (lf 92369177608216)) (node (lf 8117414157133615939732) (lf 46734412161093) (lf 3178761) (lf 1597492)) (node (lf 95119098552453) (lf 53331750363153) (lf 3277119) (lf 117661166649416))) (node (node (lf 95117487743109) (lf 11215908654132681310224) (lf 7181475939) (lf 3539315)) (node (lf 47832447049751) (lf 68723839311917) (lf 974899) (lf 10201579544)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 3277079) (lf 12214460470)) (node (lf 127005875314855) (lf 12544200349672429731860) (lf 3424585) (lf 1695868)))) (node (node (node (node (lf 1597603) (lf 1032292) (lf 1597603) (lf 1597603)) (lf 92919873962120) (lf 53332287332377) (lf 3539285)) (node (lf 5436219409) (lf 31339638464533) (lf 108203214782563847118798886) (lf 10201653272)) (node (lf 31338296188949) (lf 96111964126363120197550110) (lf 8523833403) (lf 102265856147496)) (node (lf 87046200935750735069642768) (lf 1794253) (lf 3457321) (lf 548928))) (node (node (lf 13221798021) (lf 8707709976289488486564) (lf 68725987057749) (lf 3539297)) (node (lf 84672462880915) (lf 12752183446) (lf 7449960491) (lf 1106004)) (node (lf 10404224882845128286226) (lf 11806208975238779568176) (lf 3195139) (lf 11543248940)) (node (lf 55528357404707) (lf 1695823) (lf 3522869) (lf 14362001475))) (node (node (lf 79791760533807327459983364) (lf 12819226791) (lf 53332690051161) (lf 3178861)) (node (lf 83417800140907063963435012) (lf 104466222637226) (lf 69826438324271) (lf 10201071640)) (node (lf 1302559) (lf 55531042021381) (lf 3162383) (lf 688180)) (node (lf 94569275629700) (lf 5839167571) (lf 3440961) (lf 13422788680))) (node (node (lf 253969) (lf 11879702697) (lf 55531981545509) (lf 3219847)) (node (lf 87421443301523) (lf 103916399599773) (lf 811091) (lf 100066027552796)) (node (lf 14966841503) (lf 57729796874309) (lf 3424537) (lf 12214599734)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3195211) (lf 786516))))) (node (node (node (node (node (lf 286739) (lf 14362083414) (lf 286739) (lf 286739)) (lf 26940786663433) (lf 14899929286) (lf 3178833)) (node (lf 1302673) (lf 3691421747) (lf 13134568226422340206660) (lf 3473789)) (node (lf 118209782161559) (lf 35738356244511) (lf 8523800663) (lf 109961632350236)) (node (lf 53330676293663) (lf 99135754527527676485877768) (lf 3277083) (lf 12482773050))) (node (node (lf 1409392645) (lf 102816082665643) (lf 6376087579) (lf 3490135)) (node (lf 11879587985) (lf 11363464596172608667668) (lf 130857387475110) (lf 425991)) (node (lf 84628054252200188107210772) (lf 105015575691422) (lf 1711436585126035516) (lf 11274936360)) (node (lf 2617548835) (lf 5436448837) (lf 3522861) (lf 688192))) (node (node (lf 581639) (lf 3288719399) (lf 68725718556749) (lf 3506533)) (node (lf 46731190509587) (lf 31339772813337) (lf 68726792478821) (lf 15435874311)) (node (lf 981871590655615122) (lf 565315) (lf 3326211) (lf 11543543852)) (node (lf 55528894308389) (lf 1712335) (lf 3506487) (lf 15436636262))) (node (node (lf 110511187370117) (lf 35737416622121) (lf 53332555735073) (lf 3309935)) (node (lf 83572884127876) (lf 35738222026805) (lf 1958097) (lf 13892780056)) (node (lf 4228112411) (lf 56630687899719) (lf 3326223) (lf 1015860)) (node (lf 30239724199971) (lf 48933972369477) (lf 3178821) (lf 14362992726)))) (node (node (node (node (lf 1204357) (lf 14362329174) (lf 1204357) (lf 1204357)) (lf 89464347826477860678582308) (lf 122060220711062) (lf 3342673)) (node (lf 1187857) (lf 3959873587) (lf 13134568226422339960868) (lf 3383707)) (node (lf 6715326495144419672198) (lf 69823350956087) (lf 7986667575) (lf 10469769244)) (node (lf 53328528777233) (lf 936859236700815496) (lf 3178785) (lf 12482936890))) (node (node (lf 78582687194285503361908741) (lf 90671650296583557193433100) (lf 14967070875) (lf 3318163)) (node (lf 1543675923) (lf 93696104730989123407855638) (lf 57731273498665) (lf 12482723847)) (node (lf 720660063086346376) (lf 35738356228145) (lf 14093884496544902529118) (lf 11275075624)) (node (lf 11208532131) (lf 7315497029) (lf 3309873) (lf 15435874368))) (node (node (lf 1630343) (lf 7449468971) (lf 1826911) (lf 3424615)) (node (lf 29138736029701) (lf 35737953542185) (lf 68726792233005) (lf 1032199)) (node (lf 121506840682651) (lf 1614019) (lf 3514795) (lf 12482723892)) (node (lf 55528894275589) (lf 1712209) (lf 3440955) (lf 1597566))) (node (node (lf 110512261177481) (lf 11215908654132681343016) (lf 12986944728738332016672) (lf 3391859)) (node (lf 30238247673875) (lf 35738221977645) (lf 1007735) (lf 10201366552)) (node (lf 10805829783) (lf 127008023060679) (lf 3277077) (lf 12214362166)) (node (lf 127004935774371) (lf 51133264076821) (lf 3342663) (lf 15435874383)))) (node (node (node (node (lf 1335431) (lf 1032288) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 53332287348809) (lf 3424597)) (node (lf 5435957257) (lf 31339638579221) (lf 61029808365607) (lf 3506559)) (node (lf 13745439023113) (lf 69823216705567) (lf 8389615675) (lf 94569274638376)) (node (lf 53330676293657) (lf 876635) (lf 3227943) (lf 126456320278586))) (node (node (lf 10000375941) (lf 130303739125925) (lf 53332555816989) (lf 3440993)) (node (lf 5570224147) (lf 105015642742935) (lf 7449976939) (lf 13422878792)) (node (lf 87971199090824) (lf 35738222010401) (lf 14093884494345342271550) (lf 11275321384)) (node (lf 29139809902627) (lf 14832738501) (lf 3424565) (lf 1695811))) (node (node (lf 40134926016521) (lf 12819243183) (lf 69825498701855) (lf 3211625)) (node (lf 46731190509573) (lf 1531963) (lf 1957999) (lf 10200973336)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 3211529) (lf 13422362676)) (node (lf 94569275629730) (lf 12396576851988690042896) (lf 3350935) (lf 13422559304))) (node (node (lf 95118293082253) (lf 11215908654132547092496) (lf 6778806307) (lf 3252619)) (node (lf 84022336846697872777953286) (lf 68723839311901) (lf 1007715) (lf 92369446043676)) (node (lf 12819095707) (lf 1646665) (lf 3326231) (lf 13893025846)) (node (lf 127005875298467) (lf 12544182333624451366932) (lf 3457353) (lf 1032271)))) (node (node (node (node (lf 873787397950718084) (lf 15436054630) (lf 873787397950718084) (lf 873787397950718084)) (lf 96768366002312) (lf 48933972287513) (lf 3359063)) (node (lf 82209907429036952849055752) (lf 11363464596172608782372) (lf 108203214755541699262988326) (lf 10469212167)) (node (lf 31337759285257) (lf 96114251522628260181950494) (lf 1711436586065690716) (lf 11274813480)) (node (lf 88521357631641) (lf 1794255) (lf 3522857) (lf 1597504))) (node (node (lf 7231862348606289805445) (lf 8707709976289488486540) (lf 53332555767837) (lf 3375461)) (node (lf 1220629) (lf 12282282134) (lf 109412288176133265261609002) (lf 14362001415)) (node (lf 10404368998033204142098) (lf 11806208975238779568160) (lf 3227907) (lf 13892943916)) (node (lf 55528894275619) (lf 663631) (lf 3359031) (lf 14362894422))) (node (node (lf 79791760605864921497911300) (lf 16040452263) (lf 53332690051153) (lf 3309933)) (node (lf 83418980732527781374738436) (lf 104466222637210) (lf 69826438291503) (lf 10201096216)) (node (lf 2214846491) (lf 97926681079912863791333380) (lf 3211535) (lf 14362001460)) (node (lf 1368103) (lf 6107603027) (lf 3473729) (lf 13422805064))) (node (node (lf 385041) (lf 97318390276241) (lf 59930430971973) (lf 3375485)) (node (lf 100615582834835) (lf 12685099180) (lf 811059) (lf 102265050841116)) (node (lf 1318945) (lf 44535120437257) (lf 3473689) (lf 12214632502)) (node (lf 8486322024707295297670) (lf 103367511432038939215151174) (lf 3244363) (lf 819284))))) (node (node (node (node (node (lf 548883) (lf 14362116182) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 122060220711062) (lf 3211601)) (node (lf 1433745) (lf 3959857203) (lf 13134568226422340206628) (lf 3506557)) (node (lf 100615985488019) (lf 69823350956091) (lf 8523800631) (lf 10469629980)) (node (lf 35736342732825) (lf 99135754527527676485861384) (lf 3326235) (lf 12482797626))) (node (node (lf 2483200005) (lf 102815948431523) (lf 104576584825608357357961242) (lf 3539287)) (node (lf 14027071633) (lf 1499191) (lf 15503769766) (lf 1105972)) (node (lf 84628054252196339615170568) (lf 35738356260921) (lf 69827243663455) (lf 13892911144)) (node (lf 2885984291) (lf 6241787981) (lf 3178801) (lf 14362001472))) (node (node (lf 1122439) (lf 4228259887) (lf 68725718556701) (lf 3539301)) (node (lf 46732801122323) (lf 35737953558569) (lf 68726792478765) (lf 15436144742)) (node (lf 1286173) (lf 581699) (lf 3350935) (lf 11543740460)) (node (lf 55528088969221) (lf 1695943) (lf 3522871) (lf 1015875))) (node (node (lf 110512261111941) (lf 35737416605737) (lf 12986944728738600517712) (lf 3342703)) (node (lf 85771907383428) (lf 68723839311931) (lf 1958065) (lf 10201235480)) (node (lf 4228112407) (lf 98530627489893313900199942) (lf 3457297) (lf 1032244)) (node (lf 88858040197222780681601030) (lf 48933972369429) (lf 3227973) (lf 786511)))) (node (node (node (node (lf 1335429) (lf 819296) (lf 1335429) (lf 1335429)) (lf 89464347826474012186542088) (lf 53332287348821) (lf 3227987)) (node (lf 2214731789) (lf 3691405347) (lf 1892455) (lf 3408255)) (node (lf 7895918115861830975622) (lf 69823350956079) (lf 8523849851) (lf 10469802012)) (node (lf 53330676293661) (lf 110514207752328) (lf 3457315) (lf 117660227125306))) (node (node (lf 10000343173) (lf 90673421238059478307602444) (lf 1810525) (lf 3342687)) (node (lf 1812111379) (lf 93696104703966975552176150) (lf 57731273269289) (lf 12483354682)) (node (lf 87971199107220) (lf 35738356228129) (lf 14093884496544902529086) (lf 11275108392)) (node (lf 11476983971) (lf 7315628109) (lf 3326257) (lf 1015872))) (node (node (lf 1122313) (lf 4228243495) (lf 53332690034775) (lf 3457383)) (node (lf 46730922074117) (lf 35737953542169) (lf 13429720636300764741676) (lf 1106046)) (node (lf 103914654638229) (lf 1630403) (lf 3522821) (lf 524340)) (node (lf 88255274378863047984037892) (lf 53331750395977) (lf 3522875) (lf 13893173320))) (node (node (lf 110512261243017) (lf 11215841098488869093392) (lf 12986944727638820388896) (lf 3424627)) (node (lf 30238650343447) (lf 35738221977629) (lf 974947) (lf 126454038577176)) (node (lf 12819112095) (lf 7896134315035445444742) (lf 3211543) (lf 13087719478)) (node (lf 100617059377319) (lf 48933972254741) (lf 3375433) (lf 15436734566)))) (node (node (node (node (lf 1335443) (lf 15435874404) (lf 1335443) (lf 1335443)) (lf 96768366002340) (lf 53332287348761) (lf 3473749)) (node (lf 3288604689) (lf 33538661834789) (lf 61029808136231) (lf 3539327)) (node (lf 31337759301653) (lf 69823216672815) (lf 8523833451) (lf 11274715176)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 3408169) (lf 12483264570))) (node (node (lf 11074183301) (lf 130303739076749) (lf 68725718605909) (lf 3490145)) (node (lf 10134659219) (lf 104465886920854) (lf 7315742819) (lf 1695751)) (node (lf 1269787) (lf 35738221944865) (lf 3162371) (lf 11543150636)) (node (lf 55528088969251) (lf 15906480325) (lf 3473717) (lf 688195))) (node (node (lf 40134926082057) (lf 11745452199) (lf 105785658223678075989245982) (lf 3228009)) (node (lf 46732801187861) (lf 94905178124558541550665770) (lf 69826438324327) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 55530236715013) (lf 3326217) (lf 647220)) (node (lf 92370051022980) (lf 14027432081) (lf 3375425) (lf 13422592072))) (node (node (lf 95118293049477) (lf 97318524526761) (lf 7181492323) (lf 3449251)) (node (lf 84023517438318590189256710) (lf 68723570810925) (lf 1007699) (lf 94568469331996)) (node (lf 14966579355) (lf 44535120453701) (lf 3375385) (lf 12214501430)) (node (lf 127005875364007) (lf 12544200348022960848916) (lf 3490121) (lf 1695870)))) (node (node (node (node (lf 1089541) (lf 15436071014) (lf 1089541) (lf 1089541)) (lf 96768365985928) (lf 53332287234073) (lf 3408215)) (node (lf 10805715085) (lf 11363464596172608782356) (lf 108203214782563297027211302) (lf 10470088732)) (node (lf 31338296188937) (lf 105015911309487) (lf 1711436586065690684) (lf 11274838056)) (node (lf 88521223381137) (lf 1925327) (lf 3195179) (lf 13422362688))) (node (node (lf 73735) (lf 8707709976289488437388) (lf 68725987057741) (lf 3391845)) (node (lf 29138736029715) (lf 104465886920854) (lf 16040943787) (lf 14362402902)) (node (lf 102815008792731) (lf 11806208975238779502624) (lf 3252619) (lf 11543412780)) (node (lf 29140078370853) (lf 647239) (lf 3408183) (lf 786499))) (node (node (lf 92918464454789) (lf 16040583343) (lf 53332690051105) (lf 3162479)) (node (lf 86321931657363) (lf 103366643761306) (lf 13503516619794991923246) (lf 13087473688)) (node (lf 2214846487) (lf 112163609419970) (lf 3244303) (lf 786484)) (node (lf 30239321546787) (lf 5704933395) (lf 3506497) (lf 688207))) (node (node (lf 385055) (lf 11879686313) (lf 59930430971941) (lf 3391869)) (node (lf 118207768879251) (lf 12684984476) (lf 679987) (lf 10469507100)) (node (lf 35736342749213) (lf 99135754527527676485877828) (lf 3490073) (lf 126456051843126)) (node (lf 1384489) (lf 103367511432038939215151126) (lf 3260747) (lf 15435874388))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458199326806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128457) (lf 14899929238) (lf 3244369)) (node (lf 1433759) (lf 3557187619) (lf 13134550210374361710628) (lf 3539325)) (node (lf 118209782145171) (lf 35738356211759) (lf 7986798679) (lf 10469670940)) (node (lf 53328528777241) (lf 114912455614601) (lf 3490077) (lf 109963645616186))) (node (node (lf 4630683653) (lf 129205167038635) (lf 14967087323) (lf 3359067)) (node (lf 7674638256168252833928) (lf 93694038668630720082395158) (lf 130857387475110) (lf 12214255623)) (node (lf 84628054252200188107210760) (lf 35738356260913) (lf 69826975096895) (lf 11274977320)) (node (lf 2886000675) (lf 7315529805) (lf 3211569) (lf 786496))) (node (node (lf 1237127) (lf 7449485359) (lf 105181121517887267174711324) (lf 3359079)) (node (lf 29139004497941) (lf 35737953558553) (lf 68726792429645) (lf 1015815)) (node (lf 85837127663781805736280084) (lf 680003) (lf 3449251) (lf 11543756844)) (node (lf 29140078338053) (lf 1827023) (lf 3359035) (lf 1597564))) (node (node (lf 92919001391241) (lf 35737416605713) (lf 12986944728738600517664) (lf 3482023)) (node (lf 85772108734596) (lf 33539064504349) (lf 1712305) (lf 117657945423896)) (node (lf 6375596055) (lf 98531217785703672605851654) (lf 3178773) (lf 102266795671606)) (node (lf 88859811084653856798556166) (lf 51132995625029) (lf 3211591) (lf 1695840)))) (node (node (node (node (lf 1597573) (lf 15435874400) (lf 1597573) (lf 1597573)) (lf 89464347826477860678582280) (lf 48934106603593) (lf 3375445)) (node (lf 2214731785) (lf 3691405331) (lf 61029942616135) (lf 3441023)) (node (lf 1253401) (lf 69823350956063) (lf 8389615723) (lf 10469998620)) (node (lf 35736342700049) (lf 114362699792520) (lf 3178789) (lf 12483035194))) (node (node (lf 11074084997) (lf 97318390292645) (lf 53332555817045) (lf 3375457)) (node (lf 3422724115) (lf 93696104730989123407757334) (lf 57731139051561) (lf 524295)) (node (lf 84122707067016) (lf 35738356162593) (lf 14093884496544902398014) (lf 126455112319016)) (node (lf 93469629776035) (lf 7315496973) (lf 3375413) (lf 1032256))) (node (node (lf 22541666164741) (lf 7449468967) (lf 69825498701915) (lf 3506535)) (node (lf 46732801155093) (lf 31339638497305) (lf 15906726061) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 1613893) (lf 3547567) (lf 548916)) (node (lf 95119098552483) (lf 53331750395921) (lf 3162431) (lf 13422461000))) (node (node (lf 9887797121271134789636) (lf 11215908654132681342992) (lf 6913040483) (lf 3473779)) (node (lf 47832446984211) (lf 68723839311925) (lf 974931) (lf 10201563160)) (node (lf 14966595743) (lf 8486430125394151096454) (lf 3227927) (lf 109963377180726)) (node (lf 127005338443943) (lf 12544200349672429731908) (lf 3408201) (lf 1015887)))) (node (node (node (node (lf 1597587) (lf 1015908) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 53332287332425) (lf 3490133)) (node (lf 5436088337) (lf 33538930286629) (lf 108203214782563847118798918) (lf 10200743943)) (node (lf 31338296188951) (lf 69823216672799) (lf 8523833435) (lf 100066832859176)) (node (lf 87045020344130017658339344) (lf 1695949) (lf 3424553) (lf 12483280954))) (node (node (lf 13221666949) (lf 6936768500368374268044) (lf 53332555767885) (lf 3514795)) (node (lf 10403111059) (lf 12752183462) (lf 7315742763) (lf 688135)) (node (lf 32437673631771) (lf 35737953509409) (lf 3187075) (lf 100067101294636)) (node (lf 29140078338083) (lf 8707854109071898083468) (lf 3506485) (lf 1597524))) (node (node (lf 79790579942186610048679940) (lf 12819226795) (lf 122610177917086) (lf 3359083)) (node (lf 46732801122309) (lf 94905178124558541550665754) (lf 61030076833839) (lf 102264782405656)) (node (lf 8117414157133615890572) (lf 55531042086981) (lf 3244301) (lf 1695796)) (node (lf 94569074278532) (lf 14027399313) (lf 3408193) (lf 126457259802696))) (node (node (lf 112711552966797) (lf 11879702701) (lf 6913024035) (lf 3187075)) (node (lf 84023517546408279781031942) (lf 68723570810909) (lf 1007667) (lf 10469408796)) (node (lf 12819095703) (lf 40136939708425) (lf 3408153) (lf 117659958689846)) (node (lf 6715398561535624495238) (lf 12544200349672429617172) (lf 3162443) (lf 14362001492)))) (node (node (node (node (lf 2483101701) (lf 1032316) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609451) (lf 1794139) (lf 3424599)) (node (lf 10805715081) (lf 11363446580124630417428) (lf 15973802182) (lf 11274616839)) (node (lf 84626873552489231146975240) (lf 105015911309471) (lf 1711436586065559612) (lf 13087604776)) (node (lf 88521290514576) (lf 1925339) (lf 3326251) (lf 647232))) (node (node (lf 188423) (lf 1433647) (lf 53332555702301) (lf 3424613)) (node (lf 46730922074131) (lf 35737953558581) (lf 130857723322538) (lf 786439)) (node (lf 102814874558611) (lf 11806208975238511067168) (lf 3260675) (lf 117659287601196)) (node (lf 55528357437477) (lf 778319) (lf 3424567) (lf 1597536))) (node (node (lf 110510650499205) (lf 1450033) (lf 53332690018337) (lf 3211631)) (node (lf 86321931657349) (lf 104466155389082) (lf 16040911023) (lf 109961363914776)) (node (lf 4228128799) (lf 112163408068740) (lf 3260687) (lf 819252)) (node (lf 30239724216359) (lf 6107619411) (lf 3522881) (lf 1695828))) (node (node (lf 9961593105864873607174) (lf 11879686289) (lf 57731139018789) (lf 3416479)) (node (lf 100615985504407) (lf 1564735) (lf 13651140118577370775602) (lf 10469531676)) (node (lf 35736342749209) (lf 99135164195684672269221896) (lf 3522841) (lf 12214829110)) (node (lf 26940786663461) (lf 103367511405016791359471638) (lf 3293515) (lf 1015892))))))
set_option maxRecDepth 524288 in
private def p1717932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd341b8436d869a0db2270c3c909c10dbe1a6836e82eb0f1c0ba410b808e042a4bec9110a3d25ee1b5849e92f30dac48a49778ae2157e2af807e91a3001c468856c928311144a045678ace0c6229cc539000d25d607484088b9b17842e645c78d16171a129c0a304a5216e345885a84ef09fc13b808892e7089416c485380d2214a2fcc39509ba17e433c865e92e3042415c4907920e0a7244cc8990a3d25be044896d808e012415a496b85f2089c16c49698da2070c375496792b60fba4b2c1db0435162e2c5807e92c711941ba83fa832f01fc0cb858b8ab219dc2c5494185ee03544a049618a1a147a205c36b0815159e2b3807e8abf19842af474383861d0a4afc28311c125763c7879708a21e32429c3d710a50d7e1a5835e9297252c1af839081f3037407c812c92b713e41f4848692b303f4203495787b20fc24aac3c9078a129a4a9c2b9056e03fc457494f86c2253a2d9c50d0b65254601a80e4929f0d3c1c4494d839206f4396494b86960d341c449498a3e251e27a83ee928b0f641ff494389e213bc49549418b660a72466c0e9080d16ce2d988cd0a3d24fe074844b080d07ae0e781eb044a06ba0f7c1ef127b137c250493b850201ac10d444d850a0ba415043df87be11341fd49398d02146a49bc50d0a5d24d646088c7033a055a29ac6770a6a001a2f2c6730bc924ce12182a8926305ec236488780da0e4230fc467110e187a497c81d0a121e02285c80b0a161e02496c3530c2d24ae14e892990be0fc2493c4410a3d249617787ae82df05ac0b784068c0318041ca492390ca047a41bc8370675218e20c80cf123d16c620c80cf087204a443185b0924308240ed82bc923f04a4432829c923b0a14171829c92370f441c1488d85760ae412c888c9233244c309851e913b0ba444e49178c6611b248ac06d071911de23a8477104d244e21c83f0922313d41f8490f81da03ac29e490d8386242e141829e91f70b34151461186a623ea2d8c5b10c22242614f890789fa0fc244cc61307e1223e0f488768c83146c2bfc8990c8115f6447857c8af319d42bc454f8a9e15fa2ccc2cd0f5d156e2ad807e8a9315242cc490587a601fc30186770ab1240e0f882b68b2f19d42cb490185fe0ae247fc107057517ee2fd839491fb218c30848fb88de120a47cc103081123de20c8193024523d606a88f3887623ba478c48709f20fca477c41706a60fda476c2ff056d23ae08182b891d3033c1f945fd83d20ada2a0c3950a8217f2473c0770479239631b857c906720cc2bc48e382060aea470c50903c20aa246fc03f00820ab2458c5030a1a114421c852f1162147a46ec48509e6147246dc4ab03c2082a43ac19310ea147230dc0cf05450766345861a83a7074c00681d88ba30bd414d431b80fe0c6c2b3c55f0cc2174206dc00701b614d433b856691b30c2c19c46898d121a2c2d748d784f202222fbc1f1094914de29b85f70729235608188a091a70a14171829a91a319e429c48cf8a1a1472466c6750d0110ae048808f067d05d60ba842b08ad14ce1ec83fc8a6314cc27585309197146416a48c989e213dc29748c780e6230244dc4f309ee20be243882f0535185e21c85478a8e0a8427b84fd0a3e0fd4309c6810a9719d430945478b6616dc2a3854b0d02185c44d48c582d6067a461c4f70a3d230645d8089117f04f418f82da9177088c45d48bd8bf20e5245dc31d05b1161e2a585869173089416e48b7863e0ae245ac4510a5d22ce18e8088845b07b4115c31d05690886115822d096e0882458c86d0cf506ae10d81ab043922be0f68088915b217c1f948ab85de1bba454c2eb05de1d12453c34110fe0a8a452c4c109d1228e13e821c91430dac204489f8a1a132428e489d8a26147a44dc3f509ea147a2d0c22d0b42147244cc6670d05225e0f482ba912b006c449c34b069a0e32448c6410cce1852447c6370d09094e129888d82da0222445c3c3078a0e3a2c4c54f0b11168634186670b4118f633f863c9113087410d81ab03ad0ec61c7838d07620d7a443c5470c6522161ec83f2910715b42c0c6790b0121c64388610910309f439c487f9046175a2cec6790b391ede3db801a90fb1ae43ef80888c7f19d431f487b90da18ba2ddc1230b761a2c2ba487980fe0e542ad86790bf121de15b82bb02ee043243ac83d068118d631b863490e7119c33ec67d10e319fc318464b8cea192a2e2c54f0b8921be21d818d08cd21b63458688821705c405b810a90d71a3c2dfc6750b7d21a634788678cea187a2dcc54f0b7121962d888638cfe15da334c4ff0a3e19a4345867a90c3218434085470b66184c14d847f07dd218628f852309ee11f423d829b07de217e42385b690bb06c410e485b8cd213fa42cc07f00b6156433b855090af01cc11e45638bd6151603f85450ac521560de829a90a701cc053485185ea072414d484f835a07ea426c4810a45212e0e1829a9093209434048478a96185a422c2cd0ea5210e0c9883e908320f419d483f8676147c41ec5d7107719fc33e48398c76191e3458646906f175441ac68b0b7520ce33a85d88a7b001c03f85390cf2156a29dc0070a7a14ea418c485105f16d4416c6670c8120ae141829c8bbf153c2ef48298cfe1842413c007072a14ec33985fa904b151c2d948238cfe16c2410c1f104350b1e15f82c70da5) (ReplayFast.packedGroup 6 0x48c49f846693ff0f2c27449fd851a0a3c29c44ad8a1212b44fe84fb09f223844fa83fa93fb14240f082c50936194432785c50bea238427e83fa837f06fc2648683905a1a0c28e49fb8a06114429549898a06076443683fb131214aa4cbc41707ee264c1a8887884b7105c21c851f0d0218fc2a5867b06a612bc47789f913ee0fbc26384c309fa13bc1ee895b0c02265c0e28542837f13240df41f7894a127c12d81f693f30d4c2578585890613e41f744b785aa0b5c25b813b0b0a18024fbc3db086a279c28f49f58bea170a088c3d9082210e428d867b0d021a140ec854b0c6a0fc408880cf0ec927ce08388a0910b104444249e9883210e44f4851a93e3159430a49ef8822255a088c43907b2140c228891307fa044423349ed8832244a421c439108527ae41d851e93d31a042a583f693cf1a042a583ee938b1f944e249e58fa60dac40149e387ba0fca4ebc9c313ad27860ae816708cd056e181815b0675277e12782470415056e0ad82d693bb091c2fc49db89aa125a4ecc5fb08e614ea4ebc9d510f205fc187833a93ab098c186833893a707cc25049d1896621e24e7c0f7024d273617282e90e9909be03f85ab04dd196e26683950cb5272e2c0813a9393136429649c78d961f2443c49c58d7e1ef443c49c384d2063c1a043bb87760efc23249c1868e0d0c1f749bf91be1a9a4c6c98d134a21e22b1c2a90ac60aaa4dec1930675163e3ef858e937703a415c49b9862e0c542ad49b78cee17ea4dac53b130526ce2178466807b00fc01e812693630f4c23649af874a0e8c1fb49ad8c0e12142f2835a93570f4c31a846a93530eec1df846a934f0eac1fb43a987e20ea41f949a5868e0d0c1f9430184c60c0419c49a3819e24724d0c45101ed10961ed842f089e10924cfc8d101ed26762a6855b0bc614e41ee83f107e60ea41ad416182be0584297499b87820efc2954999868e0d2442d43138a32114c1894997836a11cc4ad885a8ba71c942e949958aba1a3a4c7c0cf05c6263a2e9c00f0032005c2e9499387b610bc1f84313862614ba4c8c87f0535163e007858e8c8b121c32286430b72211c14f84fd11d1263e48e830513151d0e0de8742931b00fc01e8124931721fc19d48f191e210224c4c36109a6127a4c3c1bd114d261622980f693070c34187853e930311bc255848492ff0f4c29b860292c7146418287c68e3f1d5c38f41bf837e121249ac193030a1c2a478c109078e100a462c25903f1230628c87c6917b031406b8826916b14ac43483fa91070d4c2434857885e10dc30047cb87a20f343cd47c78a0622d23e1c53f0bd20d9a3dfc1e108de126a3ddc4d309411ede257835311e11ec60e188168f37113c22988788edb01440c881288ea30f741f8471f8032005c00786548e3b21ac29647018bae208c42a46dd819e0a72362c13b110603d22c7c0190b1d158e0ef85628d7b183c31786b987ee11b41a783cb0721158e0ee88c486d30ef42b183688d67141415446a1888206340a3469d8e461c7429e423785f201cc11b468b83b60ab4074812c8cff0be442b467980d20f5c0534677850e0a2429d467588e2216a339c283055519c614182a88cdf1f7c1128227001e163e00b864c839b14d429d858f0bf6131c0e644cf847608dc2678019001e0752336c7a1044e003c3d08225044e005c32b466b85f2230200dc6c10035199e36486668cc31a64330465d8d52197232bc6b10cad195635286548c9b1ae43db46378d7a1932315c6c50c6d189e34e862a8c471b3431345d38d42188a22bc6b30ba50d36025834c8743012422b4371878a0dc21b6c3c506d90dbe1e2836e86d30ef41b44367877a0d9a1b2c3bd06c90da61a2836886cf0d141b34365868a0d9200cc0190741003e00783a0802f005c1d0401b8f7e006a333c7c70035198636e801a8cbb1db400d46578f36006a32ac751003519363dd801a8c6f1f0c00d462b8e02006a313c7cb0035188e38f801a8ba71ec400d434d869a006a1a5c34b0035150e2e985428b5b174c2d6459f8ba6167a2c2c5d30b0915ce2e985728aab174c2aa43958c560e5203fc62b00fd001e33080068c13198430443e18ce60f82306c6730ca9164e33985928adf19cc2b745e98ce617a22ffc679117914e633c85388ad319e42b4454d8cee15322f0c6770cb9173e33b85ce80571784015459b8bc2166a2d1c5e10b45157633a855c8be319d42f845598cfe15622e4c67f0b9117d631b86228be718dc2fa41a98cce06a204dc66701351636333864c8acb199c2f944bb8d1612ea212c68b084913fe33784fe8ac319c427f455d8cda13fa2acc66b09fd12ee32b84ba884b189c21243e18c1a0f821cac5ff072906a62c681a88137159404d407f8ac201fa2a6c55900fd14fe2ae807e8057153401540078a7e001a2a1c543000d243e2098962918f0be449a48c5807e243a2fcc3c10bf111de1a4847691270be446343b191260ec242cc03d10b103e60cd80f8909f029446241e580820792079c03f01e5079e02081e687c30d1c1f043d387760f4a1adc34306b513761e084dc88ab0efc22a405b807a016a02cc03d00b1015e01e805686d3010c1b4436780860d9a1b2c04306c903de01f80f681eb00fc07a410d808e043222bc255109d07e602481f883ef01240fb41fb809207ea1e3c3c708ad0d761a5835c86e3)) (q (ReplayFast.packedGroup 6 0x5b40c2827b03d6085410d802f00d60d34083836c830b03a4272893b043601340c286cf0e161c1c37b86fd0e221bd438782cd05d614344214185830a1d743b287350ebe1d6436987530ec613241a980c90a1a27a20c2ca5b14c20614496818714ba248c20c87a2925b1b9436f86eb125a1bba529ca5b0b6e209442385d90d02296452941858dd21e9c0c2892294c70b4c518c1f1056e128415d81771461298606a80c70dc9297e220887294bb296c0c380c7024215dc2bc883b0bb2296252dc2f705da1eb252cc18714ae1ebc3d689278a1a249a52bc2cd067529560f884a094a71b9436f88f50dd522d650f846481cf0d8c281841308a2039c27984f91169294602a841d025106be12b8259035d2446488851a949f070c14480bd053d293628784c30a39276623889d8949703fc0984a49826605ac0974a47848a11b4233809902d214fa522c3070a7d0306060829c94830a6c27d8486947b09f4473408f8126023c235479591c2078427d84988d5705b43b386ab0f2a0b0c3a54a2b84be086a262c50f098a1472506c19306811e563ca8a2b0f1e1e2c355874b0f2a10e420c86ac940306ec14d49d183be077429e487b81d20d8420448278bbe18923c9c1930f23106421c84668f1b27f42ad47898a5e21ec2334787898606d44134785817e033429c46ab8d561e1c3c9471983fe1a1c28f46ab8f2a1e0c3cb816d0ece1aac38c87850f121d2c210c1e10616141428682c505060bbc33881ff0b7a1a1c34a88230a3a147c29689370aca21541d684d50842196a3c3c16d0ece1e5c282878306161e5428686ab0e321e443c3874b141e07fc34a82c50e3a0dac3c687c70f1d07fe14182c50bbe16e42e281ff06711c7628284a5093e076c269871d0ce11b5e43689fa8d5728343ca87970a1a1aac515851e8d571b5c3cb874b02da1d9c34385df0f060afc35547918f2205b43b3874b057e1e0a3c8c6d70f221c6451e89d087bf14441ef8a010a3d27463cb87830d571d2c0b687670f2a1aac3c28789141e0c2c19c833b02f6025412f82830a0a1434520851f119e0eb452285af05360a740d880bb042a1a2c2df868f126e14b40b08421048e2742522c3ad0a0a143441a886d0ce224dc2968161049e10844e84a41850619ec34388350b7219c414d81db0362085251eca41147a1d2a520c16d0ece14143cb4a3d82da1d9c2ea8835148219c451e878294831e0c0b687670506175c4118795141e0a6c14e8025034628f42ea883502da1d9c3ca86ab0f0a1e2415580ab0a8629043cb4a438a3e14741d684310bf529062eb883b0baa21b428689370a5a233c28f842109660eb430041ff855207fc14d4a3f8a1a16f42df883b0d1e147c22e8936947b0c2c3cb4a3b82f2101a3c8c78f02da1d9c3ca86ab0f0a1e243c5874b0f220b045158a39895e070c1a9889b04b528de19c834114260c1c0ca88789457283c3c14a2184d206541a04a0d8f2a1e2c21c878e940320ec30e495d81d20aea491c2cd124623ea494c8fb053623ae06586768d5b033c35686870d0216e42a589068d5b033c461851f0dba13d4494468386a619120b7c0bb026505b63c187910e961e2c47582a50f2a1aac3c28a0f0f1e1e5c21c850d0a3e19ec34381d90b7205b438c82cb0386186c151829b0dae02ec06280d709e213f414385390ada1a0c08182b9057604b412c816f06411a0e3cb878f0f1a257445883fd061e03ca0b6c795141e1e2c3c784390f2e143428f86810a961e443a588eb0d061e1c0b6878d07b20fbc1a78a0c82db1e5c286816d0dae0b340c98a0082db01b408182b9057604c412c816d06411a0e3c784390f2e143428f86810a961ab41b98a2b11de033c36b8103144223e2245c2cb0386122c44d8682941b1a042a5879508720fc406786d700da221c1e58a0c8e3f076c38f48ad915a0a8a48cc3d90872246251ac3d9019e244a439c8730a3d28ce4368936946309741904a2f879a21e2500c439019e147c500868493e327c41c24497892e18c2516c0ab01e528ae3c683d90f1e10e43cb895d0a1a140c28f867b0d021a140ec854b144f18d448783ee8cfb146c33e846491d71e3c51386d70f1610343c6810311d6101c15d825902f20c82514c4a105760adc12e80ff0641289e3c784190f1528961788338897b09f451284e9047207b40f884bd09c1289613e82149447158442d85b90c1e19ec15083f509021482510c2bb03e20dba2ddc5bb0ce5188631089bc9097170c2df85f50d1e212a50fc87107dd286e28a8a1a943b0f641fd4a1b8a2e21e24c0c4f9091122f60e1898090970ff427a87c68c9f10bc21b88bc840312a423782008c4321fc14e45658506212a24bc82907e1080630e86210c7a15942c684870702080424d40e7892e193c32585f50d1e0fec27a89fa81c3038400580e694330f641f883fb142f20a430e4645819e191250ac85b0b5d12b61b184ac94270c24508c1830675283e17782e50e950396098812f033a0392506c4390d021a142a58635122611b405d817b0265218e0c982cd10c5282e4e687828e3f13bc1ec83dd093614e42f383648ba71c7c16585d291230d4c25788ef1122122a504c1cb053d25ce50389730ccd281e09f82da91af0a0446b4a0585060c2c1554645859e070c32284fb09f222b414f4a0386ca17a42fd464583861912500c8e50c6a) (ReplayFast.packedGroup 6 0x1d7c16687a883cb1ba40f282418daa0b1c1c441e58dde1b6437286d30dd61bc437186990d2e1b8407082ef03ca104412086ed06d617da120c4390a1a147c34385df0526103434286350d0218fc33d886d0c8e0dcc280846f06560c6417f82f7056e25c4263835703da235c24480890362090218cc93708be0cf217bc50105fe0cb41878983056e15342f481db0c060d9424e83d30a5211a2149c08b032a0cf417f82b712e222ba0f2c6e508721b4c37586f10a1a0bbc28f86850c6a1a1c2ef867b10da1a0415286db0dc61a6434b86e101c207f414986e705ee112c22784530806101c1b0836b02121bb423783190656069c045819501120cf40f688ec834f11bc28086470a1a21e429f84c309aa12ec2c9849d034e0792195c501061a136c29643198c7e152c263835709120a641fb42f788ce0cb41f1429388721144458832d08cd0a460c6843b07e90846281811588a2045208bc51912c60a2c4ca411587b2045408c81170422244a139c32d10e509c6178889e822b105421c84670c5e18c40ec88290a6604544f74121876a0d7a070c95105260484070426b89fa0cc2090c32b059a1ebc3d6832b059a097c13587ab02421ea2135c1f104361e8c3d384190bee0dac1c386d70f49048616687a30f4e10e420c850d019e0a940d8837303fa14040908181012a09ac1df844f04e2183c2a586810a36147c26484c3098e0a44139899905ed09c628084390832143406789c113da0fdc27e835704e20cc417482f504e6169c2d285ff0b9e1354296824506310cc60b682a084e31a5434685b910760a8428d82f509860bdc139426b8a0210e4286825f04d627044c983f706ae09c43468693107618d428d83bb08ca130c4bf42718a02266c295824709aa09c417bc5ad0c0109ae286860f0a9621b434086330a56146c23284d3098227fa108ca170a65048616687a30f4e106409087a508a228d4438879082430b343d187a708721064067826b0d2a21b42a786bd009a08444ae812084d711bc28082cd0f461e9c21c84190a1a033c12f892d03fa266c135852b0a5a112c17f8403056e0d840ed8211093a191c35e426b88de140416687a70872106428680cf09a6091c26a82f70f2221cc317863105220bd442d8999105220ec13583db1222169c26385fe85ef1e9c21c84190a1a033c12f83730896114c203840301d20f14198851b0a3e130426482f7141613a439c87050df90cc634386810a9e152c09083f701220d6442c432b8362097c3a786a30eaa1d643ae87630eca1d3420c84390a1a0cac19883370e06147c43986f50cf61a04342844b089e114c436863f0c6a1d7c2368403079602641b584970ec1254625b8292925b0114024821a92470764299483f8eb20b343d1429385261bc2382c3d70cd5151e28289b90ab6114c29743e98a361a0431f848907d219a2149c6eb0da61bbc07086e50362143437486d908720cac19883371162147c373867b10da1c1414983e3926e14c428084d312f61bb2149c50d0872147c33d886d11621b9c36d86970dc2112c227840306d61bb4280846f0a5a13541f1854707ca0a4c42d43e387da0f8c1ac8357136e288a382c50d0a3e1a1431a86810c7e19ec43686db0d2e1b8412f887308da112c227845307960264201836b0dda125e280846f0a5a134c12384d509d221e426083a309110fd624b846681c30fd412f821d042a090436c832b0662038436943f587ea097c10e82150482019402481eb0dfe12dc0f481ed0aba022408282b902f205cc18f840701721aac37a80bb139a144c38282cd0f4624643d347058eb224643ae45998b321d9236bc50d022213042748a3509a61b5c30747038a06143422884390f8e1e243468119105227ba37fc763059a1eb237ac7a5059a1d6a367c757059a1e8225bc6cf059a12da2aec655059a195a1fac3f50ab91bce14583110561104637984110ff210543fb44118832104440146f38dca1ba420686e68d9f1da41c4c74d05861b620f5c39707860f140f583888abb1e8c36c84190f4d0fd612f821d042a0904195833101c20fd43ac44b7858e1d221fac25f0482085410e832b0662038436984190eb903860328049059a0afc37086e30db61b540f481ed03e2198404486ed0dd602a40ac810508de0ae437286ef02f205cc18f86f1080e02e435585190a021b9c070828507b20514334885b0aba110c21a867b0b9612dc467432f80da087216ac34706860fd2120c06b043906960ca832f05aa0694120853c82e3064c1688a50821b05c4086469b83e60aea016c12d005a04c2341c6830e360b34368468385960b3c36c461784321c6c15f871684330b2c160876883d700c41af416d8b6e2094423868112f902060b680810e0e1c34379870f0e221bf4177870b0a1a1a6c37f870504b622c4381836b0e1102060408a5b03d6138c10c84410c2e20043d187270a1a0b2c0c6883e8c2f086452d80d50c2e0d3c1c8836d020624b4529861b11f60b3c38d421994b61ffc39887ad01aa0b2c0c6898b054507ae52d87f9101a204427180d5088a151c1a7835307221f4a0eac80d030f106c2578682830b002c00a81d482db07c44aa85f709420aec15b804b04ba05dc04480a1036205b407d80670436094c4a8813281430854050821882db07c42fb82b7094209744aa804b057605dc04482ff14c6))) (q (q (ReplayFast.packedGroup 6 0x20ec47d829b11d60fd2040c7fb0c221ffc3fc89d309ca1e8c26f84d303e6129400981b10fbe0bfc31d86e504820aec514887d02060794034875903a60204449819d0cf118ee17f8727100214340d882d103261d641778a570baa175c43688230a5a13c414d462180e608ea308c7f913a613943ff87a31002137c0f985fd1042073c12082ff0eb21cf443e82ef113e019c34386e50bbe064c52b458b838206cc29d41998b1606622f9c46f0a0a0784255849b0ca2192c2e2868f0be3232447045e9830e1ffa0fbc36b03ed173e2828a048b77076c3dd4565887603541ec840d1255122e177848a895b0b142564293868a0a4a160c2c10ac9169e16689a282cb10e4286851f0cf621b44fd840d03b20f6428184510d02152c1f786850c6a243c3e382510a6605941e0803f08ce119404b83a31209164e30183d28b0b26944ce42d585aa265a2b1c2d113ad0b2616485628abb26a45234551859a188214bc507052d045e28181168a130efc3e543898a060e22116c4a904590b0e16185ba897b01044e844b78a121e52247c3bf0f350a4e1df8292890b103448c447f85f225ca212c7f3138d1076166898e87ff1a7c34e43e3809222321e8c2cf149d08460098210876f134451e4385858224321bfc51113ed0dc616889c286df0bcc350436d895218420f5c1eb11150da628286f286cb283c50543518a2e1092021c04306d10c660258370858f012c1b741ad835a07e212bc25706450a5e207836307b211bc2548353090e18ec32181d90be6211c1ff838107e603a402680bb025d08ce0368133071e213c097422f906e19c20a5c8490a45050e20c843905de1ab2053c46f09521212038c071001600e40178231045e08cc16d80a7076e052c0a1429388a2113c501426b809221da0f2c04b06d9046e0f6831d056d04564f883ee80cb017410e40578236015c0328119058e1bd42cc86ff03ca107408a4211802a223a08cc057107e015c37f80570b32015c032850d02320bfc2fe811d04220ae413581070ab909ae163843903ca107417f82b712e207c40f688d701120174084821d036209ac149874d0e6a132419283648233015c03281e500ae0b1c02b841b0a1a10e408c868d0d2620a441d86350a3e146c26082970e9a033c47787a8852f0b8421c82cd03261e4c178846d08961cd41e584bd03a2073c2ae8107080d046621c829709a629541e080570a1a019418c850109b61354297841b06a20b343a786a302310d4620d87990d5e04663e5811886330c6402b429780ae14342968501052e295418c42978a02139418c850d083613bc280829703e2208410a802f0e9a23fc20d8655039e0a4c39a835305e2279c44f4297859a033c18c889903e2295414b84e504d608540e881cf0576041c32b405780ca1b7c37886d90dde1ba4286811b0da611fc33d86810d0a21b42f8854b0c7e18d42e783d108a21b9c1f186e500ae12dc29640578dbe164c3728439092e114c28686db0d2e1b840fe84d314aa1bb42c2832b09aa11842a68879132e15441a880d700ae0dfc2478384896f164c21c84b68b0b143436f86db0d2e1b843768501065614b437284d50872125c517846c87c71b7c371869905fe17f415b82b912e207c40f6810711ae0224376866100ba1b9410e81b10dd612a4237888287a3173c03286df0dd2046c2c9847f0d0a18d433d886d0de21bbc28686d90db61a5c37085850b4e0bfc187832d061a119c235843d07a20adc43c81f107c5169e2c284d30b4d173e03286df0dd2046c2c9847f0cf621b437786d30db20bbc378850d0862113c2c284d310e60cb42d3c52f0a0229543764593882e1b922c2c5310a560bfc28089030dd912de27783ef06a61baa24bc3d1032a11b223fc6ef0da61b6417786f10a1a1ba428f84390dc910561e8846a87eb293452143e389aa1bb21c4c4510f8e13d41fd4241857605dc15b421184221a6208ec6cf0dc5046e25b824082331bfc0f28293058e0c6441f8353087212a408c846d0c6218cc41485f111de046c1c2411986a6047408c838886cb166437f81e505260b1c18c883f0a1a0d4c21c84a906c90eee286852a871327c447743658a421a042a5863f0b090cde17a81c9054108b621c822d0c210bde414883b129108b62bf85228423004400480130ab90126023804905750796422879c821b0854017821a821309ec02e81d10439019608481e5059a01943d741098eca01960f280650a1a1bfa070c82911d101960f284b705ee079407086cf107e019408686a504221bd446b8971021228ea108c1e505ee043441f841904221d8a086c0e103ca0bdc41f8065059a1eb416686b1107e08b450586ab066e0434440422d907e106436782110dea0e1c46b4065925a1b3c20c83650d561bfc10886f5045a019410e821b007207b41c883d701120e1e18f897084d70b34067873905ea09ac44c422d925a1b3c1168107021215740d581e900d622cc15b422d845a101c15c831f01120f1c03583d70732252a1b2c6ff05a610641b98439139a147c33d86870d020a4c32385df0a9628c44e083190a0211bc1b2874d0d5e0a14067833714460fdc0d881bb08fe072c38f821486cb0c140c9833c866f10641428336821b07243d440b7816e043208ac503022a20fa19bc0cf08720cc218cc761059a1eaa17bc1e5058f1d7416687a68527) (ReplayFast.packedGroup 6 0x84645487ad05ea1ce2092c6ab06ca0b8c3d6411994b61c3c17786fc821b249440f40a18dfa0b9c355408183760732005c0cf059a23da002c505000a1dd406784ef09d61de420c877f087201dc44c40058a020014005872f0ffa140c403810f101e046440d81430f55002e053810f0a06001400582110bee29540f88049056e0aec120825d01d2022405081b103e223fc1b58a55021e13c408c84e504360434026834d0102033c14f85b711ca049420c841b0fa5084600284ef09d61c9c3958731019e106421c889905de1c6a0ebc2ef059d002e05387290bee07c4108804b03ca09ac25082b70482002c12e8089014201ac0eb827b04350b3e27885b30535001600287a30f5a1ea406782cf09de13c40e1829f0b6e211c4f687a683ab217c14f4005874a00140ea87f8874b0e9417782cf0a0213c420587eb0f821b0c3fe86dd104a17643408961088610d440a8a4d0ac5102e002880d074a0bbc00282cf0a06141427881c3053620942ec86810dbe293426388030d7e1ef43f2877913ca158c20f88f0874b2044002c00508321ffc177800508320b3c08783a5104a17644de83c980e21fea1d2c4f105360a740e18678800b064c167810f09e200140e183c9074a0bbc1a085d7104619e414e43c9879200140e182cf021e081433c819309e2111c48f43c9859e050c1d2c7b1000b064c16783a5000a0f24067840b088f0bbc3ff440b89e226441a043c983260e9400282cf09e20a7c2db882511ca18d42ec803d02e21db44d4833f061a0c3c293854d0726164c23543a5859e13c402780cb0252219414f4005800a0b3c1d282ef09de13c41e4829f0b6e211c1d487fe874b064c278829b0b6e209431a85d9137a149c1c9c467074a11aa002c26904c6064c16785030a0a13c4002829b0b6e209447286350bb200f44d489bd061e149c4c1854d08d615bc30183d314a2015405e89ce800b09a41318193059e140c282850109de13c417782ed064e0f2414f85af0b6e16d443688e5108e18d4416803d02e2048c09480e9040e00141c9844711d2174c22588091036102c3ec45d389da11ac29883d3096626b2223c5d308a62784235844707a6182431445d39352157c2a686290c06111c4d840059352174c229848f0a7e00142f0c56f01ed174e235853107a613742f086028793033c3ff43b9860a0ee21e2c54f0bbe0aec15b80e905fe049c19f804d14550f0e1a988e887730b8c19d439d88a2212a1cdc1a30a7908b6228853281a3034415141eb8b1619dc062829c814f1e843f4822d07860f2405381eb09d2097c13e873b0fe21f9c3fa82f109921a6428683c505fe21d43b986e30572040c36b41eb83d61fc21cbc35307b211441b1820107f507ae392875703d61f9c3f482ef014e1ecc35a83b914721f7a08ec2f1037d029e3f4822d07360e741e18397079213a43f887f50eae04742e982bf04fa1dcc39d87050992072413887ed0d0211bc31f8489014e0d3c44387cc8e0b07c44aa4703837a0a8a37fca010a751bd60ca85448de70784153452183a21482019c1d1006608f2375c82707f50db62bb863d06d9190621c864106d91b7e17788ce8daf1f8c0b287de8d9f099c43c46b3857e0a0c18586b28d7b17fc13082670ab50f1646c883d119d08b61e287a10fd21fc426087df0fce1d5c177822d03d707ac3e643c58fda0f141e4849e8d4317242de469d85060afc14d469985e2289441e889e8cf31fec06786ea855f21fc41542a7855e13c415344d18b6a2094416868111b9133e1778164897f1a342964323819e10e420c851b0d0e1a042dc854b121109de281875a843308643a682c50e9108ee1f9885f070908de41a886d0b9e089649f852e82e72704062853882832344516407785de1da2039c22505f20b6416e817300e6004c0a0827700ed08d628687c6835f0cfc0c9833911561b4a03bc237047501ce112801302820be403b807300320b740b9866b064606bc12e8235097d08de112801305f2073c11b82dd035e05cc044423b84761344267466f858a0ce443f82c08ca3014c48d464b904620ec461829c81a3034433b414185f2050445c4643819e0fc231dc0bf0ea1184621c87748b0f19dc52141d38872074a290c0750479137e29782510a550f560c88051024d0c26414883b12210c0e414890883a70bd426481c90a2611344248520830b050416d41638abe15c407b4159937a28cc2ea414785de24a2038c2ef05a21ed43ee86b7038601c40e983030bae0c3418783710a7e07cc34385b9125101c60e182ef05a207f40c9810f0f6a1f7435b84f70a26143c288829b0f1616dc41285870bb21a04506837104be098c132873d00e221e4263843d0a4501c617782ff02b2058c0a3870705f225ac16c82db0282163c03884d111cd01c6112818500e219320a3c44114c2051a038c22310fa089c038858e8607070c17782ff05a21ed43ef87dd0d6e074c2eb8a0d06e2097c13182650e7a0f544128681149a147428f84c1098e1104218870710f2056418183090f161dd417c896d05b619ac50382d9028219fc112866f00e219321eac1c305fe0b4408787df0fba1adc16088fb11a61dd4530878b06361c1c0ac896d05f20b6c3358a0705b20504112866f0c9a1344473807187aa01c20f9c50d149a233c28f84c7086221e2040c1f301020ada0e9c2ef1046)) (q (ReplayFast.packedGroup 6 0x1192308c2ef0c2116ce36e85b28b171aac092816509f506ce40d825d02c905ce35d87e10f721f44404880705de143421c89610cf61a1c340868510da177c2a5863506561c1424b839f0ab614fc0d981c10b1605cc1ee89128653208c414890684ab099419c85d50bae21b441188c910a906b616c82b704aa06b20cbc4df08ce11940b08097812e065a180c9370652119a0adc519050a0b8c1dc830102b6066418280950671012e19f839308d609a44bf4045808a012a394c15301111c961758265067107e615e82d904aa07e238fc18d05e6297a116c809045a1ffa389c265068116ce2d987308e1b14b4298850d08a2202220ac0df0ca9062e0c58414831309a44c1417d82fa062429f40d18b16034202cc05904111c161878a108df7114450e4011877a1f0a004c07302a609ec00880090c6d0d1643681d9068a0e243dc40d181a20a6a376c53f1306098c19f438b91a6247419c81c1071511ce1a9863d1052070c23946e391521d8c17887348dbb1c5417787308c9f048419c4473890e1b5c3db847108e6193a36bc3530c7a20a44b388ee8d87060c23346b5941e04943b1467988a20f640b2870f0fb2205c0c6843b06a6287c233466b88a2230443485328c5311444b1868d0d2620ec2fa85330ffe1cf413887fa8c27070c1a988ac8c230634223460990121ffc38785f788a2109a2d9c72902ca1c9a2c3c2e105f2202405787448a4f1d9436587c90fe6204c3d787330fb62004165881f021a28e440c450b81160222283c6950d1a16e431e8a408a070f643468693105217d451344fb860a0b8c142851910121f1436387ef0ffe258c34a85df0b7217341dc8339123a234c06280d7024113c606e80df0ccd02be22882cb0f8a1b1c3f787ff015e17542eb81d910da208c299885501d2240446440af84ca1144165833906820bfc0ca82b9015e03a449144eb81ba037c31b44e581ba037c32644e385961aec3f087b90fa21fdc51c880489a313142c34449837a099416589d5144a0d0418781950a8a14fc33286770ba216bc412886d0d020eec26284dc888f143452f442787b20b9a057c1bd04ca0b2c2d785d510aa0a8c19c80af050e035c4da4413837a12bc08ec2ef0596047426484fb09a10ece1328986873f143417784390a3e1a1c2dc867b10da0a6c15180af050e035c29c853b0ab6260c229893687170314090422b83ea08aa1c1c19d07c50c860c984eb083210e4421852710e500c6277834f00620fbc1c7854b0796245a017c02f00720e2a13bc00504ee1d9205cc13f01710b9e06a8290859f054c13d42b583e20ad2129c043070509061d98448842703f409741d7825a04cc08081a580ce02220b5c58b1489054e13f819d10a50546081840680d301a420684170fa101a63fb84130f9d005603480148243060c0d2404b80d2022200ac19d0265001600a816b02a20014025812102f2075c40988191002043440f87db0872054c309815483af14143bc877b0eea01dc3bf876f08720554309896082f30dac036897b09c60e3a0aac4ef06a6105c1f7415182a205520b5c92f0a0214143be41558f5e14143b4415182a21ccc4098781021a207c40c82c11092054e275851f087220020a8c6170a0a1c5c3bc877f0ef618440e181d68243142c28285030eed012e37885050da900560258014805b0184016812f04a600d4109404b82a2054c08184090096238c15c840703da07c40bc82c7078e02242c9839f07ae0cbc2708887007204842744153800a05543728a5503e21bc4374805709ca054c377821508720b9a0a8c16b01cb07c42fb81ef00960794120893b0111029e27684af1105005600280a702aa05ac006c1030812012c16388e30572101c12c817903f2022400a800d00d20392053c4eb09e2054c05388010f5e1ccc409881f08720b2c28f86870b720a6c0e18818814f054c0a8848d09d60b3c081840900960dac47182b9080e076c0fa82ff089605e41e38321083e109c22380a70f3e1e6435787a70f5a1e8c3ce825b0f51029e22382cb014d111e277872b0e4e1c8439687310872105c1a989e712c1029e27684f10a0e029c3fc87d3088e2032053c4eb09e216cc0e180a70ff61f544a08439082e1c344a180bb074916ce27881d7053610e421e85af0b6a20943da87fb0f9e21b42a48681095e14c41058a4d13b9141e27684f10ffe205c3ec844783860d4c257882e859f140c40487a50e52200c3fb82cb08720b3c0e1880485cf06c41674151800a1ba4378868302a1054e00282e1021a049408c82110a06012404e81a1020622dc173827b080e06740ba83c7084e054a0d0c80905de1e920b5c5070a02140c40341558de2140437641518dde1b9421c8969059d02862d98686813b22ac36c401b81420bb417186fa8027004400480130d92050c32b4019888e1e8a00bc15102aa05ac04e81a0801f005c0078019003517a61e9846489a3134414d4599808e012c2044005800a1664002881f10021ebc0a188128ba717a440b45078a0e207223fc47f021209ea283c507101516ce2dc8854814f25343a1871280e7029c0394593814e235a007c0a7001d005e05380168033029c00c4253814e094a2b1c0a712a5102e053896e87c7029c1f143a5814e231a173c0a7112509ee053866a8113029c044426b90620a6a12ec81b05de1eaa03bc0770efd) (ReplayFast.packedGroup 6 0x2340ad80ff004605cc044819d0266037c0238199031618aa0ccc379031707a4219417383da10ca023c0ff09d6011c2fe415b80460c64097889701be13ac315834b122a0de2016c1f1020623e447f82b5112e00b41a64151815e00be01783b0815f0e0c098408d813e0374081809f11f2225c06f834c804703ec06e812e800300043d388110e561afc3de87e50eba0bbc057880d0ff2054401181c305de0b2c36086bf0fca043c0a2808d0e820b3c3c788d30b5e20942e385d902b50236286826504e213242d086990d0e0c3c18685df068202340cc41518ff21d74395880d038620443d382ef0596143435f87bd0fca1f4c257841306a6122c28384c70986054440181e507b2103c24f84a506fe184c26981db0bf6180406280d70a5a14ec2cf89d90cee0c14186821f035213fa0a8c103080e0ae422582ff0a5d02be00088110eba1e9c177872b0596143436086bf0f7a1f9440780af101a1fe400681c30956047423788030e820f64073878f059e008e385844500461a1c4b040e7850a1cea057c001101e1d7439587d3058e23e4401880d05661fe2011c2cb0045002627b84f304d5000600087ad0e9a1ac438d87a300121ea4057879d11aa1e940b2836502320b3c10840af83861eb421c850d0d5e1e643cf810f095e105c12d86d714b618c43468197089611440a887a4801300043d687a3087214343a686af0f3e043c00687a508a2059420683650232084452d80730e5e03a429981d910ce18bc34781968003039c2d980e70012123405787590fee1fec3ff8019059611440e1818b009205cc3ee87b50d6e030438382d300020b3c39e40018596112413882550d0e0c3c18685df0001062e28687fb03861fdc22882cb0fba1ed435b81e50f9e12bc24f84d307761a5434685070b7220ec1aa829b0cee0fd2057c0e70012062c02480af0ec61d6c0b283650dc60bcc16786f6815f0b2c057850d099e0bbc21c87e10d761ee44b080c10d0e1c242ef838b13aa1aac2fb8688815f0b2c27d88090d56103430480af059e1d120c5c06903161d7c3a987630eb60d4c21c845107b2140c1f788710601062e03482cb074a062c36487ef0f8a1b1c27d88090fb21824355845107b212bc239861d015e0ff43a280e900e608ac45b84f101120674096418b899e0bbc27140e78012040c47c869b06d6027c15c840705fe112c07387270e621b743968721087224dc1a9841705ee1a32073c0e70eb21adc3da87dd0ffe1394060870681cf02ec073875f0ea61d8c21c893711de211c34940e781760b2c07387d909e2105c173870e81cf0bbc21c89370c961a32004c00d0b66003402480e700121d6435b87b50ffa1f743fb87ff0ff60064165846f0956143406081c3037e1c1c39e815304f605ce355830504422302004c0e7009200243b1875b02ca0b841b286e305e606b445d86f7063e1ca2004c04906320b2c1d28009099e10342c586090b0e22fc0d6831d008a02241eb838e8013202440387e10d761ee40d0850d018210e423784ab037e1c244b0873f0d0e00241c586aa81cf012403481730eb21adc3da87fd0fba1fdc3fd87cf0ffe00640c5846f0956039c1b1850d01821aac26a84db037e1c1c1ef873d085a06ca0b9c173072e1d821d2c817099e20120c5c30500d20b2c0b987fd0fee1fec22881c3031616bc46943978ebe1d4c1cb875a836701cc27283a482e70b2c0b981b3099e205c3ec82b383860a5a057c2eb015d030617682cb124e1a1c011c5df0b720302000c1bd04ca0b2c15981950ab616740008687098a227c28e4001800216e42d18023054511260de850d059611242eb8823107613442e8438b85960e2a204c10308121a6c1a6438b860a0e2a344c0090e7d062617687ff03121a1c49341898b72177c3ee86b70f6a0302068c08b04f50306176817d01a20a24060417d93aa05f419d81890681189e1758702813f040c097812d013e0f8a110c68911a5008e01182208a3b1c144ea850d12c2147421e84310cb621e40ca82b28c3f026423545f78a1a0bbc21c851f0d0e177c0de82b3032a0e7a1c5c2e3050a177c2dc85cd07160cea2b1c45f0675115e22789b285670bac389402f81fe01b42c9821b043a0acc01783d70ac50de622880bb09ca037c06e845706c6286421c84f086eb10ec0c6850d0c22258444c867b0d021a1427c864710da152c31a832b07ee11b4284837906ea276a25fc1b3100d0c062288300888f074439f87d10362201423784a906a6121c31f868104e22022023c047056610ce2c9821a81e707b4152810f00ce0224219831f0f9e1f7435b87b50e0e03cc355443f8eb61d4c3ac86f708a212fa219c1650c11100632a86370c9a17dc313438988a205ec33c8707088e1ffa0cdc593043904de19d8339012a09840cc412b825604da06dc02501b5062e43681d9126e1f641c48808826f066c04440f385da063422883630a320c144b182850f121a543498691087e10cc2ef85cd0bea18d42c6833d05ae10041fd818b026e02c427c80f30ada15c42ff855f09aa090c24e438986c60e22095c067033a04aa292c4f30a4a1262173c43b031a1e2427a82e6897f0d8c0c6843b0c3e1bea23ac47509aa156425f473b942a234a180c16508720c02100c35304011cbe15d88c505710f7e286845112c221cc1ef86850306065431a8879079a)))) (q (q (q (ReplayFast.packedGroup 6 0x77c072804282b7070c162830b12be12ac0b385bd03fe056a100c30b023a1a5449b41ff882e11ca0fac1c3050607844af84ab08de16f42e088230c7a16341c2852512b615620b9c173008507b620b875283d70ef41e087e10df621a429840ff81fe1aea0d9c0010eea1be410c81b308960004228877712b2114c3a4877f087214343b8876b0d4e01dc28f86870bbe0e2c4ea86ab0bee1cdc039865d003a28840f4c50d0872147c34385df13aa16e429f81eb073d06ce0008219036506fe28681bf064a09ca0dfc50d126e1e24346833313d506ce00087490efe10e428687710ed61a9c03b851f0cf61a1c43685df09be1dec0e18a21073d06b61ee892a83531464297838b0d2906864f080968337026403fc07f0b5609b20ccc2ed01aa0abc19d401b861612ac23788e1096e136c46d801b04d21e320c5c46f095607841fc88e10de60a3c07480f5080a15b41b089fd093620e400d4183876200e41c6401b838a006a0b9c45d08b60cfc134820304a505a621b85f882cf12ac4af846f0b7a208c31e838507da121a0adc30b03c212ac4af846f0b7a17042e188350b7e20a431e858d0c6a175434788bd090e126c24c808309660d5c1494157812611b2079c0dd01e5020e297853109ea145428b84db0096060c041414f85e6053a0a8c1830de9053e42089608283251c2964041807e0104153411d85de07fa023c30b008e1d4c0228762808f11441858283099e03fc3e287ef0fb2011c40d8023074903fe01f839d11bd03ee3bb877f099e1d2204bc467012e1192079c0fd0171039e28682ef08721c62072c38106fa080c231833e8087125c4f0804307020df410183cd067e286c230852e815f0bac3808724814b14542fc40a386a620a436b88ef07de06d40e283dd011b001c2b580d8810706542a28a1b10ae11941d183ee80cf0994512404786c6257c4fa86fa808b114421c85030469008e25784730b7a1a3433880230a6100de04a861e805b0aa415580ef0979008e26981db0945006e1ac8486802b01d40ab814f007610a4120400d906a21b42f8400986160c143b3400180021d940008801001200b440e88190f921b2c152800d009a01b43ed82c700ce23e4405400d8002002401686cd01060c6400687db122a0ec400d8039065d00360008801001200b4041880b103a206414b81b10392228c3a34009800220040048023002a1ccc40987af0fe61b2c1528765008e1c440468063014a011407f80f90d36188a004c01500021ccc40987af10021fcc36582a50eca0034405840d015e0f6400087330f5e0b2c40e80a3009a1b3401b8819103e043423781c301ca1e5c1678747023a132400440e58a26039a01bc81d0f921b2c15287db00ce206200ac001100200dc011873310261ebc3f986cb054a1d9400a80af808e1c42011c813081a105c40588d50fb5005601b80011002204c011880b081a0004400803710321ccc3b281c30f5e0b2c40986cd011a207c08680a5015e10e407f8089002a02ec0b682a2814b07d449e408d8002149a011c0230206102406f812e806f000440087650e661ebc40987f30d960a9401b8711008e1034006880a808f10ec06a82ed031a0b2c19485d70c620d0419d886f04d2098c0b48545063618b4142856512560f6c22a40378e6620744098023006e0c640238439103d011e405840d07b20b2c02380bb01be0fc431186190b7224743cb80730c4e1d1a023c80b081a04bc0748047011a1f6a051c4ab1031023640583d9011a18c441483ef069e0e32046c13302f611b41e5838e808f0d8c4a28201103100de08180ae805f067c098401b8b260a0407f83e31495000600082a5005a006c3d587990d5e1d343d487a3005e013403682c70f3a23e403387a4805f00b40418319006e00b404187a50f461ea43d5879d052e06c40e488a30e71006e000802d054a006c3de86bf0eba2034407802f1006011c026806d0fa61fe4033c3630952043c1ec840f06a60a5c1c081bb039617b42f781d9105225141fd83f302ce02ac0a04047800200b400d875d005a00bc18c87f9008e00dc3e94047805a00bc401880d101e0a5c0d881c911461d02017c8f9010601b4163402d809200b4072401b8002006c3b08759005e0184033806d058e1d4c47c8417008e10fa017c01b000201240418319005e00de48a83b1071e00e4273832e805f1d643ad840d0ebe1d843a9843f052e056c0d880ff0335006e000803700da0b1c47c806700c200bc024806902a201b4034806705760f8c15c81ed025a022405d831f0d56006c3048519011a121407987fc806f00bc00080a301060c6401b8068814700bc00080830632028c01bc915046600dc1d840a3800200bc0418049014603ec07f84330b26182408c81e9043a100405284510cf2184438340a5900e111c3fb40a3800200bc041812f026202ec30481190712023638486bb0f72201c3fb83750fa1020e08188f902620b1c1f184070106028c05283c7043a221c1cc803906bd00be000808d005e0184033806d00d2011e000808d0092011c0a8c0e901f603fc044811b0d560c1428c81ed04f208540a8866b0c52073c3264151900e20143fb87d10c6e20240e7864109921cfa023c897008e0f8c096404781ba13ac1bc862a805f00040468319005e01240a88068805f000404683190092056c01780010092) (ReplayFast.packedGroup 6 0xd843be867d08da0cac2278195034d045e31f854b13020fba07fc43906160a0c15f84cf05de03fc07387e10f72258433d86870d0a20d443685df0b7218d42e786b301ca284c415800781ae001a025c74510121fbc36387c506160afc108804b015d03be18582bf050603fc07740f1857e0662077c0f108a20f64016896303d6045c07786950692177c2dc85cd123a035c0ad40f185c6146418582bf050603fc3f087b9016216bc2ea862f123a234c1dc8a130672035c06281950242172c2e485bf0d1a173c00386b280970c2c15f802d01e211440f583d9050603fc41a81d910da0d1435986fb0f8e14c40ed85150a2e134c1278495094e012c3eb881506a605a445a40f58b6e209442385d901b603d201bc07d08a600da021c2a900860aaa0bbc4fd051a0fc41f78359011902c6171851905060c2c41a85c710da173c16b83130a5e02c421186c4815f16bc2ea882b14260314057417389ea019a0b3c4530d85056e28c82e30772193c4694151867e11b4123819a8283035c1ac80d910be0fda07ac3391426099c130897701e9039e06281ac800f001c07a81e312ed00de06088570b5a054419f803704d903960ca833f013211b206cc0d71411010e06080d907e213d4021852d0ae2093c2af40d9818202ac07a856d0ae215a42af80d9049e009c0a040db818a278a003c543000e14e42b880f500fa01e44f085470a2a215a060c3c1077e14c2057c2eb057e16bc2ea882b0d3a0ce406b81b704ce098429e40a388a2103421340a183a2073c32e400d801a00043ae87f9102214343d3872b0ef20b1418587bd0fca0474210828305de1a1c34a80af0dbe258429684b3075a10d429b8659099a2774337409785ba05dc12b4067906a21b4112867280c7068c07780da80b31f14286899880a70c2c11b404b89ba17e433283cf0a89011e0c68441029d0036006874d001a1e8c3d684390a1a00043b48047062a0c5c357879f021e0a0c30b894100961e94228840d07b2025c31781d910da216c37d83bb092226243d5404b801a00043b482830f461eb4286861712821bf402383110f061c6c21c805900e608a418a83170d5e1e643cf810f01e6195c00e87a90386012c3d581f70f3a105c257835303fe018c2ca85ef0896014c201836106fa194428484bd09860314448405384160834029826e80c7105c0ff8631012d012e14181e10956012c2de8649055a21ec3df404b895611bc0e18283104618f4025855880b31eb439c82110142147a025c95b0709011e00687a30f5a10e402587a508a210341ec8235008a1a34349879d105217d431a8046809700343d180010e9a1eb421c850d0e361da435787990f3e043c14186170096112c22780590f52070c03188230c7a20ec1c2851b018a035c26389d90ab2256c20184af06d61e72031c5bd119a19ca02cc7ab03ea1ea2025c50d0506250421c86af0f3e24dc34a86930b8a18d4339895f0ce203a43d581df11421e7420b81a0805b0e74339400d80020034393810f0e621c5421c850d0e2e0c2c30b82ef0a3e19ec3438681106a21b42ef85b90a96173c35989370a5a0cec382869d049e065422f81a30059010e1ec83dd01e900b634f87230a7e15bc01183ff01ea035c4ab4023818a1d42006c00d004600b435b87b50fba1ffc0608758805b0b14185818d087606640a787628047003400087710ed61a9c3bf80c10e91003600681b30dee1c1c011870e801b06cc185800d0ffe143401689370a5a1d6422787ff0fba1ed4162830b0032108408e86870dbe2584259843d08ba17fc117865f03be1372016c7ff06161a5408e8758801b06cc006845100861d6c021804b0ec6112c08786a30e9e1d843af802d00b21d4a016c4390a1a0b141858417005a16f4318849700c6146c340854b0c7e27e2031c45108a6113c1df84c3098e123c30081df0ae60aa4153828f01e9012e229844b058a0c2c08787630a1a10e4351874f00960dcc3af84ab031616f42e0883b0b1a146c3df84c3098e0a4a025c48d08960b1c201404388a2008c40480230d8e1f1422580431036205c02587d900b30dac201404b88a2114c1df82c50616105c1a984af03fe175c2de85ef0c621a342e7867103be05ca021c2c5061607d440b40238616039a006c1b3061600340118763087224dc3468693105217d431a875b081a0f64021804788ca0fbc37d83cb129d008e0d9800d058a0c2c08780230ec6143421c89370d2a1a342ef85c51076019c02089610a360b8417284c10d5603cc3a787610ebe1cd4039865500ea00b43a9836b00c6060c1c784e7047900b620b84af0145008e162830b0ec61d7c49b85f30d2a0d842e289750de50036162830b021e08043e286c70fde008c404840d07b2003440d88170386010c1b98047005a16f42e085c3106a16fc41185490bea18d42ea868f05821bec297853106c20d9c28a851709a617ac02584a30aaa065419a81db00b100b614182c50616173c33880ef01e20774016404781ae0d6411d402d858a00b429c8269032a179c19f83670dd5010e20682c503ca011a006c40d058a0c2c256895f001a16fc2ea860f0c5e1a3c041402384020b141858283015e1d143f786c70f8a06a4355807300020fe440b815b1036008c0fb87d88047056c162830b082e0d4c257802303fe0d842eb85bd0bde18c434685cf0ce2)) (q (ReplayFast.packedGroup 6 0x112c26981ed080e100c3a9875f01d20b1c1a984a107de076c27e82b0800f0054170801d0616043c01d800700d203bc07f860903ca1aac17c804a800f0b8400e82bf05060c2c000810f07f20114021850d08722584073867b0d0e1a1441a886d00b205cc2ef86350d66173c4df899b1256284c072800680870034170801d008a0fe4185803b057e0a0c08787c50d8e1fbc3ec870f102e0d4c07a82f90d5602c42d785d50c1e09f434e882b01b20ee406d81b1017605ec0ad82150d421a2a00ec0010efe1dbc0b284170eee05a43a44015802a1d3400a86b10002003400e840d082e1e943ce806d02f2010c451827d03a2073c10d889503f603f40978085010e04c406e819e808710343d284170f3a1ea40bc87ab08de1eb439c8211113e15fc0d0401d801a0054000876905061eb421c850d0d62043c02187a502ca046452d8211024a01cc00e806d1146054c0e88183112a0c6407c81ef011100763d283d908a21abc3cf879d03ca140c4fd819709a60072021c00d002a00043b482830f5a10e43d4804301aa296c0b6892706620cdc34081b10e72152c47a879d00da228a021c015001a00043b487a905061eb421c850d0dfa010c3ce806d02f21eac237808d04fa228c0d581d10316195a046c7ad0e7208440e484c907d20cc2021c0150dfa003400087690f520a0c3d684390a1a1e643cf835300c2010c0468783024a0c4444e82f706fe19ec340868d0b8e152c31f852d0626232c16b802307de23bc25c813b09f205cc14c85830912131c2a0408d81e601cc32b40618f5a1ce410881c90992227c01cc1170d01007631781d910b61bec248849f0f55005600680fb061600542068417008a1d8c3ad8439003a05140c682f3124e19ec343886d0bbe24dc19e844b04be256401c875300da0cbc0d5892d03a2225201cc75300da0cbc44480350072101c099884f110d0076006875b0dee0074352875300da228c0e881cf0316225200ec75b0ec6143418587350dc6258433d8687106a21b42ef80c1126e14b4225845308be0cf412f824704ce1a8c3a787530ab601b410d8889080e076c00e80e913fa0ac2022c417081a0c2c00682bf004e10e41778961008319ec343886d0bbe158c49b4027861600ec38788090fb201b440b8027114607440e784f10426199a013c7ef0d8e1f1415f830b0e8a084405781c9106a1a74359882503b6176410d825f0671005600680fb061607f400a87630a1a10e4013818d05e61c7c49383bf08a619ec34386810d0a21b42ef86350a5a0cf4236825f0132091c1e586a3008208a40cd4041808201b4197839100722222020c4390a96270428686a30e6a1d4c3af854711e60d4c26480c301a6045c0dc8538804f003400a87630872143407d830b004e1d6c22883d9008a08d43c4868d02f620a43a9891300da05ba013c00d002a1bdc020802700da09f445181ab03a2062c32a4027802a003437b80410ebe1d541fc87630872143407d830b021e01843a986ab141e0d4c1458961004e0bdc1bf867b0d0206fc318868d0b8e152c229852d11960b5c12584b90d461d4c24b82d50a8e02b44e5406181e601cc32a804380c207444514041801a0fe43b1843901f60c2c087873505e22584013867b0d0206fc41a854b089601044e0806d0d4a1a8c3af840701d2040421981db05620a3c0bb40418e6a1d8c21c810f0dc6258434084390a96270435187530ebe0d4c47784c907de045c1ee802503720232013c43912c21a1431a81670d02152c4e0830b0a1a19ec436852d01821a1c2ef88350082236407282470086156c27e89fd1226009c1f7401581f60c2c08782bf00760054286843901fe0bbc4b080530cf500ee0c680f0802b1fbc36387c5001a03ec15f830b021e1c3c00a80ef10121aac01680e900761d1437180af106a076443686b30df61c340ed836109a6125425384be80771b2403984f1025e04b4030812b0cce088c09f82dc802b1c3c364800d01f60fe440b801500da00ec45181d1039e13c41098894807701b43f786c70f8a0afc185810f0e8a1b8c07a80af069e20d444386b309ce259200ac81707f21c3c36487ef0d8e1f1415f8283021e1f641a980f5002a1aac09280b10b5e1754307869d01b20a7450983b901b606ec05d817b032a14e40eb823f0ab5005636480f300e613c4333806100ea074400a8a4900760674044835d04ea0ed447340f58fde1b1c3e282bf06161d1437180af039220d434e80f50b9d03ee00680010efe10e43a4807712c21a1c34086850b7216242a5863f0c6a03ec26786f90eee063406a836f026a1dec47a876f00da05e43be846f0d72068439b827d1146086c0d883a1089a0b7435540fb80021dfc21c800d0e9201dc4b086810c7e03ec3bd8121082e1dbc03681790efa11bc0d081990e6d068603681c9099212241a783ed110e074c27386ab0356086c1d081fb04b20b62090c001001a03ec3bf843900ee258433d86810d0a18d4090873702d201b40ccc8a30142062e06e821282d30004006843912c219ec34086850c6a048439b854b00461a1c2dc886d0ef61dc43b586a70ede0d4c477849707de035c27e8169089624dc0df86ff130505a63548959080e100c0508101058e07bc0d288a2824310e40b3886d0ef614343b8876b0d4e07f40e484c9022e0d3c1ab83530ede221c48a89790796) (ReplayFast.packedGroup 6 0x2242c986610116017442e839e804710e44b086870bbe1a5c36d86e10da21a0c5108066802b10e44b086850c6a1a042a586870bbe19ec436850d0d2e1b6c37089370a5a114c03681fd00ae010419c802301ca091c1cf855b0a9a169400a826c80db10e44b0867b10da24dc22986850c6a1a1c2ef86970db61b84368868313aa0104072806680d3208c325829d086a26da033c39f038207a201dc0cf0326106416180ed05060b3401d40358c3216e448540298ade028c21d8034801b23dc0108128800f064c20c80cf059a295c2a885d50bae176427b84fd05060a1c144886d104620a42bc87c70a5e23a430d800d000e23dc2298029133d011603d8193083210ac09485750af20114319885701c9018e0f8821480c323dc012812880b3015c341405390460c0a025c193059a190c0b384f5005d011628a883510da0aa429684d503cd010e28a830b09b214b434a85df0b8a24cc19f403b861616bc2db8825106a23942ec82a902520cfc121842b040601fa01bc193104a176419f85b70c6a16bc436842f086e106429785310a2a091c01b898c806b03dc14480e6805f05442964025804a0082016c0270f8e14b407b824712ed009e21b85151436215c1238573134214c2010c4fd050e0a2447480210a7214d42b685e306b60dec1bb846b0df62612012c4fd050e0a241e188e906b214e42a9856d00b601e44d0808e801b0d1c1a187b511d21b6a004c419019e064c0b384670dda11442b780090c3218ec48480f70b6e239400540098b72153c1e880f70015001e01f86b700161a5a000c0070eca001c40f8801102610e43d780010f021fcc3e486cb021a0a0c15f80090bae208c41d864b0d3a147c29180d7018a143c2888819004a0b040404009800e20044098009082e1f6c206880b00021e043d782bf021a207c36687f30f921b2c00686870b721a7441581b1017603140168733065e01b45248592801b204c3c087af057e284c21c87f30f921b2c44e851f0a461e5c2878511004e1d1c40c84c7146e097c0068733065e01b40e881cf043605e431181fb01e603f40428087005d0026003810d103e200440984390f5e00043c080350012175c411883b05ee213434e4009857e0a0c21c814101ce1fcc3e486cb142600ec33d86870d0a20d42dc86350d3a20ac0dd80090a760c1c29f81950aba0d0201dc2bf14260a0c21c814101ce1fcc3e486cb149a147c29184f50a22131c49588610c0228dc05d854303761a7444d85b7069e0d4c31a87db001a1ccc443806d079624c4099400d84d2003201ac007103100b615f8a13144205ac08e4027942610e429184c509961af451b402590a213240a54009804a19cc0558008801b098c2124009857e0ce419d8671012a090c1cd4007800e1d74006800700021de43d388110ff2143418586bf0f7a1f940fe810f057e0bbc01a8027101e203438e802d03ca00242d785d50d3a23640d8825f065d0026185883510da0024359402d85de0afc141850d0d7e1ef43f283f900a627942d7860f0cf600b41a9869d10a2036436f8a4d01b60dfc040403585de0afc141850d06161afc3de87e503fa0f641ed83dd1006019c40685af0cf609c452680d90d3a020436f4027857e1434141894105de0c2c23a80350b5e175433d869d1056009c36f8961004a031421a8443039a11dc0d185610b8a1aca01ac283061620d4436885b0d66124c296402d8b5e19ec41583eb12c1009e185833b026e05740b0886b0b9d007617082da802b071c0db8538800f001c3ac80070f4600043ba830b0ffe1ed435b810f05de0a0c15f8047002a1fdc11a86950b721714415829b0552018c2e740158002001c3ba87a3057e0a0c3ff82ef06161f743da86b70ff600542ea867b06720cec5098195147e24cc0f940158f460afc3ff850d00a5001e00a80070e9a0b843d681650f4a00343d4843912c21a1c2dc850d00021da40878283003a01b40bc87ab08de19a401383e5066e0a8439c81b11145009e3d487ad011a228c0d881cf03a20cc432b80bb0425007617087ad02ca1e943d4843912c21a1431a86810a9619ec43688350a1a1abc3cf879d082e0d4c47a80610dfa065c17c844b080e100c3c180e9058e0c441b480098b7614b2003c00d002a0b84000800700121d8c21c816512c219ec41a886d0e920c2c49b844b0eb601b44ac86a502f2101c07481010b2610cc19781ab03b60e8432a81fb06d200d40e882590d5604cc01d82fc8013001c00a82e10002043c004801d02ca1ddc02280fe803b00540038009001a01b4000877f10120c2c15f8045005a1824074812f029a04c2004c373001a0b8400083f9003a143421c89610cf6002415f805280130004006837307f20074170843912c21a1431a86810a961a1c2ef867b10da05e4036877b0efa009c02182ff0012012c39b88a3014208c44ac817505bd012e237843912c21a1431a86810c7e1a1c2dc867b0c8e01b40e484c909120d3c1f68887122a0a8c1e584e706c20cb410d846903b614a424e40438b3205e403682e1126e112c22f8959080e0cf4080825f08660cbc0d583a1014219740fd82fd05f6037c12c81330077052416f4027801a01b400081210df2063406a86b8803b009c3bf4007802a0b8400e830b000e00ec3b181650eb500ee3b1850d0872258433d8681106a21b42a589370a5a))) (q (q (ReplayFast.packedGroup 6 0x97c38384c1085a10f421880110e7a003c17c8033016a038a008c4c50d9d003e3ee86b70e7a01fc17c808b002e04f4205400d86161dd417f86e50ff2064c3ee87b50d6e051c14d898309fa022c205897108221fdc22883fd0c4a07642a7862f011e049a005c30f06161ffc28681930fba1ed435b818900e2002c2d785b7104a21b447285d90d02288436f89610a3a260c21884b5096615bc4fd852b08b2003409180f701660a2442d400d819602f433b83e110b5002e2868193028e0a8c2ab898301960dc413480510baa175c2ed887510da20ec4b08a43087a1314259806f0a56116c04d40078a1a1f743da86b7137a05642ea85d7089e21b4411883b0a5a1b7c4b084b3075a18042fd8147000e06dc0e3800b0a85001e00385fb0cb606ec0e581cd001719dc05e8550800f070c0de865a800700540018811000e0bfc18583050ef21aac00581b1001a1cac00780130e81003e15c80e905de033c16688a3009a003c3858935088a047c3258576801f0be44b583b7030a003a005c30b0ef20bfc17780cf059a186c2db88e50016063c45380911376047a005c2ef104a1a044b084350dbe0eb4186830f138a2934406400785de143436086bf0f7a1f9406782cd0016001c39580110b4e186c41586ab03621de400f874104fa018c407802114ae0ce40c7817f00fe0cac346883b0dbe1304004402185de14342ea85d710da20ec325852d0dbe10d422184d50cb6072c034401f85de0b34008861b00270724406401185de143416685af104a21b42ec86810a5a295c19c86df12c2091c0c7817f075a12cc21a89c4800f0b3417786bf0f7a1f94003861b001b070c406400b8e1624d4222814e801309ec13f867e800f0bbc28682cd0b5e209443685d90d0214b452b89d506e21b7c4b0817f0ab60eb425984350bfd000e00a82cd0002050c20c819300261074355800d000e0bfc185877f00061cc408d85fd057203a400585750aee15e40ec88230bb208b430d834112e2041c0d8825f011201943334003861e0c2c16681430fde1b1c20c80cf00061c3c21d83290bae15dc0be80290015000e1668143019e064c1d98745061a0c3c185841d0d561fbc36387c508320be40088269130615142f2856f003e218c14e804f00aa081410385af0b6e209447288470c6a176400580030c8a00241ab83e710ae286c33a40038832161400180f708a222141c9835a801b00540c9841d0d560b340a1801305c20464108800d05fe0c2c193877f002211fc36e4011859a050c3d882cd02860c2c3bf8193083a1aac06882cd02860c2c3bf830d061e0bfc0c9841d0d5601cc3f786c70f8a106406789830ade183400f829f10fe004200fc6c70f8a008c40b40118a8a07f420c80cf059a0a7c2d785b70b6a076447286350a92002c0b880e9057a076c105801f09560024008843710ae1bec50d8471008203da00fc0e9096212340fc400d823200540c9841d0d56084417582cd02861fbc36387c500261064067800100421b7413e800d03620a540128077058601b40758027035e00b403f8043048619c42de85c30b7e20a447286350d1e04a4025801f10ae150c0dd8816805b0b3406784190326050c13e81b1004e0b0c07587ef0d8e1f1421581290aea20d415481a3102e072c29c85430b220112013c5d50bb220d42bc82a90252076c0268216804b0464108827d019e09ec03188a30cfe0974026806b098204a43ec836d102d003616681430326107435580730fde1b1c3e28419019e00ec3bf827b0212022c33380a9001a00942ea85d70bb217740ec88231052014c2bc8635053e10dc030402580fa0b340a187c50d8e1fbc01d8419019e06bc1238025053e16bc2db886d11ca211c31a852d0016009c02540258326106406782cd09ee13f429686950d1a1a4c2a788290bea18d4005812907520092006c2cd02861f1436387ef00761064067802d08a6019c0d7826d0b52003414f85b711ca211c31a803702cd003620c84fd1192003433b868d06b2038201dc0cf059a00ec485402d859a050c3f786c7019e14fc2a6856f0b4a09b40d785d70bb2019c411857908a2242c14f800b051203da010c2cd02861fbc36387c503261064067802104c606bc2ea85d70bb221b42bc8129009e1ec441489931046014c14f843709ee19dc29684d90bf5008616680cf083200b40a1802108a61ec406782cd00ce0172036c0ed0585019e2ea85d710da208c464829e801b064c20c80cf059a13dc46487890d2a1a3434984370a9e20a42fa86350019017616681430fde1b1c3e281930832033c40b85d300ba0a7c2d785b710da211c31a852f0a62264c04183930149017620c84f7004623243c486070d2610dc4d54021859a050c3d882cd019e106401681430fde1f140c980210506242c2d785b7106a23941648049809e04a2016c2690eda20cc0d74021859a050c3f786c70f8a064c20c80cf0a7e00b42ea85d70bb217740ec88231052014c2bc8635053e10dc005812900460082016c2cd02861b1c3f785450a7e1f140c98419019e06bc40b8023053e16bc2db886d11ca18d40058009086e215c0168a1b08e201061ee885a8047033c27e8677009e0d6409488fd11d1005600086e90dde027400a82ff06160c3c18686d50046015c0248041060a1aaa020c5fd099e1b9c34b86db0dc2046c15c8971020e) (ReplayFast.packedGroup 6 0x83a00cc41908720062007c00f0da5005e28d86870d02177c2a580170dd9004e20c8193087205944b086870d02177c2a7854b06e2283431d82050026049a00cc8f70aee20a4184848107ed005e31d853a800f000c0034013807e058a008c0cd0091001e00086d3000e003e168800b80ae1c52003c007060a1aac1858749061a0c3c17f87630872143400086d3032610643aa874f0d461a9400582b9023617f4074800f0c7218c42a7883b11ee049c28f80c9009a1b8c45181d10ebe195400b81050a15003e0c984190eaa1d3c35186a50f2611443ad89710112022c00f400b8e2a0c14355830b0e920c3418782ff0ec610e42868419001618bc31c863103b2153c2cd8829107618ec28f82f3064e003c3ad845107b227bc1fe811301d22482007c749032610643aa874f0d460fe400783d50049003e07480f7057a15c40ed855f00a20822005c71506161d24186830f0ec610e40c9841900162584343800f0bbe0dc2007c41903260c3418787550e9e1a8c00f400b8eaa1d3c35186a50ec61b8c17986f70ebe034400540078ec6143400086d3083210e40c9878908a21d6c0a786f710861ad417080150e6a1d5435186a5000e003600687490e6a09f40fe80730ec6143436981930f1211443ad84530eaa1a8c007862f0c7218c443685df0a9e20ec29681af0a36091c260807f012204a409380bb01d202e42908654801f09f40fe850d0f12114c225846d0796008c0d780e5002601fc34a82430b8a2334153400d83fa14340c9878908a6046c006862f0c7221b42ef852d035e091c03f808b070e0222006c11b04fa07f4286819308da0f2c01180130d2a1a341e2883b03e2146c26084e909c2089c310827a800f1d8c28686d3083210e40c9878908a6113c3aa874f0d461c54003800d0c5e18e4318883510da177c414883b0a5a06bc28d826904c612cc0078879019a269a006c7630a1a1b4c20c843903261e24229844f002a1d543a786a308da00642ea85d70bb220d4323886d0c7a20ec2cb852d0a3612cc1d383950cb6198c00d89dd09ba01ec008800c80331b4c20c81930ec610e4286878908a60082003c7150ec6143436984190872064c3c4884305ca114c0a787550e9e1a8c01387150ec6143436984190872064c3c4845108a6113c00a87550e9e1a8c23680290baa175c2ec886d105220ec2bc85970a5a18ec28d84b3074e196c00c807b13be12bc00340298da610640c987630872008438a40278c72177c0d7826904c6009600b875e804714342ea85d710da20ec296851b09a62292010c7550e9e1a8c0d780e504c6007e005875e8033106421c845708da002c26384c3012617ec2f08126802f10e428684190ab61604005862f0c6220a441d863b0a3604e426384c306a221e2005c5450c1610e4286845708da002c43c83d309860d4c01c851a8017131c0058938802b143417888428027059c017400f81820b2400784f70a8d003620c846d08ae17542eb85d910da20a42bc8419007a030409483f7135e0d0c006401183be082408982a6801f27f4164400d86f6001a005c3a3074e045a003c3d30c0a180c2ff854d0a2a2722001c00100061b643cf87990d5e1e9c3d180cf083201643d684390d5a0b8408c8211024a0bd400581b1052a003c17f87a9038606ec0e5871b11020edc00384c10472061433640078872143420c89e90a360c2423c83570cf61a042bb863110b6152c003800d07b60f740c885390a86156c3008251049212ea007c4190f5a10e4356829503620464092821100e60bd417080cf0d5e1e643cf800f0e3622041db87a90376072c00884c1098608e411e866d00ea107c32b80a90399004621c850d08321abc3cc879f022227a428d83090f4a11e41ab83530cf61a042bb86310d1a1e7442d854b000e14b429783db07ba06440c0844b0806150c29c836b0c02156c26b87aa801f070c3d4400b80021e9c02c86d908321eb421c86ad02320494108807305ea0ba428680cf0d621abc3cc879f0646014c2de86310d1a002c38d8881001e0bfc00687a90986131c0098011047e0c54128876913f61e9415c8971020e022408486568027033c20c843900a618c40c881570b61004643c8567006a264a007c4c10a1a1abc3cc852d0a5e134c25984e9079611b40c887a9098e123c26d824f0f5619c452a87688017000436c80cf0f4e106402c87ad0872014c34686310b2a15dc28683230d5e1e643cf876d001600343d481870986131c0078245049a137c104820b089e013c23d85fb07ee19dc0ea400f8a8a123c30585e8801b114c0af87908017033c20c843900a615dc3b6868d0a1a0c8c35682f50d5e1e643cf852d0a5e1f1c26984b3089e114c3d2800b030e131c3ce848f09b625ec3d5400b8966033c02985950cb60eac1d783f70c3216e414f82870512002c33b85390a7e194c12389df09b6093c25880550411002e027802a800f10641fb846d0252024c4d7837b07a6016c2aa860a8007000400186e50ff220fc00c87ff0326001c17f830b060a1dd4355800b03620034393800f0e7a07243fd400f857203a4451804d001e1c1c06389270afa047a007c96b05f20edc0c2858e801b0f243ff400b8dca1fe441f80190ffe001c1858775060a1aac186830f05fe1f743da86b700161c9c08d82b901d2003441285d90d02283449386df12c2)) (q (ReplayFast.packedGroup 4 0x14001400f8012043c00887590ebe1d8c3a9875d000e106c1a984390326003c27785010a0a0fbc3b087490c3207c41e240118012005427684ef00261d64351874f0eaa1d7c3b187530e2a1d7402a841b06a612bc21c819302aa045430c86150a960f342a7882d0c6605c400880a70906115c05f8786802b001c3ac4009802a0024000c005000100260048758802b1b4c00280070dc9002600385050a0213bc369874904ee1d84081869b11f21d741b5809f080e1d4c05d80090896105c14886f680270b441668714801b0b340a1400b85a20b34087800a8013037420a400780061d7400187630002000c369841903261d5435286a3087214340078013008e210c00a87890dee0b8450786e308a21d6c003800d0e29001e00184390a1a000436981930832004c3c484510eb6114c225800f1086283c17080070012101c085809705b5002628688430dc6283c02386f70832064c3aa874f0d4a1a8c21c81b104f600243af808b098207140da801680270004001800f0da6001c0d882ff060a0c2c3a587490572004c38a811b0bfa00643ad80b7003a059200cc6a512e2041c2c9808900ca1952009c30b0e920bfc15c80e9056e076c187830d0eaa1d3c351850d00260c9c3af8419087206d400c87850ab60f5402885770af620ec2a4851b08fa) (q (ReplayFast.packedGroup 2 0xc4098003103e00343b2400380061d8c00280070ffd000e001800f0012005400380050a021414352875d00161d843a481930872106450782f30dc60dac4f986f700e61954018838d00be09ea001c2770006004a005c00b0eb21d743b18321000d00563ac800500061d62009c75904ee001a007c00f0023) (ReplayFast.packedGroup 0 0x7000a00043b280030e99001e3d780110e99001600188010de2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717932 : (runProg 6 (evenMask 217) (s1717932,get4 s1717932 0) p1717932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h92 h120 h122 h124 h128
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u116 := (R u128 (R u124 (R u122 Z3089 122) 124) 128)
  have u108 := (R u128 (R u124 (R u122 Z3090 122) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717932 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4139 u106 106) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,Z973,Z2195,Z3670⟩,⟨(R u71 Z319 71),(R u120 Z1227 120),Z2560,Z3876⟩,⟨Z526,Z1555,(R u57 Z3010 57),Z3967⟩,⟨Z765,Z1842,Z3443,(R Z4049 u127 127)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1049 u5 5),(R u37 Z2278 37),Z3721⟩,⟨(R u71 Z366 71),(R Z1313 u58 58),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3900⟩,⟨Z568,(R (R Z1603 u96 96) u127 127),(R Z3183 u58 58),Z3987⟩,⟨(R (R Z809 u96 96) u112 112),(R u101 (R Z1904 u69 69) 101),Z3531,(R Z4069 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1132 7),Z2345,Z3780⟩,⟨Z446,Z1396,Z2753,(R Z3926 u112 112)⟩,⟨Z635,(R Z1632 u64 64),Z3324,(R Z4010 u112 112)⟩,⟨Z878,(R u37 (R u7 Z1974 7) 37),Z3577,Z4093⟩⟩,⟨⟨Z181,Z1184,Z2444,Z3823⟩,⟨(R (R Z489 u90 90) u106 106),Z1500,(R Z2858 u127 127),Z3949⟩,⟨(R u7 Z714 7),Z1765,Z3388,(R Z4029 u90 90)⟩,⟨Z926,Z2086,Z3620,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4145 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,Z991,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3692⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1245 57),(R Z2566 u58 58),Z3880⟩,⟨Z538,Z1559,(R u57 Z3014 57),Z3972⟩,⟨Z772,(R (R Z1865 u108 108) u116 116),Z3458,Z4054⟩⟩,⟨⟨(R u1 Z45 1),Z1076,(R u101 Z2311 101),Z3746⟩,⟨Z387,Z1363,Z2650,Z3906⟩,⟨Z572,Z1609,Z3231,Z3991⟩,⟨Z833,(R u37 Z1910 37),Z3547,(R (R Z4073 u96 96) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1143 7),(R (R (R Z2376 u106 106) u112 112) u126 126),Z3786⟩,⟨Z453,Z1402,Z2771,(R Z3936 u126 126)⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),Z3335,(R Z4017 u90 90)⟩,⟨Z882,(R u101 (R u71 Z2000 71) 101),Z3591,(R Z4101 u127 127)⟩⟩,⟨⟨Z185,Z1199,(R Z2459 u64 64),Z3833⟩,⟨Z493,Z1507,(R u120 (R Z2908 u116 116) 120),(R Z3953 u112 112)⟩,⟨(R u7 Z725 7),Z1791,Z3413,(R Z4035 u96 96)⟩,⟨Z945,Z2126,Z3645,(R Z4121 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4151 u112 112) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,Z2227,Z3708⟩,⟨(R u7 Z340 7),Z1289,Z2606,Z3884⟩,⟨Z547,Z1566,(R u57 Z3111 57),(R Z3979 u127 127)⟩,⟨Z776,(R (R Z1870 u108 108) u116 116),Z3500,(R Z4059 u114 114)⟩⟩,⟨⟨(R u65 Z65 65),Z1107,Z2332,Z3759⟩,⟨(R u1 Z398 1),Z1367,(R (R Z2668 u56 56) u60 60),(R Z3910 u96 96)⟩,⟨(R (R Z597 u92 92) u108 108),Z1617,(R Z3235 u64 64),(R Z3997 u126 126)⟩,⟨Z864,(R u101 Z1932 101),Z3564,Z4080⟩⟩,⟨⟨Z158,(R u7 Z1149 7),Z2388,Z3792⟩,⟨Z457,Z1411,(R u120 Z2795 120),Z3940⟩,⟨Z701,Z1723,Z3351,(R Z4021 u90 90)⟩,⟨Z902,Z2029,Z3610,Z4106⟩⟩,⟨⟨Z285,(R Z1207 u56 56),(R u57 Z2493 57),Z3841⟩,⟨Z512,Z1515,(R u57 Z2922 57),(R Z3959 u127 127)⟩,⟨(R u71 Z742 71),Z1817,Z3427,Z4039⟩,⟨Z952,(R Z2140 u58 58),Z3654,(R Z4129 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4157 u114 114) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1020 u92 92) u116 116),Z2236,Z3715⟩,⟨(R u7 Z344 7),Z1302,Z2616,Z3896⟩,⟨Z558,Z1574,(R u57 Z3118 57),Z3983⟩,⟨Z780,(R u101 Z1891 101),Z3512,(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1124,Z2341,Z3764⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2716 37),(R Z3922 u106 106)⟩,⟨(R Z620 u5 5),(R Z1628 u64 64),Z3319,(R Z4002 u96 96)⟩,⟨Z871,Z1958,Z3570,Z4087⟩⟩,⟨⟨Z163,(R u71 Z1172 71),Z2436,Z3810⟩,⟨Z461,(R (R Z1495 u89 89) u125 125),Z2821,(R Z3945 u96 96)⟩,⟨Z705,Z1732,Z3382,(R (R Z4025 u90 90) u106 106)⟩,⟨(R (R Z916 u90 90) u114 114),(R u57 Z2067 57),Z3616,(R Z4112 u126 126)⟩⟩,⟨⟨(R u7 Z304 7),(R u120 Z1215 120),Z2551,Z3868⟩,⟨Z520,Z1534,(R u57 Z2926 57),Z3963⟩,⟨(R u71 Z751 71),Z1830,Z3434,(R Z4043 u112 112)⟩,⟨Z966,Z2170,Z3663,(R (R Z4133 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4140 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,Z976,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3689⟩,⟨(R u71 Z320 71),(R u57 Z1239 57),(R Z2562 u58 58),Z3877⟩,⟨Z529,Z1556,(R u57 Z3011 57),Z3968⟩,⟨Z768,Z1843,Z3446,(R Z4050 u96 96)⟩⟩,⟨⟨(R u1 Z40 1),Z1051,(R u37 Z2291 37),Z3722⟩,⟨(R u71 Z368 71),(R Z1314 u58 58),(R (R Z2643 u113 113) u116 116),(R Z3903 u90 90)⟩,⟨Z569,(R (R Z1604 u96 96) u127 127),(R (R Z3184 u58 58) u64 64),Z3988⟩,⟨(R u1 Z814 1),(R u37 Z1906 37),Z3534,(R (R Z4070 u96 96) u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1135 7),Z2346,Z3782⟩,⟨Z447,Z1397,Z2758,Z3929⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1666 1) 37),Z3327,(R Z4011 u114 114)⟩,⟨Z879,(R u101 (R u71 Z1988 71) 101),Z3578,Z4094⟩⟩,⟨⟨Z182,Z1187,Z2450,Z3824⟩,⟨(R (R Z490 u90 90) u106 106),Z1501,(R u128 (R u120 Z2893 120) 128),Z3950⟩,⟨(R u7 Z719 7),Z1773,Z3390,(R (R Z4032 u90 90) u126 126)⟩,⟨Z928,Z2119,Z3632,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4146 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R (R Z2221 u108 108) u123 123),Z3696⟩,⟨Z334,(R u57 Z1248 57),(R Z2567 u58 58),Z3881⟩,⟨Z540,Z1560,(R u57 Z3015 57),(R Z3973 u112 112)⟩,⟨Z773,(R Z1867 u116 116),Z3469,(R Z4056 u106 106)⟩⟩,⟨⟨Z61,Z1097,(R u101 Z2317 101),Z3756⟩,⟨(R u1 Z389 1),Z1364,Z2651,Z3907⟩,⟨(R Z593 u92 92),Z1611,(R Z3232 u64 64),(R Z3992 u112 112)⟩,⟨(R u65 Z840 65),(R u37 Z1911 37),Z3550,(R Z4074 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1145 7),Z2382,Z3787⟩,⟨Z454,Z1405,Z2773,(R Z3937 u127 127)⟩,⟨Z682,(R u101 (R u65 Z1692 65) 101),Z3337,(R Z4018 u90 90)⟩,⟨Z884,Z2011,Z3593,(R Z4102 u127 127)⟩⟩,⟨⟨Z186,(R Z1204 u56 56),(R Z2460 u64 64),Z3835⟩,⟨Z496,Z1511,(R u57 Z2919 57),(R Z3954 u114 114)⟩,⟨(R u71 Z736 71),Z1799,Z3417,Z4036⟩,⟨Z947,Z2130,Z3651,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4152 u112 112) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1017 u92 92),Z2228,Z3710⟩,⟨(R u7 Z341 7),Z1291,Z2607,Z3885⟩,⟨Z548,Z1569,(R u57 Z3112 57),Z3980⟩,⟨Z777,(R u37 Z1885 37),Z3501,Z4060⟩⟩,⟨⟨(R u65 Z66 65),Z1109,Z2333,Z3760⟩,⟨(R u1 Z402 1),Z1384,(R u37 Z2703 37),Z3916⟩,⟨(R (R Z598 u92 92) u108 108),Z1618,(R Z3236 u64 64),(R Z3998 u127 127)⟩,⟨Z866,(R u101 Z1936 101),Z3566,Z4082⟩⟩,⟨⟨Z160,(R u71 Z1163 71),Z2392,Z3794⟩,⟨Z458,Z1447,Z2806,(R Z3942 u90 90)⟩,⟨Z702,Z1726,Z3352,(R Z4022 u90 90)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z2034 u56 56),Z3613,(R Z4107 u112 112)⟩⟩,⟨⟨Z287,(R Z1208 u56 56),(R u57 Z2497 57),Z3854⟩,⟨Z514,Z1516,(R u57 Z2923 57),Z3960⟩,⟨(R u71 Z745 71),Z1818,Z3430,Z4040⟩,⟨Z958,(R Z2141 u58 58),Z3656,(R Z4130 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4160 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1021 u92 92) u116 116),Z2238,Z3716⟩,⟨Z360,(R Z1310 u58 58),Z2618,Z3897⟩,⟨Z560,Z1579,(R (R Z3179 u58 58) u64 64),(R Z3984 u96 96)⟩,⟨Z785,(R u101 Z1895 101),Z3515,(R Z4066 u96 96)⟩⟩,⟨⟨Z87,Z1126,Z2342,Z3775⟩,⟨Z440,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2722,Z3923⟩,⟨(R Z621 u5 5),(R Z1629 u64 64),Z3321,Z4007⟩,⟨Z873,(R u37 (R u7 Z1962 7) 37),Z3572,Z4088⟩⟩,⟨⟨Z164,(R u71 Z1174 71),Z2437,Z3816⟩,⟨Z462,(R (R Z1496 u89 89) u125 125),Z2824,Z3946⟩,⟨(R u7 Z707 7),Z1735,Z3384,(R Z4026 u90 90)⟩,⟨Z917,(R u57 Z2070 57),Z3617,(R Z4113 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z1220,Z2553,Z3873⟩,⟨Z522,(R (R (R Z1548 u90 90) u96 96) u126 126),(R u57 Z2927 57),Z3964⟩,⟨Z758,Z1831,Z3436,(R Z4044 u114 114)⟩,⟨Z969,Z2191,Z3665,(R (R Z4134 u106 106) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4141 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,Z982,(R (R Z2218 u105 105) u108 108),Z3690⟩,⟨(R u71 Z321 71),(R u57 Z1242 57),(R Z2563 u58 58),Z3878⟩,⟨Z531,Z1557,(R u57 Z3012 57),Z3969⟩,⟨Z770,Z1844,Z3449,Z4051⟩⟩,⟨⟨(R u1 Z43 1),Z1054,Z2299,Z3724⟩,⟨(R u71 Z369 71),Z1341,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z3904 u90 90)⟩,⟨Z570,Z1607,Z3225,Z3989⟩,⟨(R u1 Z817 1),(R u37 Z1907 37),Z3545,(R Z4071 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1137 7),Z2348,Z3783⟩,⟨Z450,Z1399,Z2762,Z3930⟩,⟨Z652,(R u37 (R u1 Z1672 1) 37),Z3328,(R Z4015 u126 126)⟩,⟨Z880,(R u101 (R u71 Z1997 71) 101),Z3579,(R Z4099 u126 126)⟩⟩,⟨⟨Z183,Z1193,(R Z2456 u64 64),Z3825⟩,⟨(R (R Z491 u90 90) u106 106),Z1504,(R u128 (R u120 Z2894 120) 128),(R Z3951 u106 106)⟩,⟨(R u7 Z722 7),Z1787,Z3395,(R (R Z4033 u90 90) u127 127)⟩,⟨Z938,Z2121,Z3635,(R Z4118 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4147 u112 112) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,Z994,Z2224,Z3701⟩,⟨(R u7 Z336 7),(R u57 Z1250 57),Z2594,Z3882⟩,⟨Z541,Z1562,(R u57 Z3106 57),(R Z3974 u114 114)⟩,⟨Z774,(R (R Z1868 u108 108) u116 116),Z3483,Z4057⟩⟩,⟨⟨(R u65 Z63 65),Z1102,Z2329,Z3757⟩,⟨(R u1 Z392 1),Z1365,Z2657,Z3908⟩,⟨(R (R Z595 u92 92) u108 108),Z1612,(R Z3233 u64 64),(R Z3993 u114 114)⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z3551,(R (R Z4077 u96 96) u126 126)⟩⟩,⟨⟨Z141,(R u7 Z1146 7),Z2383,Z3789⟩,⟨Z455,Z1406,(R Z2776 u56 56),(R Z3938 u127 127)⟩,⟨Z690,(R u101 (R u65 Z1698 65) 101),Z3338,(R (R Z4019 u90 90) u96 96)⟩,⟨Z887,Z2022,Z3596,Z4104⟩⟩,⟨⟨Z187,(R Z1205 u56 56),(R Z2461 u64 64),Z3837⟩,⟨Z499,Z1512,(R u57 Z2920 57),Z3955⟩,⟨(R u71 Z739 71),Z1813,Z3424,Z4037⟩,⟨Z948,Z2132,Z3652,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4153 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1018 u92 92) u116 116),Z2230,Z3712⟩,⟨(R u7 Z342 7),Z1293,Z2613,Z3886⟩,⟨Z549,Z1571,(R u57 Z3116 57),(R Z3981 u90 90)⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),Z3509,(R Z4063 u126 126)⟩⟩,⟨⟨(R u65 Z69 65),Z1121,Z2335,Z3762⟩,⟨(R u65 Z415 65),(R (R Z1388 u89 89) u92 92),(R u37 Z2706 37),Z3918⟩,⟨Z599,Z1620,Z3317,(R Z3999 u90 90)⟩,⟨Z868,(R u101 Z1937 101),Z3568,(R Z4085 u106 106)⟩⟩,⟨⟨Z161,(R u71 Z1167 71),Z2408,Z3795⟩,⟨Z459,Z1469,Z2817,Z3943⟩,⟨Z703,Z1728,Z3359,(R Z4023 u90 90)⟩,⟨(R (R Z914 u90 90) u114 114),(R u120 Z2053 120),Z3614,(R Z4108 u114 114)⟩⟩,⟨⟨Z290,Z1209,(R u57 Z2499 57),Z3861⟩,⟨Z515,Z1518,(R u57 Z2924 57),Z3961⟩,⟨(R u71 Z746 71),Z1819,Z3432,(R Z4041 u106 106)⟩,⟨Z961,(R Z2142 u58 58),Z3658,(R Z4131 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4161 u127 127),Z35,Z35⟩,(R (R Z1022 u92 92) u116 116),Z2241,Z3718⟩,⟨(R u71 Z362 71),(R Z1311 u58 58),Z2620,Z3898⟩,⟨Z563,Z1590,(R (R Z3180 u58 58) u64 64),Z3985⟩,⟨Z795,(R u101 Z1896 101),Z3519,(R Z4067 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1128,Z2343,Z3776⟩,⟨Z443,(R (R Z1393 u89 89) u123 123),(R u101 Z2742 101),Z3924⟩,⟨Z628,(R Z1630 u64 64),Z3322,(R Z4008 u106 106)⟩,⟨Z875,(R u37 (R u7 Z1971 7) 37),Z3574,(R Z4089 u112 112)⟩⟩,⟨⟨Z179,(R u71 Z1175 71),Z2439,Z3818⟩,⟨Z467,(R (R Z1498 u89 89) u125 125),(R Z2829 u56 56),Z3947⟩,⟨(R u7 Z710 7),(R (R Z1759 u106 106) u114 114),Z3385,(R (R Z4027 u90 90) u112 112)⟩,⟨Z919,(R u57 Z2074 57),Z3618,(R Z4114 u106 106)⟩⟩,⟨⟨(R u7 Z314 7),(R u120 Z1221 120),Z2554,Z3874⟩,⟨Z523,(R (R (R Z1552 u90 90) u96 96) u126 126),(R u57 Z2928 57),(R Z3965 u96 96)⟩,⟨Z761,Z1839,Z3437,Z4045⟩,⟨Z970,Z2193,Z3666,(R Z4135 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4142,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3691⟩,⟨(R u71 Z330 71),(R u57 Z1244 57),(R Z2565 u58 58),Z3879⟩,⟨Z535,Z1558,(R u57 Z3013 57),(R Z3971 u106 106)⟩,⟨Z771,Z1851,Z3456,Z4053⟩⟩,⟨⟨(R u1 Z44 1),Z1058,(R u101 Z2304 101),Z3733⟩,⟨Z386,Z1362,(R (R Z2645 u116 116) u123 123),Z3905⟩,⟨Z571,Z1608,Z3230,(R Z3990 u106 106)⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),Z3546,(R (R Z4072 u96 96) u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1139 7),Z2354,Z3784⟩,⟨Z452,Z1400,Z2770,(R Z3935 u126 126)⟩,⟨Z675,(R u37 (R u1 Z1677 1) 37),Z3333,(R Z4016 u127 127)⟩,⟨Z881,(R u101 (R u71 Z1999 71) 101),Z3589,(R Z4100 u126 126)⟩⟩,⟨⟨Z184,Z1196,(R Z2458 u64 64),Z3830⟩,⟨(R (R Z492 u90 90) u106 106),Z1506,(R u128 (R u120 Z2905 120) 128),Z3952⟩,⟨(R u7 Z723 7),Z1788,Z3412,Z4034⟩,⟨Z940,Z2122,Z3644,(R Z4119 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4148 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,Z2225,Z3707⟩,⟨(R u7 Z339 7),(R u57 Z1251 57),Z2600,Z3883⟩,⟨Z546,Z1563,(R u57 Z3110 57),(R Z3978 u126 126)⟩,⟨Z775,(R (R Z1869 u108 108) u116 116),Z3488,(R Z4058 u112 112)⟩⟩,⟨⟨(R u65 Z64 65),Z1103,Z2330,Z3758⟩,⟨(R u1 Z395 1),Z1366,Z2663,(R Z3909 u96 96)⟩,⟨(R (R Z596 u92 92) u108 108),Z1614,(R Z3234 u64 64),Z3994⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1915 37),Z3563,(R (R Z4078 u96 96) u127 127)⟩⟩,⟨⟨Z155,(R u7 Z1148 7),Z2385,Z3791⟩,⟨Z456,Z1408,(R u120 Z2783 120),Z3939⟩,⟨Z699,Z1712,Z3339,(R Z4020 u90 90)⟩,⟨Z891,Z2026,Z3606,(R Z4105 u106 106)⟩⟩,⟨⟨(R Z272 u5 5),(R Z1206 u56 56),(R u57 Z2490 57),Z3839⟩,⟨Z509,Z1513,(R u57 Z2921 57),(R Z3958 u126 126)⟩,⟨(R u71 Z740 71),Z1814,Z3425,Z4038⟩,⟨Z950,(R Z2138 u58 58),Z3653,(R Z4128 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4156 u114 114) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1019 u116 116),Z2234,Z3713⟩,⟨(R u7 Z343 7),Z1299,Z2615,Z3895⟩,⟨Z552,Z1572,(R u57 Z3117 57),Z3982⟩,⟨Z779,(R u101 Z1889 101),Z3510,(R Z4064 u127 127)⟩⟩,⟨⟨(R u65 Z70 65),Z1123,Z2340,Z3763⟩,⟨(R u65 Z424 65),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 Z2710 37),(R Z3921 u106 106)⟩,⟨Z602,Z1623,Z3318,Z4000⟩,⟨Z869,Z1957,Z3569,(R Z4086 u106 106)⟩⟩,⟨⟨Z162,(R u71 Z1169 71),(R (R Z2432 u112 112) u127 127),Z3801⟩,⟨Z460,Z1470,Z2819,Z3944⟩,⟨Z704,Z1729,Z3375,(R Z4024 u90 90)⟩,⟨(R (R Z915 u90 90) u114 114),(R u120 Z2056 120),Z3615,Z4109⟩⟩,⟨⟨Z293,(R u120 Z1212 120),(R u57 Z2503 57),Z3866⟩,⟨Z519,Z1519,(R u57 Z2925 57),(R Z3962 u90 90)⟩,⟨(R u71 Z748 71),Z1822,Z3433,Z4042⟩,⟨Z964,(R Z2143 u58 58),Z3661,(R Z4132 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4167 u126 126) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1047 u5 5),Z2276,Z3719⟩,⟨(R u71 Z365 71),(R Z1312 u58 58),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3899⟩,⟨Z567,Z1591,(R (R Z3181 u58 58) u64 64),Z3986⟩,⟨(R (R Z808 u96 96) u112 112),(R u101 Z1901 101),Z3525,(R Z4068 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1129,Z2344,Z3778⟩,⟨Z444,Z1395,(R (R Z2748 u113 113) u125 125),(R Z3925 u112 112)⟩,⟨Z631,(R Z1631 u64 64),Z3323,Z4009⟩,⟨Z877,(R u37 (R u7 Z1973 7) 37),Z3575,(R Z4090 u112 112)⟩⟩,⟨⟨Z180,Z1182,Z2442,Z3820⟩,⟨Z477,(R (R Z1499 u89 89) u125 125),(R u120 Z2839 120),Z3948⟩,⟨(R u7 Z713 7),(R (R Z1763 u106 106) u114 114),Z3386,(R (R Z4028 u90 90) u114 114)⟩,⟨Z922,(R u57 Z2076 57),Z3619,(R Z4115 u106 106)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1224 120),Z2557,Z3875⟩,⟨Z525,Z1553,(R (R u57 Z2929 57) u58 58),Z3966⟩,⟨Z764,Z1840,Z3439,(R Z4048 u126 126)⟩,⟨Z971,Z2194,Z3668,(R (R Z4138 u106 106) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717932 ok1717932)
