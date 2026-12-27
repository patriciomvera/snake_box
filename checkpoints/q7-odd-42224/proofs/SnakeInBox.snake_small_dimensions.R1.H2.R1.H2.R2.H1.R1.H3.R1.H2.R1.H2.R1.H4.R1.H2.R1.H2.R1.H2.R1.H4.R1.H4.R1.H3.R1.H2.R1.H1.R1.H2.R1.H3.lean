import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2479494 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440925) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 14362894422) (lf 125905692565667) (lf 125905692565667)) (lf 55530505183301) (lf 15772442787)) (node (node (lf 918828892453732493) (lf 3457383) (lf 918828892453732493) (lf 918828892453732493)) (lf 59926403915789) (lf 13758931085) (lf 62129722712165)) (node (node (lf 954846693886673028) (lf 10200973336) (lf 954846693886673028) (lf 954846693886673028)) (lf 12550824099) (lf 134705007206549) (lf 132506789224625)) (node (node (lf 121508719730829) (lf 139649520484396) (lf 121508719730829) (lf 121508719730829)) (lf 35738221977645) (lf 139103053766813) (lf 139104127525053))) (node (node (node (lf 78582687194285503361908741) (lf 3522869) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 100616656707747) (lf 126457259802696) (lf 100616656707747) (lf 100616656707747)) (lf 7822338331541218279556) (lf 8707908163813707907236)) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486540) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 6715326495144419672198) (lf 139648178307096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107989974220161190) (lf 118211661586583) (lf 2007267)) (node (node (lf 14966841503) (lf 17046683700) (lf 14966841503) (lf 14966841503)) (lf 1135012671898730652) (lf 1826911) (lf 1148555360443678942))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 16913129596) (lf 92919941079177) (lf 92919941079177)) (lf 128107132035269) (lf 9076843046387410583718)) (node (node (lf 10403094675) (lf 10470088732) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 1728595) (lf 69826572574823)) (node (node (lf 972861642219094152) (lf 94569274638376) (lf 972861642219094152) (lf 972861642219094152)) (lf 532533) (lf 123709622493337) (lf 16443547861)) (node (node (lf 123708011454621) (lf 105565599039546) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309487) (lf 140202699612319) (lf 925793))) (node (node (node (lf 110511187435657) (lf 3490135) (lf 110511187435657) (lf 110511187435657)) (node (lf 32438747504683) (lf 131956428636256) (lf 32438747504683) (lf 32438747504683)) (lf 1925327) (lf 1925227)) (node (node (lf 46731190542357) (lf 1695879) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 1531274456545771540) (lf 8855513644349823500462)) (node (node (lf 981886983818403986) (lf 138549740404776) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559963) (lf 14967070875) (lf 16980598971)) (node (node (lf 15235080355) (lf 12885549120) (lf 15235080355) (lf 15235080355)) (lf 869299194305052832) (lf 8302034753247350751392) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 15436636262) (lf 125905692565637) (lf 125905692565637)) (lf 55531042086981) (lf 1603340847750594628)) (node (node (lf 1302673) (lf 3244397) (lf 1302673) (lf 1302673)) (lf 90673421238057828838834188) (lf 8707854109071898083468) (lf 62129722662989)) (node (node (lf 47830433718291) (lf 10201096216) (lf 47830433718291) (lf 47830433718291)) (lf 3557187605) (lf 9003002018649834406036) (lf 1085498367919390896)) (node (node (lf 8117414157133615890572) (lf 548916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810925) (lf 139103322218701) (lf 1139548160517701820))) (node (node (node (lf 13221568645) (lf 3473723) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 14227767375) (lf 127005875314855) (lf 127005875314855)) (lf 56630687899719) (lf 1892455)) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 132505178579145) (lf 132507057627309)) (node (node (lf 88520954929301) (lf 100066027552796) (lf 88520954929301) (lf 88520954929301)) (lf 9076653868811560468630) (lf 8191327264458147414166) (lf 2023651)) (node (node (lf 87046201075363972919787536) (lf 13087719478) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 69823216705591) (lf 69825498701911) (lf 1148553160883421374))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 125358553464916) (lf 128104447402121) (lf 128104447402121)) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 12013723795) (lf 11543830572) (lf 12013723795) (lf 12013723795)) (lf 97318524526761) (lf 6107619411) (lf 110621361578709332567638062)) (node (node (lf 32437673631771) (lf 105564391079976) (lf 32437673631771) (lf 32437673631771)) (lf 4362412057) (lf 1008925627905638552) (lf 17114783927)) (node (node (lf 123708011454609) (lf 13893058618) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866527) (lf 9371950412022486253726) (lf 3195139))) (node (node (node (lf 7379454313395251101828) (lf 3342687) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218878664867) (lf 131956697071716) (lf 96218878664867) (lf 96218878664867)) (lf 1053962173398220994) (lf 109412288176133265261609002)) (node (node (lf 46732801187861) (lf 15033171975) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 119311307530437) (lf 1974385)) (node (node (lf 51129237020685) (lf 102266124582956) (lf 51129237020685) (lf 51129237020685)) (lf 9224227824150619963546) (lf 1810525) (lf 16846250171)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (lf 106115624206496) (lf 1013430876934635680) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 1026915284316102788) (lf 17046683715) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125908377215173) (lf 130307766132963)) (node (node (lf 1433735) (lf 3309935) (lf 1433735) (lf 1433735)) (lf 130304812884139) (lf 909391) (lf 110016824881924623630434348)) (node (node (lf 100615582834835) (lf 13892780056) (lf 100615582834835) (lf 100615582834835)) (lf 3691307031) (lf 1761367) (lf 1007699)) (node (node (lf 10805829783) (lf 1695796) (lf 10805829783) (lf 10805829783)) (lf 139101174472891) (lf 121510330736797) (lf 8523735135))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 15033172047) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8486466157489704943750) (lf 1612349146650951718)) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 132506252353737) (lf 139104127393965)) (node (node (lf 119307817394327) (lf 109961632350236) (lf 119307817394327) (lf 119307817394327)) (lf 450613) (lf 9076798001593970114710) (lf 2056403)) (node (node (lf 106113677910169) (lf 116560447045686) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 123710025195735) (lf 8523849793))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289417) (lf 139652204838996) (lf 128104984289417) (lf 128104984289417)) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 7748434236364146507923) (lf 12214919222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 14295916691) (lf 140203907735783)) (node (node (lf 102815008792731) (lf 11274936360) (lf 102815008792731) (lf 102815008792731)) (lf 11511056562061215858712) (lf 8255168603) (lf 2056315)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 9371810785588751483038) (lf 123710025212113) (lf 3326211))) (node (node (node (lf 42334217805837) (lf 3391845) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361715875) (lf 138553901154406) (lf 129204361715875) (lf 129204361715875)) (lf 7315628109) (lf 15906726059)) (node (node (lf 117108257235091) (lf 16107044871) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 117112149942421) (lf 132507192107217)) (node (node (lf 103914654638235) (lf 109962706092076) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 68725987057693) (lf 8389615709)) (node (node (lf 24741763391493) (lf 138551351017536) (lf 24741763391493) (lf 24741763391493)) (lf 680003) (lf 6778806307) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 116561655005256) (lf 56628540137507) (lf 56628540137507)) (lf 117111747289221) (lf 130307766132901)) (node (node (lf 927837191354318982) (lf 3457393) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304812884133) (lf 1958095) (lf 139104127639781)) (node (node (lf 118209782161559) (lf 125354526933016) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 1540282755446259734) (lf 679987)) (node (node (lf 12819095707) (lf 15301640244) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 8265136760400524181660) (lf 140204578693311))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 15436734566) (lf 22542605918217) (lf 22542605918217)) (lf 1477224663142154248) (lf 128108608413863)) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 8855446076609906966728) (lf 9298226494919463764140)) (node (node (lf 119307280490633) (lf 125354795368476) (lf 119307280490633) (lf 119307280490633)) (lf 450601) (lf 123709622509769) (lf 1728691)) (node (node (lf 106113677893785) (lf 126456051843126) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372703) (lf 123710025162911) (lf 8523751521))) (node (node (node (lf 92919001325701) (lf 3359063) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 138552827412566) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1679555) (lf 132506789159081)) (node (node (lf 46731190509587) (lf 1597575) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833321) (lf 8043744303020015894674) (lf 131407411994799)) (node (node (lf 120409073868947) (lf 123156577386536) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665754) (lf 16846135515) (lf 8255135803)) (node (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (lf 532529) (lf 123709890961617) (lf 3482023))) (node (node (node (lf 112710479126669) (lf 3539301) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053944579064422562) (lf 139654889193596) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15906513101) (lf 15772442795)) (node (node (lf 117108257235077) (lf 17046757502) (lf 117108257235077) (lf 117108257235077)) (lf 3959840787) (lf 134704738771141) (lf 132507191877809)) (node (node (lf 103914654638229) (lf 117659287601196) (lf 103914654638229) (lf 103914654638229)) (lf 33539064504349) (lf 139103322218715) (lf 139105067180221)) (node (node (lf 55528357404677) (lf 1597519) (lf 55528357404677) (lf 55528357404677)) (lf 1728707) (lf 15772459235) (lf 3326223))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552453) (lf 15033172035) (lf 95119098552453) (lf 95119098552453)) (lf 55531042054213) (lf 8634112179769926238370)) (node (node (lf 918828892453707908) (lf 3506535) (lf 918828892453707908) (lf 918828892453707908)) (lf 90671650296583557193433100) (lf 15906611405) (lf 62129722712109)) (node (node (lf 954848892909928580) (lf 100065759117336) (lf 954848892909928580) (lf 954848892909928580)) (lf 12550824083) (lf 134704470204565) (lf 1085498367919587536)) (node (node (lf 8117288054694580748428) (lf 12214255668) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977629) (lf 123709890928845) (lf 1139548161054703836))) (node (node (node (lf 9463472261) (lf 3309881) (lf 9463472261) (lf 9463472261)) (node (lf 127004935774371) (lf 131954818023496) (lf 127004935774371) (lf 127004935774371)) (lf 8412634141899923931268) (lf 9003056068993060733092)) (node (node (lf 9731940489) (lf 3473779) (lf 9731940489) (lf 9731940489)) (lf 8707709974640019669132) (lf 53331750363153) (lf 132507057823917)) (node (node (lf 7895918115861830975622) (lf 92369446043676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107989974220161174) (lf 135804653068487) (lf 2007251)) (node (node (lf 8191210140627843104918) (lf 102266795671606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429847708) (lf 53332690034775) (lf 1148555360443678910))) (node (node (node (lf 1237127) (lf 3440973) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 17046683727) (lf 128104447402149) (lf 128104447402149)) (lf 114912455598217) (lf 9076870068535266164902)) (node (node (lf 12013707411) (lf 11274616839) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 5839167571) (lf 62129856897071)) (node (node (lf 972865490711134344) (lf 11274715176) (lf 972865490711134344) (lf 972865490711134344)) (lf 3557105689) (lf 119311307448473) (lf 138554908639444)) (node (node (lf 106113677861009) (lf 13087752250) (lf 106113677861009) (lf 106113677861009)) (lf 105015911309471) (lf 140202699579551) (lf 925761))) (node (node (node (lf 110512261177481) (lf 3539287) (lf 110512261177481) (lf 110512261177481)) (node (lf 32438613270563) (lf 138553498501216) (lf 32438613270563) (lf 32438613270563)) (lf 1794243) (lf 7449976939)) (node (node (lf 46732801155093) (lf 14227767303) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607913) (lf 1531270608053633044) (lf 9372026984762365821102)) (node (node (lf 981886983952621714) (lf 139649252048936) (lf 981886983952621714) (lf 981886983952621714)) (lf 7010609527555859234970) (lf 14698569883) (lf 17114816747)) (node (node (lf 12013887651) (lf 13893107776) (lf 12013887651) (lf 12013887651)) (lf 106115624304816) (lf 1013431976714764448) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 16107044931) (lf 774711505958748292) (lf 774711505958748292)) (lf 55530505150469) (lf 1603340847750594596)) (node (node (lf 1433745) (lf 3162479) (lf 1433745) (lf 1433745)) (lf 90673421238059478307602444) (lf 663631) (lf 62129722662957)) (node (node (lf 47830836387863) (lf 13087473688) (lf 47830836387863) (lf 47830836387863)) (lf 3557072917) (lf 9002984002601856041108) (lf 1085498367650955440)) (node (node (lf 4228112411) (lf 1597492) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 123709890863261) (lf 9335178535360133824700))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360931) (lf 14228774996) (lf 100617059360931) (lf 100617059360931)) (lf 127008023060679) (lf 1612349146651181126)) (node (node (lf 10805715081) (lf 3187075) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 84122774184073) (lf 102265050841116) (lf 84122774184073) (lf 84122774184073)) (lf 4362526773) (lf 9076798002144061571222) (lf 2023635)) (node (node (lf 88521357631641) (lf 109963377180726) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705583) (lf 69825498701855) (lf 9408965512754617893054))) (node (node (node (lf 40133315338245) (lf 3342673) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318121808009) (lf 126458065109076) (lf 97318121808009) (lf 97318121808009)) (lf 7969930299079227113608) (lf 128108608659625)) (node (node (lf 14161207443) (lf 425991) (lf 14161207443) (lf 14161207443)) (lf 106114751783085) (lf 5839151123) (lf 132507192090855)) (node (node (lf 32437539397651) (lf 11274838056) (lf 32437539397651) (lf 32437539397651)) (lf 532521) (lf 977398781112287384) (lf 16577781975)) (node (node (lf 7084274890716363292816) (lf 116560715481146) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551833775) (lf 1843297) (lf 3227907))) (node (node (node (lf 7379454317793767399558) (lf 3490145) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 1679437) (lf 16040960235)) (node (node (lf 46732801122309) (lf 15033491552) (lf 46732801122309) (lf 46732801122309)) (lf 8855234388183685070992) (lf 119311307530389) (lf 7584211025)) (node (node (lf 85837127663781805736280084) (lf 105564659515436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9224218816401005428890) (lf 51133398294557) (lf 16846119099)) (node (node (lf 55528357404707) (lf 125357211287616) (lf 55528357404707) (lf 55528357404707)) (lf 106115489988768) (lf 1859683) (lf 3293449)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 17047249022) (lf 1368103) (lf 1368103)) (lf 117111478853765) (lf 130307497681061)) (node (node (lf 1433759) (lf 3342703) (lf 1433759) (lf 1433759)) (lf 103915728511141) (lf 1712335) (lf 132507057873125)) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (lf 105015642841255) (lf 1540282755446358086) (lf 1007667)) (node (node (lf 12819112095) (lf 14227767348) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 139103053717661) (lf 8523735103))) (node (node (node (lf 13221666949) (lf 3375433) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 15034081376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1646665) (lf 131407277777123)) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 123709085524113) (lf 9298240007368016167084)) (node (node (lf 119307280507017) (lf 13892812828) (lf 119307280507017) (lf 119307280507017)) (lf 4362526761) (lf 123709622509781) (lf 2056371)) (node (node (lf 123705863954585) (lf 117659958689846) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 140202833862875) (lf 1040497))) (node (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 123159664394326) (lf 792726454291169416) (lf 792726454291169416)) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 14698602707) (lf 132507192058031)) (node (node (lf 120407194837147) (lf 13892911144) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 104576584825608357357961242) (lf 8389615675)) (node (node (lf 87650737709102135901454371) (lf 126456320278586) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9371806279240076607646) (lf 123710025212065) (lf 3350935))) (node (node (node (lf 9887797121270329483268) (lf 3424613) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 837765199746654370) (lf 139653412798566) (lf 837765199746654370) (lf 837765199746654370)) (lf 100344827939109294114897932) (lf 16040943843)) (node (node (lf 117108525670547) (lf 16107233392) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 121510599237829) (lf 132507192107185)) (node (node (lf 103914386186389) (lf 11543371820) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026797) (lf 51132995575837) (lf 8389501021)) (node (node (lf 55528357437477) (lf 139650862661696) (lf 55528357437477) (lf 55528357437477)) (lf 811075) (lf 7181492323) (lf 3211535)))) (node (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 117661166649416) (lf 56628540203047) (lf 56628540203047)) (lf 125907840311429) (lf 134705543946405)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (lf 130304812884109) (lf 1712209) (lf 130307900350637)) (node (node (lf 100615985488019) (lf 126454038577176) (lf 100615985488019) (lf 100615985488019)) (lf 135802505322663) (lf 122610110881991) (lf 1666398938913718322)) (node (node (lf 14966579355) (lf 15435874356) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 9298167940976811344028) (lf 140204310388927))) (node (node (node (lf 188423) (lf 3490121) (lf 188423) (lf 188423)) (node (lf 2751782921) (lf 16107044943) (lf 2751782921) (lf 2751782921)) (lf 1477224663142137864) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 8265082710607389065360) (lf 9298240007367613317292)) (node (node (lf 720660063086346376) (lf 126454307012636) (lf 720660063086346376) (lf 720660063086346376)) (lf 450585) (lf 123709622509721) (lf 9224480056518695862450)) (node (node (lf 123705863938201) (lf 131953610063926) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117047) (lf 140202833862815) (lf 1024113))) (node (node (node (lf 110511187370117) (lf 3408215) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044931881915957384) (lf 139652339056726) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1794253) (lf 1080992019110461640)) (node (node (lf 46732801122323) (lf 13422362631) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 1744981) (lf 140203773485231)) (node (node (lf 837756402579759250) (lf 125355600674856) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550600218) (lf 14832853147) (lf 17114833147)) (node (node (lf 15235063971) (lf 12885450816) (lf 15235063971) (lf 15235063971)) (lf 106115691421873) (lf 123709890896033) (lf 3490053))) (node (node (node (lf 112711552868493) (lf 3359079) (lf 112711552868493) (lf 112711552868493)) (lf 1417261) (lf 14027432077) (lf 16846250155)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (lf 12550856883) (lf 134704738771093) (lf 132507057856721)) (node (node (lf 103914386137229) (lf 123156845821996) (lf 103914386137229) (lf 103914386137229)) (lf 68723570860085) (lf 123709890977949) (lf 139105067049149)) (node (node (lf 55528894275589) (lf 1695939) (lf 55528894275589) (lf 55528894275589)) (lf 1859779) (lf 15369789603) (lf 3522835))))) (node (node (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 15033983072) (lf 125905692598437) (lf 125905692598437)) (lf 46734143692805) (lf 1876069)) (node (node (lf 9961593105864873607174) (lf 3539303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307651620) (lf 14832738445) (lf 59930565189677)) (node (node (lf 954848893111279748) (lf 102264782405656) (lf 954848893111279748) (lf 954848893111279748)) (lf 837769598262853778) (lf 9003002018649834406084) (lf 1085498367919587504)) (node (node (lf 8117414157133615939732) (lf 12482723892) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221912093) (lf 139103322218709) (lf 1139548161054703804))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 138551887888456) (lf 100617059377319) (lf 100617059377319)) (lf 8412670172895966150788) (lf 9003074083391570215076)) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488437388) (lf 101553901350691461298487312) (lf 139104396091597)) (node (node (lf 7896026205551422750854) (lf 94568469331996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1107986125593821334) (lf 122609976533143) (lf 2007219)) (node (node (lf 1318945) (lf 105565330604086) (lf 1318945) (lf 1318945)) (lf 1135012671898615964) (lf 69825498701915) (lf 1148555360443547838))) (node (node (node (lf 1368199) (lf 3178833) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 17047347326) (lf 97318121824393) (lf 97318121824393)) (lf 128107668906181) (lf 9076870067985174806694)) (node (node (lf 14161191059) (lf 11275395112) (lf 14161191059) (lf 14161191059)) (lf 35737416605737) (lf 6107603027) (lf 69826438324327)) (node (node (lf 972865490711117960) (lf 100066832859176) (lf 972865490711117960) (lf 972865490711117960)) (lf 434217) (lf 123709622395033) (lf 17114783975)) (node (node (lf 123705863905425) (lf 109963645616186) (lf 123705863905425) (lf 123705863905425)) (lf 140200551866551) (lf 8265145767599913156766) (lf 794689))) (node (node (node (lf 110512261243017) (lf 3473755) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831877675) (lf 139653010145376) (lf 58827831877675) (lf 58827831877675)) (lf 1925315) (lf 7315742763)) (node (node (lf 29139004465157) (lf 14228185172) (lf 29139004465157) (lf 29139004465157)) (lf 132503030800529) (lf 1531274456545656852) (lf 9372026984762097385646)) (node (node (lf 1286173) (lf 11543150636) (lf 1286173) (lf 1286173)) (lf 9224227824150620029098) (lf 16846119067) (lf 17114816731)) (node (node (lf 15235113123) (lf 116561118134336) (lf 15235113123) (lf 15235113123)) (lf 106115624304800) (lf 1013431976714698912) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 1026915284316102818) (lf 16107724912) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 117111747322053) (lf 1603336999258325028)) (node (node (lf 1695889) (lf 3211631) (lf 1695889) (lf 1695889)) (lf 103915728511147) (lf 647239) (lf 68726792429613)) (node (node (lf 47832446984211) (lf 109961363914776) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 9003002017000365523092) (lf 1085497268139327664)) (node (node (lf 6375596055) (lf 13422362676) (lf 6375596055) (lf 6375596055)) (lf 106115557187757) (lf 139103322218653) (lf 1139544861982818492))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 14362001487) (lf 127005875298467) (lf 127005875298467)) (lf 7896134315035445444742) (lf 1612349146651181094)) (node (node (lf 11879456905) (lf 3219847) (lf 11879456905) (lf 11879456905)) (lf 11879702699) (lf 123709085556881) (lf 139104127590573)) (node (node (lf 119307280507029) (lf 105563585773596) (lf 119307280507029) (lf 119307280507029)) (lf 3691421737) (lf 9076770979996205891734) (lf 2023603)) (node (node (lf 106113677910173) (lf 12214460470) (lf 106113677910173) (lf 106113677910173)) (lf 96114251527134608588390430) (lf 69825364418591) (lf 1040509))) (node (node (node (lf 40133852209157) (lf 3375445) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104984289445) (lf 131955623329876) (lf 128104984289445) (lf 128104984289445)) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 12013756563) (lf 1105972) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 14430150867) (lf 140203907735787)) (node (node (lf 50031738724379) (lf 13087604776) (lf 50031738724379) (lf 50031738724379)) (lf 532505) (lf 1008925627905540248) (lf 16577781943)) (node (node (lf 8264866511433774596240) (lf 117660227125306) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833759) (lf 12986944728738600452128) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 129204227498147) (lf 139653278580836) (lf 129204227498147) (lf 129204227498147)) (lf 7315529805) (lf 15906726115)) (node (node (lf 83418980732527781374738436) (lf 15301927012) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855301943827497320592) (lf 121510330785989) (lf 13577312605488510795824)) (node (node (lf 85837127663780156267462668) (lf 11543273516) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 9224227823600260169882) (lf 53332555767885) (lf 2072701)) (node (node (lf 55528894275619) (lf 126456722931776) (lf 55528894275619) (lf 55528894275619)) (lf 565315) (lf 6913040483) (lf 3326217)))) (node (node (node (node (lf 1597603) (lf 3440941) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 13422420040) (lf 56628003282983) (lf 56628003282983)) (lf 125907571875973) (lf 125909316706469)) (node (node (lf 1695903) (lf 3375473) (lf 1695903) (lf 1695903)) (lf 130304007577765) (lf 1695943) (lf 139104396091627)) (node (node (lf 100615985504407) (lf 117657945423896) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841239) (lf 1540282755446358038) (lf 811091)) (node (node (lf 14966595743) (lf 14362001460) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 139103053652125) (lf 14093884496544365527102))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 15301640271) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1477224663142154308) (lf 131407277777095)) (node (node (lf 14027202705) (lf 3383707) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 132505178546321) (lf 8855504637150434525356)) (node (node (lf 88520954912905) (lf 116558702215196) (lf 88520954912905) (lf 88520954912905)) (lf 4362526745) (lf 119311441764553) (lf 1859795)) (node (node (lf 123708011454623) (lf 123157516910646) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117051) (lf 123710025195679) (lf 1040481))) (node (node (node (lf 84122371432581) (lf 3490133) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915957412) (lf 126458199326806) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12175328519692063703106) (lf 132506789388457)) (node (node (lf 15944596496403) (lf 12885426183) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 14430134419) (lf 140203907735727)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 94902964506261946789871642) (lf 14967087323) (lf 8523833403)) (node (node (lf 11208532131) (lf 131953878499386) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 123710025179345) (lf 3391749))) (node (node (node (lf 95117487743109) (lf 3457381) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053937981860438178) (lf 138554572243056) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027432133) (lf 16846282987)) (node (node (lf 86321931657349) (lf 16912539772) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 134705007239381) (lf 132507192074449)) (node (node (lf 121506572230805) (lf 13892943916) (lf 121506572230805) (lf 121506572230805)) (lf 35738222026781) (lf 68725718556701) (lf 14020088513050138345532)) (node (node (lf 55528894308389) (lf 13422362691) (lf 55528894308389) (lf 55528894308389)) (lf 1614019) (lf 6913024035) (lf 3244303)))) (node (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 123158724870216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377182341) (lf 9003074085041039229124)) (node (node (lf 3288473609) (lf 3359091) (lf 3288473609) (lf 3288473609)) (lf 6936768500368374268044) (lf 53331750395977) (lf 139104127639725)) (node (node (lf 118209782145171) (lf 131951596797976) (lf 118209782145171) (lf 118209782145171)) (lf 135802505322647) (lf 122610110881943) (lf 2023669)) (node (node (lf 12819095703) (lf 16107044916) (lf 12819095703) (lf 12819095703)) (lf 139100905906333) (lf 9298154428528259072156) (lf 140204310257855))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 16107823216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 119310502125765) (lf 9076870068535266394278)) (node (node (lf 82814444134824463330082835) (lf 10200743943) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 131951865233436) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362510377) (lf 119311441666201) (lf 16980549861)) (node (node (lf 106113677893777) (lf 138550679928886) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117039) (lf 140202699612375) (lf 1024097))) (node (node (node (lf 110512261111941) (lf 3424599) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044931881915941000) (lf 125359358771296) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1925325) (lf 1049465172316979368)) (node (node (lf 15944596496389) (lf 13422878792) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607917) (lf 46734814781461) (lf 140203773452463)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178115550791936065562) (lf 14967070931) (lf 16980599019)) (node (node (lf 11476983971) (lf 13087801408) (lf 11476983971) (lf 11476983971)) (lf 106115691421857) (lf 123709622460577) (lf 3514795))) (node (node (node (lf 918820095555379332) (lf 3408231) (lf 918820095555379332) (lf 918820095555379332)) (lf 59926403964965) (lf 14832738501) (lf 9224444023324234498218)) (node (node (lf 702645114753925252) (lf 92369177608216) (lf 702645114753925252) (lf 702645114753925252)) (lf 12282388643) (lf 134705007206597) (lf 132507057856689)) (node (node (lf 121506572181645) (lf 126455380754476) (lf 121506572181645) (lf 121506572181645)) (lf 33539064438813) (lf 139103053766869) (lf 139104664527037)) (node (node (lf 95119098552483) (lf 14227767363) (lf 95119098552483) (lf 95119098552483)) (lf 1613893) (lf 15772475619) (lf 3195157))))) (node (node (node (node (node (lf 1204357) (lf 3522851) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 15302418532) (lf 125905424130181) (lf 125905424130181)) (lf 55530236715013) (lf 59930162520101)) (node (node (lf 1187975) (lf 3441003) (lf 1187975) (lf 1187975)) (lf 90673421238059478307651596) (lf 15906480269) (lf 68727060930661)) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (lf 3557187621) (lf 8117540287063797563540) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939724) (lf 12885426228) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33538661785629) (lf 123709890928797) (lf 1139548161054572732))) (node (node (node (lf 11074084997) (lf 3440955) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 139651399532616) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 9003074085041038983332)) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (lf 4228243495) (lf 123709085556937) (lf 139104396091565)) (node (node (lf 1253401) (lf 10469408796) (lf 1253401) (lf 1253401)) (lf 1107989974220062870) (lf 9076798002144061571270) (lf 2056439)) (node (node (lf 53328528777241) (lf 12214362166) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 53332690034719) (lf 1148555359906676926))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 123159530176596) (lf 128104984289447) (lf 128104984289447)) (lf 128107668971721) (lf 132506789404901)) (node (node (lf 10403111059) (lf 11543085063) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 5704933395) (lf 69826438291503)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 434201) (lf 1008925627905638600) (lf 17114783959)) (node (node (lf 123708011454617) (lf 12482895930) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866543) (lf 9371954918371161129118) (lf 3162371))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 126459138850916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1925339) (lf 7449960547)) (node (node (lf 46731190509573) (lf 14362402902) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607889) (lf 121510599237843) (lf 9372022478413690945710)) (node (node (lf 15944730714125) (lf 100067101294636) (lf 15944730714125) (lf 15944730714125)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 17114816699)) (node (node (lf 8338730055520019054755) (lf 117660629778496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 869299194305052832) (lf 1013431976446263456) (lf 3211529)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 16913031292) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125907840344261) (lf 1603340847750348836)) (node (node (lf 1302663) (lf 3244399) (lf 1302663) (lf 1302663)) (lf 130304007577771) (lf 778319) (lf 59930162339885)) (node (node (lf 84022336846697872777953286) (lf 10201194520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 9003002018649834291348) (lf 1007715)) (node (node (lf 10805829787) (lf 647220) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 139103053717709) (lf 2089087))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 14362992726) (lf 127005875364007) (lf 127005875364007)) (lf 8486430125394151096454) (lf 1612345298024710182)) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (lf 11879702695) (lf 132505178579089) (lf 130307497500845)) (node (node (lf 88520954929289) (lf 13087506460) (lf 88520954929289) (lf 88520954929289)) (lf 3691421721) (lf 9076798002144061472918) (lf 2056419)) (node (node (lf 123705863954589) (lf 13893025846) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405495) (lf 105785658228184424664121374) (lf 8523849825))) (node (node (node (lf 40134925950981) (lf 3391829) (lf 40134925950981) (lf 40134925950981)) (node (lf 128104447385737) (lf 138552693194836) (lf 128104447385737) (lf 128104447385737)) (lf 8560262138234951729288) (lf 132506789404841)) (node (node (lf 14161240211) (lf 12214255623) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 14698586323) (lf 132507192090799)) (node (node (lf 87421711769747) (lf 109962437656616) (lf 87421711769747) (lf 87421711769747)) (lf 335897) (lf 1794139) (lf 16577650871)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (lf 7084410014100092207262) (lf 123710025212121) (lf 3293443))) (node (node (node (lf 24740957888517) (lf 3375461) (lf 24740957888517) (lf 24740957888517)) (node (lf 102816082649251) (lf 131956831289446) (lf 102816082649251) (lf 102816082649251)) (lf 6241755205) (lf 16846266603)) (node (node (lf 86321931657363) (lf 15436144742) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 121510330785941) (lf 132507192107241)) (node (node (lf 85837127663781805736230924) (lf 13087637548) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1548349) (lf 53332555767837) (lf 8389615725)) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (lf 581699) (lf 7181475939) (lf 3244301)))) (node (node (node (node (lf 873787397950718084) (lf 3522861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 13893173320) (lf 56628003266595) (lf 56628003266595)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 1695919) (lf 3441009) (lf 1695919) (lf 1695919)) (lf 103915460010125) (lf 1827023) (lf 132507057873069)) (node (node (lf 118208171548823) (lf 123155503644696) (lf 118208171548823) (lf 118208171548823)) (lf 100617327796375) (lf 1540278906820018198) (lf 811059)) (node (node (lf 10671579287) (lf 15033172020) (lf 10671579287) (lf 10671579287)) (lf 106115557073053) (lf 9298167940976811344076) (lf 140204578824383))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 15302516836) (lf 1384489) (lf 1384489)) (lf 1477220814650114056) (lf 131407277777063)) (node (node (lf 7674638256168252833928) (lf 3441023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 132506252353681) (lf 9298240007368015970476)) (node (node (lf 119307817394325) (lf 123155772080156) (lf 119307817394325) (lf 119307817394325)) (lf 532535) (lf 119311441764505) (lf 1859763)) (node (node (lf 88521223381137) (lf 125356540198966) (lf 88521223381137) (lf 88521223381137)) (lf 106115691372719) (lf 140202833862871) (lf 1040449))) (node (node (node (lf 92918464454789) (lf 3539285) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 131955757547606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1695949) (lf 128108474212521)) (node (node (lf 29139004465171) (lf 12886007872) (lf 29139004465171) (lf 29139004465171)) (lf 97318390276241) (lf 14698569875) (lf 140203773485287)) (node (node (lf 120409073901723) (lf 117659019165736) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665770) (lf 14832853203) (lf 8255266875)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 532541) (lf 123710025113761) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 3506533) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064430763) (lf 139654083887216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14832771277) (lf 16040943787)) (node (node (lf 117108525703317) (lf 17046683655) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 121510599237781) (lf 132507192074417)) (node (node (lf 121508719730843) (lf 116559775957036) (lf 121508719730843) (lf 121508719730843)) (lf 33539064504365) (lf 123709890978005) (lf 139105067180253)) (node (node (lf 55528894341157) (lf 13423370312) (lf 55528894341157) (lf 55528894341157)) (lf 1630403) (lf 15504023779) (lf 3293455)))) (node (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 96218610196643) (lf 125357748158536) (lf 96218610196643) (lf 96218610196643)) (lf 8412670172896167502018) (lf 9003074085041039229092)) (node (node (lf 5435957257) (lf 3391859) (lf 5435957257) (lf 5435957257)) (lf 8707655931444491223180) (lf 44535388905489) (lf 139104396091621)) (node (node (lf 118209782210711) (lf 138548666662936) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 122609976631495) (lf 2056437)) (node (node (lf 14966579351) (lf 16912449588) (lf 14966579351) (lf 14966579351)) (lf 864795044787617948) (lf 9298167940976408625308) (lf 140203773386943))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 16912449615) (lf 97318121824421) (lf 97318121824421)) (lf 119311039013063) (lf 8781695141208057757862)) (node (node (lf 10134659219) (lf 10201653272) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 972865490711134356) (lf 139648446742556) (lf 972865490711134356) (lf 972865490711134356)) (lf 4362510361) (lf 123709622493385) (lf 16980549845)) (node (node (lf 123705863938193) (lf 139650191573046) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117023) (lf 122610245099679) (lf 1024065))) (node (node (node (lf 92919001391241) (lf 3473751) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (lf 1794255) (lf 1080992019110232232)) (node (node (lf 29139004497941) (lf 1105999) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 1531274456545771588) (lf 9372026984762366017742)) (node (node (lf 981886983952629915) (lf 131952670539816) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559979) (lf 16846151899) (lf 16980599003)) (node (node (lf 12013854883) (lf 109964048269376) (lf 12013854883) (lf 12013854883)) (lf 106115557105825) (lf 1013431976714764496) (lf 3522821))) (node (node (node (lf 918828891648401540) (lf 3424615) (lf 918828891648401540) (lf 918828891648401540)) (lf 59927477723173) (lf 15906480325) (lf 1941613)) (node (node (lf 954848893111279762) (lf 94568200896536) (lf 954848893111279762) (lf 954848893111279762)) (lf 12282388627) (lf 121510330671253) (lf 132507057660081)) (node (node (lf 121508719730837) (lf 131952938975276) (lf 121508719730837) (lf 121508719730837)) (lf 68723570860077) (lf 121510733455517) (lf 139104664395965)) (node (node (lf 125905424130211) (lf 14228676692) (lf 125905424130211) (lf 125905424130211)) (lf 46734412161093) (lf 15504007331) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p2479494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc941918229077202640e1805f028614ec29e85c7085e14c23c6c3471241038e3ad8a13148a2d543ae878d01a603a4071893f12422a0c5e4839b03721e2424381888f1b1c7c3ad875d0ec227645098a4516aa1e3417987dd0cfe1a943bb86ab0d6229dc536898103ee0c3440e87d910ea183c3e187c1068e100c4f98a6512422f3c51347dd8eb61f7454c8a6c979b0b8c38647dd8eb61d844ec82f30e3e1d745098a4516aa1e341a089f3068e248419889bf068a258c26188f90e5e2f341fe840f08ea11f42718a27109a21543f187dd10b2207c18681e90c3e19543258a7714e61f042148a650a26071c2d085e495331d6c3b089d905e61c7c3ae8a13148a2d543c6834113e60d1c4908331137e0d144b184c30ea21ccc3938a9909c6213442a87e30fba227440f871b061a17b40f481f714e62604114839905aa0c941f58bd3825e094a54cc75b0eba284c5228b55068227cc1a38921068a258c2018a27153229943e08a7709520b8c5e8c6590e192a6654c8bcf838e2f2a5e6c7330e5e1c9c38f86250c3a07fc1218207064a044400b4bcb8a8a2d5a3c6ca4514260dbc1bc8377127e260454186b10f192f261a089f2970b1d6c5098a4516aa1d74398871f17092f1e1108320978b105c3124bc3856a077413c4bc1832e058a5dfc4150c452ef65d2820704b2187c311847f0052108255ec1b315792eee08c83249773192c12a4bb78e760db4267819702b9199e333878508fa2d525d4c57d17510d9e45a885884230bec1d78366841b08340048210976b03042ad815c9767070c17083e89763081c12c4baf832a2eb605880989757105c2824ba9899e14325d3c5f7082219243114ba58e82081c20e862297471b345cf4ba1836a07245974b9f8d2a1c0a5cec6cb0bfa18ea5cdc5b109a6149a5ccc11501312e5e2678504972b0b4404c4b938d2617e430e4b9181f2142a5c7c05b0826113a5c6c6d1045218f25c2ca9d17092e2e1dd87a296571d6c5954b898022040a5c3c02b005e04f4292844a970b10342824b8385ce0b4c04c4b81896a02625bfc4b70bcd2df605882b301312dee2f6860a96f310c4328842c96a706640ad46678f121e1c34a86a516a5198e33186670c112dde2618514813f10dc04f843496eb1d541ab4b7391622146454885096c30b545b04b71838e0faa3c4c7890e3e1e325b7c2bb04b52db6208861c96d71cbc3c5483d907a11525b4c74906452d9e19889b287930f1c1e4809896cb27ac34f89ee96c716dc3a387a4959f0bf45674b6183fa094a58ac0f70b261cfc266850887630ec458a4b5f8e3a1e1a5aec3c506452d6e11283c1063d2d6639a850896af129c2f44b558eba2d4e3af846896a31cfc2c98b4f87361e1a5a6c4b10a8a17a25a5c38106e225a25a4c3e5168f0ef41df8098968b096c0ea825c96870ebc1914b41844a026259fc2d9040a0972561cac306192cf60ff825895ff0e6457f4b3b8d5a187a59cc69f0c3d2cde16c86a70e192cd63a483cd06452cce23f847d0f052cc61148258965f1b5404c4b2d8eb61e0a595c6d10f452ca63b3836c964f088400b4b25955618ba591caab0c192c864f68af113d52c7e3a084110c452c7611082fd06492c6e1dd87490f452c6600b83f507ee113a58bcaa30c192c561d98098962721d444d885296230894583cb07076e2c3e3968326961b088417e831e96170ac4584c19301312c1e1db831e90070b3c112825a8fc31f844014b05859e0262438c8af10e12c0e12e825b03aa083a580c4cf0a112bfe3c2878d0eba2a72576c7410e6a17ec576850a95fb1d1c2954afb8e7e1d6c5494af995f20b5416c89ee95f325ac171897e95ef1cf4356878495eb150c078814095e715bc2724813915a204a4ffc9ff002d2bc62f6860c95df12c42f44aed81e2005a575c4c309c52ba626880d0902b2054439c8a910e52b9e4e188d3002d2b962a281c702852b8e171870a95c3066c0ae4adf810a11543f988ad10792b761908325033a048a56dc5870a112b662c9878695af1614284486b90da21aa56ac4cd0a5921fe454887e916722d44594ad390fe22a445b4ad18bee192c31e4121832e031c0904acf85fe005a566c5930f152b2e45b885d91522172564c1990acd2b1e2c5857b08d120863f08820958b13342934ac39562207a560c9df0682263255fc0f109a2142255ec1c501312aee1dd881a9573227438d47f985c606c41f447d3810a1f4c3fc4ab7836a072404c481b877e0b8c04c805f10352ad6261871a95671f5c4584ab18fba2152557c2a50542075c13c4a8f896e17923e6ca8f0f992ab626b873a955721bc554c8b510f52a9e00b8233017e0c92552c65505ca0974057870c953f05bc0b5806f029605243f7c003010a1f2445687f28f9b1e9454f898c80e705bc0b5807302961fbc3e5c0030f9a1f2a551c81d1543226c43a4a9f86820cc44ef83bb13552a762be858f08d12a6e1dd83c5073d213e457884e953315e42c48468952f022404583ce952b000c22a87cb114e20fa549c5850f052a46233859c9037096c12e81d504691f5e3eb881a8fa3000c3e987d0951f1d244d58a8d86622632545c7630eca11a2544c1bf035e0262543c39703820f9a542c64f0452096a232c465002d2a0e2c0859508d12a06208850494ff0cdc53ec341130529ee468833711ad0cd619583351201) (q (ReplayFast.packedGroup 6 0xb9c25b8708950f31c426d876d0f761eb46088a8706d20cc446889bb137e313c16e8c4718da0fac1f48b47077a12dc3d4805f00ee0a5c14d82530aae156412e8aa50e1218dc11a87430f3607860f081df83be1cea543c5db066226a446889bb137e2b1c16e8c63150e12dc5a34c73896e318a638c7bd0b3d31be35182050c411676045808907a514be24b84930bcd14a6294872b0a5d0da622b845f0b390d8e1b4873306c5165e22b845f0b2d31663548708987f30fc62c4077816e121403b859c98db0cc41a3890298d7080c12e442587ea1092634c33112cd319e32686d10e1531960b2859c98c71b3434b8708989f174c0e48ab7168e1b543d344dd8e2a137430647e3822614aa21fc347087e313c3f18c618f5a27ca62fc4c309c131760838b7696830c8c190811516811f8e13d876d0f7a1eb45328a4511f224840e3834512c60b8c1f583e90fc60b8c0e383af076e0ee41d18099030212dc3d44c5b844a0c8262cc70b0e1a120c335846898af0ebc1d14c55822203bc09d4c538372071c2cd4c518062040a627c43f189b1eec3d68a769897145c083813a989311f423b8448960b0f941f5819d16092b96021804115c9189e1dc83b7013110fe21f8627188f0cc41a28944988b07dc0f7895a98871cc43d04c3f87ea0fdc2244bb5968e16ec3d34627887e189c61f8bb518830d144a44bb584f6136c3b681c707760f9440d8bb50932125c3d34bb584f61db461683451299206e1dd81c707ca0fa43a487a50f4617442e785bb0566206c0568145028605fc05f83a315222ed408182fb06da002413a4c3f887e2c9e1a3834511f910fe313834704f61db421f8749164e242c48388bf12220eec61e87a50e661d9c54583210b1608941d18ab707c930f62e985bb07d230ee1708b04964f2c9c0e383bb17660fa417182cf187217442e7881a98731d243d387a509321ccc33a832104521b82593c8d713c609ec6198b270ba6071461c4b2793ba278c46b8b270e9215a442c85d90b9e30e417287a9090a2a2c3d287a10d9a11a42bd8083005600b409d831904a530e63a48c350f4e1e9436a8733013230de08a8322964f1d2402f8059159e30d4191832102222c9a61ac3cb079a026242cc8d713c627743a481450286034c0838119022a279c26184e1109a22d442c85150b42179c25b84ab01322a2c1e587a498671eec4f74c318966179a617c119028510fe21f89fb86621eec4dd481b8bce125c2dd8099008601040a145db866226ba21fc627068e09ec3b68c1105c6176c61381c707d20fac1da83a30b1606043d4881b093211844fd8709087e1ae23d4c05f016d1e9e3d487270f4d30b63b38a8b0b160e8a2edc2e30eda124c25b85db184e206e1f483eb076a0ef41df83a3013205fc40d4a9188ba2a42615c71d0f41308e1988944887f0b8c1f5817f030210fc40dc043008204ea21fc2e30caa30a41f483bf07760ef404c881b1846017c2fb8c0b028a02dc21f842c98531264249870a984f0cc44814bb185c60ed41f446278f7a2ec2310c6270e421882612c4c30a2d308e170805f027609745a28113040e005a5d8c34713d2245c5d88c21868a256260fc6530c392ec63b68a3311d609ec5d8859f866226d22cdc59f08b6166a5d8c3bb0e922ecc5d88225013204540d8832307d20f9417d8245074605fc09d4bb18e920c841938733023204543d285550b89017602e8bb0983b0b8c1f44c1b91a602624e1c76713862a2a60cc5f70bf21b9a60bc71d0e42089c369863c982b0b94609c06304b50dee179837b0619168e26485a30a251f1e45587c70005304619889a4981f019412d4c0d820e145a3f4c8a70fd1302e3a286d10c753026393871d180f1a943c1484185aa0f8a22ac84108a93016335870a98071cac2824c018b2614225ffc57d0acd2c26192832305762c225fec7690421143e32a8a6c8a0f141c391850e97f71c9c1904bf78986100c2718b130c112fd62f985f515292fb638884e097d7084c1924ab588062ad2408c36710212dce3ba8b7309c12f36214862e970b0b6c165809896ab18ac35e87088fe71fcc0424aff88ea1c323ecc75b0fb22a765f689208fb31d6c522875d1426038c5288a9d16aa26843ec8a6d082e2fd43f1c331137d1f663ad871f142629145aa80e314a22fdc4f98aff13022e14513875d153a2fac53289a103ee0d1419887d912c626fc52d8bf507fa11fc23a8bcd10de1f8c43d87c114ee0b8c384870d0d7a193c539842917f317b43154bf58e621c7c2828bf50a192bfe3588afe97d7071c5f54bf78eb62fba5c2c75b01c629442a18b8495472a8c1864bf591f2284c07c80f1002e1ccc393812d064a08845f9c34512c52f363078af10d1629cc53b864f17992fc64f98bef868226825f6c34713412fa6398871f17d12fae398871f0a822fa62f484750a092f9e0cd816297cb044c0684be3855a09da553c7330e4e004405f8aa7064a0aec1914be1890218925efc6470c3d2f7608e8324907f20fc22a4ab58bda182244ec5ed0986138c55a884d116a22725edc1190a592f66201860e9783031c5e04bd781d22f562b78a82979f183438a84e29533100c5754a8388061392071c75b1342038c3ec8a5a90eb046419147dd8c96187a3ecc75b148a23e4509875f0e661cc4393834506620d1c1a08963137e24844f981191622) (ReplayFast.packedGroup 6 0x8e29e8022802f23cc00b48a791d6229a452c8f51149228e45f88a291432344450489f91ae227a44dc8cd113522b647289fe9133239c44c488b91de222a443c8c1110d2206476888090db23e44364867918a219a432c8c910c9218646e886091571d7c5c748a9892a2d6a234c8e108d120be46f882e87ef011c1fb4431892a10c2216c495085910be24a842e88d323642344015802a11a2005c00b08d1004e0098468802f283400b48a7940a005a452ca0f002d228e4858016914326a400b489f93ba005a44dc98b002d226650080169117282400b4887925e005a440ca07002d21b6509801690cf253400b486592de005a430c9f7002d20be4fc801688c7118c00b43f787ee005a1fcc3f9002d116622c801687eb0fd400b43fb87f6005a407c82f101d1fb641787ec810b219c042400390ce000a3f5c8670fd5202e453880a907b22b441e47c9915a1f223fec8ad0ff91f7e45587de906322ac44541d39062074a05ec831017900864188020902f20c440b47f591521fd241bc8a9106d1fc645787f08f9f22bc3e747d590da1f52421c86d10c120ee436883a9073226c44c4807913622023fdc89b10711c6e451871a8fef229438d47f591421c6a3f8c89f0e3519a644386688aa721942a94473908611ca0e9c80703a502f63fd80bc810b1fdc04247df8fe202123edc7f5010900863ef80208fab1f6c01047cf8faa0082001c7cf00052a7e1be8a9e987b125c61e4b0580862c125c3cc29187d2a9e0098aa68047008c5c34bbd80162ef25fac3f317e9199e1fa866695db0fec5764a8b879a2a2a5f4c58317d1305632c8c1497ff071c5a64b8f899e2ffa5bcc543171d2d6e1fb8b78967f0bec5ad46c98caa2cfa10ec03d0439043e01d810e8b5f12443644053891e16ba01cc03900a5129624584a4982f193c60b4c19893230625bec49916f92e9e3a08ba6975f125c5d74ba98e7e2ea2210c3f5084101a6020806880cf0104033406b808201aa25ec493097912ee24984ba897f124c25f44b9892612e2091c0430245049602181248467011411946e189321b82118c045046108d602282348b8f125c2e344d987f2136220fc3f5083d108e1fa84228dbf126436f46e389321b8a372c4990dc9180e1fd86028b93125c2e445c5892e1712218c3f7086110b61fb842c8dcf1264373442f87ee10ba090c043024131e6259809898e717b43164c5787760fa2629c5b70bc530b63a5842b0c752c2e394871d0c491f263e480029573015c12948b58d7a18b2415c8311055209645a8824950f02c4585481b8bf6079a303c7170c15166e08e83228b2f22d455c443f85be0b3404c43698ed20d92136c26d03cd01de21f8077068e23fc21f8a8700ee25ac1b4859710361db426d859b12ea25bc62983e50f5a181a40dc9751192189c170881a959f017c3d48145090a00ac041459786d2136c3b6859718a60fa462b83ea86d30da42cbc34711fd0da61b484db0eda314c1f483e502fe25bc46489750eda136c629859710370d144a04607930230b440d459785c20b3c04c8115027601641228acf063d0da61dd87ad130101de543859700ee181c16a8369164d318e3a7811f06450da626d876d0b36181c16a82cb18a60b7416d8c7306d2216404c8115189a2a2e3a485bb166a1e3639987a48c0f1db426d83690b36181c54587ad18c6174c3c687490f4e1e943998c39156e0af41904c638c0e2a2c1f445598ab215543d24c398086011447c8749065130ce61c87a5044a2b1e399832095231ccc1914a8b87761e363d6878c90f70d1c45f46078eda136c62983e909b61db4629885906d20eec31386070f5a2fca42cc00d008600140208855820604ea303c3bb0eda136c62983691522166c626805f076e0eec25b8a8507d61ea4373829b0e110e861a3890680ef310442a807718810a7636a870880ef2a1c2cb887b0c0e235c4ee876d09b60da42cd8347120e01dc55e81c5044a2d041938acf025e080c1294077950e165c43d860711ae27743b684db06d22a4403b8b4105f60bf456783a1040601641298225062e09e409d802b053901de543876d09b6165c2cd860718c2216403b89c090f71d24630485985f6235c4ee8c610e921d9c19183210222088400b80750f5217443d246079882181c42ac43f158d181e2cb876d09b60da42cd8a87068e241c42a86071881215646b8abd07963182303c76d0b2e235c26d8369150e181c61a8c608c0f2a2c4e0808b01120f4403bcc330eda136c2cb859b150e1d2402f8753125a03a41c58569096e2a1442c807713da173c2a2853b0ab2277c4f387a1098610a435e84e116e6213442a867f116a21b4386887b103e1954315837b0c0e27aa545ca87078a31822cbca870b2e2a2c1cb8c6305aa0b6c63981c107c931de08c852898e731cc3138c75868a254a639c3451189306e4e48c1a98c70e5c0e083ea95172a2c21f834512922b1e3dd8af8951730cc543859713c627745638c630b162a2a638c0650289318e61989e313ba2b1c46b8c6318c131a639a87310cf92a2e4f189dd0f5a27cc3a48a8b0d9a1e8a631cc731869165e54384db0eda165c631839718d20b5416d8347068a231447e862718a60f92634cc63150e31a43de88ea98d30e5c1f1876d09b60e5c2cb8627037a0faa631c7bd13d1313e3518620950f10fc5438c68954b))) (q (q (ReplayFast.packedGroup 6 0x7b43e54d318d4e0e7a697c6471a5534b60748a989a5717dc633c73d0c3906b60de81ac985b1b2c2fe8c2c835b06b404c46678e7a199a5c0cc6713a22e025dac73d0f0d2e860dc83ea8f1b1d245c583bb0e920f941f1878d16f91fbe21587ee96db16dc3d04a8f8e822db24e8c6d10e8a1e840d087a29387272446987bd0f761efc3d689cf13aa27044ec89c30cfe274454782e3128e0d144c2415382a6159a547c3e917422adc2eb829c93a319fc4e089c911a60efc1de8b4717062adc25b87090d9a1e7c54789d11a5a272a4e8c9c90b0615dc46e49c39386272c3d689d90f7e27043dd89d50f7a273c4e488d313a22ed436a8ab707d20b8c5c186f9128e16ec2f3834f0a8224125dac9d10f4e27444e488d30b762e0c1f481c71a5624124e8c3bb13460cc44c249c38f7a273c3dd89d50f7e27043d689d9138627244698b83036a16ec1738b470f4e1be469849c3976a1eb44ec87bf13821eec4ea87bd139e27244698d33138612c44e849c38b6e27342d985bb1392234c4e189d18e161b543cf8d2e938727144e488d3093612dc2558b470132270c46e86d50e0a1e8c349874513a2274c20185ed0852348a699cbb50f5a27643df89c10f7627543de89cf1392234c69984b7168e2e82699c7ad13b21efc4e087bb13aa1ef44e789c911a61c2c36a8ab71a631794696c07713092ed63dd89d511a627243de89cf0f7e27043d689d9176a34b2697cab707d12ed61738b830dee2ed2696cd2b120a26143df89c10f7a273c0e387ad13b2315c19889a297430fa45d087a69a570d1c4c24d2985b21c12693c4291849349607b85069a471824643cc8708693486395850a9a3f067c0924d1d900e214a664c5a11991346e21485168f1b06440ca878c9a33009401882589a2f084c318410f8176043a3c6c78d064534562fd86230c3e1aac2104d1388fa109267fccff0c3934460a280bf02492fae1778bea8d1310d43158aa910651a0634086889a1f13342824d0d8e2a18aa685c5fd0e75342607c850b00520502683c57d0a1134162098b909a071c3438182b30dcd34063868703056630620fac1f516f522d645a87a299ff00d421041058bda041211cc75f0afa1e1a082c85b10be21c43fd88070c1a10dc11c862e81ff03fc003810499fb06f467dc2e107d533e626184e119ea144a67bc4e119eb213c42d4cf3857e1b82678c60919df2c4c26f4ced832a1722333c69f0f0a199c397861c999333243d04ceb840208242324ce98bee1902673c7390a1133963ec8ca29673195459c4ce38a86142a670c36d06ca0e3c0ae4cdf8952122266ec2b503ba09d25cac2e517292d0e17d8b4299b7141466cc50919af00cc2114cd58b0612ac2f44cd38192049263cc5e30bd216ec63c4cd18aee16cc2f14b998c4e0c84191822f17311fbe3a7811915a9042e17e82ff07e9042608581090fdd316616f84af18b1333e3a084110c46333639087350a15332e36d87a299931af43154c7f8d1a31fa663c6090e2a137a662c2f9098e1fc2661c5ef0c11330638a862e997f1b343b187a0997b20fc2f887ca9977193465cc74d0bfe08b431e4cb791e2282c56f4cb5894a10e25b4c3bb16d132ce1f883ed09bd329e65388fd19630d1c4a14caf8bf61892656c653084132ae38887570eb211bc22a4ca9948200540058013114910165158404994f0d3c6524a098ebe1d74488800b14113296593890099471cf434f878299431d743af8a0e9653326c5944c9f941e1a944f74c9d8d4e1ac464c4c9b8d3e1aac64cca3d002a002c0098016965329a451b86a5002a002c5944c978eba1d7c55348c9919225aa64ac34f068a2402504c9110eba1d7c5044c9387f20fec39d446f89c211bc2714c918d5a1cf43c54b6b96d61892433c95310cd22e645c88070c551a26344883e90cf002c00a801310cd322e1cc8c8a983f103c60f4c8f881e192430e440580161012646c14b06b9322e1f583e507722e12507c9e3141d1f3e00587ce991310dc3068c8790e220d2642c85315421832641c8790c1932063558699154f26445534c7f83e6182a63ec66b0dc131ee1908325033a30fe05f8122914326bc00a800b00262282065c0cb0e752f961cd818895972b2c2894b8f85661b825adc5ed0c5d237600588dc96b30e642d5c6a70f1116962d285ab15bd28364ba897f0d4a002c5064b298026220255dc9910f121e1c34a86a50ebe2a9e00a80130016226a507c0150026002c44f48c98f0e1d7c3c486b10d3a278c507801511912a063458bd8942714a4295804709a6135400a83f8941f1e1c3c4875d0ebe1ac40054a0d802600544324a09802a004c45148dd802a004c57347cf802a004c4434405802a23720f8c0e700de101402781f10f9d281e13087ee940b19ac3714a018c46187c23f842093ff022417549f9832e031c09249f78e3e1cc4284438d8e422d62135c3af071a27741f082cb170a045413549dd85aa0f82135c2fb063e0c8c393874d06ca09ac11949a98e82262e2fc873a92df0bec1e28b28929b018425a80b6925f1d04540490b81e22f92476c48308fe1432473c2fb078a1d9c1b248e580ae02da470c7410c490d8e1d8809902a20d8a46fc145027614dc09246438e4a1ce4286463f8c7e1ca4321415982b2118a46ec013115923661fa850c9193004c44f48c1877a2aea457c00d154d) (ReplayFast.packedGroup 6 0x252419b89449c0b0d2c1a289869c070cc44dc4e018ec22f1639f8ad886930d144cd434384021abc5e2433d867a37fa19fc33f123d0cf619e834312850cf61a4833d120137fe1a189869bfb10342c885049bf71e1424187869bf30c8c39287330f06267a6fbc57d0b1e22826fac7331acd37ce20e86429be31c2c23c87049bdf100c4e14ded868a260a6f5c6950f1137a636687a6912302144484cc787d60f941738b46995b1a342018cc68713189430f847d19590dee1c4868d03ee0dea559c6930c3d0dee3a9837b15661dd26f3cc6d13050da633883689bcb1a5445047e389aa1f8a6f1cd8f0642079c15b83d09bc316dc29d85e299531aa434b8ca89bbf1da4338836c9bbb1f646c8c73f0afa1e0a6b5c1f7130134e602f813a9a2b1cf468a4ad7899a2b5a35dc495093218fa359c6b308ba1aea63ccd6d1ad50fb63278d3882130fb46c8403b80760422297c52f18f1169624785a49a2b002468a4cb7947632da584cd7316112ef602e8bbc9267192c4994b6b8e7a2daa457c007115d2ae616b8ab8862f1cb418b4ad78e7e2b5a6b0c7491ac12db63a38b6c97b71d3c5ed4bdf8bee2f7a59cc73d1671323e2fb8c8e983f1a8460f490b89aa242a506cc9d14192c3e3a78b0e9b2f1d3c6cb4ddb869e32c2616c64d185934be34f8d2e993b1a7464e4c9b8d32326a46ec9c911b935460228d509153011c4544431808e10c2217c047085d36fe522800b1b7d37660ee82329baf15542e44dd588061c9c38e87850f0e19fc2b48cef156934762f684c30852100c3178d1d09c5374e21484c30bda100c306886f10ee0d9c41d8ab10a2e10dc27181070092034c0a04a018e3a1ca45004dd18b2e21ba6e7cd3b0249373605580689b971a142d74dc98822142a6e3c69d0f09128625084349b8b022402f81250285370e2bb85830029370620381fb0c1921a62c2878680a721a40294dbf948a0054009886c9b7b11d425e4ce186da065c6704dbb885234361b38aa91a1a145a6dcc7290e3a187a6dbc2290e9a33a26dac2e11ac536ce20184e29b4f0ebc17d83209573080c55c405d8cae017267ec0fb01e6226a343c6870d16369c4cf41ad835a33f43134ce98c9633a26d8c6990f090c5e39c83170a6136be4018225059e36bc013825495bb35cc56e442d808e10b26d7c08b00ce200a631c62718c602626d6cd4d00ce09626d5c2fb044a0f041904da9873616543c44da7873225926d2c7390a4d368e0fb868b16f521061cc88409b430b8402b825c9b3f0d1c6cec33b130506b61f183e5059e06b26cdc0e117a93666211850c9b2f135408e85309b2b17b45e644a3894610ea6c9c3110c5d364620084071529363e192819d064136361978335866a241a6c5c033084136263868d690e15361e3b383c50f45361628b88430fed1afe35f82650cd135de22e8d769b0700a41294d81908621da551c68b03ee2a8c5bd4cc78eea22c44288873198d0c2e201885110e6270c1858bd89aff100c2f68ab510de348c55486eb0c5535f6285850908fa108a19fc33f133d35ce021804506490bb612a8d4d05d9358611283cb0641330612a802704b519ce339873a98d70b5c02b8c6a978f0bf45e34bfd9982145a063c0c71ac10d8e17d83af071e0c8c1908225044235cc16a82e101320d8c0cb8bfd04e935ee103825c9af311fc3864d7788ce16626bac47f084935ce1c781ad07c135c617e82ff113d35be1d783e29acf0ef436a87a2866b0cd4481433f867e27c2197cd67065e26926b3c33f1acd35b624c84970f4135ae04c8b4707d206543d24d698cd61b9a197c987065e241a6b3c33513053596032825c9ac7018c12e4d61832e048a6afc0f70a86141a56bc53315ad35762d987650f49356e2fe86cb0c89356617e822d0649355e03481429aab0d044a44d53827e00940a14d518c7210ba303c60706190d0e1a18949067e23f21a1c33d0686241a196c33d065a26926a7c2fd07ed353612a80ad04b12f7607480df12252c3e17f8bdc926717dc10381ff07ee19023e7c9330f9d0c7e587831e9a971f046a4c7b314c92eb626685330e7e161466d418f831e2eb2621c495092e12643a38c430a612f862438be09a830df41ac4aef802a2bba5c5c4d70182159a597c013001603f2577c013001611a41828c9293af176c4c849cd8a7e2bba4e1c4e30e2a1822469c3411382350459789d71386273c3da87d90f8227544ec82e31392234c1988347134624141dd874918ae2e2c0e189cc9a8f04b41924cbd8bde32f2193c2e1059e189c04c8115064d35160888af49a6b04643a7853715a92cbe4e187bd139d27363fc8b2e938727344e189d6939b0d044e08347120a071c19889a31a82059430289c911a6322c4b489cd038e27244698d4518ae0fa431383b91a8d27360fb8387068e241429d85450a8227344e289cb080603a4696885710a620845508d350619351e02f814502860c6405f811904a600c4081873f0b0a17a42f184b3095a17242118b969a8b272446982e1059e189c04c81151a7a2c3409f8059048a2b9c061831e9a7f1d1469f4d4387320b545b84d41868a251a5ccc74d17312e063668b1a96571d6c4e8874516562e0c1de8b809a7f1b741de87a29a7b04540a14d3b828a06440a04d398452096c0a2814103222e52549c73f152534de114874d064134d638b860c9a67)) (q (ReplayFast.packedGroup 6 0x14dc58a4e658026228a731c13f028a045c02f80989cc3078c33e4e5f8016004c00a88809cbb0e4c3c24e5b8eb616dc71f85790b121b5c55b4e598e661cc419187990a55395e5228a849cab1b7471e4d258b263492618c9dd1861394e3818e51816a1c12727c6ad0c49393611686409c9735cc51b8a2a967b088459e4e4993523242723c0550289391603080989c870164114831f064a330468c8a3902752ef63258bbc9c8301646a98141147200c41294e3f8eb61e8271ec645115218f2577c57715dd38ee32786d10c7d38d671a8e3987060dc44954e378eb61e3271ac9c106f224b20d6c39b03590d8e1b180451b4d38ce34c862499831cdc11486411982353a718c763135110f6284843d0a1938be32585f7174a380439d4e2d8b1e331a194c3c505f60ca2700c2291a9e33a26fec2250131375664886229b87133429a8dfc9a9f0bfc6a74aef8b0614cc577800b00260fdc5624d6d8b0614fc5ab4c3b8e7a162461d4cd78016004c00a8898969f16345a744978b0a1334299873b092e343a663c013001600544534c9f8016082a648c41d082e322e2348c75802600541fa4c638da22c6a621c013002a002c4454c3b8d562cb261ac5fb0e752d7617d8b5c98531cfc3ad85b7099a14cc2c28ad715fa20543c385e3017e05e407e4b99817e03f25cac4130a0d2e1600a886097070e746484b7193de1a5464f4b6d8daa02624d7c9af0a5d2d260218045063d2b663ec8ad8968f291c2c68934968303342b34b2f83aa08c2595c6d10c792c962c78a0e96131cd427686248cf719ec0f3408d811a30ea582c08d198d2bbe0468dc2831f02340c74327811a0c9a55ec08d165d2ade0468aee86c702341b14a89811a318a0d6c08d03590fb604683ec950f02345954667811a199a541c08d173129160468b9494830234645400b811a002a009c08d002528f60468b84942702345094015811a0052135c08d04d5189e0468626947302345434a37811a30d21e4c08d079128ce0468b46945f02345824a2b811a2d0221fc08d087d285e0468b0893c702345c149dd811a2af24ebc08d156d27260468b48876302341d848c1811a230204cc08d013126be0468a88932317dc3518a8e92eb1064283495392662ee2488c02908451aee32586ba90eb0e5470048158a0a00cc284471b8a0a14245998cd68d7717dc4998bbd1b59176e05780b504b512662af873a892f1424019810a892b164c2be858f0f9d07964388da2811b264404681e4812f1d3c17d8874811b025c0468a450776275a046c7b30119115e0dc89dc812f275c04680971482115c3d98a44892710a4289446187fa183a22fc1b907c1115e24b84990eb61d243d541dd83ba08c2162c11106490a463a78874811b38c40468a3d092612644f18e3512a60a3e171870884eb080c01582a483eb14dc562408d9c6a02320f7c5ed08522c9455a408d947a023422f8c9d1952025e4c885db092e12643df87ad13c6291404ac3bb0f4d02364a98097042625d4046867f147a12542308493092e115c24c8e3113c60b8c148870b146e1ae432786591472285c2f68095139226440fb82f316f621bc5508aa90c5e10a41988347145e26bc48881190e9e310c2988a4509821d5438d409792ea28f404b899108c2115c35c829103c9025e51e86bb1472023422f84611652025471d89c90d7628e42f6867f08be118422b849905c6025c1b7839b0f021df43bc87cf13220bcc0fb860b10de21e4410830d068e0cc406980e9122226bc5158b1b148a1d542cb84c10f6a14242a08a32812f07bc3ec8991068e24445b8809683df264424c8331068e26bc4888b1b16e2291404bc7b51465025633f8095012e26420f2c34113c5025e0fb87610bda117c2308493092e115c24c860b10ee2ac41a089e315c638b432c8a45142e1ed45198e2f0f9e025c3c385690b0a28ac0748a82812f1d843928365075e176a04ac3911c75023633f8a3d08be025c23084930932097c1478c9d141a2ca413b827519ba00440f2808d12a61aec51c82c5092e126404a839106be278c3d387b71489025632c8a170ec2126404a89e30f6e1f145228a331ada2db438e8a2f0f0e161451584c31ba90256008876108be02542498497093238b44c88a450f6a28cc717815d0422176a046c495093202346148a38811b08dc04b808d03de07d41748e3883eb1d8422f80950926125c24c8e2d148a1ed45198e2f02ba084471941ef86de0e444f1899103ea20540f74c298c8a1d3471946bb8c9e1aea162cae31c750a3e51e846108ae0a3c35c8c291c7507be16281ef050930a671b82918caa0b8c614428f947a31d4148828f13ae35bc71dce3113c538e64a98339069626bc6b789e29c6f254c71ac345132131d604b846104f209dc00481d703ba0a3c1488e3118ea278a719c339135d31d64c88c751482023412982550cb2019c1f581c70f7a28ca718c341132138be0e0858d0bc938b61da87a69c5707fc0fe86b49c532ad44b84e2780ee2792712ce051285388e3a6822d064138864ce8e1f866226ea199c95500ee250a196c32d0665387615986e28f8f1f1c3f24e1b9c0a252270cc99f1c2f0d144b04e15868a2672709c33913050cce4c18333130d38464cf83311379383e07b8e0d9bb62402611cc231bdb0ce46f64c239846250a705ce051c1335544a14e079c0a) (ReplayFast.packedGroup 6 0x4c649416b8ade05aa16fc4af05be3cba79dca9919ea3c0a5b6c7a50f4616ec5b64ae18ac22b8279cc749178d337633b8cdc8ed30bdc1318b7486d71da41b54cff99fe187a79bc6590e15322e40a8505081a322a1b5c67106d53c7e398875d0ebe3c7a79ac75d1c593cce0518182908b1f7c42284a49e631a8430e4f2f8d521c32559c5f915653bbe15a842308fe0a7a667c4110cae2c7c7778cce9e5b19645228b449e5706cc69e4f2984560c7a5cac0f917293c9e20e80f90a0d3c96360862a9e4717dc3238bdf0c3a3934790c03507e93c7e64885049e3b0bf444d4de58d4a3792762c2b50305391e07c8e469ce303cc07d88a29127019402c8d7c807f00fc01e862e901f203c44940cf819e3b12649c00b002a324a5ddce4508952cee3258b3a81bb08a43a6872f0e662eec71e402181ba0082509c74b1425390e3a68e70892f1d3c24b4e2f8e8238ba674c74d1c851afe3a68ce88d071a0c35f4e4b8e92392a734c74f1cd13bee3ad8b5086871d041a14edf88ee11e43c44021880e008272dc74b1cb5378e17e8de29db335cc77d4a138a76284a24bc73f092d1c6e39f871a997b0fcc65e4e41800a3902717c74d1c5d34262668d089c8700147214ce98c9633a235fc7570d7d3af643a8ede9d6f001475b4ea7801e3af273bc74d1ced30c63a48c3099831cb46604e598e92396208dc2ff023534162a18d048fdf1cf475345358a6a1fba5dec72d17792c263918b089c470bf471149918c8e264269cc1c31a710d0e2fd8342823b1d3c08e4e2d8b0a38b2719c73d1c65399e3a38e6686531d241944b5d8e922d72726c74d1c9932a63538ca8856b120476c41dd856a077259dc5f716753c6e021811f01313c664ca8f17820e309278ac74f17753c4e357869b154d39763538e5c9e23130c54c884d17d710a41b38c0d17d52e16009800b17091f3e3ae875f0f9d320e02a80b6809b1c2c38686950dcd008603781f9009a00846414f0f8cb229146b1822504a9046e08d814f01a1358e32c8a451ac602626d6cd191b593c360af80d08d8b16243c146698d8a19a2785c05f02893c2603282290ca2096c3a68e3d19721cdc1fd83211a320ac47844beb955217b45ad8beb0b2d3a760778e9c9e1315144ee813f028a045472244098ae6102426f4f078e5219f2782c53b18ed3c0e26184929e030d044804eff8e7a266277ec6a30e19047626a811d0a553bee6c78a4504a53be641588568e0f1a7c32a8706854f0a9c3164ef78d62283a425c7ed10953b7e3b083951dbd3a566518e951a5d3bd620484e49de717e430f4ef18d2a2bf2777c0f915d93bb643786089b2710a42f687f11b0a21f46c94e338bf238ca683c73f099e341a66cccd91a1d3ba677589a494fb29f47748eeb8662261a774c33714fb29f44d247f795621fda751c3951d453b3e0788ece9dcf15f46484ee5882a18823e3c7c700713b8e42684de8b570e742d54ee1822e14a2556c30315593b7e3c38dfb0f0a160476ec69508093b6e044807e9b4b1cb46d24e2d8afa38b276cc02f08453a8e0aa8ea29daf100c5784ed59afa00d42854ed39ba629b2768ca4505ca045450b8d3c95eb2bd407c83f69d9f03e444f4c018e7e3002598c2290e9a192c4998b309d9b01942088657089d300607b8c00967b019432b8b3d08a2113c20a8b19021604440a180b3142d3b2e2fc867c9d9313042894ec7896a1142592c57d16493b162b184d898ff17b463f44498822194c2244ec38e9e04640a0813f0156285a6e4c7411b913b0639c8d4f17b53afe39e86228177132c05d85169d7b07f412982c905ae02621bac37506e2249a75dc7b9002d3ae600280591d6e0b24101822504a520263e4880904393ade02c80f51d6a04ec0d5809891b30fe446c4eb580be06dc09d4eb38682264a758c00d000a003c6ac4dfd969237f418f4eaf8682249a756c341133533be2f6840319de1832082c403020939763b08e5c9bb30ad46ec4eab86822652722c0411c893aa63528aa69d4f1a7c329861e9d4b0e0c4924ea38b0206122d4c5a916ed3a7e74f89f30f6a27a2750c56f01d2317a74fc7c50682265a74ec0f511352b6639f839d15b13a5623e8e949d371cfc2be858f09ce342c39d84690016005400983fa9d1703dc7454e9986820d2c4a14e978b8e14c26acc34111352d2e3a68d5886e72d2c4c2837312c93a56697869f084200d45ef4e938ec21e12748c2290e9a193c3208737064a363c0998e569d1f03bc07a88a49d1b03bc07a88989d1703bc07a88ac9a171d746854e4d8bfe3932013c027006a1132618c5b7023214ec29587310a52011c71f8b63057e30c451b4e8986822692743c3471d0b0d044834e83886e027c01c4e759cea1e92700c1f712f5342608c85371a6a34241fb4bbd8e4a1cdc1148bbd1c0135561a28d549d030d044f34e7f8b1e2bf273ec1190a6e34d46a98d4e9ccb00cc3114af787322bda71bc3bb169238da57ec00b002a3992509c5b71c7e1b5c2db8afd0a52134c02389dd1bc216240058a1297231d045c84b079cda08bc5834e7b80be189a674c2291c8633a46a783249cf308a418f4b91883a2e4273bc229064d39d62e180989ce70b9c3864e7184520c9c12d4e6f883a08244704e6d838606c404c4e6b8b8a1e9a734c119168534a63278d289ccf1d942de87a096771cf41028b3a962b)))) (q (q (ReplayFast.packedGroup 6 0x21b43ec840d0e723624208872b071a2b5c34e86710cd62fc44c08a6d07fa1f643c389a106de0e6c1c881f7127e2764179804714e617b458b80df1242071c2f484430289011e4d088e703ce088c1168c46804b27742c2853f0fb21cfc0698ad9004a23e453b89a1026a2a4c3c380470cfe0dbc1c8839915b627644c086990cd60bcc53681f7061a20745508da314e6183c1fe85051a1e13441a38331068a24844df8f0912c5239e10681d51c7918d63558ada826b1f6456c802517e1011e2c2873f0a7e2ccc5ab84a70a0a343c47340258b0a1cfc29f8a930f0e32e401280f7157e30a41cf896f15b62ccc5ab84a71ec2343c0e281350896114c02384310c6a0f243d1496f92de06cc0e2812902ba2d7453d496f8ce217a42f184b315c225bc53dcd6d14f60f226b6c66b0f461cb46ef4c298b0a14fc39f8a93038e35b456d866b15cb14fc0e3858518a6178c2dd873f157e2c6c09285e909662b940a18a3308863d843d140258b0a1cfc29f8b8b004a388c56d40259df630a42c2873f0f0e14fc5998b57094e3d8428283df0392134407e8005004a31e42258d3f0861388e549866b163638766cf8de998da240265cc5850e7e3cf434e8ada97e732e44b54b8b9ece0d347804ad98b0a14fc267892f0e7e2054233845b13ba1f6454987870d6a0e4c56c839917e216cc66888ab171603f40d9815a93bb161429f87d90e7e2a4c362869515b627746834adb88d20054005801307ea0fe428249dd81a614fc3ec85850e7e1e1c2588a9306de1a9c33f85df1946133c2d9850514da26041fe89dd137e26840fb82f1061a2074550860e93bb1cfc29f8585099e1f6454986a70962177c2d98ca311f220543c385e90d8a1a5456d89a117e614fc2c284b10bd2177c0ca8659148a2c0c787806513ba083a6c4c73f1a0e36242844adb8e7e05e456d8d070e7236263958c92981b1cc43af875d0a1a23b400584228d5f1ce42608c0d06491a6e357869b141d33ce3d182b70cf932e634e8ef68a37146c2164c858b6e32fa630c0ad011612d46c44bb7990a2a6258bcb1706192c8625a870a93bb004407e48e78bbe06547a548698e923d022b8c0890b7637a417543a5874a33cc6ae44fb87223a4a24bc57d1cfd0e962d98e3e86f70d7c15b82728653261c62084fb06f6261c2b881ff03aa07f40eb81db03b2125c43483a1130e004407b8541074a0e7c3b0832913e61ecc2c289ef0cb21e0c38d84cf16e10ca63b08329182121a62b881d903b6075c0fe81d5002213ec434837a892f15c40ec81db03ae07f40ea801109f60dec24b85cb10d3261c1a38331120e269407b8e9f073e1d9c194c3290e920f145db4497930e15c40ff89eb03b607f427d837b06de034c0f488d713d2239c437887910420cc418689a5068e1c4c38c82f3120e270407b8541074a16143b0849713ce1e0c43489ed086227744ef871b0e562faa4eec1d903fe01942288b450966392c4ee48e793d2261c4f588d71ece03dc1d2839f0b0a1d8419889a5092e1e0c46b867f16f627b4434ccb91696388c726866b022a2a6c70e842c8ae3261c0188f7289f7261c0188f731c361cfc1bd898703fa3dbc1d2437b90d21cfc4f8874113d6140427d871d0e4a261c01880d31c0a0d1c1988949120e269407880f7113e24b40fe81d7163a25ac0948c611c96239c4e0837b0ae21eec4f485e9096e27ba434c98718823d8c4f989871eea27ac43489ef0062034c0f488d513c20e8407880f7113e24b419881cf03aa07f40eb81db03b226944b587491c962e344738387163a30544f689c1020e04644ef82f313ce0c342148819103a0d9c550851716f62c8426584c90d0a04227b1c8690f1e3a7c7b18f7696571d145954f75930e00c47ba8e1a9eef1eb44f84f7583fe3dce44f80f1074121a63dd87c10f6627c44f487d910d13dc64c38f6f81ee0e827b6c7610f0d3dae2998d0e9ed3116c23386b89ec716143c487870ebe2dc2795c7b313dd27764f9824b11ae1ecc4f782d1148a07a44f589ed11ae3d9c74f89dd130e0cc44d281151e5604ec29d85410a8a034c4f38f6313c93d9e4838f65868e261a7b1c9df1dae2c4e5898a989c3b08a474f80650232044472b825b1c3a3c227b0c72b0e3a16142824ea784423a9a77ec6551df92b1e3a48ac70f452e363a4864f17193b6e003802b024a34e2605c64f1815373e6e781409cab089c72a4163830a06240b1802d1db53d7e0c881229ebb0d347adc34b11f93d663b285669eaf185439d416389a2133c0b14b6d85c6315c0e489d716da1ccc6b04ec78ca63b1a7aac1c51cda3a7a448c491112216ba1f7c3ef07e2145a7a9c6a10e193bce34d8ef28f571ccc3d5459b85fe166a7a8c53318a5313e32c82050822313a798cc911e6138ee1148e3a9e9f07fc12a4f4d8eb6328a752c68d1a6707dc5bd4c9d83f634ca0a9c5c102a50e161c28ea512c90e161c28381124d283664e8a0d0d2a25fa2afc55f0b913d2e2ae85c89dff3bfc4cf4bd1896a2f427a4ca390156096a77ac749013228dc36e87a296db1d2451b8b6c8d8b1a943624bd983ee2f622b6c56d1de9268e17882f313453d1e663869514c1326e64d8b290d2a29a27a2c193079d3d0e031844c9e830f141904f3f8d42194c3814f3d8b121ac45964d2b96661aac6954f2f8d4a165459642b98cee0ae43704c9388d2) (q (ReplayFast.packedGroup 6 0x2332043c8d1011e021c0488c1b001e001400683a5075e0eca22fcd59113d0ece758889e874b2d2446843499d5a27b448d8c5514be0e944be83b314e2350c1a443a5874a29c41d9cead13da315452f899b11de0eca1d2c99b074a117c52580e91276315452f891b1d5a27b40e388ef07360cc41a283eb07ca26e4618895c88bf117c5388aa51115117e13d857111150e964cd8c5514be3ab44f688ef074a29c41d9c7ad0f7629cc537833106922db44dc43a588be185c52a888b1496266c53381f71d5a27b448d8c5514be0e942978bff14422a641a4885707660b8c4108be9061914be62a8a5f08be299c30b83a514aa222c525899b03ee3ab44f685690b1a317c49d8857068a0e1c410895d061a0b8c5f443a58c2e295422f888b1496266c53381f704f6315452f891b1d5a27b40e388ef14de1ecc5398b1314420e942c68331068a26e44ae8c751d9a2a6c61e43a598aa297c48d854514de1ecc5398ead13da071c4778bcb152614bc1d283bd01be310a549c99b0e92380a445c99b18aa297c48d8ead13da071c2a0888b0e7e16142f48a9314de1ecc5398025165a11e425e8331016a315c4dc4a9398aa297c2c2891b0a823ab44f681c719aa2ffc65c8a930e361a54784488b9236315452f854113363ab44f681c71115185e22f8c5514be246c75689ed038e14ec5778a4b0c2e246c62a8a5f0a763ab44f681c70e7e16146f085e91ed629cc23a87b3175a2d345374aef9236315452f853b13363ab44f681c717622bbc5bf85e7096210bc7828e0296ff315452f891b1d5a27b40e388ef0b72278c1f44b638f021c22577caef14e2117c5d88b630f1e246c62a8a5f0a7609ec75689ed038e23bc5bf85b913c62f9c04584b70bd201342c4858d18062b3c32e4c03929a008c0414be793363ab44f688ef1cf52dfe4cd8c5514be246c75689ed11de2dfc73d4b639236315452f853b1d5a27b44778a7301c616dc5b18b7f14652ec65778a711236315452f899b14de1ecc5398c031c052bbe62a8a5f12363ab44f681c713361eb403b8de114e5185e53887ad0f7629cc537874715de314a2b8c6170ae12a963a0891b18aa297c2a08ead13da071c2c28f1f1526178c65186ab0d3229bc62187b30b6629ca2b8c91b18aa297c2a08ead13da071c47787ad0f7629cc5378cd119aa310c34986cd154a1c1451982e313c60b4c2b846179236315452f85411d5a27b40e3899b0c2e222e53887ad0f7629cc5378be719a2335462186cd1636380a30bc7411236315452f85410b0a3c7c549888b0c2e186431a445f84f63ab44f6899b11de0d2419889b908be1cf46bd81ad14de37d43d98a7288bf23bc75689ed18aa297c48d81c718ea2ec453883a30f76117c5374bb192363ab44f68c5514be071c4778f3d176229c26fac91b1d5a27b462a8a5f038e23bc63a8ecd1536315c61e8df49e83067c53d4e7b8c4e380a4e9c245063d0ece48d8ead13da0dbc62a8a5f038e266c47783eb07ca023416a83b312fa0ddc4e9445f98aa297c48d8ead13da071c47782e30caa0fa473d845e9e7b0e4453f83e505c20ec24bac0f912e9222e48d8c5514be15043a08f27157e222a5bfc1c516fd3c262678c42874b119c1d24ef7857e1b9a6facc5514be23bc171808d059e0f6c53787b314e62cb42dd8c7d0f4d2ec63dd87ad14de2ec45394be993360bc41798df513712f9e62a8a5f17d22f9a772c065023230bc5888e6c9d9b1d243ad83bb0f493a7e27984ff02893a4e1d782fb06c9371e1cc8dc69c9f08147274e7f9cda04c45884e758a863b32617c53d185d315662a87c114dd38fe1f283eb05ce0ec262acc5506930d244ae4e238e8e28cc73a4ba187362e8262ac99b18aa380a6facda113a535a625a808b0cb21c2c6b48bd098ab315448dc91b068e266a62acead13da37d41dd8c549beb3ab44f688ef18aa377e1718c570e922ecc7368df51c9536861c88d6e98ab1ed4539445f9abe09741038c5511150e3e1c783af08bd35ee4cd88ef06620d141a389b912ba246c17186551aae357c4458d6d80b235ea6afc2211e9d355e171869f0caa1c1439e8111162239b462b83e90dce3064313845d1a722f440788cfe9a1f133429b850899970bcc1ae4acd8e7e2b32589cb13150132e63af875d188532163a387a298eb0fac1f28c3187720232614c57518bd300e08c853b0b6e14a4618842e88c319fc2304bf182220bfc75a8e4a97cf1d943b18c4297cb03dc5f246358e8214146578e33099e18d2577c5b7190a2bba2c8c591081a357a5cdc0650ca209623eec5f70fb92bd603285370e9e046469a8b1d15ea05025abc4d30a4e2e6c2de8e9e95cb195c7724ae18ac22f9a017c02f0902109256cc2f30eaa165a56bc2071b412b2e3278cc11a6d14b626a81130a592aae1ee831d027d29fe1f583e303860ec245cc8b90f2a1c545654a078eaa0d645ba81490296281a53dcd531aad27760e183ea935f11dc25d496f9b2a2aac5bd48b991721e52297c9d70a5d19ce3b186730f45104e38e8c02826b104c2068c7481bf1d8c6654047999e195c7668ba503fe0fda012c7d9004a011c29f85850e7e14243958507081a1ce46c48a930cd61e8c6838cb90f0e037c53f8d9f026a261c5728900826b0cc44d28ae518d9037e54d8d73079626ba023c7d9152614fc2c280250a0e104c39f850909a2) (ReplayFast.packedGroup 6 0x26d40d6895d022a352c3ad8b1b166a180c53887251aee2cb2523c59f18fa273c1798ba1126e318c52380e91862298465d83e90776352a65dcb8f162208940838119025e094c52981e909860c3440c83670a2a1684630cecd1a9530c652382e318c20cc44da8c3117661fe41f48a851bfa02645f48119025e0894529880304a6195432c81e914ba374c50e4c3185c6323c1cc8c7d139e0bcc5d0893701d2189c02f804315de287465c865514ba17b42018c3099730b8c313805f0086097412d8b45063234e40188b0315a2229a647cc5507c60edc5c74c7d872229fa63cca8500be189a63ac62707d1318e1b7837914fe273a630c59f17970eec5e54c5587ca0fac173862698a71cf46d84c43868e245a61ec115063d2a1e1148a869873045404c4c3186de0e647008b1691730de418641e583ca21f2363c429184a360455a43ab8eaa0eac36388b897fb0d9c5548bfc985b0b843d446b384f61aca60dc5430049305e26686490e75302e2c7857d1931300e1a3899c800b001463a41ad800a06b25ffc0051e792fb60028ee497d3001473f4be7800a38fa5efc0051c452f2e0028dde95a300145684bbd800a3d5209ac00502692ee60028f20808f00140234a7f800a29fa5d8c0051e9129be0028a6e975f00146674bad800a3cb25d3c0051ac5292e0028a4a973b00147874b9b800a3b424e6c00513992cf60028b3c91b3001446c495d800a25725c7c0051cd92e360028e6291e7001447948eb800a23aa3c6c0050f19230600288c08d7f001435f408d800a0232582c0051609063e002818e864f00141934a89800a2a225bfc00518f10fb600283ec8dbb001436e410b800a042a5bec00519d51b6600286d8948b00145224a41800a29020acc00502b128f60028a3c87eb00141fa43fb800a0fea231c00508c52c660028b1888cb001423243f9800a0fe222cc00508b109ae002826a8c4f00143134a39800a28e251bc005146d0f2600283c8946700145194a2b800a28aa21fc005087d2dce0028b7c93c700144f14b6d800a2eba4ebc00513ad272600289c8876300141d84aed800a2bb2323c0050c8d0266002809896a72d344ce4b4f866226725a6c3471239281e1be8a0696973b0408c8d5296931cfc2c28f6a96770d1c44d4b318e9e2f6c08c853b1d2d2cae32c84b51e852c1e322863b045214ba3ebc6d5077a1e9a1c5c57501d20e2c583830d103e1f5c55888b117da1dd2583c7130e322dca314c6291ded2bbe3148d6895a318a46ab4acb8c522e3a552c62918c10ae631482b88693302c1a44a939caa0d22473c8e706911f763ee8348950f2e6c1a44a8595960d22541cb8d069129ce595834894e318a463e4a6f9dea0d22533ce3b0691297e695834894ab2e741a4404d8c520132525cf230691037606e8348944334dc1a44a139b6e0d224f6cb3b0691274674a8348939b3a441a449b99d360d224cdcb31069114d629a834893232d2c1a4497d9a160d224aece770691254e568834892772ef41a449339cb60d2248dccc1069123e6509834891eb34a41a448f39cae0d22477ce79069123ae583834891af38bc1a448d198c60d22466ce4d0691231667483489183390c1a446bf8d7e0d2245fce3d069122be3148dd89117254c1a4487b93220d2235dc6bb069121666ad83488e9b24cc1a4474b9a7e0d223a2c6291a050fb61f683488dcf30b41a446e597be0d22370cd2f06911b7e4e883488dbb2a1c1a446d995060d2236bcc8f06911b4e65d83488da3305c1a446cb8c5222ba362cba70691197e5dc8348845f08bc1a44227844e0d2231cc6390691088e1118348845b08b41a4442b88560d2232ec6d3069118de31b83488cb71b741a446518dae0d22327c6cb0691193636c83488bff17fc1a4422984520d22325c745069119263a583488c8f18a446046458c9e0d22320c64b069118fe32883488c7b18a432e463b8e9a0d22319c6490691185e3268348846718a411946038c521b8211ac629046917f632283488bef18fc1a445718c7a0d22297c641069111ee31d834888d318a436f44318da20d22217c6290dc90f463198348876718a430143a58bfa0d220b9c5f7069102463148430811f18a437340878c52196a022c629085d010e54283488083191c1a440258c52197a007c2e30caa1c32006c47b097900160028331119900164688091010e0d4c0068749011e00141e88b48800b233443d88d1001a01143a488f90f6623cc020800f000a0d143da87ad118a23ac47a82e31a86096c1298655041d00360078005001a009445380430f8a227a021c00f000a0034468852f001e003400280250f6a229a012c8d1004a1ccc6b94025801e003400288d1076605cc479802508be003c002800d10da2c6c1dd86cd1872357439286c508d1009601283b311a2011402187b711ae0e9445f81c7064a21643928b4e82e71ecc0078005001a21b446887c302e6235a012c8d1001e00140068025114e1f143da88d70a5f21b40b9c3bb169100961d9873f010e0d4c0078005001a1614297889f0f6e1f0c43687d9004a23cc596878719ca1b1434a842308d22ea42d98d5d099e3d640b98b528a5f0ecc2c2873f11a2011402188cd064a0c7c399873907761e1c47c83dd0f6623cc65189cd0e360d1c2a088be8767234447a8eb111ae0114021831f07761eb447c43a5868e))) (q (q (ReplayFast.packedGroup 6 0x26b41a3890f068a254441785ed146a17ac4e387b31475271e59c865515a21a7c0ff88b79772319a417cc31105e28ec5e9887f116e123c2488345068e0cc44a8890f135a0b8c5e58a43181e1ed463e8131138e071c3aa83e9074e1e52417c82f146a2f4c43e88711b460d1c4b9890f0f761ecc3e187c1147e290c4f081310732350c71b8c46905f20bc618c34113c120be4178c15868a2542417cc1514760d1c487882f0f8204c46108347121e2a2c0e3874918ae091c193482f982a28ec4178a8b866226b2417c82f011a04543d987c114862a2c098482f9abe35b4417811105fe2da4610c7b3148530561a289510caa0d1c1988341121e26b44f082e31796357c5218d6d105e2b44607c7ad147d2f7e1718c0e97a71234248862a95db10442a18aec977f004400480fc975f1c746904b618986312a557c2d705920262555c05f18e92a065c7822517a62c42532cc790085298e6b38bde94c302a4057829f1786095a52ec2bd0469294e32c8d64932f2f0c14f42c585fe0b12098c131132d291e31d8da6946308cc1904a1d8cae2efa501c1c31e15256658283e3038628ca098c13112b21eb453249e98c7e230603288c093a7299c47980650859273e1148324936b041c68d4959866226d4621813112b21eec5304959868a0d044ac8bcb13d121a617d8868937308a41718c150c4e2a124d7c4110e8201945d78e7503fe081c0488b19099a03c4285497b8bf60fea4bacd67013124de0b9873a922f045453d45758aea32b2098c131132d23a60f98a808dd7323c372c1b113c5167e215852c89d31a7c372421188621e82099c6450bed04c65318a470e7e0d044f481310266116c233875f0afa133c1988347068a26d448b89590422297427486e90d6a1e0a274c97b03ee15f43af873f11d2280c5188a6105c62f2c3c3878316a230c40c78a6506de19fc49b89cf09d22dec4378879104a208418680d301ca341c5f483e9074e189c04d84ea89d30b8c3228cb9150908461088ca314c1084646b89e90e7e1ba45b0841d02161ecc4f48a65163635845388782826704cc621418f8ec20e446d083af04220f94167818e851f1cfc7168c8a826704c41a08a63148e04cc61042758eba0e94327867c826725ec4f4813304ea331c648813508fe1064240847514ba07dc2cf8a1d07fa042c27485ed15e22bd4437887714a62aa441d84290c5610d435e86eb051e2982274c95d0db2070c3d4427582660ff44f4897b0e7e1d7413a83a5114e298419889b512ba08a431d8da7139e0bcc1bb84e714ba07dc345860f10f2208418680d309d233a44be82ff021613ce5dc8d8289d31ce427481631e161b62273c63b0452235c268888a84eb04cc2cf89e912ea13fc27984ed13721d7439f878504ea224c2738e9f02822e3c1ef8111044a09c45dc825284eb13b427984ff15ea02442fc8e751722042c39d874915562ecc4d782751a962982273c4ed09e613fc4498e9f171e0f741ef822509ce0b0453286cf0f6629824dcc73f0d3219ac33887811126001469d8b8f011a0edc11282c092eb1d7422e89e90e7e25d44dc866b163635224dcc75d0e7e1e0a273c0930db63214735427597660b8c3fc89b90e1104ce4bd89e904ea04cc273859e914f191445349b98d9e0262453c2e30d2a193c38244e789ce13dc5f488a707d2023408a89d30275229e29b8a530a86287427b83630b2624dc1c38e2d0e7e23a45018a31074e0eec1d7862714ca273c04d8d3905e6041c18e8111062a26e439d84290bd61804453801909d6209c42e887f0a321e4431544eb8ed2281a273c3631c5a1cfc28580f101f2229c30082fd0e76139c1db8627063a2e3c02f814289cf2c3408a8129011a0fa21b1c7390e56139c2778163028a017c150c6271455058e3958739171e070c1db8a2a826727a413a873f054225d43748331136a2d8439584d10266150c5ca8aaf114d04ce39f86e916c2134439584b90266141c69280f9114e32bc0948b1c8267133437484b909a21cac2758be918c2229c6578b1d04420e6c1b1816302660c9c1294c6180b23182657c083114e30b43138bc696c314142868543026e03c407c80f7025a12e404188a7161a30b431349759e8e1e0a023c543008d0a864f482750e7e301c150872b09a213345b0845912ea03e402c859f14c22fa4630c13b022a17146304b6194c20cc44da8aaf978e0eec6a446b1971e050a150c73f0a0a14342a1812d01e204e407c845908ae0a845818331011a26d41dc8b0c88af1aac0ff8cae8543021c4c8859e84eb1cfc39887270eba38b466385050a1a04b407880f908b22c742cf4131868227a45318a470e7e0e6466a834512b20b546728e2d1886342c39787330e621d7c3b08cc70d6204c4286850504ea03c409c854308b22d845a281fd04461894043413185aa120415082a5155e07f45dc8093056e2afc07883e108ae04c47864d0b93d2339471683991a071cfc3c34ceb8bfe33a631d82fd0e7533964f4873f0eba371a57acaf5008a34d266ac3990e7e1a9c5ac8f350f0933463a48d86999f0e545664cc18eb6192c6314cbb820e36ea523ca47068227a2631c4310c8a1e8c3d087051ca606841e482b1146e0f3a523c347148d30c617782f3139e1d841c883af06ca08440028d6f055a063a523ca63122e0d144ac8c3114c2291c04682cf0662) (ReplayFast.packedGroup 6 0x17942a3814513fe01a40f3808b04ed27fe1168319004a278c1f448e18e4e1cc43998323064a04fc1dc8d511662157c2a385e48c733c5431c8b30910f024c4ff42a38e5e1cf43558be10eee1d743b087270e660e6415282a305aa28f45e18d8f188d1dde3bb8e1b1d321dde3ec87b70e5e2ce479587d8892b264c19889b081fb1f643af875d0e5e1cf464880fd0eee189435587b7141e1254640477781fa1ddc4a184951c111dde47086190eee163c3c48e050e7a1d743af8c910e621ddc2c7850d1e3e221c07e87270e6612541cd8399041607545df812d064a384a3bbc73d0eba1d7c648888701fa1f6400980150eed238607e875d0ebe32445f248878ebe1d7439880310016163c28647778f6e227c24a8aa688af1edc50740fd8eba1d7c64887310e5e1cf422b8c670c462e94355869f0eee38ac00980fc88af1d743af8c910e621cbc39e865511c2189435587770026005400580fd8a1a221c64080fd02ca115a470c6550eba1f6410381ff0486238409388870b1e325c59487b7164923863ec875d157a1d743af8c910e4e1cc4399873d0a1a238444d8901017e0c946cf48e19d0e0d1c24a875d0ebe324439787cf11c2081c0ff82431653125432a845702ca1d743af8c910fb21c9c39887330e7a2ca4286888701fa02fc198832512052ca63ae8abd8f66302a443c75d0ebe32443ec87310e7a3c7c286854101e23aea3e7c7d90ebe1d7430287b31651125622b8ddb1579115e3e7873d0eba1d7c6488731092a143407b8457164d1f3e22b83451245115e39e875d0ebe324439884950a1a1cbc5cf87cf0d56115c4708031110e03c45dec34711f52e7e39e875d0ebe324439884950a1a03dc3978bbd0c4a1aac5cf4bbd81e603ec07b81ff068e228a55ec75d0ebe32445f284db177a01040b28abd17b20d144af4bd98f721f6255ec73d0b0a2af42a08f1e957b1d743af8c910e621cbc39e85850a1a2af45df86ab11c21e24018839904152ef63ae875f19222f943978bd90d3e23846528c0f177a1bac1988df6981f1d743af8c910e4e1cc4399873d07321dec78f850d025a00c410581d5064a311a5eccca50eba1d7c6488be5004a1cc45ec85430ef624ba5f2c75f0eba1cbc39e8c670c461aac3568bdf802a327a5ecc75d0ebe2ef42c78bd3868a219a5dec75f0eba1cf43c486ab0d3e10145048c1b1e3d2e7e1a38a088dd71bac62a4b958966112a2b2c6f3151d12662ae84988ac7158c2b2873a969306d404c4b47896607240984afb96da177a547c5bb0f4d2a2e0e3813e94ff278c5c34a43899a336251fc4ab0b06177a51dc4b7146518ce3198173151d28d62f180b30bbd28a63a385b7197d0a3e147848f0d2a1e0a50ac5890f1127862c285df09621a7c378871b0e561e824ebc4b10e19271e5d4850b0b8a15024c7c451089e11d4005448b8916263a4d7c5b70f4126b624789738b0a1e1a404c545038e17a2275c37d09d500f601e880892a3116c79849338a8626ba147c53f051d243e0dc8be491f31a2c5ec48c18cb22f7a2cfc53d0b3d225e0e18c2c895312a479f448f8a7e123a44ac08b177920de32a8c6e8bcf150c5ca45cb8b0a2d1a2a3c5cb0a8d15262e58548839b172c0e645998b9616622a6c5cb0a9912ee2e584ba897f172c25f44b98b9612e22e3c5cb0b8d17162e585c48263179c09845e18bc204c22f2c5e50261178e2f181308bbf177c09845e98bd204c20e2c1c5026107260e48130835f06bc09841b3836604c20dac1b5026116c62d881308af715ec09845798af204c22bbc5770261071e0e381308a6714cc098453b8a7604c229cc539026115162a281308bab175409845d98bb204c22eec5dd026112b62568130896f12dc09845d78bae04c2259c4b3026112c625881308ba7174c09845d18ba204c22dcc5b9026116ee2dd81308b6b16d409845b38b6604c22dbc5b7026112ae25581308b07160c098458b8b1604c22c4c5890261129e25381308b0f161c09841bb837604c20dfc1bf026116362c681308b9f173c09845418a8204c22c2c585026107060e081308a7f14fc098482f8c9e2e7a245c48b18291d2e39e86ab0dad12461c882e314fd122e6188895105e122c50a863f11822a2a247c7310eba1d7c147448d8c9210ac297448b905e12342458433068a25444e38131135a0d044f0848f14520d1c4878491147e350c4b987b3148620dc3a58a3517b2100c643474b8682278441789c70262124451f89ad0f66290c2478a2901c61d2c1a28951068e243c0e38bff08661cf444b842d14262a2a44bcde111f2046449948378cfe1a2c51a864102e61cf461d8cfe89231eec4d6448f868227844d689c702620d144a8882f0922122c51d867f0f661eec5218a3f0c961d6c39f85850e96123c37682c3106e22561a3890e906f275c7a88541157e2dfc62b8dc4891f26b44e381310f7628fc246848b112a225c1b38837068e10d448783fd091d28ee4d689c7026228ec3dd8a3e94772bec6104a2d8e8208143ee49ad868a254451d882f068e0cc41a0890f135a27844ae8a64938f1ed44e38a43068a25441a38331068226b44f08bcb121d271e3e08a3a891f1cfc247848d0a822d242c28a2d1d921412417c82f14860d141a383310682254448789ad13c22f2c3a483bb147630cc3e08131038e16ec0468c56905f303c1a089e10662)) (q (ReplayFast.packedGroup 6 0x32e61988926996b15042c28abe995f195449e4c718a8a31c2655c4cb021a145264fc2d30c8a089c12a438d8a120e3438e85fc99330b3c5c74c8f8672250a645c33b1201321e0c2802b030d28761038a1c98f305cc30f4c6f98b62612630c947120a27044ea892b05c62e8262dc9011286261c248899c94bb0b8c460870500ca2d1452e4c55838e0fa257fc00515fe06d404683e298970b8c57f83e298871bec3c14a478452291a61dc4ab0841028e05480a308992c7e1a28b1f12c530c625881bb0a8a17a258fc9a106820cc44f981ad137d139e32b8b1e85db18ec11488d70ef21904273893b1b1e13441598a45155e1d341764a898e9e189c62d8a88855f0abc11a4c2d8cb212c42294c1b898e1f6a3e8cc2f0232225450b45f18d1e1a1460d4455880618246f7860f19861c542f8801d01b2137c3e8856b0ae6115226ec84f10e2137c27284c5098e039c26e8c1b83d61f6a3c9c60901ce03643c9411b822203bc75a811b01310a8660d82a0985703d4077886c98431cfc2c2878298370bf417f886c982b0d144c94a6f8c9629bc04c8733045e0c824cdc6bf0222266a607c1150275302e0df8098951f278c1ed8a8e8817102c3bb4bf58af216242024be5836a16e40984be185ca2bba06fc2b1055a3c1c06f4b878cb20b8c5c34bdf8bc611dc09844078b121e0a0f8c1f9080e18320d4c1a903e12bfe31381c900092b7e0a5814d0fb52a7e1328776952b14e42ef443f887e1c22503c1b5039202624ebc5b10bbd24be0288ca2922f1a9476e44518962114245bc4b70261177625b85dd18e9211e25b8708908b19644eb47798c761de241fc5790b12115a41ec089122d204608c81c702862d2c030862705211fce2b085c68f9f1d045598dd48daf133c2bb892e8d230d144d0446d88da1a42108c64b042113ae61587848457343c55f8dce80a308ac3ec80510dae13ac0ff87078f6e386a36bc0510456081c70544eb8eba1d7c3ec805108ae116427587071c3601443e7873d0eba1d7c3ec84570dae261c1988bc313491c1e02884eb0eba1d7c3ec845708b21f3c115875b0e4e1ccc39787f31292261c1988347134a241c0888325064608fc121862918ce1ecc23a870713dd1fce0288e0489d71edc3ec448b891613aa340c48b0d011f7e2458a068fb7122c54a47d3891621123c9c48b1979042624581088077122c01d477b891632aa3bbc48b15bd18e6245883c88ab122c22a44e989161f4a17bc48b0fe502162458084858f122c3ef42a3891620fa11ec48b0fb508ee2458bf483e3122c54f405180a21f3c15184e90ebe1d7407ec345154d01463ae875f045613a411b839917be1f64397873d068a014460f8bd880a30e6c07e84e90ebe08dc1cc8345124e25944c9875b0e621ccc4c683391bb6260c4808639008a1ddc4ca8429047a216c0f887d90eba1d7c115823707322f7c1a2898d01fa264c19c89830c721ccc398875b008a1ddc4ca8429047a1ed442f88070ff61db439381e90f9e1dec4b28051119626243b0898508d60b1c38b82f705f21f244238bcd1e4a08ec65a463984560e6457f87cf0fb21d6c3af87310e661cbc39e86d901121e4c21681190c72264445b479395fe292c5ec42c7931a1d6c3af87310e6601141638429132a1dde14883b916610b1e245839b124e0e644b288cb13121d844c287d90e4e1ccc11e886310be20ac40384eb0eee1e4c68b423d808a03f44c987d904560e6457f877b0f9e1d6c3af87270e621ccc39e876d047a0b1c5f08bd8858f0754119423d81260edc5988f191bf1014604d8051058e189c36c8291064237e44ca8213020e10a411e881118492f864c683251e2a041c2168be513291dde1d383a90642260a365c4ab0bd113a63ec872f0e7a1ddc27486cb17c2307c3d9895e97c308ac1cc8aff12861d844a382f303d20dbc07e89550736248c074830d10320d9c3bd87cf0fb22f84623822b03aa03f44aa894f0f9e1f6439387330e7a0d1c65287b31e2a257c192842d12ae041c5f2cd2714952f8657f820b177200b424487b50f6612ac4af4aff800e004410546cb8eee1f6457f86cb17b31ecc4ce4aff8f9e1cbc32a82e315fe319a365c7d90d961ecc70f46cb8fb208ac10381ff08b21f3c39387330e5e23841a387b50d9624740e38c67173e017c240847505c202da5e1ca1304522c3c21648e18f661f623bcc22912a51dde3e7822b0fb21d7c3ae872f0e7a004c00a88671772187432a87b319311b2e121832502222efa274c7cf054728543da87d8845703f43ec875b0ebe1d743b0872f0e7a1ddc1158c81154e189430f840f08fa106c3da87b30f1236a44ce839909d219544a1833913062a9c23e84751bb624040e388e10d96040a115c7770ebe1d74397873d0456004c00a800b07ea18943bc82a313ff0cc445042a38ebe1d741a2834710ce28245cf81c3000908ae15189ff0eee1cf43978be10d56189423a847d068e103c20d861f0fb208ac5938b39177f1ecc48e49ff8e5e0cc43ec8c4716721ecc4dd422b8eb61d7c3ae87610e4e1cc43998bbf0456022c04481c304ee27fc1928d511662157c3da85e493ff08ac0e180890e661cbc08883f513fe079a115c7270e66189c1908323022a044404c822b07e92efe44b8b9f8e4e1ccc1504b2992522af607489b091c31ccc39788e1022a0464088855f07ea) (ReplayFast.packedGroup 6 0x50c15089250a8219d41d782c713aa06a451142c784ce038c4958779000a03740f286e3123622d409d8143054224942a0867507b6189c28880d3042617743d4802b058e13a468e808307321eb451242c78d06099e00f8779000a03740f286e3123622d4495813b02860a8449285410cea0f6c3138221044a3adc0bd80ef112e177400b41a99236084c07180dd0ef222d4495813b01a6347400f800503ca1b8c0a182a1124a150433a83db04ba06a4657893883531d5406e891b042622d43bc892b028600140f286e302760a8449285410cea038c26186c31002209c0698d1d003e189c04d83a706de0f54093846f0e2e0fcc2fa85f30d062dd41ac814d029206a413087ad12fe0e6453a41a991e20bdc1638cb7102620142b981a904cd1b0e214885d10fe124c3c886308d0724ac3bc800501ba0794371891b116a04ec0a182a1124a150433a83db04ba189c28885dd0caa1eb43d48a6b00562904308c08309d3121466144e3933a19544cc446f9a3a130c5e6887d109e1fc462f8c2905e615a44cf899d125e2662071c01f12561de400280dd03ca1b8c48d88b50276050c15089250a8219d41ed825d0c4e026c1d783a70442084c1b78a1914a229344fe88e31d16272c32a8993126a292417987ad0bda3654527888510fa2904415887112ee3704029c7690fbd007e49587790dc622d40a182a10a8225a42618779116a0a84492892b000a03740f286e3123604ec0a185410cea0f6c12e86e9010e189c04d831b075e0e9c069822104260dbc09382370f6623dc5088a27134230ac4ec842905e624fc6a18a4101c61cf44c08053103220cc426830d18be138c237801f0ad215ac1fe87831c6618443558dbf0932179424d843900721f9c3f686390ef617cc3fa868280a710a4412836715522ff42498bcd0c62063438786c306b213a40a680528ceb034c10983e906460b8c1238675127a34fc49e895d12d31ecc528495d9a3a1ecc513493d9446293468e8a688ceb1c7439486749257246c3bc805f048a31d2492c0650a8a050a150c0dd0ef2001437182a1124a0fa41718d28924b189c1ed8aef1a5122d648d82251169246e3bc80051a4e02341ed8c3c916b045418c8bb301310a8628888b50f6a1de43718a7705c6349c1f482210c4e0c6402f8d390542050a473c39b1d1d231e3dc886c916b1b8c3748d288ef3326454046c18d820fa2371c1e51c960eec5d946c19a7a0232340cb8f140630e409f46759cca2802150c54701f20a82193c0330056239425c847908ee2daa150c0f10f6a21b2127c5550b89079612781e504a62a0418983e883cb093c17d87330e5a1c94177873701ba023419381b10772045410982470276079433a8623054119d6019810a8543034c04682e30cea0a844ce4675811a0b8c1ea82a113aa2be4534837703ee17b41868819155222d21bcc8d312550a863d287c10b75079604681b1049e045409d80d31a7a1cb4193824705aa0b8c17d872505de1cdc06e81e501f203d40198623054229dc4d089d914da26041b1c37715450a861718bd90e5a0c9c10982d505c60bec17780dd07aa0a844ea8af9149a24f4534875506ee07dc2f6830d1032207c2cb8ab10986295c5f6853b17aa288a150cd3f01ba1b0417d82ef18e617b4442887d104221c46d188c712da25a449289770eaa0de466287f1061a130c2628c9d12f21a045f68e2883cb1cb4193824704260b8416a82e305fa0bfc392873701ba042c44d801710ca0a8431186c111020794639424f8e5a1de4122832681bb08a44ae8d2712ba037402f824f12361b6206eca930386022c04d899b03d2257453282290c762cc45108f15064a0e9c1dd811101ba07f42ff88e70dc6119c335867513d20d8c4ae8a65148e00141d180f7028a34a42a043638c761cfc4be83630f0527a64ae8a65148e27a426c8ceb0e8634ac51189d514d2267452b8a4d12fe0bcc1bb8ba1141624f40758ac31a5934ae5d08d4881bb08a45988f1514420eec31d832502220e9c54981c30116026c4cd81e912ba299452389e9177234ac00c8031005a080c472814501ba1b8c22e846709722f042a085d90306282c6a4cd3f0f6624fc4d08a2714b629444c08d3781d22c4a505c8f11416288c4ea8a69133a295c53b8a4d12fe24f41798d2d1df2122a06ec1c3028a266c4ae8a65045218ec4f480dd117e1c841d28d370d6a12e42ec87831a8629dc3d68a749a871ecc6268a789a7f1ecc5364d378e6a1c8423b84ad0a1a151a695c46507f61b8c45f4b319526070c044873905fe0bf4695811911de04ec1dd80311a9e118c5984d2b85fa0bfc39b8a930386022c4ae8a65045218ec45f8d2b07760c54371813b00621192695cbb3152718ec36c86270e6e23bc08a811901322a4c6954d2f83d2034c018830d113534ae4ae8a6507d2071c694c7c10f6a29da693c2530ef32a0455546bf9426266c3bc86bf12762884216805f057e3c6a357c1c503660262176c72b05da088421486ae9a4302444cd43f989a20fe268dc27b073d25ce39f89729a2f1c741e4c7a10f4a28dc1e482bf1e89342e0e284b30261340e25985e888c311843c1448d8bfe088c2464ce983260262672c5e50bc612c42a54cd98b92179266ac53f198f12c42f44cc388b612ac2f281a10b9132f62c3854101ee2afc2f18ae10309172e3b085cb1a05))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc1218545010e081430c82730cfa07941d18004848706a40ed801702220bfc5b48d288353076c00b82ff02222da4062831f02c6136c46085470351076e5f480c507e602340b184db003e00240ec81fd03fe076c12188c11796151c62a85dd0352312c313831d0f5213a40418ba103021d0c2f284990b91090e00f81ff17d203141f9808d04b603740438545047f0fa41dd8d28802f2fa406283f3011a096c0b184db01ba007c00b8c75040e00b4223854703ab12dc043401797d203141f9808d04b6007c23181d5075a22944368a410f66083c32a801683ab1eb43dd886d1796005a0c5c7c11339031600f8225047e2e3c062831907d100b601688e4818b08945c78005003e0b1c0c5831b06260ebc1dd8627006208945c78143047e090c110816309b6075458180c518561eb447340c5803e037462880c50746014439e8ad10e7634a430985f903cb1e0c2c48579002507561128b8f003e08fc52082970f5207543de85dd1899075653c87b50f66177453a418b803e08945c7840082c7058c4018b8f03aa07940c588ad05fe04440a18b6908de110418f446f94a21ecc52687b50a7606a2220c01f080308fc1f4418b82c6200c0c5801e83cb0754401801f03ca062e01882c7022a062a0eac01f03aa2d1404683f3877230f20f2c1e50a820fcc06e846508020b8c1708acb002e2e7c58d88c6880307942a08803171e10041dc83e888030fcc06e8af506b3118c3da83ad10d907964018b8f05ee34f40c5c08d0132096c18c8bb282c7037400f824d0486058c5f68659031607946a2835908821004694444181ba2fb404885430896071c25986270d8110061dd8749063e2f1c08a846307590d666a285430cb2007c5dc844106b234a41dd8f3886c70bcc1b14359838e3a7c2f441e581ba007c0b18bed0cb2195c0c58a4d0f82071c492854503ca04540858441005e109444b845b08fa392c2e485e083cb037400f816317da19640c58091038e24942a28111089622b425981d91c960794528418b812200d4018818b149a1f040e38c708317150c2f3840b1406112c23b84be82c7007c121824d01ba058c0c58359040e00c40168087179629443da81c718aa051431385dd0f510d6600f8243049a037445681d903fa07fc78a8087179629443da87ad038e31545278627035a12dc308889683170bfc0888b0f16220c7c5b48b8f14a2050c3da81a903c9058e1ac80dd008a007c121824d1a6a0fcc0b185f50316118c43683bb063e04541d6c74907762f2c61983e90b8a071a0c5c0dd008a34d41f98683003e0f541878237039e07f40ff80870dd22f2c47b8a11130229b44d086eb06de10044ec818b075a21bc49f8ea5163e29e2200c01f03fe090c12683af1b4e2c341f4871d0e562fa40948d7c875b03742f68429003e07a41ea830f046e0bcc0c5881910de0c345788b7b1b82034c06b84010d0a0b1c3ed810708dd062e17985ed085220945548d950c560aa410e880b105a223c2d7875704ca0d5c665818b07591a0e00f80dd1132296c0ff8bcb010d17d60b1878f07e603740228d35003e09343da81c70a82102c69e80f70bea118c2e486750f66005a33ac1c718aa22dc31345f5838e007c12680dd03fa07fc0438c550c4e12dc2f9cacf0bd1058e06e8359003e081c0188087058e2f2c205816305471ed44d0416381ba0114083801f040e021c5e58031006a34d412187b514b61bac151816317d20f7476a8baf0e4a0c82151c0dd1796007c1038a6d0bda10a4101898114221ba40168019049a049c11b86eb07d20dbc1d38627075e026c47289d909360bcc237850f05461d5c132868506ae34cc5508828854710a415186390fd2223401c843910662ff468682a90b5d143e200868f1a4511be3ac84c91b09102e0e3854102890d6600f8a1907e6102c430820706b1102e00f81ff06b30d644c643f3822203c4163435981ba007c1268a1f010e2f2c51383590e3a1cac393840b058e3b5418e83f2881707a406980f712621eb45128491138a0a8440e8aa116f619fc3da8c2086b303740438bcb144e287c2f680451a6a286c4fa88db003e090c0f48da7138a0bcc3aa82c506b211bc43081cf03fa2f1c4b883a70c4e1eb41bb809b144a06b4498850f1406034c58b830d1032209456c8b751a821f7c264826504c20524205446f803e090c06e80871796289c12680310f5a289439f86eb08de0c8431383dd1c8e143e3da854088df007c39c83151daa0fce5f483e886b3007c58e82c70062218217bcb110d610b1e5888b8f02750a8617988b88353189c170801f16222e3c071813b0062312c2ee87a9052e05ec30840e3803e090402f8627063d007e0d480e3003e0a843d98a56854306a43bc88b51256099e0a187b50a7507963d98a4c8353038c00f8779116a24ac0a186e314b629dc3e0853a81c7007c3bc88b5125604ec0698143000a0dbc37180dd05c60fa4529825d075e19540718a5b144e26844ec8a6d15ea14ec17985ed14a21ef42018a79162e29046b540e38f6a1b8c3bc80051236088445a892b028604ec00f82e307d2189c29d85dd1d1a1ea401584e90f5a020c1cc8a58803f1de445a892b0276034c0a1891b0426001437181e501ba0a8449285410cea0f6c12e801f01c606a45138a771a3a143a0d4c267003e03740f286e30ef2246c45a892b0276) (q (ReplayFast.packedGroup 6 0xbf40ff8d4d1c95097e6b68d5f113507ee522801f1ada226a0b5c749146e1eac7254163822a044402f8ab91d4e226a09ccb2b006a2e9a08dc14d02921dda06ec3550e260d6a068c7c31339025e3db8bee807300e4039c07302c61d3c08c853b012e3b0478a8225045202e450b8099124a06840228c768173017c0e28142812f058c29d80730e9e04646a98e41038a0c4c50b407382c61d3c08c82910e7200e429d8ec10a56354c2dc81c51bf900e63e281630e9e046458e8017130e0344039889f01ea00c401980f9125a279405c89df027214ec09b80dd008a00e43de8291012e0c7c4f887370e4a1ccc18b8213023627ac7198ebf1c9e2ce43128247073e0c9c3558dfd0b7e283a08dcbd70bda2134554862d0d7a1ed464289f281bb005c1334039802e058c068874f02322c74039889f01ea04e429d80590f7a27c408d801702c604e429d80d101ba1d3c08c8b1d00e6227c07c89e5130e02e43de89f1074e277c07a892d006200ac02c89db11aa049c11b840317ae2134429882515422ad457887c10cfe07dc18387b512d62be44f982a5053e0e4c1298a3704be2704109809b00720d5209cc01702c61d3c08c8b1d00e6227c05c89df130e034407c89e501ea24b402c80d313b6235406e8127046e050c0d281391c82064c109822504520264022809b112a07145ed8b5d0ade13044e084e110ae1ef43f089f102d6046c01cc14b007104e608c829111de1ce40228bda8173016461780d10a7a005c018874f023204e4148831f0e720894295819501322e7405c4139802e390451c8193044a294c04c80b993de1f040e2407382c603440698017130e276c46a80dd0e9e046417f8b0f09aa166c07780f1042608a449689e501720194617853d0fa2069450b8a390a5a39645ae809b038a02cc21389c10ade04e44f585ed0c5e221443e88210fc2213c150856d03ee07ec0f680728273195c12e84530c363d5a05cc01702c6261c06880f113ca03bc4968b0f04520894109874f0b36135405c89db11aa0464093823713be01145ed85310a7604e40d0809901361ef44f880390237005c4f580510e7a1f044f78b650f6a1b243c28a9b13e500e62018bd70bda21344298aa90ff62a843168af10c1237043e0866303ee07b464e87c911121f9c2368039087503463a78119163a005c08d889f05fe2c3c2cd8ec3044a08a429e804501a1046e00b811900b2050429d811b0116024c6fe83cb0f6a27ca08dc017023201640a0853b0236099e462864503b5046e00b81191d6e24b413382fb0e7201640a0853713ca261c074853d0a7604ec06e874f008a14c43de819516da27c404c8895014a16f4156811b063d0ab600b88950e661c9402c831315722ec41298a9b040e1e146fd80870d2a283a133c017023201640a0853713ca261c074853d0a7604ec06e874f1e2a0a4450b8229147222540528b5d0237046c6b6865503b71f044f7411b93820bcc4f289df13d617b42018b1703d207dc01b896b03b6107a068cec30a76046426a811b01a2365c0cc85610fe62d740af40dd855a1d3c08c8017130e03744e0809716ba36ac1e189f30132017c44a826681bb0ab43a78119163a005c1a983771c6a25ac06e8eb9113d0ab63a78119163a0ab41a9837106ea0dcc06e8eb911350ab63a78119163a0ab44c283731c72037475c8ae6855b04645ae82ad07060b063db89a0855b1d3c08c8097078636ac04c805f16ba225409d82ad0f6e24fa156c74f02322c743db8c2a8487249c74e8eb4847f09ec10741db88ba11fc03d899683533aac4f34163932a005c740412f828a038c02f809881c7088417e8dab04de1ca438e872b03ce07fc44940dd85fe3c5426a82250235031600b8ac0803f0bf411081ff1036357c1568a4505b204546c7831f0e3a0f0c5598276802f007c00b824b01c604bc5554017803e037406283f3002e2fb408c874f1e2a2c3c02282c705ee0c7c58e87390a6200c429d83bb08c6171a00bc0c507e6023400f801705ee04440d481db02c600c41ac416383b606a400b82f7022203141f9808d003e058c103835882c7005c0a281b902c606a417b8107018a037400f81e9047e23045e58242847f005c501801f05ee04440ed8bb90352037404880c507e6023412d8087089612fc22d83ad1a51076e0d4801701ba024406283f3011a096c0b184db003e00240eb81d903fe076c32c823f0d02280c1db8d61058211a422e8425097e112a11fc0c507e6023412d81db0cb206a400b82f7025208fa0edc0c507e6023412d801f03fe03740438bcb02c606a400b82f70222041c0f481db028a06e4121c2430f6a296a121c2430f6a3b4a121c98d144e24c42d48cf51d41076e0ff84db03d231443de8ba114d628946e98a588353005c06283f3011a096c00f80dd038e06a40ff81db010e2f2c0f2c67518aa17242aa8627096e17a20edc01f002e071c0a282f70222058c26d8c51038e051436080050c4e05fc68141a9803e005c0e3814500620bdc08880dd012203141f9808d02c607a45dc8899035222046e98861089612cc63a41a982c6007c0188111020e03141f9808d04b6136c06e82050cae226c628886510c20e3c2148ae7184a0bcc1bb8863104234ba00bc0c507e6023412d80dd003e2fa40ed801705fe04441628b11058e0c7c5b487290e3a1c9c07783af0352) (ReplayFast.packedGroup 6 0x3cc1cd849901f60e6c219812f164e03dc25f412f886604bc0d68c6c825f0e6c39f8593162a243c0dc80f7002e06144fc8d390276016403f8481091a14343988acc81f70e6c151849881e7261c1aa815301e63a1c2608d2481e7310407d8e8701e61cfc6208cb5066226943dc8bf113e503ee1aa80fb113e3a1c07b859304560cc44d2810b09aa014420b85fb03fe058c0dd8541070604bc6c48395199e05441b5416383fe1ee40b189f2870715041c18c010e56378a26ac4330f8221d4193422b8442304207dc3fd083a27ac250886f155203ec1098e87162a279c6ca8229182103ee01480fb09aa3a1c39f859309823004115842f028a1cac51c832089831f042a041538e7e164c21989ef125e3af44f58e0506623a1c0fb8949134a2c5407b8039085a0c9c26089cd0f6a27cc3ec8f2f165a2fc433f8b7112de133c5d481530426108c52284d5801213ca260c73f06b627dc5b88782864f03dc39f8593064e06ec2a08cb515c23b1469244a18d161282151cefb0545123639f859308fe121c4768507121e123225fc73f0b260fd43c48c0d16a112860fb860e89331cfc2c98165038225cc2e58cbd0e621d743af8499002a004c00588d915fa0d1c67e44998b261e2439f8edf11da121c2f280f315c2061a246c4cd0a9911be64c8bfe88db15140e3814488d315840cd85c488b31ba457c86590e09114e26685330a11114629f86d6888f1b3433e835f0f4511062fd83010e7510be3928ce6884b070c17380b688031514616435586aa259c198896487eb01445da437380a20dca1c6c3e5071a0f8a0c8c19101310e360da89e286ab0d544b2425f845218fc12f435586aa0e321e1c63b045224ec19043ad85fa30d21cfc7d7140e17921c7c76317010e364b5834112c90e161098c7304510876315862f055208721c1c73f196a15042c28973073e03dc600832703761ce457081451e66392a1bbc63f09190dd62fd84e686ab0d141a3835512810dce39e893686e303cc07d845884770684127410d86ce2aa45fe85a30c5e043411d435b8afa1d7c267871a86b315f45cb4355802e23fa1a9c54115150c9e0dd85410b0e178a037c06f00da014e17a8052863724bc026858f09750c665f08626862f1ce439584d1099a3d7c191431385da2d241f441cd87360fa40c88f5f039a056c2d88566860f0ddc17bc1f7162d0bb60e483e8858f20545cc850880cf0c7c1f48f5f039206440038011041e094c5ce80668583180433d873a856b16d42f242ad806a360a134c63b0452023416783b91b1e0c7c39b819f023e22fc7668a0484bf0ee4313808d1825080e40f881d15622a844e141fd9d4203a456140278cb229145d38099004e2c0a0fdcba91ed105f632c8266804f12d401341638072392c02f886904a61d244cd85fb10361d042148be30ec638c433882ed0c4a217c1fe87fb094104b62d985790bc9038e53984310c2e034621685fc80eb026472281c5172a050c2138f16805f1f140fd80d1005e038c03a80b881c70344044802f155e1f140e2805f03f6038c3db89a10e9200e44c989990a2215144c6807502761f0c4ce89d3096e04b405b407580be02247538aaf038a04440b1889b045231ac03a81d5016d00be3e280d1038a017c04481fb01c61edc4d087490072264c26189990a221f0c4ce89d3148a12dc04885ed016e00bc595898d085205ac096813b020e145c363885f0cfe201c5aa412d8072034c096802b1a3a2c7444d8213058905ae0e2805f016e05142f9817d0bd103463db89a10e921f147258a370e661e8c3d285bb01321b5406840e383f61f1407180f901e203dc44d81fd040604540948ea702d6097c15681d50a8209a42f941d589660752156c16b03fa038c07c80f11136088412d826985ca034212fc1fd0406045447980d082d7038c07c80f111360bf40b5420383fa038c07c80f111360bf407b87c50a82005c05c8143142e392c0d98727134202647538b3f0f620e7c4b9899e83fb038c07c80f111360bf402f816b9c960b02071c7c50a8205ac02f80e3013204540d9813e81c705ac02c80650f8a15040fd822501c6080c0fe889b09a20b1438e889283fb024c557822505fa07f413481e71dde3332071c05900ca15040dd8587027e141c08882b507ea108c0c180e308b62f02101c16b00b2097c4d081fb0f8a080c152c7ad133d097e11287491ac20b1478e420380b201942a080170e7e161465a89f711b2141c0718423073e11fc3c5416b8f8a150400b81411a76051408881bb038a02640b5889b05fa3a9c72589a10f62267c39f858513ee14243958dab073e1e1a0b5c7c50a8234ec0a281c5013208940dd8141022207ec4cc80390a2200240b581e91772080c5d78ccd0a0e25941c28dab0ad216142c18577130a267c00587530d1a1dd4458887316f6193445f416b8f8a150469d8145038a026411281fb0072144412c82531152291451c8b730486097c2c285d3133e05ac3d689a084bf179c043838c84871ce43958a2a83f71f0c121820700b2001c30287c5133a138c12f81fb022a06cc09d8033058218841e6856484871edc121426780ca151422842438f8a2684133822111360bfc0888b351c96017c0e2824302ca1f0c4ce84b7148a1b241528083016d0a96302899d09c629147a9426793421d2430282c51136099c3e184e284cf))) (q (q (ReplayFast.packedGroup 6 0x16ec5938099148a211a174c30705d21c743a48c09165a240c57e86fb066e16cc1cf890685d31d6c18382e90f421bbc37a8b2d073e3a1c01642e98eb60c1c2db85b30b762bf4352859b0f12240417486f7164e211417bc90d05ee31b2174c4ab0f461c2421f83db14720ac452285e905d2152c22280a719bd0c1e1fa86cd0eb615644818749060e1e8a2acc559121a171c483832b1201171e04a8de88ab30fd436686950eb612c432c870901be3d744838a07151e2c121fac5790b8d0c1e1dd85a885ef24042e5891f1d0a02563ad809508661d241dd8ecd071e2c6c35e83f505ee2bf42ae85bd0ab224542a68f4d16b210a438d890112320d545fc89130bda100c0fb8b2285ef02543528da90b3623ec480891317ba0bdc7a68b590f1224641aa83910bda100c48282f3060d0bde352859b1b5223ec4808bdd12261d6c04a847705ee1dfc3c642f78d4a37ec27d836f073224141aa82f3194a0b8c3868655123217b420182f687eb0fd476645cb8e921efc3de890707760e3c1fa87a50eca2bf4255839f0b06244c03b890087eb0e3c1dd80950b6616ec57e89e30956172c48c86a107ea1c222e5c3bb086618141fa8df1158e18f4112831287eb1b54189409588620fd448f85cb0e5e2a0c04a87990f7a0cf43a485b70b76038c4f1822f0625025604a833c8b970fd448f88d10f7e241a1fac43108661d6c58d890707ea10b4533833c8b8f162457e43f58862399c1fa86950b8d0fd63ad83f51eb5171e3528afc8b7f31641aa45af8d2a1a9422b4375899a13441fc842d0e9a0dd22d4ce871201169e35183548b4b2d9c4ca421b8e7e14fc2c28d98837b1c7438f87a5037a24041a68d9f0776261a0dec71f042200b438e87a50f4200bc4c38a330776070c4c183391286191c32a86f50e86165c2a08130805b168c0de871f04221db477f85ed0e7e264c38e87a5074e1e8435e8989119628cc1da82e71d9a26144c185a5131a100c6cf83391202250c32381c312b2017c37a836f0efe0e641cf83550ade00b4426886f06e22bcc55a8ed703e203642f8402d86aa02dc17a809b02ca17b44128aa90c5a084c10d825303d200b467780830e2213142358d4106ae052454f45a58e3e1c743d28ecd0422260c6cf83391202250c32c8646837b1c7c38e87a5124e06f42d1c02f130d06f651981bd07362c12271c4b109c500be1a68901066e3a6401789828b371cfc2c78b2c8b2f1ef44cf43658eba19ac33b87850e4a0d92061c0c306091326370873d125e3b9c264459189622022100c20106a915b600a800b00260fda2b2c5ff07f515461a68914840b08141aa45238e1637c428fc4bb0bb6022c057850d968a08d2279c4cf0d362c22154c31305521e92274c337130d139e25885de89c71abc09844e185ea0ea45ba428f8962275c14744dd869e250a264c05113a10fc6520835487df2f0c11486ba87b310a41b38aa919923c0a16ec2dd06a90f5e51b87a485bf1a5475442ab8b1e301a154c5bb01190a4e04481b11e810a1616f835485070ac43d142678b1e190a09ec6530e7a01442a28667096230843c1870d0e0616342bc85890566283c3578ab30d9a20bc2fc8131052604f4174809904ce16e4048413d8ca6022455285c91d8e148c292851f027a1cec0618c50843b0e641aa4217842e32e44944217924e005c5de41d1802e021671b8a9c809f005c54e403d98de267a00dc3670992165c2a88492800310a42f6803d000207e40f883d9191221bc43c804f00360cdc5548817043a365431587c310160aa43db83d7111e0a0c14586650b5d00f621485ed007a0f64306886f10f221dc19b834b069a2aa440b883b09323a0c6ca862b0f8607443f282170f6e0f5c14288311b9500f621485ed03e607ac042803d10be1fec19b834d0931021621487c50bda21f444188711076182421a809f0f861a3c1a6803f894a212c741403d83d607cc21485ed1b2a18ac154803d013e20d443886630f861edc19b85af101e087201ecd950bda07ac0f98337085218ac154803f043a00f440683f107de0aac04244d598421d743af84570fb113062998ac4897f0d044ce403d885218ac154803f043a00f440684cb010a145c155c18d09250a9e15582a68933087474187eb101912362f6803f16b618ac15485a50b5e224444685a70c7112063478685109e100c65984dc881b1d243a389b287eb1b7c32584310c8a318c046870487070df43aa8d410ed22b7a1b8c4c50ad6137a0b6c40309ca215c42987e115423b5c55a81f903d61a3c1408adf02d90dae028858d170506be0d78c0a854712c461d41539ca212ea0a0c13f1b9a0502068c5ff045a18ec36980d0825f2084438860681e703cc09781530736277c151839b130e0dac1a28e87129206ec638436b87363dc2151c39b130e0a8c1cd87b513e6164c3e0873f165a2dc44c38d070a863a1a0a9c0f302a6277c4c6834706620d14486822b9356005c4a74153825e1cfc2c98153178a0fd43c4875d0ebe08ac35a801501ee2aec1a38e70854703dc743422b8e7e1cc43ae875f026a14320c2c1ff06e9058e1a3891882a704bc0a985911ecd054e20685910e7e370c2c98b511c3a1ccc39887270a1a31ec1b88221164e383a079c0f3025d05463ae8c52825f04bc60a8954825f27940978913068e264a097c017092903ee198899281e7) (ReplayFast.packedGroup 6 0xd562018bb6843f087c1aa44f389e60d5213dcf1306a907ee13d81fa804f09ec01340f384f603ca0b5c27b02d5019e13d806686d70dac1aa443f887e0d5233bce6f06a919d672e83548ccf09ec443466594c20d52331ca2d06a9193643d83548c8f23d41aa437b84f60dea321cea706a909b613683548c733bf41aa462d9de60d52315c83706a9187e62783548b5716ac1aa461b84f6337230ac9ed06a9184e65483548c232ae41aa434386860d52303c84106a917ee5be83548beb28f41aa45f396b20d52135c26b06a9179e59b83548bc309ec581428d851a0d52166c2cd06a90b2e165835485930b241aa408384f6020a2ebc27b0d6d0a6e14d8354852b0a541aa45cb8d3a0d522e3c27b0d71157e13d86b4873b0e741aa42d585aa0d52105c27b0415020613d808080ff09ec03f42eb84f60baa139c27b04e509de13d8276853f0a7c1aa407b80f60d52106c27b0419156613d8a9a874709ec1d1451b8d2e0d5228bc6a906a9143e353835489971ab41aa429985320d521c9c39306a90a5e14b8354841308241aa42d785ae0d5216cc2d906a90b6e16d8354872f0e5c1aa44bf8e8e26ba24bc53b0bc511be15f860285831364160426d8c0209b20a5c99d169a2d3c4dd801701ab12fc4f740bd85f2052c06a84cb017a218c28b42718262178c23b84bc843f014457b41e78c02087c13881e6889b024c0d88b8c888b11bc63e443d8cae24ca1fac03912ae39a44a34399934a00e44a4438f9a0e2fca1acc08906b20e644e440bf828602fc0a2435981260efc4438312866b1efc4c3431b8e821cd46828aec851f01dc4968c3113bd083e35786ca83fb161439f84cd051d06b62bb8a0e81571274287409580ae083c6528f01120e015c04a8e37066902567808907035a23ec0c7890505c6025448c80ab1226015c1b7839912020d5417980e903ee07f41508915103e20745588aa117ae24344dc8b7b0cfe1ed45e889210fb2298a04acf01120e015c18d890d012a0cd218dcf01120e02ac489869f0e7a01443c2839b125e015c329831b082a11f408585990aae155439d8ecd194a185468082e30886097218dc65312021cf434f84fb120a0bcc0288785073623ec1b7805718ce188439b81e903fa245465282e317a22a22055cca50e7e3c044838057015601441c7890d07de0fd448e82e30caa24bc04a8daf06360d6424b8ad709da042c4d443f58f82015a1c7c0570822195c10783598e7e24bc5c984968157015c05583358f6a2482154cad3070909a65f089b881573c0448380570156243404a820e81573c0448380570156083e3e0891c81570eec5e38e3707321d6c39f82e3071e359c32c8c57092e2dfc6da8317016602ac1078031006a10f422640579202015c63642678b62178a02bc9011d0e099c38f871d0e4a015c49083bb164e3584154405780ae2efa133c057123a3a1c1fa8c6d088a1e0c13389190d561a6457e826906b1097e12f83c284d316cc766411d8b62134c08e85670bc606d40ad426780ae247430283f5088a1e0c7438335073231b413482670d6a19ac58d835884cf3a1c19a839906aa07dc1fa84450f062c9c63681ad11f62ccc13342699d0e0cd41cc835500ae24741fa84450f062c9c636818f120a0d8c13487b312423b341dd85bb05da29ba133c67f01a62f7422988ed04ce141c48a872b09a214fc56e890d042625bc114444580ae238448e43f59d0e0fd43c0833487eb163447d858914123a1c1fa8dc706aa0e1c2c28bdd122615a402b891d09f624141798c6d164e111448a8c5f0986213442b836710420c340f481f7123217e43ee861f0cae1ecc486892109261684766444598da015c48e831906b31ecc49043198b6e3b3217bc5ed0889015e4808057164d073639f835880af00b4780890705c60bdc497890118da07341f48057060f0c6412f41cd9e02241c171830707220bdc5ac81b503920f742e38dfd0e4a1ccc39c82ff0f06301c0e68ef080af243401689211e02241c17b8b59125e2404636855905c60d5448c81f7060e0e44482839b11f60dbc45e89090bca17a41f483a70c4e0ee404d85cb0abe146c02182290c8a233402b820f04a9157e0168f01120e0bdc4808b5906aa24bc48c81f71dae34cc489867f0a66157c61045cb85e621bc43c88251042122c072830c8b8f0b8c0e483dd140e2a2411280668ab30b8c25b84b10bba189c1f48313150a175c112804500ce3694544433598da2bfc59343079e02241c480830719490bde4808b2707ea1a54780890705c6211417b877f060f312c63642f7921a0fd434a86610b0a244c2c688fb0b1228242b48f01120e22f4484878509f6371c1b7890506aa24045ee830702da0bdc2fc8918860f3c0448383f5114e329217bc90117ba0dbc4868913117a24240b68ca512320ba632a8cfe805b1d6c174802d07ea1a543668ba30e0a394c2e880df01321e9c1df83cd066900b63ad82f70d4a1a5457e85b3060e1e1c38e802d0f421bc41cf8e86888b2ad41ec886e860f0bdc352869515fa16cc183839f120e04b43ad86a7066e240c3a487a10f4a1b540d78a9a860f1a9434a8afd0b661d6c25b86f10f421e9c3a48a3306690bde480830709620bda183c75b05d22cb4480871d0e1a2c9c52285bb0f4a28e42f242e98eb60c1c17486950d9a2cb4390871d0cfa32fc3d18901056e)) (q (ReplayFast.packedGroup 6 0xd3402b85450a7607143e685e5025a15a42c486dd002a002c00983fb035e2a5c3a4867b1cbe326c39e8cff0caa3a620d7c3c5032722841958aa682e3040405381710a8207145fa85e482e3029c0b882f701bd05c6080808b0eb6029c352850f0d0204b40d78171078a12544b98361115505c63ad80df1a3625ca080c0a70eb6040406f89730b0a30842a085e50d4a064c0e5817111561a02080ca37014e04042bc858905830054005801311420cc444d41018eb60844080834d00ae15143e68a37194617941e48a390f361c2419b850f000210aa080ca370eb6084405389a5020227ac14685e5079228e43a3879b0e12279c33f833b00ae15144ef86c7062207ba146c5790b12283a080c0a70eb6328c34d8682814f1d6c3668695014e1e8438e8b2d0202176414641018d9a029c3d381010c7e28ca080c6cd0eb6029c3d0874914f90006201800081c70cbc01640df9d662792053c75b0d2a1b342dd835f087e029c2c680df0cfa31a439087290e6e19cc3c2855901c5037e06f874901c716ec366869506be1c244f18a451c0d037e33c85bb0d9a1a541af8709148a278c3ad80df087e308451484670f46038c45781010f0a111c1bd83cf00220bf40eb82c081c7038c0ee822d19a209ca080c73d014e173c366869506be1c242dd875b01be02640568a4513c62e8c21f8c211452024431e844b1a2600241398cd11c0d029e366869506be1c242dd875b01be02640538b6d148a278c21f8ba3184228a46518deb165a1c8438e867d0f46111c1bd83cf1a36004400480d115c218f40c18c3102010d7e2dd86950eb6174425b8b2d01321c8438e8cf2851b1d6c34a87090f421e9c27587290e3a2a3c33e8b2d06be0a342c68d1a866f1d6c25f840d143616943d3833713ce28cc0e484b705ce179438486950db910363ad84bf0962183434a8ba30e1219644ab85510b76278c20645518eb612fc3d384eb14720f6c2a881308c1b12c43ad84bf0dba18341cf84e70aa3279c2a285508c1b12c43ad84bf0b7616cc66b86a50c1a1c242a289e30aa2279a2d2c5b30b761d6c25f85a519ae1a9425586e28b4b1d6c25f84330b761a543738ca3165a37ac390871d0cfa1e8c22382b7013212dc7298709087e2914139863d01a21692373c6950eb612fc2dd85d10dc71c2452289e312ae10361a589e6866f1d6c3d0833708191b762bc858919ad183635285890e121b2c604828316d915d64ce8341133a29d403b8a4c8a7b051409d851d1a3d106e39287370c3a106c67f4481930e389c4f8445593d610ae19b89b688030cc47444141822205021ecc9e318a90d662408454863317b402787491e222a643a883d91099080e39f89ad1a62308203ace09164e0e2c4b080e903ee10043518c470f661f0402787d9038e38dc1ac83bb16360c641f483910566255c4a38b130542253c40c82030a8a0d9c1fe807488030e2c4b088c312960e1c074816503ee0bc418683f5103e20740278ab1154211545bd86dd129d0bc617982f106f225141c886ea871707dc1c543f5870e07dc1868355103e2ac41fa87b5002e15142c888110ad2317c4ab43f5861a2074550881f1562311c5e7806507fa1ed420043ed802e1bac4a7836f07d90d560fb83870856253c19883ed128a1c5c179835507e910ae1c381f7002e0cc44d583ed0e26268c2ba849113790fb6201830d162e207c38a8ab11b6505f602787b713de10ac1a287b701d214f44a4816509b60cc44d283990a221ed4032854502fa024431d8229150e0fb41628c508a7b07dc4ef8331134a0d144a483990a220d5421685ea8857013c3da860c86ef14f403286590dce1924215837716ae263a306c2170f6e27bc37081f7024e06ec2c68c3113be100c1a28949066226941cc8511098610b42f5860d06aa21bc0698ad918c20e547518b710f1117ae2f585ed160d1b863db8f768dbf0d1435146d7919216242bc8ca117e61e12369c1bb042d1b2602f80bf1b8916760e38a7b0286022c056831307d60e442ce46c385aa08741f546c18bd2375c09840f781ee085a1cbc397042d013e4d08331009d099e2bc826687030e0436040478e82104402380f109a2338a1bbc64906ed1b061c380f3042d0fbe509842d0a2200e41f743759426190411481730c76235c5d283748b0f161c10b407380e614442a280651a422cf2348c6af028a04fc02f8c38809f26845e4869112c6013c4df436b86d6085a35dc1c1042d1ae646989848c7f072445b459f8cb22c822cdc1e306f50e362cd838c86ef18fc03283770b3e2c621f8c2d91089085e10b8eaf1259085e10b8345124d085e10b8922859708741f88b8f076e0b2c1f146b7857e1aba35ac5e90bca16c42a546b189563d4a282c505102a108c22d84ab147e33b42f4459b876207245f3450d8bba1c321c5c68d07150a4e0e389e30e020a4c09841e5838e20f44f181e488e300e44d942f78f1e37742cd8680813f28e4384403f880617b4214867b07b20bdc2388833013e00fc21a429f8a1a096a13cc279053d1ab600882ff14611aa60448bd1165604e46ba46a7917a233c46a801711851a8e0a5895e8d03005434043518caa2aca001c0e901c2039c06c83510006208a34ec4ff0066344a34dc73d0d56162459646978f0e37ec0a886838af2283a340c01300162cec451467b898617b420183d91dc5) (ReplayFast.packedGroup 6 0x14e0e3853b009219243bf897d0a421672025c53b03c6040418285d10fc501265a586d8805700a425b80fd114e0004216802b0bb2079401484b701fa10b401585d90d2a1d7461082750c9e229c0e381bd043a064c0ee85f70e0201241bd8c5480930044004810300d20512015c8a70eba1a5408087830db21c741084029914e06f410e869501fa193c13a8391105e1c24169829304e614ec0688c228047071c0168193037a08741c8836f0d2a1d74610845d0002013c014853b005612c45f2813113c61c243678099129a008c041402b842e011401584950092260c59489a3068a260c13089448093049c1ea8a8d06720cc446589890cc21db43748943007a04b417a83a91332100c024886f10f221dc4398825102e13840378055009607e40298383093e03ea025c2f507521384037805508061d54145804b00a60e0c05080fb8ae611ca025c40301ce1f540b6804b0ae6046a02ac4030eaa09f434783830236039c02587d48093100c2f682f50eaa3b5c0f88ab503d609f434784e1104e21443fa8371183500ae3a781190a5a04fc6a98102805300b40de821d07221a543ae8c2101f6005c0148c15005a03ec14181bd0722087400b80290d2a1d74610876d068a26544c684290056041c0888115184a13641ec8105063a0c5477f898b133100ae01686950eba30840c981bd043a03ec1c8801700520d14141898d132a232c4c4800103ca0c3c0e3812708ba013c374829d13c60f642e485dd0a1a189c1db85e50e1218f42b4877f0d7a3064024810f00aa320c015813a821f082c1c44049813610a426182170012073c04180b70092085407380d90f961f2442487ff054220cc1b38d0d0a26063408742a1886e10e41ff84a4842b10a462f8cf9109a214c2d68aa90ff618c421b8439042a0ffc3e9429d802e024c04483f304660044004806910a90a0e00b81c703261a543ae8c21000212c42a286c1012604541f9813f1aa62e241194029838e00040278193042e1a543ae8c21128625544a3895701d20bcc26183f512b6328c2fc873d0ad2317c426885706ce208415081e91c660e243f780290066253c4da813a81f7049c0de821d0722064c10b86950eba3084000804f1bda03ec4c18945136203a44d180a704c304b41fa89b681f7000402786950eba30846f683d50eda1ba407d8331128600f44ca80a70eaa0bd4261812d131a364c4cc40fb8d2a1d7461080fa84231a5413a81dd10b106f610881bd1bb6015c3758dec842306f44a18c470dd62c9a0dec2e315fe06a40d7cd9f00ad06a60e383ea832716341cd8dea825b1a5422e85f90e7a0ba207ec4b10c2e20ba053c2e3108900fe36585e909622e12016c03f005a03f42c48101025a029a08dc3571a82098408d412d8b1230242558001038e1b2c2f2853b0b92330c0cf83231bd903f607e803e814f0d3c02b403f805a000401f858909563024053894305c61c3438486450c52023c15e8c5500ae04041908d9e82031c943998782814f00fc2c4892f005a36a410b8a15072217cc25580a712b6251c62282f30202311c59385910a82255407483ec8203162436581c7068e015a053c00105c61c3438486450c52023c049834707b2015a01fc867154e0d1c1988057002e2282016c02d00ae1a940de402d8d4a2a9c3528331068a379400b8866803b16142a0873f15b50006000801d005a16ec2d989e305be0d1c02b81c718ae0cc46f2402d805a00041cf8a3b035d00b600e86a5014e00fc0168579037900fe00e87810002071c582401d8002029c00e84ab020217442bc8ecd05810076000803f038e029c096801d0b122a9c5e98aa7002e27fa00ec001003a00fc3ad8ca3073e16442dd89e301321c2438684310f3e2ecc31e403f80021d6c610802d032606a400e8a0704220e7c01f85bb13c621146584211805a06a4000801d140e04b40538589037b0d1c55341a98002029c25581010ba215e4766833b1141040600084b714661d6c0804193805a08dc6ed4101965a06bc38e85bb12e900fe1cf85e90b6e152a00ec2d3053900063ad8001003a04042c484ab18121b2c0c986af007d04060538101141e004c00a800b1ab1064e36a82830e11040600e80010eb616cc2bc85e3146a345c596401d8002029c3ad86a501c60a3450785b313c2139c2ef85e3146a27944ef849b003a06ba071c341005d00760c9821107910006053875b0dd2038c2db85b30b9e328c00e86a50a1e2dc400a800b0026335c34083fb07ee15142a08b85122e00041a4834b10cd007600e803f805a0d347b3401d803a330470d801d19823a6200ec0e30b6e06a43ad80e30b9e2cb4651876d003a27ac1a08efe803b1d6c61080df01c6151409385cf165a16843748ac10e3a3cec2148f0310b60414438803f003a3b5a071c0a70eb6040424d84ab096e12c42ec819301c615043e681af01be08443d086f10daa2cb404c8723033206f42b38341141d08463ad8ca304221c743cd8b2d066e19fc21484550bda100c69140018002397a0d7c75b0f4a1e9c38e86f11659064e3a483d682e30cec4d241018eb604043d287a702e21d2405381af0bca04b42c48192835f1d6c08087a50f4e05c436a86af069a00b20b8c6d50e92029c14689a50bca1abc19d802c8203029c0808171051a17940e28f65005905c6080875b0422029c374817109b6)))) (q (q (q (ReplayFast.packedGroup 6 0x8c2bc803b130a1d54016853b132a00844c984c30b2226344978999085a12dc2ee809913060afc15d82f51b2617f202ac5b51591000e0118579005217cc3af803b130a0df449789990b222634016853b132a00844c988cb13120f542a780010cfe04140f481f303d6250c00182e3002e327c3228c5504aa09741e9822300b216d40cc811b1135012601480230af21e241f589e30dfe0ad201dc02907220e32017c0e907e900b601185790052071c2f185b513c60fac0148391004615e449780290be600840e3859104ce178c2da89e308b617a425b8561005a02642168001009e31541db82bf057600bc4cc8993130a26544c689830eaa130c17a83391b2604cc4a1402f842e0cc41a289b1136e2ca41aa402d8736061c643807e804300a40118579125e00842c8854106b50086010873f004615e4497845b0a6607f452140218002015c01480230ebe2d44267873f0af2376c6cf80210a7e33541838269058e06d46fe40218002013c011875f0af200a44b9839100ae0d1c4c287551bb60b8c4ca892f1332232c4c48d9f06de2d4410b8c210cfe17cc1ad842d131a01242ee85eb162200b40108a07074e189c2f2809b0b4200bc304886f104a0d9c459848b0f2a1c6435e84930c8a2b8a017c0210a9e0ff45d4803b0c1621bc4128769091600bc177863b139d00ee0f481eb005e19141148dac805f1d5421483ab0076146405e885d021e0422016c0291bb60b8c5888312805300a4017834100533ba4000804f0f6e000402780230af224bc04b8029005a02c44c389e513ce01a428780550f1203ec10b83930a9610b44ef80e906f2100c3aa82f3113a0d144e6894880d3000402780230af224bc04b8029130e2794374817d00d1025e016854100ae3d940168541069a015a024c541099e116c06380490b6a22aa024c541187e048c003821a805b012401640698002025a016c001004615e449786e900ae01a42ae812d0b563004016412d804601a42ae85b50b42015c05880010af224bc3af86e9042e04b425886c10d5e03ec287802d0e7e2afc1018b01102a0f040948f2908c500b6016804e81f7008c2bc892f08b6135407d412d809e24bc3af86e9085a0d6c01487b7130e27944f389df01d205f479d850f0f060d14390812c80d3015c0588001009e008c2bc892f0ebe1ba42f185df037612c410b842d06b600a43db898713ca277c0be850f0f061e241a2872100d204b658389488163008c2d884d30e9e02c402b81190a7614aa058c0010161047e3a785311b2e047c0ad411b89ae159a001c5ed0d8e07bc5fb83110005043e1328668820b130c201860f10f221dc40b8ab115d6102426f80e701b205a414480d184c609943ed40b1824e025e04b8f6680930d347b2402d80521edc4c3817d13c9008e011802d1b1a043c0828001009e008c2d7804918421d842c2878900de034419386af1a360b32016c105021e02c451c8001009e008c2d780490b0a13546048101005a0c84191822f0321043e000804f004616bc024858509aa302425581010bd217942a085330b92330c0cf83231b190416000804f004616bc024858509aa12ac016870d0e12191432e833d01fb1504107404b89562bec36540498046037c01180d10002013c3db89870096115c2558029005a1ba407e89490c8a01242f340fd80463812025c001009e008c068802d01be1edc32786e90096191c70d40f3909e21c41ac40d1805a008c000804f125e1cf434f8173008216242c2883f01fa33fa016c001004600b404b869f0002013c497883f0b0a261c743813d025a386a050c1f90be100b600080230dd203cc22e869509aa034407986950046028401640fb81f602861f880a081f7000437480d081e700b42588001009e008c22b86a50e8a196405040d181be012e02780290f6e012a050c0010e0e013a037c48f184100b6000804f004601140168457107e1a94604878900de037c39f8c210e620344282854100ae02842d5834d01e5028602280230002013c0168457107e3024352878900de037c39f8c210e6203443b084ab0e8a18f468d82d90e12023c045809301410346299845315aa1b2c0bc8129058d028639f8023000214142a081cb19b101be0118001009e00b422b86a509561d1431e82370f6e00a403789de805b0004027845d0d2a135401480df0f6e00b44ef863d046e01be4c38001009e100c2f686e90092015410b80e900d21e242b484e5109a214c55487fb15423b5c6e08e8703da049c198849908520e62034c0e908060e4c19889c10eaa0d1c1798057113a0e6202ac58d0b5500b6000804f005201143db89df1c360004374802d0096179a029c6af0a762e32016c0010d2a1ba4016870505b2012e4c3804982fa3a1a016c4b70936100c2f6875d0d2a1af43678689013210a44f385b9005a17642948117023e05c402b402d8f061c743918527130e14ec74340298f6e27aa011c02d0cc21a543ae8c210326085c0de836f072208740118057005200ac053812d068e308405382e30002013c4c98989119626144c6899901c21d540b6856902021e0c6cf871d1e22265454484b703920bb438485e50bd20e9c35e85a10a3a1e5415483248057376c02b4029914e376a011c02d037a0e440008695038e008c13a88a701fa00a425b802b0a76192402482110096014c2f185250b39) (ReplayFast.packedGroup 6 0xb1a04fc0a501be1ef43d680810f7627bc3b6871d0e4206f415082b713be10b404f82c788f601043a1409f837a02044f384c3042a1684249885b10e238144a48a45058e1c242ea809e858f19fc34982bb956a27aa15bc2a10e3e1c743d687bb13de06f411587bd042a12c414e8949067a15142f486af056b07f419642a1814a1db4240429d948a3cda149c51b087d043e2f6868d19e20ff419681fd177502963dd89ef0f7a1eb438f871d130e386c0878293014a140427a8583141e06f41158331054226941a38691120d0a4e08789870e3e1c7402781c1037a283c2c1829c821f261c2bb80e105260ad207ec1c1045502963de87ad042a043c4c387bb13de291407e8293014903f63de87ad042a038415b80fd141d0ade4c387bb13de1ef43d6871f0e3a19ac11582930542026425b85e9068e1abc48342a1930e1eb40fe8c1081fb261c3dd89ef0f7a1eb438f871d054208ac1988e87134a07f407e40a5842a038404f8a0f09561b2c2448709014a0aa60e08098821f1d044c387bb13de1ef43d684f909fa0aa415a80e1042a386c04f8a0f0832043a15ac71f0e3a013c51a822f0bc60704674409f8e3e1c7439081bd0cfa08ac15b8099096e027c2f442a98552386a155c19713810aa63d687bd0f7627bc27e84f9056a11fc2818741130e0aa41558422856b1c7c38e804f0de2177a155c7bd0f5a1c7c38e80e1001619ac11583470662241c4d281fd0d210aa62588cd50cb2177c0ca80e1148a301409a42a183820a7607e83a0821f043c4ef84b1108a33542ef82d116d9043e21983470846241c2558a3f01fa085436881c1021d0a4e2a083a082cb059468d428b82ca166210bc1650745040e0b2810281070594041407d82ca01f20aec16502b9057e0b2815e82b705940ad416182ca05820c1c183042d0a0e1ce8216837f06fc10b427d8b1a085a13ac58b042d09be2bd8216835706ac10b41818302085a0bac175042d03d607a821682f705ec10b417f82fe085a0dbc1b7042d06e60dc821684d3164c10b4267872a085a132c39b042d03be077821680f301e410b42618b2a085a0aac155042d05de0bb8216829f053c10b408f8f1e023a11ec78f0b91013e3d0804e845f1e94027422b8f46013a10dc7a7009d08562dd804e84231944027420f8b82013a106c6db009d082e1e3804e840f0efc0274203877a013a0fec3cb009d07c61e6804e83df16f402741ed8b86013a0f2c65b009d078e1da804e83bb0eec02741cf8f3a013a0e5c799009d070636a804e837b1b3402741bb8862013a0d7c79b009d06a63cf804e834f1e5c0274197878a013a0c9c64b009d06463b2804e831f1d8c027418d8e8e013a0c4c749009d061e3b3804e82db0df40b6417d85ca1aa20bcc2d70cc905c639f89c681f7001c07d416f80a21a5a09cc089027105a600b8eda817b15bc05e401d80a200720b1c54509c5056639e8a5e8237038c08d41578ed62ab20a9c73f05550506172859e803f195400f413d8a8a2042096c5451a15048616c8638823f0b945e841098eba042208ec73f196902a61038ae4801b02a4006411b930e38141988398821f1c243818a450c79042634c8eca8197049466980ca81ff00044ce40478636011a07dc0f1028103862d9804e818f12ac6bc40bd81c2069c0b740b18e8211744a8409d813a128a04bc74108a214fc20884b10ca611245c9856d12a21cd401040818b6e013a03fc2e3035101ae3998bfa80d3058c19889b7002e0d144ad4067847a1ddc3e5826505f23232030c1530e05012626785410aee142201bc545006d00ee0c48216806f01840e28144805f12d4739402d8b02085a014c57f042d007661086ab0d320072011c331068a08aa010c7410b062eaa001c5b1092d000600080230006015c0148ddb1896367a000c0210092000c016854b0052000404484b703921b02011c02d0046000c02b8029005e189c6cf40238006008401480230af2278c1ef85b519c900be016800300ae008c2bc80290be624bc01b8a07007600bc6ed403b800606ba01bc3e9005100b600180571b3e00b4011845b0af200a42f9803b096e0204269875f0b62159c49780210092107c00180ff00ce0e440ab8e93031e0264137820d00d600dc0ac4067807600a403386ff004615e43af802d0bba0472033c00300ae376c0248003005a008c2d884d30af21d7c2b387830e3a00a43c4839100ce011401d84b705c61b4404c80550625019e298811f024100ee0338049004615e400184d30ebe16c42b3802d00ae376c32280451b3e00ec08f40678052012401185790042000c35a8a0700ae376c6d78d9e809b26646f7898c8093008c2bc84b1009216c454a40498006015c6ed8d9f0962000c0118579005217cc497800105c619644dc8307009a00be1128066805b00a41cd81c10091000e01481c700060e6c0244003842e00840118579005217cc4978001009e00ec0018331068a00b400b89a3136e00bc4d8402d842e256c4aa82f1005d000e01481c70092008c3af85790eda000c3c1871d0e4600b44f182e307b616d44a185670672065c6fc8982805b008c3af85790f061c8c38e8721020200040278029007626143aa802d0a7626540108993038e119c62a83a700aa01a438687090bca1af415f86290b421e541e9863711760c944218c5c80d300a462a8001009e)) (q (ReplayFast.packedGroup 6 0x57c241800114fa01fc62a81c702d6150463281810f5205d4118c207040602620b5c1c7026205ac0d08244833b057c062851b000208c4171807f18aa071c38584b70bb20ec410b817f027e0674122c09902ea080a118c0c514f906ce32c84b115c506b6003805904a600c40a2813b0a7604920bac7ad1c2101364398851009a264a0a7c14f01c606b2062c001018a05d419f8e87066905d60ba815e8337247c1a3899e82eb0b8c0ba81dd07d20c4c2e981c1043505d600080c502ea0d1c0bbc7ad0002267a0bac7ad123d03160af8001002e053c0ba80c502be005c00080e313e2021c34887ad03f905d60af8017000205d2062c15f002e000406281758a82053e0718480818b053c06281750d5e22dc04c417582be053c00b8001044a01ac3708189045d053e0af80c5148a00e42888017090615542e885cf047a06240a7816b013228ac0e087330455053e28d86130f7e283a05cc0b91bf903160af8039002e15a404981b3022a23bc4928b0d018a10a40bb858701be053c0d185a10b9e33e40698690829f05d40a7813b00b2117a0bbc1150366120c00081770b9e150411881a282ef057c08a8b0d11de0c7c0d98093002e1a4469e8d53049209140cd81770345066e060845e82ef024c2e882150e1619ac047415f890600046538e991c16071c0bb89611846250c375807712aa15dc2c3854110ce057c337851b0ce231541ec82170dfe0bec1b6819b026105de6538e0b068a05dc611415f8dd6071c00081dd0c4e0ee425b81310aaa08f45a58ec302fe3194277815e82ef00040bb82b5054a077215ac72b0e7230dc1ec4177838e00040bb85770b0e15040af8c5507b21bfc09882a50429057e2a081c703ba189c1dc83af096e391c0af8131047a04f473e8bdb1e2a242c022822d07ed05de37581c7090600040bb85550b9e31940bf813f033e04641ec823d03b905de37581c7090600044cf82b518aa0f6437f811502ed0ad63d681dc82ef04c40d1854102ee08c62ad8c6483bf06240ee822e8167064c3978191031e15b423d4035806a09640dd81930fb208ac10389e3040602640c281dd009e02cc2aa81ef0f0e10b439082b508f502ce12c81bb03261f64115820713c6080c04c81df03ba02cc005856d002600542b2847b0bfa191411840b384b2064c3ec81bb0456081c4f18203013200d434a80b30e110ade39f82390f0a1a5455b42b58c8a308a0efc6a5095e1c2201ac0350c8a09640c987d9037608ac030c1dd184500d612c81930fb206ec11583dd04ca08741b7820713c6080c04c818500c207740f1804f0e0a37c4385867f0d2a1df40578ab70a9e15740f7842d0bee077c11885e104ba001c0f48035006214f45d48de70662264c4c68985119626244cc810513290ac6198899483bf17fc0ef42398e7e08e2155c73f1576163c2be8c9705be1e12030c00100a2132434f804102b2193c03042a18e7e15f42308ba8816702cc1f5428583ee03a45ea8387158509de0dc83ea84b31ed400041858c2e2c82043c0f91d9e35c41108087050a0c940c487b30f6a0a84095c9ef000227c2043cecf04420ca404389df00ca096432c89ef0f6606140c48bc6810f0ac42198ecf044203e46b8832903120c8458e8d471b1e065c0fe81290256026476c825904a602d44f787bb13e21f6439f8277010e33ac27787c10bd109de39f83ad103613c47198276830b261c767832901a6061454389eb06c61ecc15542b18f6a1ecc4f780011eed0a86767822101f235c414283250f5a0622142c1150256190a099c1bb0265098e07b8d0e84c315dc58041d581c2031a014c029160106fe0cb822a821f1344087414781ee161c283410f8bf613ca07ac469045d029613080a480b7016c07a814481bb0e94108804f0bfa020421640db896602da063c04f08de08ba052c02d141d026e2d080811e06279a01fc039013608dc093872513b6235424d84b70bb227bc01f803b030627c41b78267028e1cf44e089eb03aa261c20181f70d16288447c8b1306160e9c43b80db104e20ec06e843b04c61f1a051c0f501de227a04fc71d0e4a28ac02ac1fd013100fe3b687230e3e1c743dd87ad0f7a27bc052803f009e08bc0e081bd013e12ac25b8a0f0132120402a409f814a1eb43dd89ef0e3a1c7c01f804f03821ef43b68f65120e1abc24085e4809706fc13785e4807f1eec4f787bd0f5a1c7c38e80e1042a027c50784ab054200fc30b81bb0e061c2c115829d09060ac40258545067900fe15087bd0f7627bc3d680e1013e283c25580a501be020410a871f0e3a028c115829d12920ad450784ab053a252425489eb012210cc4f384c3013216fc6ff85450d5e043c2b4803e81471ef43d6808101220a84070809f141e029406f89e7042a16843dd89ef0e3a1c940e081a90132031c4a48339134a028c437836716ee041c19140a38f7a1eec4f787ad042a0a840e08099014a1db405186530e85028e3de87bb13de1eb410a80e1013e283c15080810122031c4a480a50eda0a1463f89eb081e1a8424080a319bd031e5228659018e2caa150c7bd0f7627bc3d680e1013e283c25580a501be02044f384c3042a16844ef82a1092610a442d885f1c0a21c44038949148a0adc35e8bf913d6195435842b79be21c2432a867f05750a863de87ad010210b405287bb13de1db438e87210376) (ReplayFast.packedGroup 6 0x3206ec12f001a03740b18361058e26f20c1c11507e608cc17e832281bb251447e818903ba071c06e4163994a003403087bb068a267416e8c5482bb1b6410a873303bd05560c9818f042208aa0a2c4b3101104be1878c22825b071c0ee83e907ca06241aa82170cce061c17d8b4306360ce4088815c8203064c11882e881d708540d140dd859a17d410a81151522077a05cc5870d76150407b81470bd2102c23a84431221027e20184c3109e21c454c837108121e4a035c1bb0c8a1c2a02dc0650a8a3444492400d81c6003202ac6bd070900360068f6680770624147400d9c1600342a08ee90312021c348808b012608940fe809f00d628ac1218893085e05142e9822e801b261c06f8e0b1dd200e42618189001a01a402a89f10002052c01d868b0fb207dc02d838701d2037405c836d045e0d8c0cb88d2817300e42a285a1042a14540838925017207f435740dd90c604bc42d405b9c163ba401c851103120034032854500aa27c4000814b007601a413e86d30682016c63885e30bd202fc69e89c11ae2034c07084a7096613641b18a0f013e25f2006c0691c1601544f88001029600ec06f89df1dd200e4006803f130d026e2148d7e807f07dc69b400d807214440c480df13be100c000814b0fb209f4369898703ee1284589886f10ee034c0758367155220ec04d804f045e178c2f286bd03e207f424d800d070a026421a818300be176c21480cf02760f4401f83150e75026e01c84c30312168404d85150452041c1628b1d0276016444f405580d200ec346876d01be382c774803902020374032854503121b4c6388d3d0902028c2f48bc709660152080c4c30a22062403489df085a1eec20189ef0bd633c4304886f0ee22fac09940dd8716261a01dce0b02c627c43ec898708023a1c01d80df1842021c2a0838e8077058c4f889870802062474382c30fb2382c03480dd13be00ec117812d03e2015201dc16313e2261c74380691c16100416180dd13be151401d80e90fb208540708bf302021e0c04f81c51a0504062d080650a8a15a42e985d119f231c4213869d089503764c3803b01d206243ec84331a5a0c64426822906ce0b1406e828d0202013c11781e503e2026402f86110c86227a080c4c303121684070851517e6041c0808324807700043ec828304fa1b4c36b87890e4a1c743918bf30b9603842b380c7009e08bc2f185e502aa06640f28545001a0f3c01d82291a8d058e4c38e87130e058c70585410802062404386910116024c164822503fa027c1908243069235c2147c2250639058e705806901be0a3c4c38401058603a428887bb13de2be40b189df085a0c64099c2290265058e258865907e21c2c28d85170382283c070834702c6241a147c0df0eda01a47058987090210041618e870312144426186d30f7627bc1478369080610b42f583090cfe1dbc3b984df109a2fac1bcc1bb0c8d0c2620184c317ee33c430483090ee237421b6c189009e08bc09681e503e2026218dc189030e053c0cb831b06d90d3e049834e841b1f64040816b0bc61adc11741bf841a06fa1b4c545198d0d8602b891e829f061c0a7435f830e082c07e400582460b3400282d5011a085c10a818703bd048e0ee8017031206d4503822516220c8403582ff03be02040914359842a17921aac6eb07b2085c08a8b42869f08540b1434d83121aec0ee83e905c6023410a822f04360d2e399818f15962882195c2e30c8a0caa1a4c2ad0a150d0613e87d904ce1e1c39287890da600042a285e30bd2085476f84b30abe0264105836880d301a407189ea867f078c115433d8af2071c001433b8ebe3642034c06913310ce607081de866f278c4ee423d847a17a208bc53b0b72045c0b18a7a866b06a42f2432f843608541ec432d8bca0314384432b83761c2c6f884b706150ca60e48cfa85c30b8411843278e7608ac0de83b2863f06240cb8322863b07f4190431b8c360c82161c11b1d0d0ae62678aa684a308c40ee84b7130617a42a08c8a849700043d9814a833f00045ec4125838e04c2037c1c700be08c41f482e3011a0b3c128824b042a086c53886031b72063c117405d81c6261c0e38511002e0194460854508da24940a580bf01a637140928231145e024c0cf83e90436178c09882c305aa1af415c8a710c0615a40bf849b08ce063c117872d19c2085c03789930206317c02e8853133220e434386ec862707740c4822a862313b420e810b1c910c2e0c981bb046202cc16b43078a76085477043058fb62b7c3ac8d40860708540464301818a1aca17cc081045d0bde0de867c85e30c0c180889a85df05cc0c98c790bae08440c7847b02d610b2176c2e707d10ba616b822b07d2079417542d7837608aa166c1dd07d10b1e00b8e18857f130c2a28037025a17a406985a10ad233dc5bb42bb868e247a157c0091a320abc6b642b58e7e09a41338786853713fc6c54249802e384211ec0c502621c242aa823d035109161f983d8837f06240fe822a82d702040c6804e82bf02040c684c0829f06240df40c582d61bcc33586ef018a057c24180011c3a053c62a819d02ea06ea0cec2bf011e0a7c0c0c05f046105ae0628e1d02be0004241816b029e0b8c62a8e11058209bc3d6807f80fe00040f18231042e12dc14d889682d7031470e851b08ce067437e86fb018a))) (q (q (ReplayFast.packedGroup 6 0x1340c986450376013c0d08a4500d637c425d805f0086269454b833118b5002e705800901c6003400587d900a6037c02d898702ca0cc44d2818915ea0bec0cb80f50635014e071802713be0034029806880e313141b887590fed019e201856f0bda2ad4678886f10f221dc4398711098a131c412881715622f54073807101a20d741ab806102ce052415381eb050e0274033407180e2127423940618512059c1ae4053930e046c07483190801009e00487c101c63d9c071800900ba382c0a5800d001600243ec8027032606ec1bb804d0282013c02981a10132082c36881650f0d009e705814b0fb2038c4c38065001a002c16184010a220624048807b045e08ac0e081bd004e02241078a2b141e1c9417d81651bf501560f6822e80532dbc14f400d81c6261c74380e30012076c071806100521cfc134826313ce261c00584db070203dc03481f71c1608dc09387d90dd20ad43c189c116e21a9434a82f303f62c041fe800d0846277c216801906620a844d2886f10ee17ac4e6836710762c5c21480bb1d0603b43fe87e68053038c00481db01be01a400580e3130e07dc705823700120cc44d283990a2200a44ef842d0a8e374c09940299c16062403080e30fb2002c032802901460154048807b0456070403b8c0f004d01ee0058e0b03e207f40134055809a07c4479402984420bf46c78bac801b03dc2a180290269002e07180611c160024034807b130e3a1c0a589870a1e2be43ec82371dd626941cc81890a22003402a80df0e7e002a02ac3791d4203a442683191552277c032865908b2015412d400d8312143c3ec82830f120294016800c80ff153466d407b8f82002203bc1b703560262030c0e3001201763de89f080b71cfc3c2823916e1014e0dd804d0476013a026c19305ad012e0c4809480570a0c3c28787005a2832006c1bd0456013c0f885c480171e0c59281bd0456013c0f8824e8013003401580090016048c6cf400b801a002c3ec802b007e367c004403f83be0c0c16640098056002c00087d9001a015c00b81c70012150461085850bd211e42f182150102016c36484bc80130034015800b00ae005c03080690002111413286b90296071c361868b0fb2002400a83e9011a0b3c10a821b045e1c740c985ed012229c43c18569007e264c4ca84c3013633c44c683fd0a8a0194227824700b900fe1988abd06c500260058069001a00ac02b81c7002e018413287d9040e080c1ed803f00960cf40c680810a761f8c029816b17be040c5538009035a08d4108404b801a01a4005802b000200fc4c9806107b608c410383a700ae005c22282650d72052c0e386c30d161f6402d80dd131a026c0c98075009a012c02784ad0422157c55387830e46159c0ad89f9018234e2026c06913261a2c465898d013e216c00b81c70d92260c17a898900be16842ea8cab16ee02dc08381691a72020c069846b009a2c4c5fb882703d607e42f7830480eb005c0e386c90bb2173c025403f8406081c02b844500c2099435c81c70d86005c000814b0fb200fc19e818d010214ec029816b041a2f7c069877f00ee2ada01fc1c7002e016c06e8331136200fc4d54061865208c403d402b801600ac006800b0fb2308c0ef82150626071c16682b3013202d40538c23001a071c166800b0fb2077c10a83130566026405680b50002168419c8061002a01a403f839104ca1ae410e836f00ea250c4c488cb133a1a1c4ca899303e6130c05c8145131a23a40828aa10ad61d640a6855281731f6400a8995000226742c485cf154e050c0aa810701360afc4c64075801a002c03f8265043a000403483450d4625543458074814f15042c285e880ff002c006806100f71f641f280b9043608ac2e98b5e80f3023410a822e80ef0d8c108400b801a01dc00581dd02460b34171808d042a086c1a581de8097072444b85e502d21214041400b8016384200ac18d05f1002e03b800d0016048c16682e30195002e0058077001a1eec0a582e307d2071c70e400b80160054006823103c601dc10b8328802b01e40068231039201dc103808d040607740f1804b065612dc19681310bca069c0d781bd018a029c03f80150652023403d812e80ff15dc27a8583156d01ee0e4805f022e1ea43a1807b052e2adc129855703c208d2025c0cb00ed005629d8e1c801701e40068231039201dc103808d03c601a403f87bb029612dc19685e5009606f42b482750602161c005840511ba005400980a70ea60dfc656886080ff003403b8231072e0ca203cc00d046201dc0f1832900f2085c03f4163811a1ea40b484870105045e0e4811680ff01e40068077035203840ee8d9f00fd04be0e4808d0196152c25b823c80ff003403f80ca822f1504364407f840e023411884b70e1216fc149807f15f9032e3dd814a80f300340ee8d9f001a08c403b8329040e02340e581a9039e02040e481dd0f76052c25b81b30e1208f406280790a82309c1284079872e02343a1854b0f5201e40bd85c71a7219b406540dd922a0ac423840b987ca0f8c0da8b7280ef376c70c8ca501ba04bc00683d5038e045c4a281dd07d204b44a180b912aa01dc3dd86a307b20cbc10a86f90bc9045e030806901ba07cc00681c70d1a04bc3dd834513060fa44ce824507b20bb419782d304260d3c08b81bb131a25bc4ca406180c2) (ReplayFast.packedGroup 6 0x52631a8008815302a40044121824200220a2cad7001102d605a8efe828718b400441418c56002209fc61f001104e667f8008826f3c9c00441358fde0022099ce33001104c65c88008825f3244004412b86860022093cdb90011047e3a68008823734540044119925e002208bcc1f0011044e6408008821b2c2c004410b93520022082cba5001103f634c800881f7188c00440f78c32002207ac1ff001103ce329800881e3105400440ed8d560022073c41700110396312800881bb188400440d98bf2002206bc5a70011034e32a800881a31a7c00440c18e7a002205ec411001102de32b800880271d04004400d8b4600244cf800d0e82008405b80130f5a07743de854100fe04b40aa8c91028d004e0048741015e267c00980b98f762672058c83d0be9004e004863b02e61d0402080b10c9a169c30e842d0cee292c0858a5501e204445748563002502de00487410042383203fc19106710086004863b04be0fba006c99f1b3a24044c184e9130602e43d687bd191e00242a081730e8219045d28047065602dc0ff807f07f209842058021154e0904006403d832606ec01e809b042d02ee00486490a6e03dc0dc844d027e2e340468113044e222a05cc98301721ef40e38c8f0012190410282d504ba06041f440b9984600243a082050cc60b5413d865f044601fc3da8048816f00240b98741016d02ce0048173008202c40c981bb061602cc2b8847b009e022c1738185165e10b40f787ce816f188c20b82ee816b181400440af802e14dc29a811901f626446844069868a01a2055cc230d863842053c0ff133d02860e389430d86267a049c0f102220d4a004c0090f66024a04fc66707d1024e0048093013e05dc4ce409f80121eb404f80090f5a024c071812b068a1a8c000806a813f024c1a3836081271ed40044085831a06440f7822e80ff03c407c889a803301ec04f80930626006410d400b83821c12004c00b0f7a0022006c193074a08442b8400b801600344cf807f057501ae1248960801b01ac006800b043a021470e406b801a002c1658c230d86181c0e18230801b01ac004859700d600340058009013b00d40c5406b80d6002c00483470f7a01fc48f409b830e0cfa03fc2c71c2101c63de8e1080db1ccc36c406b801a002c01a8345009a0022034c955002e26c2033c0430372308c0ee806a80331ccc0c882910b89003600c8009001a016e2cb87bd0575003600c8c9500120134004800b003201844a189010fb20b8c6cf818903ba0c4c0ef805b07d22f1c0de8195013200344c9873f02a60c5c1938aa705fe15540f78463012204e403f400d80160064034800900ce01844808d9f0312016c4a182e303ba0fa43ec81df032a026426d800d131a047c0be82df03de0242033c26500c2250c0e88e1c80c30d1c0258c6c80b71f6410180fc807b016c1f186e507c9006600580090032009e2cb8345004e1ef44b040278b2e005c19887bd1379006600487c10016006411b8345133a308c00dc7d9014d00663ec800b0eda01a401381270bda0f5400486a3016a02dc00d89431196262401e801705c6260c03389930556054c0308995085202ac03680bd0e5601c43fc8bb3097602640e0821b0e1205c41fe842300320ab4109810d0cfe3bb2038c00b002e02ea036c00b0fb2054c1718027001203e4041842300da1fe45d983e9017212ec04c8137082607045b1406d8e7e0b8c00b87d90462080c1ee805f0d92109414f84f71885018600587d902a61cfc1558027008a063429b81f5148602e405e835b03521e041188061154d019e17a837d0bda15bc20180f300e221f441a80670d1e1a140b680d901ce02843ed80d11dae08640e988788037002c35187d90662006c0538944803701a4004800b004e1a8c05a80b7013a0cc43ec801705c626c439f8153003619fc19d87850f0622840de8709097602bc04481c31766018404d80bc80c303c407c84f709de11940298601031a398439d401b8016005c3518491134601a40048027016a1ae405b809d066226c44d383d5024e1a9c1c381f70bda182c4378879104a0d9c5548821102e0c3406980e501ae02f40c684710852006c05580d10512018403687110eae123424940bd80161f640a982e30922005c15b80b90177081c118820307ba017c46f8007002208fc11a825281731f643fc8bb3055208aa05bc023131902d6351826500861bac61140ad85a60fa2053c09f062502760fb856f050a1c64677409b8e52237c33e801106f5016e10383370461009e00487c10016009c02d809d18460d1404d899c813f070403d409d8016009c02d86a31846026e0c486eb00f607041af83130fb2085a03dc1dd03122e3c17681830131016e00487c100b601de70a86a280d709941f2405b8016009c0dc8c23031207741f489e305a6060a013c009046e009c0264053802e070c364402780d20024005805300ca005c2f682e30cb223040138a5300520a7c10981a5036207a40e0829d0e0a086c24d867f0b422dec4378877155221ac317842700ca17845bc85cd0ade1252029c065002e08dc0dc8027009b1f043514043837209941f282e104ed009e171865900520fa2005c0090f82038c0058f66801b17b46cd840310ae214c3f08aa11dae1824140827f0179002e705814b0012038c0138237024e1ef44f887d90016)) (q (ReplayFast.packedGroup 6 0x9c4cf80351c2e005c00440358006009c4cf80af005f009c0cd402d824600fa013c0550f5a00d43dd802e8013000c01381c70a8a0024016402f800600bc04240358006009c01684db02f6061402381c703ba024c09682cd04d600d2032c0030a8a308c004c0b700ca31c40048088810b024403b80270a8a00b42c884b101e63124092855518c901e615e808e80ab009c3d6802d1c3a00160028ca6805f009c29c8081031a2d1c1188085002a1cc40c785270ada129c03c85750bbd002e017823100aa002a016c02d133e385c0168249015900b601380ad012a0d143d686bb0a8a00b405c85450b2212c4079834f14fd025604a854507aa025c2c884b104de2e1c19940ad8336009c70e8ca70f5a0d32013c02700b501ee00181dd002e02b403d40af82f6385a023cc23008e1252005c9e30016026203cc72f0e3e045a036c729009b1cbc39b80d9192500f63358138806b17d40b0811501d5000e01a8003007a01e47054035800600f403c806d00a200d4026801d015e02c4189821100fe2f4a058c3450f661a8a057c035009a0074028819f0626084403f8aa6809b062c1a2804c80db000c01e807900da382a03cc1cf00ca060a036c03d000601b403c82c7002e02bc3de81c7059a0b6c0ae85f4815f1ef4096406d800600f40dc807900da02bc04e82c6815f02e44cf406d83ba18ec16b82ed00d902761a280958f761a8a03cc03d0352000a031c72505fe06cc072403d971600f4001863b194e06840b9822902da189c08f8d4c807b2e2c00181b5194d00b6070826f0bc5000e53e802d007a02540018c22803b014406080ed080d000e02081ab03260144060800302d205b400e8159140e01e4057820704620234031809d027203f455b857901c2051423184d71682065a031c1810106018c06d40af83260144060822f02aa038455b407980a20e440f1807907cd027607a811a812b308c016824b0079022605f810280e303041c884fb1eda010e2bc811280830144060827d04ca1e1a01ecc2302ea0104708802d007a1002020cc23054a267c4c184e9005a00f619580ca805b29f4038802d006a1f044dd402d86620274038402180a203041328dfb00a2030413281510f0e00b4553401d83260794020400d8e4a0602001c00d0042000c021801d00061ed401e81d9001a0254712403d801a010c0ec803d00a2008400980af03be17140ca80890201025674c8094808718ec02880210026133c2be8ceb032e0bfc23180f903a1000e53e800d0042000c0218541038e026e066801c8087000c04d8c23001a064c01a803d00a200840098169008e05b40828445008610b40ac852f010611ec25c82bd112e08441188099156e083c117409b801a000c0c980510042004c0b48537182e026c05880ed01fa2adc2be81ef010a2afc13188ab040e056a058c193007a0034028801302d21e0c6ee87850b1e2adc10881550b3619f204dc00301660034058816900260144010853703260e440f180fb01360d946fd8bd28167008429b84cd026200340c98035007a0144009804702da111402181590972020c44b8231010a055455b40b1804214dc2668131001a000c0c9803d0186308c01a805102da010c0ac80830972225c118808502aa2a9a001c00d006a00843da85850a8205c40e3801d0bd2000c0e68dbd0d92308a01ec00d007a04ac0588095035a3a62058c1ab001900f600681ad1845003600681eb0079003601e81d9039200840ee800d0a8201fc0e3815507d204bc0a3812d0042076405980b0801b003401e81d90f7a385a059c0210a86061c0b381a703860a5414c83f907c2069409488ea8083089c0b5403d807a1004006403d807a26f4198800c807b03240e4800d13f6064c010816903760104059847b008e10b401e80ba819300340e480c9080103ee00984cf02ae066409884628193032462340cd81c215dc2f140c983260084009816902da04140db82d501f6097412a84cf0322017c11382230e7608c404c8b8f08c60334064820f034507ae0068d5503b3008402381ce839307240108175001a07640e78d5483b3003401080471aa90726010817503531eb4163409580a2072462040219c3a008431d809500a207246ed412b80a2004c0d4812b05fa08b40d3826d057233aa0d4c169035e06a431d83f911360bfc0cb4021801a38740098021068e0032010c5a900422c9a061c167030e02f408984cf1752065c01881d905e2030a0b8c5850026061c0c2853f02e2050e07e8ada81a7034c0a540fb802603ec0a1812e83331dac0cc4009855e0022037c06f001107a61888008821f043c00441e192f600220edc36b0011007600e8008812f025c00441d388360022084c109001107466f98008839f1afc004400f801e00220e5c351001107261ba8008808f011c004416f82de00220e2c6b1001101ce03980088387082400441b7840a00220dac25f001106ce2fd8008835f132c00441ad8c2a00220d5c21f001106a633b8008834f080400441a59b9200220d0c3c3001106662208008803f007c004419786e600220c3c633001105460a8800880a30144004418588a200220c1c99b0011060650e800882fb35b4004417b887a00220b9cbc3001105c63a5800882db1904004416b92a600220b4c173001105660ac800882cf1b140044041808200220a6cc670011) (ReplayFast.packedGroup 6 0x1c6001470d80050026261c00086e9000e0304028800300120b0c53e851100161ecc0c4816f003a003c0b2804d05f61cec067831a8017001402880c10dd209f43d98189003a1e0c00780fd141d000e00180050026006c00a800700a203044c38001035e06dc00481db01d20b0c53e800b13be1ecc214801d0f0615a41468c5f026606fc426842105361abc1b3805916c1002e00d80b7024e01ca004c7c10001001e00280010f7627c2000c00501c6386c00d800500020034060805101aa034407187850232002c00880d3002e044417f8009000e0c7c0b24009800a003412c80d4800f0014060805101a21e1413380a501b206f417b870505a209ca000c005001a030406a80e30016004400386751c360144060802b01a200040698141036e0b6409081cb16661c140bc8009038201f413c400d81c6001470d80050036002c00380d501a6006400b811105fe003400f818900760c8c35781f1148a02640e2805f096e1ea409d808301dd007e00286e0801b004c0a082a30241002e009800501aa003400f80c100a2034407181190f0a05fc081800b006603740698e1a803f038c0028e1b000a004c00d8017003227c4240800d01aa034c00f80a3113e002c0198d1902fa1eb406e8225148a1bfc35783588033001402e400d800a035400680e3130e046419889a51c360014009801b01a200040698039003e0064288889f005e151c02c817d03a61ca45cd4019800a034405481e1113e03d409a400d81c6001400b80d5001a386c002801b01a6007c44f805902fa0b4452286af181d0036002801b002627c400b80d50032034c01c801f0a221ebc44f818900b205f452282e503e234ec51585470e6e003200cc0051c15005e0028a7c802b004c00280de8027038c0028e05003600144a480170032006c00280150a82161408e8137113e03d40a48013009210bc09781e70d223ba200bc01b000a252400b8019810e29f200bc00513e21eec002801b129200542a08a7d0d2227c406a80d305a205f46b887ad007500560028e050f82038c00280150f7a27c43da8018802b001406a80e3000a1ef44a489f1002e005200dc0e3000a3d9a00cc00513de0144068811906763ba4592818903d206f40df8133029e04240eb8272802b001406b8051002a046419d8189164a07a406c810f00c6042a004c0030dd2034c06b814105b204843828475011e00240458257088612ea00bc0030dd2034c00980d7024205040db82d9027e039c0e587050976022c0474015800a3ba2007c00308ce0752004c0790005001600180190012006c00281c7001e005c03d8025002a008470b8003038e0b3403d807f031200240608051003a00dc189804d007a2b2a00ac1c700f6027405c400f9846000c00c801b000a00b400786e9038e002403780150046078c1038231040602340148e110156019c0608051003a00c402980750f0603f40b18a7101ee0b042ea80348047000c037800f0dd2071c004804517660fa404682cf042a0c1c10d82710d7a2b2c538854101b211740c784bd045e179438e8569027209340868d8b0276041c708806700460cc44d980691b7603a44268c5e802b08dc00c801b000a00b400786e9133e02d40508027002900de2a0809a804f000c0208051004e01c403781c70012081c118820307b600c401480750f06044c53880f701c200d602782530e5608d42b3801102b50056001801d00a200244c6806f0dd2071c5d9801507d212f44ca808d059e085410d822f04e2179435e8a710e5215042b4802f13260934261810d07fa362c26f813b19762132018c003003a0144022815f0102063429d8b8d146a031c296800b053604ca016c019000a006c3dd800f9846071c069814b001e3072002c01b003200141b08e1d068e0086001801900fe0624004899f016a0144000801d022600b40268c21004a04e2002c01900361db470e80051c3a006c00c834d194d003e1718231096e003c38580c50669006e00c801b0f5a1ecc1a280a68037006400d87b30d4600043d6806a80371ecc00d80190f5a1a8c00082ba803700643d981770d4500663e0800300321ed40188021002e006a010c021003100c600c87b500a22d4c08c8e1d00960c4c0ef81bd0aaa018408c80d1154e11dc00784dc80331ed402d80310b2e1b7c00181dd002e0062018ce210f6a016c61180030012034c17180310a4607045c740318006002406982e307d2148c0de819c805f030409c847d0299008661180030012052c06980d102320b8c38684770a3d002e0188102801300bc004803f00861ecc001800b005e04f40488017038e15140108009008206ac000805103ba062418982cd006a0acc35682eb1c8a00dc5ca80f10205010e00086df01fd00fe01780210016071c0048065008100be3e0802e806b06c404f402f8006002c017801700121ed400dc01b00ed00be00587c11c42308c00180f30012034452e400b8012002c0288e1d005e00b4653402f8012002c02b87b30002300a013c05101821e1c02187848043002400e80510182061429f858502863082005c003004e00243da802100a238740ef87c116a60464079800b0aaa0a2c04885491891002e0c6800900a20344079800a804301840104027994e02f400480b7004e1f040a5402780a203040688153029a0cec0364009805e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479494 : (runProg 6 (evenMask 217) (s2479494,get4 s2479494 0) p2479494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h28 h58 h60 h64 h90
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u28 Z3059 28) 60) 64)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u44 := (R u64 (R u60 (R u28 Z3071 28) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479494 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z4088,Z897,Z897⟩,Z1724,(R u121 Z2532 121)⟩,⟨⟨(R Z297 u69 69),Z3789,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1095,(R u101 Z1938 101),Z2754⟩,⟨⟨(R Z490 u90 90),(R Z3942 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u121 Z1279 121),Z2162,Z2904⟩,⟨⟨Z698,Z4016,Z698,Z698⟩,Z1511,Z2365,Z3204⟩⟩,⟨⟨⟨Z61,Z3570,Z61,Z61⟩,⟨Z945,Z4109,Z945,Z945⟩,Z1760,Z2590⟩,⟨⟨(R u7 Z344 7),Z3837,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1126,Z2028,Z2791⟩,⟨⟨Z540,Z3959,Z540,Z540⟩,(R Z1389 u92 92),Z2211,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z751 71),(R Z4033 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1549 u90 90),Z2382,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z4129,Z999,Z999⟩,Z1856,Z2644⟩,⟨⟨(R u65 Z418 65),Z3898,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,Z2064,Z2811⟩,⟨⟨(R Z596 u92 92),Z3980,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u60 (R u28 Z1407 28) 60),Z2262,(R u121 Z2980 121)⟩,⟨⟨Z800,Z4050,Z800,Z800⟩,Z1590,Z2424,(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨⟨Z185,Z3722,Z185,Z185⟩,⟨Z1025,Z4149,Z1025,Z1025⟩,(R u101 Z1896 101),Z2700⟩,⟨⟨Z453,Z3920,Z453,Z453⟩,Z1225,(R (R Z2140 u44 44) u58 58),Z2855⟩,⟨⟨(R Z650 u69 69),Z3997,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1476,(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z853 65),Z4068,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1653 u92 92),Z2483,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z4094,Z909,Z909⟩,Z1729,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z320 71),Z3813,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1101,Z1957,Z2765⟩,⟨⟨Z497,Z3946,Z497,Z497⟩,(R u28 Z1291 28),Z2166,(R Z2909 u128 128)⟩,⟨⟨Z704,(R Z4020 u90 90),Z704,Z704⟩,Z1518,Z2369,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z952,Z4114,Z952,Z952⟩,Z1773,Z2594⟩,⟨⟨(R u71 Z364 71),Z3861,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),Z2049,Z2795⟩,⟨⟨Z573,Z3963,Z573,Z573⟩,Z1393,Z2218,(R u121 Z2936 121)⟩,⟨⟨Z783,Z4037,Z783,Z783⟩,Z1566,Z2388,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z1006,Z4134,Z1006,Z1006⟩,Z1865,Z2676⟩,⟨⟨(R u65 Z427 65),Z3902,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1209,(R u57 Z2076 57),Z2830⟩,⟨⟨Z602,Z3984,Z602,Z602⟩,(R u28 Z1411 28),(R Z2272 u124 124),(R u121 Z3038 121)⟩,⟨⟨Z804,Z4055,Z804,Z804⟩,Z1595,Z2434,Z3319⟩⟩,⟨⟨⟨Z190,Z3757,Z190,Z190⟩,⟨Z1050,Z4154,Z1050,Z1050⟩,(R u101 (R Z1904 u69 69) 101),Z2722⟩,⟨⟨Z459,Z3925,Z459,Z459⟩,Z1229,Z2145,Z2859⟩,⟨⟨Z670,Z4001,Z670,Z670⟩,Z1497,Z2329,(R u121 Z3149 121)⟩,⟨⟨Z864,Z4072,Z864,Z864⟩,(R (R Z1657 u92 92) u128 128),(R Z2487 u128 128),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z916 u90 90),Z4101,(R Z916 u90 90),(R Z916 u90 90)⟩,Z1752,Z2568⟩,⟨⟨(R u71 Z328 71),Z3824,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1111,(R u37 (R u7 Z1974 7) 37),Z2777⟩,⟨⟨Z522,Z3950,Z522,Z522⟩,(R u28 Z1349 28),Z2170,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z736 71),(R Z4024 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1530,Z2373,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z964,Z4118,Z964,Z964⟩,Z1817,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z368 71),Z3876,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),Z2054,Z2799⟩,⟨⟨Z579,Z3968,Z579,Z579⟩,(R u60 (R u28 Z1398 28) 60),Z2222,(R u121 Z2940 121)⟩,⟨⟨Z790,Z4041,Z790,Z790⟩,Z1581,Z2409,(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z160,Z3710,Z160,Z160⟩,⟨Z1015,Z4139,Z1015,Z1015⟩,Z1869,Z2683⟩,⟨⟨Z436,Z3906,Z436,Z436⟩,Z1215,(R u121 Z2100 121),Z2837⟩,⟨⟨Z628,Z3988,Z628,Z628⟩,(R u28 Z1415 28),(R u37 Z2290 37),Z3105⟩,⟨⟨(R u1 Z823 1),Z4059,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1603,Z2463,Z3327⟩⟩,⟨⟨⟨Z267,Z3776,Z267,Z267⟩,⟨Z1062,Z4160,Z1062,Z1062⟩,(R u37 Z1913 37),(R u101 Z2736 101)⟩,⟨⟨Z470,Z3931,Z470,Z470⟩,(R u57 Z1239 57),Z2152,Z2888⟩,⟨⟨Z681,Z4005,Z681,Z681⟩,Z1501,Z2345,(R u64 Z3161 64)⟩,⟨⟨Z876,Z4077,Z876,Z876⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2497 57),Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z932,Z4105,Z932,Z932⟩,Z1756,Z2580⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3829,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1120,(R u101 (R u71 Z2000 71) 101),Z2784⟩,⟨⟨Z529,Z3954,Z529,Z529⟩,Z1384,(R (R Z2195 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z745 71),(R Z4028 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1541,Z2377,Z3253⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z4123,Z973,Z973⟩,(R (R Z1843 u44 44) u52 52),Z2630⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,(R u71 Z1171 71),Z2058,Z2804⟩,⟨⟨Z587,Z3974,Z587,Z587⟩,(R u60 (R u28 Z1403 28) 60),Z2254,(R u121 Z2944 121)⟩,⟨⟨Z796,Z4045,Z796,Z796⟩,Z1585,Z2415,(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z181,Z3716,Z181,Z181⟩,⟨(R Z1020 u92 92),Z4145,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u101 Z1890 101),Z2692⟩,⟨⟨Z447,Z3914,Z447,Z447⟩,Z1221,Z2112,Z2845⟩,⟨⟨Z644,Z3992,Z644,Z644⟩,Z1470,(R u101 Z2310 101),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z845 65),Z4064,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u64 (R u28 Z1624 28) 64),Z2472,Z3335⟩⟩,⟨⟨⟨Z288,Z3783,Z288,Z288⟩,⟨(R Z1075 u69 69),Z4167,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1934 101),(R u101 Z2745 101)⟩,⟨⟨Z481,Z3938,Z481,Z481⟩,(R u57 Z1254 57),Z2157,Z2895⟩,⟨⟨Z690,Z4009,Z690,Z690⟩,Z1506,Z2358,Z3193⟩,⟨⟨Z883,Z4083,Z883,Z883⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2519 121),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3458,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z4089,Z902,Z902⟩,Z1726,Z2537⟩,⟨⟨(R Z298 u69 69),Z3791,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1097,(R u101 Z1939 101),Z2757⟩,⟨⟨(R Z491 u90 90),Z3943,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u121 Z1280 121),Z2163,(R Z2906 u128 128)⟩,⟨⟨Z700,(R Z4017 u90 90),Z700,Z700⟩,Z1512,Z2366,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3586,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z947,Z4110,Z947,Z947⟩,Z1761,Z2591⟩,⟨⟨(R u71 Z361 71),Z3839,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1127,Z2029,Z2792⟩,⟨⟨Z541,Z3960,Z541,Z541⟩,(R Z1390 u92 92),Z2213,(R u121 Z2933 121)⟩,⟨⟨Z754,Z4034,Z754,Z754⟩,(R Z1551 u90 90),Z2383,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3674,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z4130,Z1000,Z1000⟩,Z1857,Z2645⟩,⟨⟨(R u65 Z421 65),Z3899,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1182,(R u57 Z2067 57),Z2813⟩,⟨⟨(R Z597 u92 92),(R Z3981 u90 90),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1408 28),Z2264,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z801,Z4052,Z801,Z801⟩,Z1591,Z2427,(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨⟨Z186,Z3724,Z186,Z186⟩,⟨Z1028,Z4151,Z1028,Z1028⟩,(R u101 Z1898 101),(R u37 Z2703 37)⟩,⟨⟨Z456,Z3921,Z456,Z456⟩,Z1226,(R (R Z2141 u44 44) u58 58),Z2856⟩,⟨⟨(R Z651 u69 69),Z3998,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1494,(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z854 65),Z4069,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1654 u92 92) u128 128),(R Z2484 u128 128),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z911 u90 90),Z4095,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1731,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z321 71),Z3818,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1102,(R u37 (R u7 Z1962 7) 37),Z2766⟩,⟨⟨Z500,Z3947,Z500,Z500⟩,(R u28 Z1302 28),Z2167,(R Z2910 u128 128)⟩,⟨⟨(R u7 Z719 7),(R Z4021 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1519,Z2370,Z3209⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,Z4115,Z954,Z954⟩,Z1799,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z365 71),Z3866,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),Z2051,Z2796⟩,⟨⟨Z574,Z3964,Z574,Z574⟩,(R u28 Z1395 28),Z2219,(R u121 Z2937 121)⟩,⟨⟨Z785,Z4038,Z785,Z785⟩,Z1568,Z2392,Z3263⟩⟩,⟨⟨⟨Z154,Z3696,Z154,Z154⟩,⟨Z1008,Z4135,Z1008,Z1008⟩,Z1866,Z2677⟩,⟨⟨(R u65 Z428 65),(R Z3903 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1210,(R u57 Z2080 57),Z2833⟩,⟨⟨Z605,Z3985,Z605,Z605⟩,(R u60 (R u28 Z1412 28) 60),(R Z2273 u124 124),(R u121 Z3039 121)⟩,⟨⟨Z805,Z4056,Z805,Z805⟩,Z1597,Z2435,Z3321⟩⟩,⟨⟨⟨Z192,Z3762,Z192,Z192⟩,⟨Z1054,Z4156,Z1054,Z1054⟩,Z1905,(R u101 Z2729 101)⟩,⟨⟨Z460,Z3926,Z460,Z460⟩,Z1231,Z2147,(R u64 Z2867 64)⟩,⟨⟨Z675,Z4002,Z675,Z675⟩,Z1498,Z2336,(R u121 Z3150 121)⟩,⟨⟨Z871,Z4073,Z871,Z871⟩,(R (R Z1658 u92 92) u128 128),Z2488,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z4102,Z917,Z917⟩,Z1753,Z2574⟩,⟨⟨(R u71 Z330 71),Z3825,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1113,(R u101 (R u71 Z1988 71) 101),Z2780⟩,⟨⟨Z523,Z3951,Z523,Z523⟩,Z1378,(R (R Z2191 u44 44) u59 59),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z739 71),(R Z4025 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1535,Z2374,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,Z4119,Z966,Z966⟩,Z1818,Z2621⟩,⟨⟨(R u71 Z369 71),Z3880,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),Z2055,Z2801⟩,⟨⟨Z581,Z3970,Z581,Z581⟩,(R u28 Z1399 28),Z2250,(R u121 Z2941 121)⟩,⟨⟨Z791,Z4042,Z791,Z791⟩,Z1582,Z2411,(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨⟨Z162,Z3712,Z162,Z162⟩,⟨(R Z1017 u92 92),Z4140,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1870,Z2685⟩,⟨⟨Z440,Z3908,Z440,Z440⟩,Z1217,(R u121 Z2102 121),Z2839⟩,⟨⟨Z629,Z3989,Z629,Z629⟩,Z1447,Z2299,(R u57 Z3112 57)⟩,⟨⟨Z833,Z4060,Z833,Z833⟩,Z1605,Z2465,Z3328⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3778,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1070 u69 69),Z4161,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1931,(R u101 Z2738 101)⟩,⟨⟨Z473,Z3932,Z473,Z473⟩,(R u57 Z1242 57),Z2154,Z2889⟩,⟨⟨Z684,Z4006,Z684,Z684⟩,Z1502,Z2347,(R u64 Z3172 64)⟩,⟨⟨Z877,Z4078,Z877,Z877⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2499 57),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z4106,Z935,Z935⟩,Z1757,Z2587⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,Z1122,Z2011,Z2786⟩,⟨⟨Z531,Z3955,Z531,Z531⟩,Z1385,Z2201,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z746 71),(R Z4029 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1542,Z2378,Z3255⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z978 28),Z4124,(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R Z1844 u44 44) u52 52),Z2641⟩,⟨⟨(R u1 Z389 1),Z3885,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),Z2059,Z2805⟩,⟨⟨(R Z593 u92 92),Z3975,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u60 (R u28 Z1404 28) 60),Z2256,(R u121 Z2945 121)⟩,⟨⟨Z797,Z4046,Z797,Z797⟩,Z1586,Z2418,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨Z182,Z3718,Z182,Z182⟩,⟨(R Z1021 u92 92),Z4146,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u101 Z1891 101),(R Z2694 u124 124)⟩,⟨⟨Z450,Z3915,Z450,Z450⟩,Z1222,Z2117,Z2847⟩,⟨⟨(R Z646 u69 69),Z3993,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1471,(R u101 Z2311 101),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z847 65),Z4065,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1634,Z2476,Z3336⟩⟩,⟨⟨⟨Z289,Z3784,Z289,Z289⟩,Z1076,(R u101 Z1935 101),(R u101 Z2746 101)⟩,⟨⟨Z484,Z3939,Z484,Z484⟩,(R u121 Z1274 121),Z2159,Z2897⟩,⟨⟨Z695,Z4010,Z695,Z695⟩,Z1507,Z2359,Z3194⟩,⟨⟨Z884,Z4084,Z884,Z884⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2523 121),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,Z4090,Z903,Z903⟩,Z1727,Z2541⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3792,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1098,(R u101 Z1940 101),Z2760⟩,⟨⟨(R Z492 u90 90),Z3944,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1282 u90 90),Z2164,(R Z2907 u128 128)⟩,⟨⟨Z701,(R Z4018 u90 90),Z701,Z701⟩,Z1514,Z2367,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,Z4112,Z948,Z948⟩,Z1763,Z2592⟩,⟨⟨(R u71 Z362 71),Z3840,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1128,Z2035,Z2793⟩,⟨⟨Z545,Z3961,Z545,Z545⟩,(R Z1391 u92 92),Z2214,(R u121 Z2934 121)⟩,⟨⟨Z758,Z4035,Z758,Z758⟩,(R Z1552 u90 90),Z2385,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,Z4131,Z1002,Z1002⟩,Z1858,Z2646⟩,⟨⟨(R u65 Z422 65),Z3900,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1193,(R u57 Z2070 57),Z2817⟩,⟨⟨(R Z598 u92 92),Z3982,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u60 (R u28 Z1409 28) 60),Z2267,(R u121 Z3036 121)⟩,⟨⟨Z802,Z4053,Z802,Z802⟩,Z1592,Z2430,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨Z187,Z3738,Z187,Z187⟩,⟨Z1032,Z4152,Z1032,Z1032⟩,(R u101 Z1899 101),(R u37 Z2710 37)⟩,⟨⟨Z457,Z3922,Z457,Z457⟩,Z1227,(R (R Z2143 u44 44) u58 58),Z2857⟩,⟨⟨Z652,(R Z3999 u90 90),Z652,Z652⟩,Z1495,(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z856 65),Z4070,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1655 u92 92) u128 128),(R Z2485 u128 128),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z912 u90 90),Z4096,(R Z912 u90 90),(R Z912 u90 90)⟩,Z1749,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z322 71),Z3820,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1104,(R u37 (R u7 Z1971 7) 37),Z2771⟩,⟨⟨Z509,Z3948,Z509,Z509⟩,(R Z1313 u58 58),Z2168,(R Z2911 u128 128)⟩,⟨⟨(R u7 Z723 7),(R Z4022 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1528,Z2371,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z4116,Z958,Z958⟩,Z1813,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z366 71),Z3868,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1158 71),Z2052,Z2797⟩,⟨⟨Z576,Z3965,Z576,Z576⟩,(R u28 Z1396 28),Z2220,(R u121 Z2938 121)⟩,⟨⟨Z787,Z4039,Z787,Z787⟩,Z1578,Z2401,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨Z156,Z3707,Z156,Z156⟩,⟨Z1009,Z4136,Z1009,Z1009⟩,Z1867,Z2679⟩,⟨⟨(R u65 Z430 65),(R Z3904 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1212,(R u121 Z2093 121),Z2834⟩,⟨⟨Z609,Z3986,Z609,Z609⟩,(R u60 (R u28 Z1413 28) 60),(R Z2274 u124 124),(R u121 Z3040 121)⟩,⟨⟨Z806,Z4057,Z806,Z806⟩,Z1598,(R Z2457 u44 44),Z3322⟩⟩,⟨⟨⟨Z261,Z3763,Z261,Z261⟩,⟨Z1056,Z4157,Z1056,Z1056⟩,(R u37 Z1908 37),(R u101 Z2732 101)⟩,⟨⟨Z462,Z3928,Z462,Z462⟩,Z1232,Z2148,(R Z2882 u52 52)⟩,⟨⟨Z677,Z4003,Z677,Z677⟩,Z1499,Z2340,Z3158⟩,⟨⟨Z873,Z4074,Z873,Z873⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3530,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z4103,Z924,Z924⟩,Z1754,Z2577⟩,⟨⟨(R u71 Z331 71),Z3826,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1115,(R u101 (R u71 Z1997 71) 101),Z2781⟩,⟨⟨Z525,Z3952,Z525,Z525⟩,Z1379,(R (R Z2193 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z740 71),(R Z4026 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1536,Z2375,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z4120,Z969,Z969⟩,(R (R Z1839 u44 44) u52 52),Z2626⟩,⟨⟨(R u71 Z370 71),Z3881,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),Z2056,Z2802⟩,⟨⟨Z583,Z3971,Z583,Z583⟩,(R u28 Z1400 28),Z2251,(R u121 Z2942 121)⟩,⟨⟨Z794,Z4043,Z794,Z794⟩,Z1583,Z2412,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨Z178,Z3713,Z178,Z178⟩,⟨(R Z1018 u92 92),Z4142,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u37 (R Z1888 u5 5) 37),Z2686⟩,⟨⟨Z441,Z3909,Z441,Z441⟩,Z1219,(R u121 Z2106 121),Z2841⟩,⟨⟨Z635,Z3990,Z635,Z635⟩,Z1468,(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z840 65),Z4061,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1606,Z2466,Z3330⟩⟩,⟨⟨⟨Z285,Z3780,Z285,Z285⟩,⟨(R Z1072 u69 69),Z4163,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1932 101),(R u101 Z2740 101)⟩,⟨⟨Z477,Z3936,Z477,Z477⟩,(R u57 Z1248 57),Z2155,Z2891⟩,⟨⟨Z685,Z4007,Z685,Z685⟩,Z1503,Z2348,(R Z3183 u58 58)⟩,⟨⟨Z879,Z4079,Z879,Z879⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2503 57),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z938,Z4107,Z938,Z938⟩,Z1758,Z2588⟩,⟨⟨(R u7 Z340 7),Z3833,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1123,Z2022,Z2788⟩,⟨⟨Z535,Z3956,Z535,Z535⟩,Z1386,Z2203,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z748 71),(R Z4030 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1546,Z2380,Z3256⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z993 u52 52),Z4125,(R Z993 u52 52),(R Z993 u52 52)⟩,Z1846,Z2642⟩,⟨⟨Z410,Z3895,Z410,Z410⟩,(R u71 Z1174 71),Z2060,Z2806⟩,⟨⟨Z594,Z3976,Z594,Z594⟩,(R u28 Z1405 28),Z2258,(R u121 Z2977 121)⟩,⟨⟨Z798,Z4048,Z798,Z798⟩,Z1588,Z2420,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨Z183,Z3719,Z183,Z183⟩,⟨(R Z1022 u92 92),Z4147,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u101 Z1892 101),(R Z2697 u124 124)⟩,⟨⟨Z451,Z3916,Z451,Z451⟩,Z1223,Z2126,Z2850⟩,⟨⟨(R Z647 u69 69),Z3994,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1472,(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z849 65),Z4066,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1635,Z2479,Z3337⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3786,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1083,(R u101 Z1936 101),Z2748⟩,⟨⟨(R Z487 u90 90),Z3940,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u121 Z1276 121),Z2160,Z2898⟩,⟨⟨Z696,Z4012,Z696,Z696⟩,Z1508,Z2361,Z3202⟩,⟨⟨Z891,Z4085,Z891,Z891⟩,Z1712,(R u121 Z2525 121),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4092,Z906,Z906⟩,Z1728,Z2548⟩,⟨⟨(R u71 Z319 71),Z3805,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1100,(R u101 Z1941 101),Z2764⟩,⟨⟨Z493,Z3945,Z493,Z493⟩,(R u28 Z1290 28),Z2165,Z2908⟩,⟨⟨Z702,(R Z4019 u90 90),Z702,Z702⟩,Z1517,Z2368,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z950,Z4113,Z950,Z950⟩,Z1765,Z2593⟩,⟨⟨(R u71 Z363 71),Z3854,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1146 7),Z2048,Z2794⟩,⟨⟨Z546,(R Z3962 u90 90),Z546,Z546⟩,(R Z1392 u92 92),Z2217,(R u121 Z2935 121)⟩,⟨⟨Z771,Z4036,Z771,Z771⟩,Z1553,Z2386,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,Z4133,Z1003,Z1003⟩,Z1861,Z2674⟩,⟨⟨(R u65 Z424 65),Z3901,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1194,(R u57 Z2074 57),Z2824⟩,⟨⟨Z599,Z3983,Z599,Z599⟩,(R u60 (R u28 Z1410 28) 60),(R Z2270 u124 124),(R u121 Z3037 121)⟩,⟨⟨Z803,Z4054,Z803,Z803⟩,Z1594,Z2432,Z3317⟩⟩,⟨⟨⟨Z189,Z3756,Z189,Z189⟩,⟨(R Z1046 u5 5),Z4153,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨⟨Z458,Z3924,Z458,Z458⟩,Z1228,Z2144,Z2858⟩,⟨⟨Z657,Z4000,Z657,Z657⟩,Z1496,Z2325,(R u121 Z3144 121)⟩,⟨⟨Z859,Z4071,Z859,Z859⟩,(R Z1656 u128 128),(R Z2486 u128 128),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),Z4100,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1750,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z327 71),Z3821,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1106,(R u37 (R u7 Z1973 7) 37),Z2772⟩,⟨⟨Z514,Z3949,Z514,Z514⟩,Z1341,Z2169,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z733 71),(R Z4023 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1529,Z2372,Z3211⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,Z4117,Z961,Z961⟩,Z1814,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z367 71),Z3875,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1161 71),Z2053,Z2798⟩,⟨⟨Z577,Z3967,Z577,Z577⟩,(R u28 Z1397 28),Z2221,(R u121 Z2939 121)⟩,⟨⟨Z788,Z4040,Z788,Z788⟩,Z1580,Z2406,(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z157,Z3708,Z157,Z157⟩,⟨Z1012,Z4138,Z1012,Z1012⟩,Z1868,Z2680⟩,⟨⟨(R u65 Z431 65),Z3905,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1213,(R u121 Z2096 121),Z2836⟩,⟨⟨Z626,Z3987,Z626,Z626⟩,(R u60 (R u28 Z1414 28) 60),Z2276,(R u121 Z3041 121)⟩,⟨⟨Z811,Z4058,Z811,Z811⟩,Z1600,Z2462,Z3325⟩⟩,⟨⟨⟨Z264,Z3775,Z264,Z264⟩,⟨Z1060,Z4158,Z1060,Z1060⟩,(R u37 Z1910 37),(R u101 Z2734 101)⟩,⟨⟨Z467,Z3930,Z467,Z467⟩,Z1235,Z2150,Z2886⟩,⟨⟨Z678,Z4004,Z678,Z678⟩,Z1500,Z2342,(R u64 Z3160 64)⟩,⟨⟨Z875,Z4075,Z875,Z875⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2493 57),Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3534,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z930,Z4104,Z930,Z930⟩,Z1755,Z2579⟩,⟨⟨(R u71 Z332 71),Z3828,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1119,(R u101 (R u71 Z1999 71) 101),Z2783⟩,⟨⟨Z526,Z3953,Z526,Z526⟩,Z1381,(R (R Z2194 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z742 71),(R Z4027 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1540,Z2376,Z3252⟩⟩,⟨⟨⟨Z87,Z3654,Z87,Z87⟩,⟨Z970,Z4121,Z970,Z970⟩,(R (R Z1842 u44 44) u52 52),Z2627⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,(R u71 Z1169 71),Z2057,Z2803⟩,⟨⟨Z585,Z3973,Z585,Z585⟩,(R u60 (R u28 Z1401 28) 60),Z2253,(R u121 Z2943 121)⟩,⟨⟨Z795,Z4044,Z795,Z795⟩,Z1584,Z2414,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨Z179,Z3715,Z179,Z179⟩,⟨Z1019,Z4143,Z1019,Z1019⟩,(R u101 Z1889 101),Z2689⟩,⟨⟨Z446,Z3910,Z446,Z446⟩,Z1220,(R u121 Z2109 121),Z2843⟩,⟨⟨Z641,Z3991,Z641,Z641⟩,Z1469,(R u101 Z2307 101),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z843 65),Z4063,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u64 (R u28 Z1619 28) 64),Z2470,Z3333⟩⟩,⟨⟨⟨Z287,Z3782,Z287,Z287⟩,⟨(R Z1073 u69 69),Z4164,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 Z1933 101),(R u101 Z2742 101)⟩,⟨⟨Z479,Z3937,Z479,Z479⟩,(R u57 Z1253 57),Z2156,Z2892⟩,⟨⟨Z688,Z4008,Z688,Z688⟩,Z1505,Z2356,Z3192⟩,⟨⟨Z882,Z4080,Z882,Z882⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z944,Z4108,Z944,Z944⟩,Z1759,Z2589⟩,⟨⟨(R u7 Z341 7),Z3835,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1125,Z2024,Z2790⟩,⟨⟨Z538,Z3958,Z538,Z538⟩,(R Z1388 u92 92),Z2207,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z749 71),(R Z4032 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1547 u90 90),Z2381,Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z997,Z4128,Z997,Z997⟩,Z1849,Z2643⟩,⟨⟨(R u65 Z415 65),Z3896,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),Z2061,Z2807⟩,⟨⟨(R Z595 u92 92),Z3979,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 Z1406 28),Z2260,(R u121 Z2978 121)⟩,⟨⟨Z799,Z4049,Z799,Z799⟩,Z1589,Z2421,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨Z184,Z3721,Z184,Z184⟩,⟨Z1023,Z4148,Z1023,Z1023⟩,(R u101 Z1895 101),(R Z2698 u124 124)⟩,⟨⟨Z452,Z3919,Z452,Z452⟩,Z1224,(R (R Z2138 u44 44) u58 58),Z2853⟩,⟨⟨(R Z649 u69 69),Z3995,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1475,(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z851 65),Z4067,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1646,(R Z2482 u128 128),Z3338⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3787,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1094,(R u101 Z1937 101),Z2753⟩,⟨⟨(R Z489 u90 90),Z3941,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u121 Z1277 121),Z2161,Z2901⟩,⟨⟨Z697,Z4013,Z697,Z697⟩,Z1509,Z2362,Z3203⟩,⟨⟨Z894,Z4086,Z894,Z894⟩,Z1723,(R u121 Z2529 121),Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479494 ok2479494)
