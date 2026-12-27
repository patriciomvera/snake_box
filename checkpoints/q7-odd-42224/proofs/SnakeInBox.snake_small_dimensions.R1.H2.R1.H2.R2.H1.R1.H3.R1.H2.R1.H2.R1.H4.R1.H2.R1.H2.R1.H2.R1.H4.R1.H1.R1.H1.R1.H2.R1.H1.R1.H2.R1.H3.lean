import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2331718 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 450601) (lf 1908841) (lf 3383707)) (node (lf 1543675923) (lf 57729796874311) (lf 13577312605488510992432) (lf 12080144436)) (node (lf 1279072873855746060) (lf 1744981) (lf 1720442135247568958) (lf 14362992726)) (node (lf 7046832169) (lf 68725987057749) (lf 3293515) (lf 7046832169))) (node (node (lf 11074117765) (lf 103366643761306) (lf 66528037642313) (lf 13422878792)) (node (lf 99516071190675) (lf 8560262142083443753096) (lf 974899) (lf 109963377180726)) (node (lf 794657) (lf 119311441649815) (lf 3547567) (lf 125358687682646)) (node (lf 3288719399) (lf 105784551419033653416149022) (lf 3539287) (lf 3288719399))) (node (node (lf 92919001325701) (lf 516145) (lf 132506789159081) (lf 100065759117336)) (node (lf 118209782161559) (lf 5167947789) (lf 1876149) (lf 117660227125306)) (node (lf 55528894275619) (lf 66526963769429) (lf 3260711) (lf 138553901154406)) (node (lf 7583703087) (lf 8302034753247350751392) (lf 3424615) (lf 7583703087))) (node (node (lf 1695889) (lf 97926090784102505085681668) (lf 139104396091621) (lf 100066832859176)) (node (lf 119307280507017) (lf 62127843418185) (lf 1024123) (lf 15436636262)) (node (lf 1368103) (lf 136903762026697) (lf 3408193) (lf 1368103)) (node (lf 1482805) (lf 13134568226422339960868) (lf 3375481) (lf 1482805)))) (node (node (node (lf 1597573) (lf 434201) (lf 57731273498665) (lf 3506559)) (node (lf 10403094675) (lf 99135754491495030974873608) (lf 132507192107217) (lf 13893009460)) (node (lf 10805829783) (lf 48933972254741) (lf 141303956250849) (lf 16107823216)) (node (lf 128104447402149) (lf 8389402717) (lf 3342673) (lf 128104447402149))) (node (node (lf 73735) (lf 16912982196) (lf 136905372803303) (lf 14362001415)) (node (lf 117110136316053) (lf 1925325) (lf 811091) (lf 117659958689846)) (node (lf 123705863905425) (lf 118761685827734) (lf 3211535) (lf 138552827412566)) (node (lf 11879702699) (lf 1843297) (lf 3408225) (lf 11879702699))) (node (node (lf 110511187435657) (lf 565315) (lf 109412288176133265261609002) (lf 109961363914776)) (node (lf 7895918115861830975622) (lf 15906480325) (lf 8121147479) (lf 131953878499386)) (node (lf 3557072901) (lf 66526426865689) (lf 3457325) (lf 3557072901)) (node (lf 3288670225) (lf 6913040483) (lf 3359083) (lf 3288670225))) (node (node (lf 1187857) (lf 125907571875973) (lf 7584211047) (lf 109962437656616)) (node (lf 972861642219094152) (lf 101553310987325458780586000) (lf 1007675) (lf 16913031292)) (node (lf 100617059377319) (lf 123709622395033) (lf 3178821) (lf 100617059377319)) (node (lf 1387137825643986964) (lf 108203214782563847118798918) (lf 3473785) (lf 1387137825643986964)))) (node (node (node (lf 1597587) (lf 991273) (lf 66527500754985) (lf 11274616839)) (node (lf 46730922074131) (lf 128106595147913) (lf 9445818464107210014896) (lf 125356405981236)) (node (lf 14966579355) (lf 12544200348022960848916) (lf 3187075) (lf 117661971955796)) (node (lf 1044928033423917192) (lf 1826911) (lf 3473749) (lf 1044928033423917192))) (node (node (lf 1122439) (lf 516143) (lf 136904835915945) (lf 15301927012)) (node (lf 1237015) (lf 1925315) (lf 2072825) (lf 131953610063926)) (node (lf 2886000675) (lf 48934106603593) (lf 3211543) (lf 136354475212896)) (node (lf 11745452199) (lf 12986944728738600517712) (lf 3539297) (lf 11745452199))) (node (node (lf 139277) (lf 1630403) (lf 1941613) (lf 117657945423896)) (node (lf 1677910037) (lf 778319) (lf 7986798679) (lf 1695939)) (node (lf 99517145063587) (lf 123709622509769) (lf 3506485) (lf 99517145063587)) (node (lf 132503030800529) (lf 6913024035) (lf 3441009) (lf 132503030800529))) (node (node (lf 10805715081) (lf 98530627489893313900199942) (lf 132507192058031) (lf 123156577386536)) (node (lf 2080595987) (lf 132505178546321) (lf 208915598884956) (lf 123158724870216)) (node (lf 127005875298467) (lf 6107586587) (lf 3375433) (lf 127005875298467)) (node (lf 1499191) (lf 108203214782563297027211302) (lf 3375485) (lf 1499191)))) (node (node (node (lf 10000343173) (lf 11585104751532957909034) (lf 62129454227497) (lf 12214255623)) (node (lf 46732801155093) (lf 7969930299079227113608) (lf 9445818463007429755056) (lf 138550545711156)) (node (lf 270367) (lf 103367511432038939215151174) (lf 3326211) (lf 131955623329876)) (node (lf 10994736881380318601250) (lf 53332690001951) (lf 3408215) (lf 10994736881380318601250))) (node (node (lf 1122313) (lf 4228309023) (lf 136904835899561) (lf 16912449543)) (node (lf 100615582834835) (lf 6241787981) (lf 2072805) (lf 13087752250)) (node (lf 1351717) (lf 66526963769431) (lf 3522845) (lf 136354743648356)) (node (lf 16040452263) (lf 12986944727638820388896) (lf 3457381) (lf 16040452263))) (node (node (lf 13691363460) (lf 55531042054213) (lf 7584194661) (lf 131951596797976)) (node (lf 88520954929301) (lf 1827023) (lf 17249018089) (lf 14362894422)) (node (lf 125906229469349) (lf 119311441666201) (lf 3309881) (lf 125906229469349)) (node (lf 3557187619) (lf 13134568226422340206660) (lf 3359091) (lf 3557187619))) (node (node (lf 14027071633) (lf 8486430125394151096454) (lf 62129856946225) (lf 136350717116456)) (node (lf 102815008776339) (lf 6107603027) (lf 7449862207) (lf 136352864600136)) (node (lf 1384489) (lf 53332555817045) (lf 3490121) (lf 1384489)) (node (lf 12752183462) (lf 1071984270166769830) (lf 3473789) (lf 12752183462))))) (node (node (node (node (lf 1106053) (lf 450585) (lf 62129454243941) (lf 3408255)) (node (lf 1812127763) (lf 57729796874309) (lf 13577312605488510795824) (lf 13087703092)) (node (lf 4228112407) (lf 48933972369477) (lf 1720439936224313406) (lf 15034081376)) (node (lf 89464347790445215167578120) (lf 6510321749) (lf 3342667) (lf 89464347790445215167578120))) (node (node (lf 11074183301) (lf 104466155389082) (lf 62129453998121) (lf 1695879)) (node (lf 117108257235091) (lf 12175328519692063703106) (lf 1007715) (lf 12214460470)) (node (lf 6509830169) (lf 122060287959238) (lf 3178761) (lf 126458199326806)) (node (lf 7449485359) (lf 123710025162911) (lf 3318163) (lf 7449485359))) (node (node (lf 110511187370117) (lf 516129) (lf 136904835670185) (lf 102264782405656)) (node (lf 100615985488019) (lf 7315628109) (lf 1745077) (lf 123157785346106)) (node (lf 6778331173) (lf 53332287332377) (lf 3424553) (lf 136355548954736)) (node (lf 401449) (lf 9445746397716005191840) (lf 3457383) (lf 401449))) (node (node (lf 1695903) (lf 97926681079912863791333380) (lf 1135037413930598604) (lf 102265856147496)) (node (lf 88520954912905) (lf 62128917192777) (lf 8389615675) (lf 16643981379)) (node (lf 88858040197222780681601030) (lf 119311307448473) (lf 3440961) (lf 88858040197222780681601030)) (node (lf 3557187621) (lf 1892455) (lf 3408249) (lf 3557187621)))) (node (node (node (lf 1204359) (lf 991285) (lf 66528037642343) (lf 3539327)) (node (lf 10403111059) (lf 99135754527523827993837576) (lf 141303419363537) (lf 116560312827956)) (node (lf 12819112095) (lf 12544200349672429731908) (lf 141304157634800) (lf 16643981391)) (node (lf 97318121824393) (lf 68725718556749) (lf 3375445) (lf 97318121824393))) (node (node (lf 188423) (lf 1564735) (lf 132506789404873) (lf 14362402902)) (node (lf 954862087250813074) (lf 1794255) (lf 811059) (lf 123157516910646)) (node (lf 123156108132496) (lf 122060220711062) (lf 3244303) (lf 125359358771296)) (node (lf 11879702695) (lf 53332690018385) (lf 3440993) (lf 11879702695))) (node (node (lf 110512261177481) (lf 581699) (lf 16040960235) (lf 10201194520)) (node (lf 7896026205551422750854) (lf 14832738445) (lf 974951) (lf 136351925076026)) (node (lf 6778429477) (lf 53332287234073) (lf 3522861) (lf 6778429477)) (node (lf 7583703081) (lf 7181475939) (lf 3285391) (lf 7583703081))) (node (node (lf 5435957257) (lf 8412670172895966150788) (lf 7584210991) (lf 13892911144)) (node (lf 972865490711134344) (lf 101553901283135817486237712) (lf 2072701) (lf 13893173320)) (node (lf 127005338443943) (lf 136904298930329) (lf 3227973) (lf 127005338443943)) (node (lf 103915996881045) (lf 108203214782563847118798886) (lf 3506553) (lf 103915996881045)))) (node (node (node (lf 1597603) (lf 991257) (lf 57731273269289) (lf 11275395112)) (node (lf 5704425491) (lf 128107668971721) (lf 8892402629997261095088) (lf 126455917625396)) (node (lf 12819095703) (lf 12544200349672429617172) (lf 3195139) (lf 123159530176596)) (node (lf 1044931881915957384) (lf 53332690034775) (lf 3490133) (lf 1044931881915957384))) (node (node (lf 1237127) (lf 516127) (lf 128108608430249) (lf 15436144742)) (node (lf 47830836371475) (lf 1925339) (lf 2040037) (lf 136351656640566)) (node (lf 11208532131) (lf 66526426882133) (lf 3277079) (lf 138553498501216)) (node (lf 12819226795) (lf 12986944728738600517664) (lf 3375461) (lf 12819226795))) (node (node (lf 106501) (lf 1613893) (lf 68726792478821) (lf 123155503644696)) (node (lf 2214797333) (lf 909391) (lf 2039929) (lf 14227767363)) (node (lf 125905424130211) (lf 136904298930391) (lf 3522869) (lf 125905424130211)) (node (lf 97318457376912) (lf 1876069) (lf 3457393) (lf 97318457376912))) (node (node (lf 11879456905) (lf 98531217785703672605851654) (lf 1080995317913600174) (lf 125355600674856)) (node (lf 3959676955) (lf 132506252353681) (lf 1711436586065690716) (lf 125357748158536)) (node (lf 127005875364007) (lf 14832853147) (lf 3408201) (lf 127005875364007)) (node (lf 93696104730988573316399126) (lf 128108608413863) (lf 3391869) (lf 93696104730988573316399126)))) (node (node (node (lf 11074084997) (lf 11585104751532957909018) (lf 66527500738633) (lf 12214919222)) (node (lf 5704425477) (lf 8560226109437932765320) (lf 1007735) (lf 102266795671606)) (node (lf 6509830175) (lf 103367511432038939215151126) (lf 3350935) (lf 136353669906516)) (node (lf 128654538793122) (lf 6510338079) (lf 3424599) (lf 128654538793122))) (node (node (lf 79790579942186610048679940) (lf 105015911309487) (lf 128108474212521) (lf 16912539772)) (node (lf 118207768879251) (lf 7315529805) (lf 2072789) (lf 109963645616186)) (node (lf 55528088969251) (lf 53332287348761) (lf 3522847) (lf 138553766936676)) (node (lf 16040583343) (lf 141302345490641) (lf 3506533) (lf 16040583343))) (node (node (lf 9961593105864873607174) (lf 55530236715013) (lf 8389533805) (lf 136349643374616)) (node (lf 84122774184073) (lf 1958095) (lf 17249018073) (lf 15033172035)) (node (lf 125905424130181) (lf 136903762043033) (lf 3359035) (lf 125905424130181)) (node (lf 3557187603) (lf 13134568226422340206628) (lf 3506547) (lf 3557187603))) (node (node (lf 14027202705) (lf 8486466157489704943750) (lf 62129856716849) (lf 138549740404776)) (node (lf 119857371898002) (lf 5704933395) (lf 1720442135784570974) (lf 138551887888456)) (node (lf 2751782949) (lf 68725987057755) (lf 3162443) (lf 2751782949)) (node (lf 12752183446) (lf 127558852591782) (lf 3506557) (lf 12752183446))))) (node (node (node (node (lf 1204357) (lf 991287) (lf 66527500755045) (lf 3441023)) (node (lf 3422773267) (lf 99135754527527676485877828) (lf 13577312605488242360368) (lf 109963242962996)) (node (lf 6375596055) (lf 48933972369429) (lf 141304224751857) (lf 15302516836)) (node (lf 97318121824421) (lf 68725987057741) (lf 3178833) (lf 97318121824421))) (node (node (lf 13221666949) (lf 139100906021045) (lf 66527500509225) (lf 14227767303)) (node (lf 99516071190661) (lf 1695949) (lf 1007699) (lf 13893025846)) (node (lf 6509830161) (lf 999917878962077846) (lf 3227913) (lf 131955757547606)) (node (lf 7449468967) (lf 1008928926708908190) (lf 3342687) (lf 7449468967))) (node (node (lf 110512261111941) (lf 401441) (lf 9150666052579048063176) (lf 10201096216)) (node (lf 118209782145171) (lf 14027432133) (lf 991351) (lf 125356808634426)) (node (lf 55528894308389) (lf 66526426865737) (lf 3522857) (lf 138554572243056)) (node (lf 401425) (lf 9445746397716005126304) (lf 3506535) (lf 401425))) (node (node (lf 1695919) (lf 125908377215173) (lf 1957999) (lf 11274838056)) (node (lf 720660063086346376) (lf 53331750363153) (lf 1007723) (lf 16644595832)) (node (lf 100616656707747) (lf 136903762026649) (lf 3522881) (lf 100616656707747)) (node (lf 3557187605) (lf 61029942616163) (lf 3424633) (lf 3557187605)))) (node (node (node (lf 1335431) (lf 3557105689) (lf 62129454243913) (lf 10200743943)) (node (lf 84672462880915) (lf 99135754527527676485861384) (lf 141303419117745) (lf 117659824472116)) (node (lf 10671579287) (lf 12544200349672429731860) (lf 141304157634784) (lf 16644694136)) (node (lf 792726454291169416) (lf 8389369941) (lf 3391829) (lf 792726454291169416))) (node (node (lf 319495) (lf 516155) (lf 132506789404841) (lf 15033171975)) (node (lf 954862087049461892) (lf 1925327) (lf 679987) (lf 125356540198966)) (node (lf 1335331) (lf 1777753) (lf 3260687) (lf 126458870415456)) (node (lf 12819243183) (lf 53332690018337) (lf 3490145) (lf 12819243183))) (node (node (lf 110512261243017) (lf 680003) (lf 15906726059) (lf 13892780056)) (node (lf 1253401) (lf 663631) (lf 974935) (lf 138550948364346)) (node (lf 6778298373) (lf 136903762043093) (lf 3375413) (lf 6778298373)) (node (lf 7583703057) (lf 6778806307) (lf 3375473) (lf 7583703057))) (node (node (lf 5436088337) (lf 1630279) (lf 7449960551) (lf 116559507521576)) (node (lf 972865490711117960) (lf 132506252353737) (lf 1711436586065690716) (lf 116561655005256)) (node (lf 127005875314855) (lf 136903761928345) (lf 3211591) (lf 127005875314855)) (node (lf 12148056213) (lf 108203214755541699262988326) (lf 3187075) (lf 12148056213)))) (node (node (node (lf 873787397950718084) (lf 11511308763640348606488) (lf 66528037642341) (lf 12080021511)) (node (lf 3556974613) (lf 119311039013001) (lf 9445818464107209818288) (lf 131953475846196)) (node (lf 14966841503) (lf 1761367) (lf 3227907) (lf 125358553464916)) (node (lf 1044931881915941000) (lf 6510338139) (lf 3539285) (lf 1044931881915941000))) (node (node (lf 1368199) (lf 4228341815) (lf 132506789388489) (lf 16643981319)) (node (lf 84022336846697872777953286) (lf 1053962173398220994) (lf 2040021) (lf 138550679928886)) (node (lf 11476983971) (lf 48934106603545) (lf 3326231) (lf 126459138850916)) (node (lf 16040452267) (lf 12986944728738600452128) (lf 3391845) (lf 16040452267))) (node (node (lf 5167489029) (lf 46734412161093) (lf 7315742821) (lf 125354526933016)) (node (lf 1677893641) (lf 1712335) (lf 8121032793) (lf 14228676692)) (node (lf 125906229436579) (lf 123709622509721) (lf 3359031) (lf 125906229436579)) (node (lf 131953275027600) (lf 57731139018789) (lf 3482023) (lf 131953275027600))) (node (node (lf 14026940553) (lf 127008023060679) (lf 1076488969238724782) (lf 126455112319016)) (node (lf 6107127827) (lf 8265082710607389065360) (lf 208915598770268) (lf 126457259802696)) (node (lf 8486285992611741450374) (lf 14967070875) (lf 3424585) (lf 8486285992611741450374)) (node (lf 105015642742935) (lf 130857454854342) (lf 3416479) (lf 105015642742935)))) (node (node (node (lf 13221568645) (lf 104466222637226) (lf 66527500738601) (lf 12482723847)) (node (lf 5704687637) (lf 8560262138234951729288) (lf 974947) (lf 12214362166)) (node (lf 270353) (lf 103367511405016791359471638) (lf 3449251) (lf 138552693194836)) (node (lf 1351139265060618276) (lf 6376087639) (lf 3473751) (lf 1351139265060618276))) (node (node (lf 92918464454789) (lf 105015911309471) (lf 136905372803273) (lf 92369177608216)) (node (lf 100615985504407) (lf 5436448781) (lf 2072757) (lf 12482895930)) (node (lf 3557072931) (lf 66526426882121) (lf 3211559) (lf 131956831289446)) (node (lf 1450033) (lf 141302345375905) (lf 3359079) (lf 1450033))) (node (node (lf 1302673) (lf 55531042086981) (lf 68726792429645) (lf 138548666662936)) (node (lf 119307280507029) (lf 1712209) (lf 16712016089) (lf 15033983072)) (node (lf 125906229436549) (lf 136904298930389) (lf 3522875) (lf 125906229436549)) (node (lf 3959873587) (lf 13134550210374361710628) (lf 3539315) (lf 3959873587))) (node (node (lf 7674638256168252833928) (lf 1646665) (lf 62129722499121) (lf 100067638165556)) (node (lf 6241345557) (lf 6107619411) (lf 1720442135784570942) (lf 14227767375)) (node (lf 22542605918217) (lf 6510321755) (lf 3195211) (lf 22542605918217)) (node (lf 12282282134) (lf 1071984270166769830) (lf 3539325) (lf 12282282134))))) (node (node (node (node (lf 1335429) (lf 434217) (lf 57731273498697) (lf 3473791)) (node (lf 10134659219) (lf 99135164195684672269221896) (lf 13577312604388730732592) (lf 12080242740)) (node (lf 86441664369572614550798358) (lf 46734814781461) (lf 141304224686305) (lf 15436734566)) (node (lf 92919941079177) (lf 6510321741) (lf 3244369) (lf 92919941079177))) (node (node (lf 13221798021) (lf 16912982202) (lf 128108608659625) (lf 14228185172)) (node (lf 117108257235077) (lf 1794253) (lf 1007667) (lf 116560447045686)) (node (lf 123705863954585) (lf 122060287959190) (lf 3162383) (lf 136353804124246)) (node (lf 7449600047) (lf 1004422578034032798) (lf 3375457) (lf 7449600047))) (node (node (lf 92919001391241) (lf 175926021586976) (lf 7449960547) (lf 13087473688)) (node (lf 118209782210711) (lf 15906513101) (lf 8121147495) (lf 126456320278586)) (node (lf 55528088969221) (lf 48933972287513) (lf 3195179) (lf 138555109113976)) (node (lf 925745) (lf 9445746397715736690848) (lf 3539303) (lf 925745))) (node (node (lf 927837191354318982) (lf 117111478853765) (lf 7584211051) (lf 13087604776)) (node (lf 972865490711134356) (lf 62127843385361) (lf 1007707) (lf 16912449603)) (node (lf 127004935774371) (lf 136904298930377) (lf 3547567) (lf 127004935774371)) (node (lf 3557072917) (lf 61029942616135) (lf 3449251) (lf 3557072917)))) (node (node (node (lf 1335443) (lf 335897) (lf 66527500755017) (lf 10201653272)) (node (lf 1220629) (lf 119310502125705) (lf 9445818464107210014928) (lf 123157382692916)) (node (lf 12819095707) (lf 12544182333624451366932) (lf 141304157569248) (lf 16913129596)) (node (lf 1044931881915957412) (lf 1135028616763703500) (lf 3424597) (lf 1044931881915957412))) (node (node (lf 581639) (lf 516151) (lf 136904835915977) (lf 15033491552)) (node (lf 954862087250813060) (lf 1794243) (lf 13651140118577370775602) (lf 126456051843126)) (node (lf 2617548835) (lf 53332287348821) (lf 3326223) (lf 131956428636256)) (node (lf 16040468655) (lf 53332689952801) (lf 3514795) (lf 16040468655))) (node (node (lf 7379382255801213173892) (lf 1614019) (lf 16040943787) (lf 116558433779736)) (node (lf 13745439023113) (lf 647239) (lf 974903) (lf 13423370312)) (node (lf 55528894275589) (lf 119311441764505) (lf 3424565) (lf 55528894275589)) (node (lf 132503030849705) (lf 7181492323) (lf 3408241) (lf 132503030849705))) (node (node (lf 5436219409) (lf 56630687899719) (lf 7449927727) (lf 117659019165736)) (node (lf 1269787) (lf 123709085524113) (lf 208915598884972) (lf 117661166649416)) (node (lf 100617059360931) (lf 9150593986187843240136) (lf 3227975) (lf 100617059360931)) (node (lf 103366241058964) (lf 108203214782563847118569510) (lf 3219847) (lf 103366241058964)))) (node (node (node (lf 1089541) (lf 1531963) (lf 62129454227529) (lf 12080701492)) (node (lf 5704458261) (lf 8560262142083443769540) (lf 9445818464106941382832) (lf 136351522422836)) (node (lf 1318945) (lf 52232775721031) (lf 3252619) (lf 126458065109076)) (node (lf 1400875) (lf 6510338135) (lf 3359063) (lf 1400875))) (node (node (lf 1630343) (lf 4228309039) (lf 132506789388457) (lf 16644104312)) (node (lf 87421443301523) (lf 5436448837) (lf 2039989) (lf 12482797626)) (node (lf 93469629776035) (lf 53332287348809) (lf 3195163) (lf 131956697071716)) (node (lf 12819226791) (lf 12986944728738332016672) (lf 3424613) (lf 12819226791))) (node (node (lf 630797) (lf 55530505183301) (lf 68727060930661) (lf 126454038577176)) (node (lf 2214797321) (lf 1695943) (lf 1693419988264484952) (lf 14362001475)) (node (lf 99517145063557) (lf 136903762043081) (lf 3277113) (lf 99517145063557)) (node (lf 3959857203) (lf 59930162274341) (lf 3506545) (lf 3959857203))) (node (node (lf 11879587985) (lf 7896134315035445444742) (lf 1974385) (lf 131952670539816)) (node (lf 10404369013426501148690) (lf 5839167571) (lf 8255299679) (lf 131954818023496)) (node (lf 8486322024707295297670) (lf 1810525) (lf 3457353) (lf 8486322024707295297670)) (node (lf 104465886920854) (lf 130857454854310) (lf 3441021) (lf 104465886920854)))) (node (node (node (lf 10000375941) (lf 104466222637210) (lf 57731139051561) (lf 12483354682)) (node (lf 46732801122309) (lf 8560262142083443769480) (lf 974931) (lf 13087719478)) (node (lf 6509830161) (lf 103367511432038939215052822) (lf 3514795) (lf 123159664394326)) (node (lf 1351139265060569100) (lf 6376054815) (lf 3490135) (lf 1351139265060569100))) (node (node (lf 110510650499205) (lf 105015844126878) (lf 136905372803241) (lf 98966247473176)) (node (lf 118208171548823) (lf 7315497029) (lf 1876181) (lf 116560715481146)) (node (lf 6778298403) (lf 53332287332425) (lf 3227943) (lf 136354877866086)) (node (lf 401455) (lf 9445746397716005191888) (lf 3408231) (lf 401455))) (node (node (lf 1433745) (lf 55531042021381) (lf 8389501029) (lf 98967321215016)) (node (lf 88520954929289) (lf 53331750395977) (lf 140754200363224) (lf 15302418532)) (node (lf 1026919682161262724) (lf 123709622493337) (lf 3350935) (lf 1026919682161262724)) (node (lf 3959840803) (lf 13134568224772871192612) (lf 3252619) (lf 3959840803))) (node (node (lf 1204243) (lf 44535120453701) (lf 13577312605488510992464) (lf 102266661453876)) (node (lf 1279072873855795220) (lf 5839151123) (lf 1720442135784439870) (lf 14228774996)) (node (lf 2751766537) (lf 68725718605909) (lf 3244363) (lf 2751766537)) (node (lf 450613) (lf 130857387475110) (lf 3359103) (lf 450613))))))
set_option maxRecDepth 524288 in
private def p2331718 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fd620287f48fe309443f843bd80f20ef23cdc04d0f35107620d841c82c700b40b140b5805602d2175c2cd05d5098e124826287430b441d042618492098201dc029007509ce017827284e300bc13842e9859a0ba2238c42d08e120be284882e809f00c402742f585aa0bd2065c03301951dae0d8876a82eb00d40ba4177806a05da3abc8690ead0e9616c83a488e70b6c23943a785b20e9a13dc25104f509de128827688eb0b6c23a427984a209e20dac1b51095044616c81108e070b6416a8702911311a41e483ea910f09d41fa452d8a5a016a3f9c0010fe614c2289c51300011c0e1e087028abb159c2ae455b8c02156a3dec0770f79221606281fa9107163426b476d8c021db23e5c36905da0f022fac7870bc117960dd80668597179427087ca803f011c2fa80ed0596007c02c434986660d243284881818e07ea43fc007015920a641484f090fb0304192487b80ce21e6019803503ed21de1b4804d01d921d63af84ec90e7131c20584d690e303ec10f486f873e0e743cb486d876209fc18c45cb89c213c21c7c2a505560e3a296c5cb0a5921ae1a083490ca521a61a083330e3d219e36183970d8109ae127826a90ab215413582a090cb02dc073430789520c1c1ee486381760c9a430c2f70619217e16d82d707f921760fd81f9017a1f72212c26d0849216e01180ac90b308ac23284fc90af0134075477d88ca1df2212c253052d10462088425081e19d242ac24f04a20a5a208c66908221bd2429c2ef078d1efe06080ea8beb011c03e45938b261efc27a458d8bca178c2f385f50bee1634428c4f1094a0c2a427c2f706391f2e3e584f0909b12b40f2830e9097113c0cd447182d611c41fb484983a2012c0c9439383ae07a217ec2fd07260c62423c5f709d9211627084fe8ad7177c2b548438992105426b45258bbe1492420c36d08861ed602682a08b370ecc3da859a907f16f42f8458f84b2163a41ec4df0962143a41dc43f0a0a137a2c1c58305451eee0fe81fb036e1eea41cc327051e0caa41bc8310a9e13c241ac2f70662096418787c107b120ce1b68443009a0a72418c381061920be21e836709bd20b6252830c905705840fe47a784b21e9a414c54f0619209e2778791090d209613783ec904716e41ec47c989da16e63e485b89043115c27745298a52016a40fc26f103b0f241f4481b8aca091a40cc16d03f1150e2f38542902f0b8c1dc4815818a07f22bfc57f05451e9e1e483d88bb30f2417b84d1061e1e9c2c586010bb1204e06083289023096420b83e0901f0274406c38310130cfc404480b84b21ec2404c2590625201e11581f8900b03040fd480382ca07e23b7c16107d9049e093876e900303040fe47ff899a13841cb83810ffb13fc3fdc7e109e1165e300859686e70dcc07d45ff882a115c26b875f09dd15ee21c815b032115362ff86010a99099e0e780668087010c133829c8a2314442bd82a28ff303043e747f788d20e5c28047f587920f6a3f9c5ef0a251fc613d843304ed1fbe27084ee8f97179c2fb411182220dd41d2450385ee0c6a035c28b00d60a12280c50309361402250c4a1094e13fa2c7c3810a3915460dc81af0325147628e81e9094e12b427883110a9f17dc28fc5e70b1d14762a785510a3a147c2fb85930f950ef608483bc8fdb129c27847eb88d211fa3f4c45f033d15f62be82a28a6b082c342451b8a6a0a8c28d85828fcf0e5c27f47e58476019a3f1c169047607da3edc4430fb51f863c385f08fbf064c09981948fbb05a403347db86da137a3ecc15303211f5e0ff86608fab05b40c847d383fe1aca3e8c1ff0d4d1f3e13a83288f9b138422f84ee8f970c4425284f0877b0ef4095419f833e152427747c98baa17e23e3c16503f91f1600a87c3849e094414e47c18b7217542c847bf8b5e17ea3dec1ad0f77042c033453985aa0b5c14f45218a4214e22a4c5f90baa15223dcc5cf0b6b17d42da47b7832a064c099815e858b0a7c14e82c504d51ed628e85aa8f670ccc3d8c2f7061d1ebe1e486568f5b0e0c1a083128f570d8c07545378bde14da3c9c7930b191ea61b180a301d1151e2f785468dab1b5400a47a785ee12ba3d2c2ed053d1e8e34281590de51e861b683630e3516de2f385b68d731ae430f80148f3f12f4261871c8f3b0db41ac87268f3710ec0ac81908a83172c2a047998f0e169a3cbc05b054614a42f7857c819307e40fe8113019116b62d785ac8f2b0ecc2f9c5f30f2717d42d447918ece173a3c7c7870b9917062f385c08f1b081c334478b865e1e261c1812107651e1e30085fe8f0b179c2f24783884e0fda3c0c5bd0bc11dfe23484808efb0e4427d477b82da0fea3bcc31b0eef18143bac5e70b35154e29085528ee712bc27885d90c0217c23b8c38d09e11dbe09480668edb1764257452f80b6146c297476b826a05da3b0c7610bed1da628f85928ac315843b3c5f50be516f630085bc8aab18042aa4517886e07440ca80750931145600085170a291d962ea85b88acb14842b247638bea16323b0c51d0a9d1d7e2f985f50bc51076202841d0dea05b4334475d885a05b40c9475b896e1a523acc6bb0d8a1afc12c830a85630ac400a47578e220ce438947558ea61cd420587368ea71054202873c8ea31ab420a86b08e9f07fc10286968e9b186c3a5c2050c6d1d260ff82030c7d) (ReplayFast.packedGroup 6 0x147c25886cd07020c3404c8643009a210416e863089b312c436684b30d8a115c25b867f09b2136c3f785f10b7a082410386430cc62234136881d0d8e05b446e48f184661e5a477c46b08ce1e5a41bc2f7070220da418c2f7013220c2476c4e10f2b1e5427848eb8be613c2474c01900460642473c1bb047d229616f879681ab115c12c84171146035445248b5916a16a2413c457082e209a3f0c7e10fdd23963f785b90f4d20fe41f87ee91c7020405a48678d820bdc361838110ce138426684f10be217dc2fd85970a3e16b43e1830a91c313b42f983b091bf090c1d948db91be1b2428486c311b6190c19684b50d7e0cbc36080c1100a0c9c0fe81b7022a08fa46fc4b10d9a236c321832d096e12cc26c867f0d8a115c3f785f10b7a2234136881d0d8e23740b688ac91bb0fdc0fe81f9037602f411f481d8806132c234881c911b115c3f785f10f0e16f427088130d821334446822b03f2058446e86c71113100c44448dd88ae1dec1fa866308ca10640e5888e911b1b3c27e888d0d8d207e2668469103d236e10488d9896e19fa46bc49d07b1235625a86be90eb21d426b48b991720c62469c3890b9523460e5840108d2223a467c8b1063d149e293876d0aa6162c2f881e906220f5c27948cd83fa05b413c48cb85c60eda464c6cf09460fa23bcc1f903fa08ac05887790a01231e0b681fc8f271e4c18544e789ca139a462c2f70631230e14283e9118316f42b844e789ce1e5a45fc4a907bd22f62de83e8835f126424781af08e922ee18d88b9894a1b520bec407079205f245bc459090122d63b1830c82fb16642ce85b50a5614ec1ee828b02fa0fb23e0c3e90b8a17042c08605063202be2528306815702ac00280ae819f101c1e482f70662033c12c837707b20efe3e0830a819f0cc413784d105ee0f2412c883507b216cc2dd85970af20c7418c828505160e4416e80cf077e0dac32148b38412190a458c5810b891dae0fe876b03f51ae60ab81510d7122be0ab82b0915b081c33148ab841a190a056c0ad01d122562fe8117103518c61c085f70bf6147c2d688310772023c08b80ec8ac3071c22d82470ac213ba1a6c34d064515b624f82f705f60fb4289856d04e1002631882070011066e0d881350335099e0e8826688ab058440343cb85da0a821ccc455079502ce3cb857f073214540598502911f1fbc3c8848088ff1fc422f87650bf213ba183c4cd072e13ea17cc4ef0f2211fa0a3c4cd0b2e1e1c18c888f09f5004e19f8313112a09543cb4001867e0e0427885f70b6e147c2f88259083e202445582f90616117422984ad093e0bec18385830026051c00047f188be1fc2455c259083e22a61ec84a906150be617c837f114f228427847b1866a1ec2451c3430702228c2764861866a2182452c38105c613b414685750bed0f16342842f0d250f0e28f85b707c20f6409c84a903de023c1874293878a0a4c1e148a38bee147c18948a18bee147c18543cb87961fc244fc46d07d1151e2a38528913b178c44dc7670ee122661268249061504ee1e6813a8bcf0e4427f42398992140a11bc239046e14a22b4c5ed0afd04ee09d83da8a23047c1dc437986f20eca0efc5830a2200042b481df0bce098a223c44709f5175e16982d109f5004e09d83cd060e1db2004c66b001100461c183b28013002400980110b3d12162eb8484912f11a426584fa912b0be41bc830c91271334393478f8f1e1202448c32103f9223e136888d88ca0fd2445c23104661462436c5b50ae521a62c8876507b9212e274822d0da918c634486308fe3050c1ed47b98f7212022ebc5ad0bad1f9e1a180970eff0e0c186476b836e05d2374c4e90da91b961fa83fb037211ca370c4fb0eee0c6236fc25907b91b762da85cf0efd1b6617282df0c8d1b5626687e68da30d5c217883c8d9f132c23484fc8d3f14642b7824a8d070f241f64667885e0fda323c39507361e5a319c2fb061918c6009801100121722010c0210ba918ae3c384fc8c4f0e44193462386260ee412982dd0541188625884b70d31184e0e384868c03043404580ca816f028c05c80b701ca1f8c02380668bdf0124178807c8bdb07640ed85148bcf0f343b640f98ce6115c33b40b7816e03e404640158c5e00522eec63b0bb9176e30785da8bab18dc2ea45d38c36174a2e4c6170b91177e31386d48b8718ac2e145af8c6616ba2d1c6310b45167e309859e8afb18842be455f85ae1fc2128c03704a10ad601a876a84f70b5c13d427785ae09da13cc2d704f109ce311855e84970b3c1254271859e09c2125c24b04e509c612582708027004c15a400980120ad2008c0110569005636e80148bbb1ba400a45db8c8e00522eac6e50029174e34f80148b931a0c00a45c38db200522d7c6e10029168e36f80148b3f199c00a457d8d9e00522afc6d100290abe157801484a3094400a424f849e0052000c55f00010a8e2d182a28a7f177c29f456f8bbe15ba2b3c5ef0af9144e2f7851280b717b402d41078ace041a2a2c5670a89152e2b3854a8aeb179c2ba45818b5e167a2bcc5af0af115de2ea85d28a7717542e1452b8baa15da224c601089112be2ed84ae8a4f177425744498b921122151c5810545041e29d810680b7149c02d45198a56016a000c51900011f0e19b886c858b1f0c162484988822122021c3630085)) (q (ReplayFast.packedGroup 6 0x195c26583c909fa11b4181851d060a07943b6430386120c0c12f825d0ad2149a1d1c4e109e217ec2d685f70b6e17c43c386450c1a192c0de879507720e441ca839b05ba01bc19182750cae0d8626583c909fa11940d1846d09261e5c22882b707bd08d61b383570ca6194412087fe828f06f422184df065a0d841b383570c9e194c32882f7072e12dc259863f0caa12c432e838109c208d432c83a3028e079441b4479916a0eca1d1c5a70be20ec427682dd08a212620a3c4cd028e1ebc3b642958e92190211ac4e1072e08d4183847b08f2238211ac6030c121d9c2d684ed08fa0ec2055c45709c208d200ec01d088606f40ca818f0c5612dc055863e803b0e8c22181bd032a063c31581c7096e007426f8295106205b40dc80c384121a5200ec4b3096e12d402280350886136c00e88a3106205940b4886d00ce030c0fd8115021e08f441c808d050a223404784e3041212dc3ad87d7105e20dc34740d3899a13841cb83810daa164430180d30ec62182455c3830b21228e1048620911b0824346423589da132c11a488384121a22418c209106121b610485c88373126424b81b9089611d2433c7670f9908d623485f103e716f442d40af872e11a442d85c50b82160430280af063507760ee823503e5216e1e4840307d520fe41f885b0e260cec388485b86860cd438f483f8c9e194c1978650803b0a9416a82d7003a0a5a1d1c443037a06540c7862b01560e8c3eb48318e9219f23ebc4b5096e1a2a1d1c1bd0c56110c0c78195065a02ac26f83a3065e0cd432985090f9f071c32c43a3808a00d425b868d0d121d2431f867d068605940b485c900ce031434783a3107102ae022803503c208240ff864d0c8205940b485db00ce12d406181fb021e02ac04646e5888601340ca462b8886163e0258194889f089411686ca877705c40fe4321842e025410580c10cf20c841dd878c8033039c00c80ea87770cb425984b1096a19cc0fd83270cf619b412c822b07220cfc33884e10a1219dc07c84170fde17c42fb87870b6e235c27f4321841619e410b809501820cb4258867b06421424338832904ea12d427086750cda07ec19384cb070208ac1c887fc86430cb410b8095041619e4258867b096619cc33b80f90ff219d4147c4030443138426584690fde223c2f882410c55085e10387d6803b0074135403f84ea1f3c443832307f61b9401982db03720e8c1dd82a900ce0a7c14b803f04d5057e3368671065e19ba04cc2ef0541025610482070c79022e218816d10be12d425b877b07ee07f40fc80370376044c03380730272022c05c80c1008e09dc0c9836d0f7a216c0764073831e01cc0c8408b886205b425b84b30ef607e41fb81bb10be00dc0fe811300ce057c26f84b50962085c04c8229011611cc2848849012a1a3c348868b0c7e1a1434c845f04b2025c27088a2812b025411082090c9e192432a858f0cb90886104865281170acc2278221011603ea0afc03703fa0c8414780c903220014007815e842f085c0b681f908620fdc413c1fd0226239a04ac09d012a193a40ec2090d1d1f06090879989c21e3e1c487948ecb05b421883f68eb3056c0a9825107f50a3e147827685cf1e4c1d842e189c2133422b841709b2119c23584ef104e17c417082e70f0e21bc27f46e184de133419b83970f82128c25486e087fb10cc13a83fc8d930c3c362c4a907b11b0e1be839507651b0606083268d7b03041a783288d770d1412c838d11051ade05e80ea821303b408480e88d3705b40c980ed01d204241334631850a082c365461f85ba125a30ec78107dd164e0de8192887b100c21e404f8036013a2c8c4ff0f320eca26cc78f09f90dfe1bf8796887b1b3c234878e87a71e1c367428581321a6c25b81ff0cfd08361ec886d050905163b38598819f14ec2c8409981322362059c83f07d9026646a809909661b1204cc0b30d9210f419684b10d9a115c04c86bb06ae0db41b386c10c861b0c41883810b25026625886cd01661b2422b843d065a0964067835b06a6190c3618099028a129445140cf81661b2413e84b10d9a115c21e832d09b2187c360827705ee0514361836b0c86083433180cf034b10c43bd414584b2105c13e845707a60c041c087590b22147c3b285f707b2128c27640b3887a0cb418084b10d9a187c30e86b70d7a0824321836d06b60dac35d86c104ee1b0c17b838109661b143ac858b0b22165c2de852b0eca02cc36384290ef6051433140b384b2101c1e484d104de1e9c1ee82fd00d60fa41f6845d08a6053c0a081a50165051612c861d0d6e1af40a2841f07ba128c000443d89b2137c21e8431115910f626c84b30d8a137c20086c70792207421f843d0c62198c35d86c1028a0964268833104de0f740be884f0b6602c42de876f03f9207636384d909661b1426f84b10d9a1b2422b881d11a2198a40ec4b10d9a136425986c508ae1b1c26f84010886239435d46bf8b6e2072318c4d909be10fc331843d0c3e09e440988aa819f033c36344d9896e19fc45684b10d9a12d435f84d90d921424361838109c213c42fb851f09661b1425b867f09b6236c43386bb111a1b0417b830b04a618c2446c8b3009a03040fd81fd01d606dc085823e90cf1b0c1c084e109e217dc28f861f04fa219c40480990c8603044668812903b17dc3f746318bee) (ReplayFast.packedGroup 6 0x209214ac46d0cad013e02780d1896e06e2059c3971171013e027843f09be0cb400284b7096612d425880d7041a0034133829506ba058406886490caa194432b865d080e0f24266826f08be02ca068c28f0efa2234064809904b2101c1e484cb04de03441f6435d83fa044c0fc40d18b7e17143b185810f620344427400d801a183a14ac27904ce031c440811506550836441864c81af06940b6803701ad013e21f84df000a15a402784b7037206940b680d7912209da027c43f000a013c16e84b301ad06e64188294809f1264027849681af10fc26f80d706a60d741968005096e06e4232849108a2112c324864f0caa1944106865688972234064828f0efa0264106c25904de101c1e4820c8373112c44680c9051e1df40dc80988897192432786550ca2195c0dcc259099a09bc20383c91185035e21f84df065a001425b84b3096a12c40dc84910932119416e844b06ae0324147881d0efa026412c8381080e0d842b985a9051a035c1dc444b8c92193c32e86550ca6195c27082590702132c1b085a90c060ee412184fc8373001421f84df096a12c425984b7065a114417a86490c9e197432a86530372195a17ac35701920a3c40e877d013206e627082590702101c27a404f8896122423a81b900be1544027818e858f124424b82c700f20bd2257c31d0b0212ba27ac4f30bee147c2db88a8887b105c12c851f0b6e1b240f3881083ab0e2409081d486c31d8c3b3885086af082434c400d8016000c006886c867700cc01a81fc83ab0ee42f984f4824b063c03981d4819308243424045831e006c0c94005887a00142708620800b049425b80051061007619d85e4800b00141d48125096e007422184b506c2220c04c8045087a185c064888d06ae20f41338881018e18ae08a83268193049400284b7096a02641a18315019110f61048124808b110c2b48883096a0ea41a1843d050a228c27585e50a1e22341ab84b30c5601140ca8193004e05a415082f100ce08f4440462b8ad2220c31580c5018e21b43ef816500961f940fc462b8fc60c9c0fd823d00ce0e9402582f1054e215221ec8a3070213c42fe8565045a048c123436788b61fba1b0c4b5000a049425b844309be0cb41ab80c99146223426683610133082434540058c5612d409284b7088610f440e882f06ce137c25988830efa00fc0b681a50e920fdc0fc81fd006e08ec239811301920aa4033800504d6012c04c477d84121a4a3a4c16d07ee209c0fc462b8f5e049221ec125096e007440e882f0966228c14780c30747132c2348457080610f4240822b0b9a07e42de816110b50a3e1048690824b12dc22181250f9e194c23b83670962137c32e87490c82138425a84b30caa115c3f785f10f0e0e8c1478656874700fc0b6865103f20fdc2668858824b00742598125074618ac27083048c5712d432786590caa0ea4221862b0cae05b43bd83f704ea1194328883f099a0e5c17b87788c5712d4327840308d20c1422b838109021e44276444984ea221c3be8322824b12dc14a8125060b12c432e4125896a193c259865507521934307860d0c960074182883f024a195c13a81a4824b0e0427084f10bfa1594092832f0bf616b42fb85b70be21e1c2de847704fa132c1e488b50fba08ac22481f91102117412e816904ce0f7c03381390c551f7642283ad048d1126265822b048608cc44581f900b615bc0b0858504e20fc417584f9076904960348125048e08ac0fc88810fb90c1625a864f070212dc31f84b30caa138427885fb0b5a17f42b285f10f0e17dc0f886450c9a183c306864b003a110c0bc87ff0ca20d5c1828391072a0e6c191832704da09d40638657079222cc45a844900d20494033824702d2201a224c3c9099616f427087970a32114c23684490a7e0fc40988162916b132c118846f09f922ce2db851f08ba09741ef81e706250c161d9824306091ffe1c0839711be1ffa456c045111f056c0ca447982420e0c23c443d89c2115c21e45498a92067241cc457111d1f9e04b847c8f9f196441786528a3b090c3ca436182460e5c1c0836088fb0e34414401d896e00721b0c3b30b4e16a42cb87630a06034443042c9859209aa0a3c46507f1034e38e85050e3102be17b84d1072e02bc23481610ef1007628e8147003a0824069424588ae1afc23e40af88d2133442d80af0b8202c430281fb04561fda069c4b5027206f422186810c2a1a1c34581c70d2a20bc282868f0d320d0c1c084e10482091406984f10f2a22342f885f70bf60e441ca839b06ae12cc3c385b70b5a1a441dc832305ba01bc13a83610d251ebe25b88308bcb138404b88368ad300c401a81928a3b147422184df06ce051c25b881d096e137c1ab85690bca0bdc44645698ad2179610487d68ad30e043f385278a3e17dc2e5451d9146051a26dc4b50c9d11f622b8302828f051c1d1c641096e1d2211bc4cf046e14a41cd84fe86070f2420183da828f12cc32a8147046b12dc31f4147828e08d432e85050f9d08d600e84b50c9e19343078139037a110c27082350cb2115c12087ef0be21e1c367865702da07f40fc819307ee044c02585e4846b08d4270882f0ca60e0412082450ffe13c432885f10f0e0e8c1818305908a14042658465110e195a181c4e1070213c42f887870ffe1944322860d0c960e441ca832304ea))) (q (q (ReplayFast.packedGroup 6 0x18406f870e80c3018c231870900ca018416a82db0a0a074c24a40df8e12018c004843f0cd6062c38284290e0e0f2420084e108fd00260c5870500c6118c38482ab055a0b5415282db091e141438781b30d12083400481ff0d4a037c22f814b0f9a1c1c2fb83c90b6e0f7c1ed825310821baa0d9c4b700c5062e25980638e1a19343f2870f05b60b542318709103a124c386806500c22144031836903a61bac384820504161a9434480df0e0e20dc260870481bf05b43fc406385ae0b640318701064a030441240638e1e14e437584e107522164335820504161a9434481b300c6023c05482490dfd018e1558063055a037c07480b901f6062c0ab815104e5062e0c881ef033607d4111822681bf062c06f81fc8367130c0d9485980ca018442c453980ca018429c81d290b305e40e948518fca0b6c16a84630e122074286848e907f02e40fe47e58fca1c3240ec70d103a1f94387481d8e1a20743868709042219ac21b842d08821c1438386eb106f117c3e685f70b6e1b2c26186fe9063138c26b4827896e05e415582ad054a00223e4c3810f921b2a0e4c1c9048d14e60268538904b0814352481f89621c3a40ec20b0d111936109864c86470c8c38047f384161c32231c7f308c51ffe108870c8ff7050c0e1819c8ff310b442f47f38fca12c438647e5841612f43444463855a0a9423184b30e1a082c26086888fc707fc35247b988d21ee41ab868e8f7311a427d8357838e0d5a244c73509121caa1abc45906ae100c3dc412582a610e409247dd86ba0dec03347cf885e221a36ec661040a19e2181c6dd06051afe35f88108f8705c40fc4323865a0c8a3ddc4cd0d191d8610382010cf91d7e3f988e28e0711a441c46338e721d0c22b87468b0b1a540e5865e8adb138436a44238ada106421186f28adb1cdc20f86f68a47115c1f044f386b60db406a4091812218ca240c5d10901138e3af87cc87270e041a08874849b0e04126438f88be050c0cf424d88be052c27183930ec213ca125c20f0cd909261c682f7066220a20d9c38f0e05069e1ae81f9026e06cc11f410386d6148a057c32f015d02de126856c80db002c05b405b8702138427885f10f0e0c1c197859705ee13341cb83190bee147c18585fb0b5a1f0c36a81a70a06040c169802b07660ec403685190ade092c15b805b0b0a11a417541df8492077a01fc351007d1de626687788adb12a42b6469b885a1a6a2bcc4d10af11b6616886d88167133405947b185a623ba3d7c2d110dd191e16886468f4f0cbc41b479186761eea3acc3590ff11d2621387588dbf100c40f46cb880e1e9a364c43b1159077626781dc81a303340684239866608e22afc0370abd09ee01b827a84f300dc13c4645850a1b2a1e5c3690795183e04380ea8b770f2417b826f066209641f680cf819e0c3a2bcc33104de0bdc1e4840704b20f742d985bb0b2e15e43b4831d05160c3c05880390be7023c07445e5808215ec0ca81ab02ed16a60f383dc8ad30134076829f077a03a2291c43f0a23142426f425b84b6053c1ee44fb8d0a0d3434644898de60d3439043db8792101c1ed434b865a0d2c19b865b10261c9a064c20901910ebe39f804b82da09da01ec637009600f413c82870ba90326064838584261a5a13bc42707f5032610480c881ab00dc13b40c9819212cc348862101aa1f5a1bdc169047607e2064c0c906f6083c32f437b819a0252064c0cd000a03221abc14b08b20c0a06ac34b09c203521a6c40d08d21b8217ac16707ed013e206801388b60882006c0d10026013c2848505000a003425b881d111a0d5c064834b0bca12d404c4295880e1a0a006c013096a003425b8098801b004c451843f096a004c02785090a0a001414a822b100612dc106800d03f60bd4062886c85eb2074064834b045607e4440816d02d2099c033803d032a056c147845f05e90a560098005052a12dc0644295809e142414a8013096e207214ac4e107021fec14a42e5811e11e214ac43f052a119428882d30026138417284cb08de11b427f8381068e138425b820902461a0430a86d911d60ee2172c013096e1df214ac013068e138427e849f0fcd0a1e062832a813f096445087cc8027013c2848505087e0014324865d0ca6138406884b70c7e12242f885f70bf61e1c2ba851f0b6e16b41bd829507220e5c32882e5096a193c009838509f9004e32485a9072e194425a864f070213d41cd839109c21914306864b02f211942888657069a22d423683af00b61e5c009852304aa027c01d828707ce0a321c2c5a9070215a21a6c4e10c921914307860d0c96195c13c84cb116a0d3427e864f08da0e0427a88a507710b96324864d0c1e10fc115880303f207ec440816d02d2031413380670cae09e42ed834d007a193c0ca813902b6195420383c90dbd0a561bd843f000a192402785090ca603442d484890bf616b42f887870a0a197427086450c1a192c27d85f3045608cc121823107660edc1c282e503f21e5c0b682948be713ec23285f286f710fc0028649009e142432980d10b5212242f887870a0a1974270837b072a13ec2328795048617ce27f84cb0a22195a2d4c33f09b513ee28084fb0456132c40c86568ad3127c18584b304b21952288c16d07ed13d6172851089230b941db4489809e1424329850511a61972225c4070792) (ReplayFast.packedGroup 6 0xd7406080b901c2123c28881bb08e6206c0a888ae903705b40fe80e10182206a41ac1bb0a2120860d28835034a208413b832d097a084433d87bb0cdd1e3e090878e906f0e5c11c482184ee0d641a781a5065a208441ac2110ce1208606081fb0456134c41084bd0a1a084433d866d0cd213841c1812109ae13c420084210be217f42fd86770f0e15942d684fd048e0ee4413c4650c3f06f430f4821897a178c3b3821111a619ea40fc7090cf509de0d282770d3f082c34742778d3e0694410812102da0cb40fe833b06ba0304070848f0d1a1a541cb827706c610cc34587d50326207440f88258bc2135a13bc68d0d0a035446582770b561a443c288429043082c0d2481f82da07f419d835d0172099c3a48695082a1a4240ec3970b2e08e405881fc900f0edc0c6449182da201c36a411f823e124234fc6ff0349046608c811d0a310b3e1cb88c4805f0b3c34f402b805600bc42786288fc7076c05a46ff8416084432f41a58dfe1f8c0b681a503fa030405c80e10dd6206e3ea84330fff130c1b747e38dfe0cb425b873102421f8c3ce87a1072e0e0c2b6c3b30b4e165c3c38503016207ec115856d0ff312f43a347e38dfe12dc3f187f389861c6a3f1c6f90e6219e431a86e30e1612f426087470fc61ce23f2c0a1014a17522d8c817103616c23c9c39705ee016c37d873b02420e0c12c87930765037e1c680de8fc713840004777872e1ba43bb85028fbb16e41f04707872e212c30186090ece1604281871d0f9a1c5237fc32d0dfe05b40d287310e0e0d3c1b1872701aa1be41cb87d90e86048446585a70b2e1e1c0fe81f9016208ac45d47d982da10b41fd4707834a1cc419687070e1f1e741cb87028e0f06940b6880106dd13ce28f85ab102d069627981a48dff0cb437f870506ca1c3c347868d0d160e5c09083830766169c2cb87870a0602c40fd822b0ada1c1a387c70f0f9f081c33847bd89c209223ddc3970f811e46394870d0e391c3e1968365040e1c3a3aec70d0e411c3e337866d0e1b0e5c38047098cde016c336470789621a62382c2d50d2d1c0e34b871b0e030bdc34d46ff86b619e41ad8287840e1a5a088c0c5011a044414346eb82a2055c2ea41a782da05440d346a5813e1eea34dc09d08f1027e262809e83ef05b40fb40bb817603a22a7c0e701da02fc02380668a4f023c22c8834891f099c3ae447582e20fea231c1650fb10fce1f9846280bf017c09542db867e0b6a178c2f1065e0cfc37742f18e220cdc37640498092019a04fc09f05e2133c35942f18d36153c10482f106b6085c21884b3096a137c25885270206123c267849d0d5a1a9c35a86a108ea1ac2293c69b042e10c410482f10a9e0d6c25884b5096620f424584cf0d561ab435386b50d420e0429386a4891710c41ad84df04ea01343e7848b053d1a9624f8259067e0c2a34dc4cb099e1aba2a7c4cf099a1aa2178c4cf0c81027e104809f05e2196c26584cd0e7e157c39345058082006407483b700460632178c2f10a0a0dac2a780c10abe0cec40088130c9b05a413c812710ad157e0b688008a9f022c2a7447588ae19321f9c25910450bc610483f30a0a0d6c06084b3065200dc28484b5107a20040fd832702d205b408a8279074a019c13382b305e21b9423a8841004e0b2424945098862110c13c45058412022c29f43f38a9e10c4282832109e61dea190c16d0862069441e8471006e03541ae884900cd027e04f82d5840e19e20a3c26d028d027e04f809506d60b5426f836b09961334335855f10020fcc40942d5899619ac258809f0a1213342af84b305aa12d43c682070cee19b433983210cf603e42318689887a17da326c259082e208c2314505899a194204fc1e1013e025428284b50a9e0d6c06084df065209e440081fb052206dc0ba800f000e02b2282c64d06b6030440084df07e60ca204fc20903c2027c29f854f06b60304194803704f212d440081fb064e06dc08a817500ce003c00380490159027e2828095096a19341ad80c109660ca413a8207093e19c433686690ce619ec1c0833f013d141628284cb0cd7081c33a45058a0a0254326835b018220f419483f310011936266855f840e19ba2a7c4cb099a1c8a29fc4cb0cad14e644285d48a230ffc2af83f6892b125439b841b0ded125621084150de5123e01f850e88c7126c410442f82c208ac0fb400980121f72214c0090d35099e004826680db002403643b780121ef2192c00910b90c8e004887a85cf00243c841278012049a033c00900cd0b6e24f849b0702037a16cc16d086609d41fd407b8852144203ac07500f6064a16bc4b30e690b56217835309be10bc25a84b3007d0ae60128298855b09a412742ab87660ae41db40d781ae137a152c34509ad0026152870d0012207a152c20b0d12002425e870e84e714fc44541b388061c0a004c1b309c2002416b82d9096e1304261870d0e0a1bfc26285ff06660c8a106c40b0025074e137831883671a2400481d3045e1a940d9870704160904106870c83a71a24270800903a61b3c38387e3036706cc3f941d389c21a2400486030ece13bc105845703a61c32106c3a303a712cc38241b3836619ac0b6843110bd06ce41387fe83170bdc1cb847881bf096422b830b0a9e13b2032c38305cd018e1e4840908fd0186058831e8013018c3848009087e)) (q (ReplayFast.packedGroup 6 0x7ec0fe81690016011c033810f011913ee34686850d160e5c2cd42bd86ca0db41ad832d057a065421c843f0912137425084f38dda0d3438c44dd86da0d6c269832d07621bbc39284ad870613cc40742bd86ca0db41ad84d3065a04e415e83970f32129e2588790857b0cb41d886290dae1bbc34d809d07060af4189830d04aa12b425281e90a9a214215ec58b0b2a147c3c385530a4216ac0f481010772129c15e8850882313ec34a418982fa00443e3836506b6069419682c7008206241dfc6930e2e1c3439142c78b92170c38685de80bf042c02f823e831305f407280110f8e0d941ad832d03fa0cec0fd822b076e06242e485c30942177a0c4c22b031213740ca418986ca0db41ad832d0272056c0c4841109121ee406986850d16101c17b8383077d034e1cb811709421bb438c84070dc21e6423280d3058d12861cb869a89131a443ae871488230db41ad84d307621a343778721080e096440783c910d10b3e425826f0c12160416743b389121cda1b7c7210f721c92008c17d065a004431787310766104406080b9017a038421784bd0982130c399872b06de13842ff872f088211be133819488230ecc008817d08220284227c0a50f8e0052208c011034a05f41d984110e620134396832d01ca113c0ac872b080a135c2f187670f9a12f4399444f8c5e12f426081fb0e661cac1db84e10bfe0654220872e885f05440ab801488231cc439686f1081e1ffc1a78713097a130439986bb0e550ece00883878d3e1cc2079c5130a7a058a059c7870165004600881a501e602c406083870e4e12f4261874700b61c6a1c3c32d0ffe0d8c17e8397070e04843cc879e870f0e5c11c85970b4e1e2217ec72305fa1c421bec15102ae177a195c15102ae170a0a4c5ad0bd503ce00881a501e60522155c44f0e8d05260a487a10f3a12f442b414984f21ffc196834f0e3604841c184bd06561d1c1c888ec81e700440d280f302920d8c155837d0e45041e083884a86fb1c5c25e8820855703cc155839706c61c4419682fd870612f439484e109e217dc3c284d7080a0bf2155c363065a0aac26b8405065a0bf425e837d0f821c721bec05b09821cea17ec4c10e410aae2f18767065a12f410d88d30e39086e07e85ea83430bdc23c4149802203cc3ff413d82c2112a08dc11b0dea106c39a411b881e10143d140f3834a0d3c1ac81fb04f21f3c115832d01e61c5c376840f09ae1b4c31286fd065a046c1c484bd0e3903ce19680f302420e0c2c884e1023f12f43a040f3865a03cc083c60901fb16b43c440f3865a12f428082d3108a1b9c31c86fb081e0e0c08d84d68167165c2de8319094a12a427f842f07d9004600880b301e503c61378397063e1dd430280f081e71c6c1a783b1072e0cb442c84bb0e35020e090839704de13a4116884b03ae164430586090c0e0e1c1be85650aba16042d6853b048e086c18f8319023e03cc04184a9016a14c429985670a5a11b40d083f081e304841cb826f063e16842cb85a70d86047c1d982ab01e208cc17e40f18aa613fc250850109ca11bc3cb857f020e03c407e81e9027a052428a42fd84621e5c273846d060d0b2e207841081670044059836305c902ce00880b3072e14d440d40b3834a0b2c008832d0a6a082c30a86810d0e1a14346826f081e048420884d70dc217842f5846d08de165c2d680b305fa047c15588f08a6b0d3c172c20b0d150446115880480230c04196811100221c3a010c04d0882099c2f787df00420652008c011017a02e401980b102fa04440268359034a0cb442f82e50bc2165c41b881a85cb135c4398401080a082c348869508c6099c36485c880230444180832d0e1e05f40d28359009a0cb440d885f072e0bdc00882e501c900460fd822b072e0bdc1f3811700210f9e2d385ab0b2e1e1c3c283190a020f9c26b411186020694088808f06de030413c832d03f608ac436827910be14d420784d70bc2178c3c387630efe12942f3832a82230694180836f018209e419681fb04560444436c6970f9e1a6a428c4fd116a11b4323469b870604842c884a50d3504460be830106de03040fe8165034a09e4088832d04ee0104072811710be214429a485f84161a4a428c40f09ae17ac2d6838307661f3e1c8832a85971a4c105873e82fb0b2c25b817c877f0f2412c83bf07b90b2e16586718ce208443984709871a172a165c17d10a20b2c33c835b06ca12f440f42cb90a205f416584c30cd91046302878509ad0b2e42883010f9e19ec1c08709034a0cb41ac84110596135a428c17d096e21422cdc26f02420e0c2cd82ce90bb0e5c09088aa90a305f419684bd10a20e5c10888598f821d1a428c85104221c9c1a7871a90a31f3c428821110af016c3a348518f9e05f4108870b0dc618d43a3879d09c21be4000884989821ce23e7c4bd02fb05f427ac7cf0d1d05f637f81a5065a13d434b86930cbe0d6c1b683650d1a1a14345839705ee09bc18c84b30d161a4412c817c89eb1bfc27a8849065a21441ad836507621eec38e4851865a1c6c3a3834f0f761c9a424c301040e19e433d835b0e11208602d874089eb1bfc10384b10cf10ec639383650e21046e2f585ad09ea17843c383b3076213fc280811b05be11bc273481b84161a32024c031009109de10585c8834b06942698277067620840b681fd03f2) (q (ReplayFast.packedGroup 6 0xdb424840b78e8e138439f80b704f61c9c1cb812111a60e243e085f10bf60cdc3c385ad0df2225c1da804d0e860b74220829e816f030408888d3016e17c2143c0fd00aa002c143833b04360dba143c0fd050e0dbe1b7833910350dbe40d839704161f0434c428780aa002c060807110261f1c13c804d06ca0a1c1a082e486cb1ea40538250850f082c34c84e10c4e1e3a0e1c40f04de070a0a4c14909ad03f602a800b01fa0cec10d84bb034a0a1c1bc4361872e165c3c3831b094a124215fc16d084e1d243ea42878016015419d821b02da06941cb820b0d1620742d3878a843705b40608813102a07dc3e3850504a103f602a800b097612e407e86970e72086c38d809d0706048439f873907920cec060807110260c9c08881fb03fa09b413c8391022a0e9434d816102d2013403382a701d601a403c8077057e0654150802304d503f625c84bb00160a1c10d885f080a0f240608813064e07f4136839102c2082c1f6868b0b8a0d0407e43578e8611a41ab4265809a099421d829c8697099c0c942ad8c6e1ce421d829d08c60ab2194c73508760a7423182690b5d0b0620782c085ab110434a421b834a0e5c16a885f0eae082c20284d704361a2a16ac3650e350afe31a86e3080211041f687430b8e16fc2de85c108d215943b185cd0c0a13f42808247094a13941d581c10622191c15f87ea859f1014160c26f072e070e0e184d6852f013421d8463053e0a7413487c5017203ac03c82e6850f082c34841c380c217820bac6f90e360b3c322405580aa12dc27a8055096e05d2059c161031501862cb80610165062e225833704de233a0bac055096a05d20c0c4690b7a1e1c42d84550fed05d60c08175103e062c0ba8181038505d6005805502ea12cc0c080c1102609d403881fb064e08ac1c882870cda19ec33986690702211412c833f06c2180a143c18b011e081c34886850d320e0442288090ed218220bac181001605d440f800b030205d40c581c3840e1a6402d868c8317081c345417580e2030440081fb036e05d4007c00f10fd0606258805580aa19c20b7c0c100e20ca41dd80ad814202a6052825080ab015400580a90e7e02b4261815f820e1c9c1cb871b02420e0c197856c820f030403883bb0fc902b638280a980aa002c056808f042219d437f80a1014a02a4083866d0cde057c0c5410781820ca41dd825080ab19c402a810701521c1402a810701521bfa083c05507c6002c038827b015a19e43938397020e1d1c090838902de0d2c37c81810f9a12fc39c418189c217c42fb85fb0f0e16dc2d68897076a1d0c16e81810e7206861e484090fe106061328435052d05be1c484e1072e1e52083c0ad0cf212f414340ad801601c41b782110cde19ec1cb83390f81017e469872880ab002c02a805f015a1c6c3228747045a0e0402d85cb0e4e17c406080b78f0e189c42240ad89420efc00580c103f608ac090839480bf015416a80ad0e36191402f8727072e0cbc083405f80aa0b540568645045a19e400580c103fa07ec0b0805f024203ac0e18039048e12e42b187390a8610240a18182815b0ec400580c106521bfc05080a503fa07ec128816f0c5608fa02ac2d5011e002c05684a70e361d1c02a81a10e4d01561c084e10c6e19e431a86e307c6030419481fd03f61dac13c816102de08ac11e812d04fa019c024806901d6045c46985f10bfa17dc2de87870aca148428f8845048e0404428818100aa0b0405b8310894f02b400584a107c6030419481fd03f61dac13c816f045608f402480eb022e0efc1cac341042219ec27083810c4e1642056c2d5011e0f8c00580ad072a1c9c38d81a1872e0cbc0d0437986f21c6a1cac3bf00160f8c056875705aa023c108818b0cdd02b606083290ed607f40fd8279001e001c0b7823d009212f405642d580160b54253871b0e8e01c41ca44a7801601c4250c3bf042219bc02d867a890b1d1c1cac05b0e4d0b5616a839487631d5c1d883bf842219b21d8c2110cc619bc274822d10b90e5625e869706df12f437f42d586de0b521bcc39706c90dbe0f086fe80e3030407480e700e20b9a1b6c6030ece234a1b2c32f0e05069640d872682fb0e541bc401188962304145400b802212dc005868f00220d94005871306b61c7c1b686f1013a1ef42588732819f0bdc12c80cf0dbd002e00884b70015049625e8728801700440d2800b06ca0d6c19683bf06ca0db41ad832d024a0e5c27d87c1094d0496047836506da0d6c269832d07621a3431486d70dde129c078c383024213843e085cb105217c42fb85fb095216f43c3851f0b5a22d418983b90db20a0c13f889e8017002c008836506b605f40d2832d077e02c41b2836d06b60cb427d81250e1a1bb437e86250da603c215ec43f0e1a13ca092c0e1017a02e4019836d06b6134c19683b10dde04841c182bd024a200c2e18189032a06f41338725081a0b8c2348485102d0af61ad812106ca0cb421c843f09ba12220c4c6ef0272056c39083c9080e09641ee85b70bee1f342588728824b00cc0fa8193035a099c1b781250af6170a005c01106ca0d6c0be81a5065a06240fd822b00161a4c38b84a10e45020e115816903e203340238067094208f437686fd0c4a1b4c041828480170cb41ad836d06ca13ec0fd822b0016048429a80e505ce0edc03482bc8a6b) (ReplayFast.packedGroup 6 0x1b540aa81850e4d0626026822f0b9617c42fe87870aca21141c883ad048e1d3c0aa818590c61baa0bac6b50d6613841c0820b068219f4090878f00be234c1c885f70bf6218c28f87850b5a03f426b83b903de100416e808f0626094c14187b50d4105be0ba832d03020d640b74181845e04841c1874f040a1d1c37c84e10282130446987430e7217c42fe85f704b2117c3c385650786075427e82470802209a0bac383065a1ad4359812100be082c1ac867d11a61a842fb85fb0a3e1e142d684d70772106c14186ad0f5a056404781ee82df08142424105896204120afc41708b20b8c3094155837a071c0ca84410e8502ee37581eb017505261fe81910e7e11043678742820b041425e874e8283071c2d8411185a60b4428041058962041205bc15b016d03c600580f0820b002c07884bd0cf903f60a881570ba503c610586b2816f054c2e9405d80ba002c05b8217096e197a069c7b109ce13f205bc20100ba002c10384b70cf902ce270851d09c21ff202ec00b00ba1b72057c0a1014a167a054c2c5004e0a72041c15502ba1752032c4bd0cf5017e35a87bb0d510176005803880ab1b7401cc20104221aca018c25d0f5d00560ae81550b3d002e00a84b7002a0154005805d0062011c261803902de05b4192835d106a019a01cc05500ba011c00a800b0072028405c82e701cd00e6005805500ba013413c881300720054260805f0e621cb438986f10e3e1cac3ab840504de096426b828b0a5617a202fc04d008e010401882f100be019439f81750baa05940044065872e0bc4032871703861bb2032c2f1064a08ac03285af02ca1f1c00480b10eee1b1a032c2f7072e0bc41f3878a80bf013417882fd0e4d017600a805500160204261805d0676017c219877b0faa05440ab825080bf05b41ae848f03f2020415f816f0986017c39887130de21c7c217872b0e5e1d5c0c68843076e178c0768763011e202a02fc16d02de03543bd840103fa02c40fc8081057e130c0af82f100be0d84412405f85e21c44377832b0e42063426b83b70bc603b43b1808f101900d6040829d058a1e6c2318269006a093a02ec05d0016015400a80810676019413d82970152017c395872f0e621cb4217840b08d21d5c26b85e10bd216f42bb885b02c206340de88b680bf09ec0408083072e02cc057873f06521c5c39e805f108502ce19c832f0e3502be1cb80b3015e1c6c38c887303021782057c0af00b612f43a240b38e721c5439b875505ee11a443987790bc205842de878707d6128c44b40a9852e110403c82c502ae0652041c7270eae0bf2032c0c100e2204c3e380a880bf17ac2d6878a80bb09e40058055002a0204409805d0e621cb438986f10e3e1d5c207826f09ae17842cb884f0162113c074405d8016015413c881306760054178805d09820ecc02f839701061c5c37a873d05ee096417180648107020c37680af0ded020e1cb834d03861d0a02fc7270e46101402f405d85e2020402e8079032a1f7c0ab815906561bac2d785a3059e15f2040c0a1017203a203cc26703a202f417386b680bb0bc4200843700ba1cfc39a87230e2e1bd41cb825909ae17842f185970ec608e43d980b10be5017621b840105e2017402f839700f21be437681490f1501e603c8083011e028405980b1017a062c1338080816707f43e381610b76177a041c10901d2099c05880b9031602060b0818d027215e41be4079814a055c08480e904ce02c4059818c80bf0bc439384d70bc61d9c25e805e80bb0bc439c872105821bca00ac00b00aa02dc04184b303e201e436d862d0d1e1cac39680150e3e017401c804d0de2020425a8712810309bc20380cd05ee0cc412c8579051605040a785710ae6165c3b1884f06320c3c08280810ebd01760058055016e020c03c868f096a020c00a827b09661c4c02e80d30de1017604180150e3e12cc395872d029615e200ac813002a0174026827881070cec10d832080f302dc02a800b00f21a4c25a868b0106013413c868510260cfc27d408380f2015405b800b0966017413d808301a71f6c2218833107a0b1414f8027091a1b92041c68b0d1a0cbc27d869280f302dc25a800b016e015403c804d04f2204c0238041067612cc1788489010602c405c80bd058e019c401837b022208ac142883d01fa0af43bb871681070134178804703fa0b9c0fd816901ce019c047823d09620a143c884e901e21e9c041871680f3015405b800b00f212d4259805d04f6034c1784079816e12d402a80b7001612cc02e827b00f2034e3ed8443106615a401282c480f3015405b800b09660174244833b00f202e405e80d3107a0a1c07ec7110dde1c9409084ac81a720ec21f80fd04ce1e440b28195058e1eec39181890e2101e602a80b7001612cc02e848901d203ac0fe808f02c207cc23b883b087e01e43c8818503f608ac078879301a61c5a078c6290dae1c8c38880f10ddd07ce2598489107a07cc143c397057a1c0438b41f38e461c443778725101a11a40f9858a80f310fc0ca81d105cd017625980c1102603ac284827905ce0c9c02e807700f20e940ca8841054e009c135411186f60a1427484b310761c1c39187210e221bbc394845f0f9103f621f834a816f02dc1c34015818201c43e380a3014e005205bc0fd00aa002c14386370e8e138405b821b0e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc118822d003a0844385838d09e217f42fb854b0a8a16dc26081fb03f21ce405c80bd02c2050c1c7845f033a01440cb80290446107c20c840906e603ec37c87430e7e0dd40b981270f9503de270838d09e217f4290870b0c6a1b8c11982310456023c3f2810101fe04b43e1805300ae014439f888b0a5e145417d80f5010a160c1e787728053050c1cc813b030606740cc80290a8d0326270838d09e217dc3c285b70a3e17f429085f10b7a08bc320822b096e00f432d863d019213040fc865502da117c32b84050792135c18483d8819300f431e865b045e1904325860d048608cc118822d0456040407f805300ae014444585290ad615bc29b80c9061a0c4426a8333068a098c13881f902c205b4341865681930dc417d80f6816707bc0fd81f9043e0874043810d03360acc07d40ab813221e40f780a503f607e410f821d017a04d415780fa813302e40fd401d803a0c0404c868f0016194c25b8174803b0c0404c800b003a024631f80c9070901be25e865c803b007400584b7097a016e32e82130e8d00f610782110cb5007600583010132007431f838500160c0404c80c9003b12dc1c0805b027204ac10983430406083c00e86e30c6a1c2c05986b30cf21c9c1cd84c10e7200f41a18123070213842e585f10bfa17dc2fd87870aca147c2d684fd048e02441dc81a300de14a40a6813e807b0e4431b822b09f207e440188810b9605840b681690be21cfc19185bd07920fac055803d080211bc3a1412b896e0e04270805b0016196c102886b04221904059863d072e1944260817d0caa0e4c26b83d70b19016e180805b013212dc00580c98c7e03241078695001a197a090c0c5064d016e095809900160604090822b045e08b4121805b0686084c107870b0dc618d43a386b30c8a19e42708381003a1e542e5872709f217c42fb85fb110207e4401837b0b7a147c2d6832302c205b429c8091077201a439f8017111614542b783d107e20fac140827080b7197432d86410702016c43582110b96194431e85f70f0a05f426b41218a1a04841a181230426083c38586e30c6a1d1c33c84e1070216442b085cb07361d0c2f885fd0bf61e1c2b285ad09fa091c1dc8465037a06fc0e282dd02aa05bc24b41218a1a002c32e865b09c20e0443585cb0be217f42fb85fb0f0e15943c285ad09fa135c2328401024206220bec4c102fa19520c4c561048e0ee430f865882fb101420d865705b219220b7c4370e7105562978589070213840be83b902aa1e5c175845304b205bc276415588ba05544234181870a18fa0bac2130e6104ae25e812a82ab0adc15d8180825704ac04c800b0d1e05540ba865f001a032434a4175825602641c24155841e04ae04c800b097a18fa082c121070604aa06bc15102ae176a04cc1e10016026408280d70412002c32c800d0129035e082815502ea08ac117820908ee143c00586530cba190402d83810ca2025423b84b301ae19540fc865702c202aa0bac155020a002c104817481af1b4421880d682eb0784329865d09c20e042e585f10f0e13f4367820708ca195c31e87650371026604c864e82ab12c408241418d9e13f432b84650ec904ae19f8140820b002c10582090cb5017e084826680bb11a42de87871191002e02e805f001612dc34740f188721792005c00b00ba07fc355405f80ba002c35582050e61017602e84c300bd01de0ab85dc80bf017425a800b00be01da05dc17500ef1d3c33e405f83fe03c202ec00b00ba1a9c102871b0fae017400587d080bb017402f8105096e08a202ec05f020a0174005850d00ee0cb41978341067e1acc3a387270df20e040c4407782ea061402d81b7031601dc05d82050e4d02ee1c085cb045e01342fe85650242091c102874f0176055203bc04d0702172c2fd85ad0bee1e1428f805b0d661aa433e84d7016610041c8886301fa06540908623011e03b40848077025506de0c2805b03160d643ce818d840a1aa20c5c18503160e042e585f10f0e138411784fd08ca21142fb851f113217ec2d685fd0aca04841028247077218d437c81bd00de071c16e82df0e86214424b842d0e7d062e0ba81850702172c2fb87850d661a8433e84d70836130435641858e8e081435a41778e9e1aca0bac20b0fa505be0c085f680bf01740b781050016017c0bb822f030a0cbc19f81ff0c4205d409088d30be217f43c38565108a091c1c881bd0966062c3ed804d088612dc37287b70046009c19380ed077a21020c5c4b70d090616082816f0016017402f8177045e061431084e1070204843c788d305a217c42fe85f70bf61e1c2b285ad096613f412383b9037a01bc0d182dd08f612dc34a843f0316013437282a1004e1eda0c5c3810a3e226427086150d0a1a4411b880d04b2117c049809b030204fe09f8512830b04140b7800b00be07fc0bbc05d00161ad41c084b70cfa172c2fb85fb0a3e16dc2d6805b0d52048404e84b30d5a203c35087db009a110c287848b0d5e0f243118443009a1f6c0a5845f07be094c1848841049a123414287df03260ad40bb81b7043906062db851f117e0c2a02fc32d06b6017c0ff862100b605d625b868c82df041402e800b0a1a05bc0ba838303020cbc1a0833f0e4e1d1c0c486f8830308bc0908181009a08143a3874f09c21e3c46983910be217f43c38565048e) (ReplayFast.packedGroup 6 0x108426b85e10f0e13f423287830bfe195200bc0150cb6082c31f803d0c7a007400b865909820cec32a8405013202ac324835108820bb401780948157101435d4099898219542028349106102561ae881504ce035c0c7402f82c2117c1e487ef0be217dc2de85b707da10941ec402b868a103c44e84d68053023c23e4017802a083432d4015800e12dc31f8305012a003432c84e10966195422b87e10281001e1178015000e005c33e86b5041612c43594023866215e40f380ce802f001c00a822b002e07e41158029010620140d28879003a05840b2816d02d209ec0938053005e082c3a3873f0df2026404780ab0056061c01180eb01720212015c0890e7221e40fd8325016200aa04cc16d0e7e09bc198887902d2049c0b281610132175402080e50162213c192859d0a760a5439c815b005700ac3a1850708c2145a015c469081a00aa055c0dd03f5022620385ba805f1a5c3498685066600ba029c12701060da402686b701da03ac033808705de0ae4042402f8386103c13784f90c3a135a014c01d06d607ec0fc84b10162030405c81610d321ca4103867b0206200c01784b302da1d142ee873b0e8209ec0128469080620cc01586fa802f18fc32e820b0962196a003c22d002a02cc1208243045e08ac00e84eb002e06e433e861b0416085c359810306d61ac40038053015604e40448029009a1a84259845b0d7e1ab2014c19301da049c0d48028811302ac09c80530cfa13ac04780890d5a115c0d987ef0d5e17f42fb85f90aa616dc2bb81e9102212ac35083f707be1194129848305ba1ed2044c0b701120142055c0530322013435084b30d5a06cc20b88390d5e11941fb4053887202aa003c22f06d6186c275822b000e061c02980ed024e06c40144053830e04cc01180570ba60ad40448222800f08bc029800681571ab421881b30d5d001e08186b106d6186c00380ab008e12cc35681b30d5e05ac0b3812700ce21942e940ab82061ac41b5861b01da049c0d5816b032a1abc21c80aa800f040c358836b0c36001c02080ed024e05ac35780f1015706cc356405389c208ac02940578c3605ac0b381270c1e174a029c08f09d60e3427885fd0a4203fc07780518452087a014c2290439009e014820b0e7e1be4013873880531a4c3428691004f1f3422f85b907b5005e00a802900ae08b41158083100a069417b807710f213841198231045e007402881f902c205940b68169024e026404280170082039407680b1065a0da4192802700d2082c37186350e161cfc37c888b04de17b442784af0b320f3c3b387ef09e20b0c1bf40138d26004c34a40278456009c34986850386103c27c802a80a302cc02881f9011e21e40418169024e20140d282f709c202ac105838d0f7a20a437c832d009a03ac35b80b900a502ce318867e81570bdc34b833308f9021613b85d4810701dc37f867880ef081c108869680af01441168285045607ec05e80b903f2014e10e819b056621c2028c4eb045100a600a8241045618fc10580950cb6003432c81f902da195c1d184b30ca900561178015005212f435a4029802a08ac014806f096e026425e874703f2084409980770cf500a600a822d045600a425b80510156014a028c22b045a0074155821100a2014e25e86cc80a321e4112867b100a1ca41998039098207ec0fc802f0e7605840b6836901c21d0437d84d70f02112a01cc0a50142200c2ee402b866209bc42788b107dd00a6321865d044a02ca00ac0c9002a08bc00d86610c36090c00e84b70d6600a426086ad0f9a117c2f885f70f0e16dc3c2802b0d5e00e43a8841b08e21a8409388768073138426b86bb065a0ccc35086a908661122015c22f0792101436583d904421a8412986b1009a11041e54029845e1a74351861909c208cc118801d0752023c05280a10ba60e3409684f10be217f42fb87870a42147c08080ff0246014c02b8051111614bc28a85a505f603d404287970742111c3b9401b896e00e200ac0c9048208b4115887900360264014808303f2005410e802a802b04cc00a8139032e066c15881570ce61f3422f854881ef1bac33c40838192006c25b80f7005308ac04c8241045a084432280ab027212dc04187390f9a117c2fe854b033a065c10e401b819213841208233046208bc115801d01f6006c0f584b703c207ec05c8027002a00a2015c6b90cc500560ac8014805304d41c684f10bee1e1426b85f10b2e07ec06080b1027200a4015867300a21fa2014c1f9005e05b41b4811a804f1c2c086401b89c209041198231045a08ac00e8211096e0e3427885fd0bee152c2a285b70e1607ec0fc80b902c204cc2ea815d004e006c39c838f08be01440148401083e106437c83cb0e8503ee2758227019212dc07d80f7845621e406484e103c209041218233046208bc00e838d09e217c42fb85970f0e147c3c285d701ee13040fd81f901620304086813509ae0384017866f0ce600ac17b845f00a20c2c1ea819e805f21e4095402b805619bc339884f080a106c01740e1880202f41b480e1092a10742378672826b07ec0608879065a0ccc337812b864a011c09480ec821b21e431a8679042a0c942ab80690a5903de270838d09e217dc28f822b011e029405080f7024607ec060810c82470bdc199830c821b19bc40185c281f708ac43c84e10482)) (q (ReplayFast.packedGroup 6 0x8c39f84e10ee200a400e801506aa069413782f7065a138431a86e3000e17c42fb85970f0e01842ba851f109e22d427e839d073e11b4032806b06160e2c3d740658e161b8c0f882550ace14c4471824880bb0bdc0f8859700c21db4427839f0fc500c62f885f70eda147c426402384fa09e40088029002a00741b58103096612c401e80310d321cec3a0874500461ca201ec36b102500c6014801d002a004408180310d260b5c39e872308ae0cc434487ee80631384014801d002a0044259810306d6001c01887210e6e09bc206805c8063138400b82590d2a1c94198857903ce00f2008c029002a001c00e808306d612c419d806509c20044259807b00f200c433486110cca19cc07c86770fde17c42fe85f70eb21e1c2b2851f0cde13f4422846508ce11ac33381730092022604782f7071a0c4412e87af023a0734123403180f20074041836b00f612cc1f184b100ca138419d82070c2a1a0434886850d2a16141e2841908ae1364232846708d6221c333868d02e60bdc018804880f30074041836b00f612cc258806500f2197c33980f90cee1fbc2f885f70f0e10f4422833107221b04337407984fa0074041836b00f612cc2588065040e108c348825901ad004601480110cd61a4a008c029010600742588065002212cc0418079040e1e34339882f002e19da03cc6910d0a005c417869480cb1a64103867a802300a404180150966004202ec05d005717c43b8401184fa09e4041801d06d612c440980110cbe19cc33785790cf6079c270802a8023081c20986910d1a0964198826f0af205fc0bd8010805700ac32f86730cde09641988579007b078c2ec402b840e1a44346808902f615e2014c015000e00740158065005202b401e84d300f205b419d81f903fa0d7405c85110376049c0338047091e0afc23982b3074e12f428580ab0df61bcc37786f709c20ccc2ff40ab86d2214a03cc01d007a02b437a827b0e460da4026833301020324194875309ae178c3b38709023d00f605680cf02da0cec0fc81fd06ba02e428881bb00ce12dc37c86eb086601ca014c4c1005202ac03c4029800e00540158065003a138401e84d3042202dc3348675015e0cec33782f7066600a4024817303f207f40d681bb016217fc33b82ed0856124c1fc845104da13bc0a2831c807b138400380150056019400e80cf0676040407a84b70df20da4024817303f206ec1fb83ff08560a443a1803d01da072c44a84ee80930da409380e701da02f40244101896e19e207ac4e1096e07b405b87e502e204dc3b881970bfa152c22f87fa81c312dc39340cf896e1cfa018c08f071a1dc42f885fd0bee1e1c2b2851f108a033c018831080cb1304070827d003a019405680d501ea047c0b6851107f61194200842d054a17842f187870b6a13f425184bd0e761d1412c80fb88b20f6207ac27d003a02b406a80e109c203d40b6851107f6119420084fd0bea0a9207ac4e1068a1cd4391825905ee0252032c2110ce603d403240af86aa030403883bb015d03d620d82a50bc61d9c38440e184fa007407080ad01aa03d425983ae81eb02b425b873904b21fe4393833105ee03c6270809481c301e426084b70cf21ce412c841f01af1f3422f81430fb902561c688a6806b09643b885b90a4500ae00a8007096e00ac04a84c1006900e636785f510e500d600e87f901ae02b407884bd09d20f8c056827b0c761cec39486fb0d9a10141998369009a135c06485e10bc61d142de87870ec611a4444850102c20e4401a80ed0252002201ac369009a032428580810c760c0404780a5105a00d42ee837702a20a4c4038038815b0d54060807101c21f1c05640f1803a12f41f1827b0e761ca437d840506660da402684d7019217841e9874481af02ac3fc409580560f8c00a801d04fa09e404a80e10982035a070c3551025035e20782a50bc216f42cb8345024a0bdc137831d0162035a06ec4f707d1035e25e81fd027a1cea055c21100c902560158079896e1fe2015c4b7002a001c00e806f015600ac03c84c109c200743b883e30be217dc3c38785108a0e4404a84d7080210143aa86f305da0da4026829f0d8209ea04ac32d0666025402686c104f61c94064c4410f49025613c887d0ddd01e631b86f90e860da4026844101021bac03c819480571304270802b015605e427084b703c200540f88007003a1ce410a85590ee21c2c37183e304fa09e427085f10bee1e1c2db884509fa1b2c1c8846d08ba0254151839d0e4d02ae0038015096e130405b80ab080a102433c40ab816e13840558771079200742f885f70b7a1e1c2db8785108a0e440d080c8819f04740e440c98cf219a426b8369066619bc060887d03fa09b43b740ab89c200740558770816f19cc108873881570f8c13e82790be217dc2de87870b6e1e1442282a5072219e439c83c904b20f740bd844b0e4e02561aa887c80df1384367889b0c05005e2018016807b13ac319821101f100be17b833103a5005e22b8220802b005432d820b0c7e01bc00a865b041618fc01e863d000e138400b865702da0cec0fe835d016200bc32c842d04ce02540c786510692056432a87cd013317c42cb8787109e051c27e402f82da07f405884e1005e1924219877b04da09d43288349109e165c3ba85e10c0a210c27e865508ca1e0a017c4e1068a) (q (ReplayFast.packedGroup 6 0xa62608055005202bc21686b30e9a007418086ad005601bc1b4804d05da03241e5827504a6018417b833301e20614283803502ae03f416480a100be126201ac04d06d210b40ca819104ce0424052805680571acc1a2841b09ae178c3b387cd00c900a626080650d6611dc3a886ad00aa00a4037843306ce115c2fb80490f0a119426b8333110e0182014c6b308420a942f1876706ce0192008c01d000e003c00a801906020dac259807b0962004421884df096e00e402e802b08ae138401a8053009a00fc014806b03fe185c028819307ee06f4232855108e613f409382a90c0e03b42bb88e9090609ac16e884080a30dac25b861709c212c40b0816b024e03b407580b10c02021c0658771022617c4028855503ba19fa035c4e108ae007430c869d0c361fbc2f885fd0bee1e1c2b2851f108a13f4232846708d60fdc0b58127011203b201ac01d06d612c421884b7005601ec02e84b30072115c13e8259082e00d40ff8617009211941fa83f701aa05ac093854f011e1fbc1c685f70a3e16dc3628310809313843f084fc806b0074259836b096e00e403d805d082e12c401584e10cfa052c01a4011801e12dc00840198c8206e410284b70cb500560078007002a0064024809d00d602ea04ec6af040a1cfa035c4c100d501e613d80c880d701ac057874d003a0c0403c809d00de02ac0c240af8e86081435840ab809a0da422082ed0192141c1e5827b0152055c164826b055206ba054c441009a0da40548190813b01e4037804d003a0da4035874d09c2027410287390e860f2422080c9079609ec12987cd08be17c42fb87870b6e13f41ef846502720524054c1950356099c09380bf01d5027602686b30d621ab422083c9080a0f2c12987cd08be208a03cc06500f208140118738812b0bdc1988094810b0cb41aa809505ee018203cc0230d5901be35082050df101ae0378065897a0612030c18d0e4d012600c8015001e007408184b700ba012434981ff0d5d017634a81ff0d61012600784b709660122029c6a103fe1a12024c039002e12c401540398d2207fc356402b8d3207fc35a40298d1a07fc35440238f9a117c2fb85b70d95006600a800f0c82195c102865b001a196425884b30cba005c32a4015801e004425b80548023085c3b0865e801f001c00e8301002a00a400880190416185c007816d00460174342402382da082c30b802b0046030440a81f7077614142e4402380560d1413e816d0416185c269801d034a0354025869108360a942f085e30ec6202c047802309d202cc1bd8009024e011c076402b84fa05b4105801d06aa035402587d90d22125434a8259054a17842f185b50046128c07d4025838e22da007c0290032082c0088015000e0074012868506d2013400780c101d604a4173400f809a00741b4820b0d26185c2698301034a09ec19980c90d2a00e427480b306f6014c0078048804b006410580290d26134c00a827d068a103c13c84d70bc2178c3b380250056204c0d2402b8b2e09bc030884f016200ac348877100c9009600c840f068a135c2f085970416134c0148015003a0d540d2826f109e02c40158691004a019625c8698804b00a400c84d3003a00541aa81a5068a103c26b85e104de018444e4019802200a400a8007003a0c0400c816d0676022c01286f900bb0da4219804d05b207f43ea8193017202f43a48267007a1544239804900ce0aa447482ef10a900f60b68510806305b427084570fde008c2f84025803a022c34b833b02da09f401881fd018202e405e81a501aa0cc40258739007a1d0c20b80250046128c274864506f6002409380470a4e03b201ec42d091e11d40208084806309f400e808b0d2e05b41968355034a035402587d90e721d0c20b80250b2e008c0fe80b10a0613dc0e38459087a1202012c27d01aa012c39c858b013a202a011c78709fa11942884019802200a400a801d0602006401186f9009a00741b4873f0d2e009406080b904f60ab40648356805f01341b4873f018202e413d82ad0192005c3a140258c6e07f40758169024d008e08184b309620cec011827b004a1bcc37b86fb002e1bd2012c4b306d6110c026883301520b143728191004a06ac024402386d6030401e864d03f90066014801504fa09e401186970e7e00643a3806b0062204c0d2833104de01e419880290d2e00bc008817900ba162c2d9806480bb0f2413782f703e216f43c3876d00ba0a5445a81d90a6615040b1403180621d1a03cc0610b1616cc032873909721d1a030c4a30b7a0374030406b8e7e101c01740318052007400a8355034a0cb434b80310b1616cc0178065879209642d4880a806309bc2cb884f016200ac017c4b90e7100ae2de882b05290066011873f0052005413e8279005e204c0d284e1000e006401582f709c21a5c3c384fd07ca1db40f282488033008c014801504fa09e40178813034a0cc417b84e1012a008c39f8029002a09f413c802f1026069419884e104de0954015870b0dc618dc0088029002a07c4003801d0b2e1e1c030884f09fa0e741cf80b108da07f43e3856702d214c409380b5003201fc042402f80461cfc270806b005600a400e801506aa069413782f7065a1a5c270870b0dc607c400385970f0e00bc42784fd073a0e7c23683e500ca1db401881db0fda02d41c5851a80d7) (ReplayFast.packedGroup 6 0x44026874709c2006434b809f001601141af85f10bfa1e1c2a984fd03d2119404780e9018200f4017401b8002196c0bc80190d2e027c00d800a804f000432d817900321a5c04f800b0456006e00a88190e86004c39f4011802212fc0224011800200640bb80010e721d1c02887cd0002196c02280190d2e027c005804f00a6035439381f10e7200d40bc86f90e8e138438586350dc617c42fb87870aea16dc27e8465004e191401d873f002205b41fc87430802006a013c0010cb6011400c8697013e002c1af804f00a61d1c31b823d0476049c033804701d607d4288802680a71af406088c704f100ee203803a80a300640008747009e20640134035809e000432d822f0d6608b4322822b00321a5c04f800b008a0d7c31b880303f205a4093806d006a1752027c0010032020a024c369009a03243ea80a904f500561b4804d100a206403c40118e7e10b431b8011002a05b421481fd0082030405c80d508ea1752022c00100321a5c04f800f0e35000625a80008077075c1e4809f0be217dc2ad85bd0f0e1db42db8219005622d417f825b026203ca01ac041014e03b200dc4e1013e211427e82e1073e0e74235847b039a00d428c82570a4a148c0a7803b05120c5c14640018036000404f80050fa2027c002804509661c52022c09f000a011404582070cd9011604f8005001612c438e8717008a05e408180130e31011604f80050e2e12c438e84e100c619b2000c01900021a2a01fc35b06d61a94005401b803218fc04f800509b5004e26580128033078400087d70fe5005e26280048003001424d84cb099e005c34b865b11261cfc35980c1020e0d541ac88c70e621be433c84c10e721fe438586e30c6a000200bc005099e132c24f8009096e18fc34a867d0d4a1a4c060835b002e204c347827500e20c9c342808f07220cfc23c40098032084c00d80090032082425886968073080c359401b897a0026002809f0996133c26280090d2e19f4349801b0116197a004c005098a133c0278477000a1314265849f093a126c00c84b70e8e224c39f801b0cf205b440a81f906ba1bac00481a7047e17540dd81ad0f060ff402287390c661be420083f2801305b40048073084e10cc39c86f9068e037a00dc20f0033001426284cf099a132c04f8019003600e425888930d2e1cfc359810706aa1e7439881050df1006e00284c5099e132c01c801b007e027c33e865f0d26157c352403f896e224c39f86b30abe19e200dc039000a131426684cb013e127424d801b0d3201dc2598691083211fa00dc01b096e1d1c449873f020e0d543ce87310df20b6c4244039800a131401c4019800a131411584cf099a132c04f803f0092006433e804f896e1aca00cc80503f2006433740498c8214fc40c863c807f0014262822b099e133404f8039007e19f440286a4807f0384402801a8073027c11a865a805b0cf401640358222034a019c403060500561b48014805b1344165400380061412004c33b001100ae268844a805300cc06380668047045c16e83c6803305b43914013880611a422b84e10fde09140d982f90be207340e082cd0b7a1e1c44484fd005a04bc1178012802f12dc31f836b00f5004e1398162800b003c109800504121a5c25e800f04260014104869709820014007821300261d0c066805b09c2080c35982090d2e083c33c86370e72005c216816d03f207f41ae822b0162099c0c780f7102a1c9c3e683350131005e0078213000a1ce400b800f0426001439f801d00261d0c37c82ed041e19e422083c9019a016c27082030d66082434b845f0f9a17c42fe85f70f0e148428f85b7116a00a427f8391004604e40a880f702ae0f7c12e825f0031008e31b802b00461c9c1a880c7064d00ae2208267005605a40c7402b8882099c2c780668053084c10186b3041e19e4115822d048607e440186450c6e025c1c680ff10c203bc39382231102066c0da8267089a124a011c2f7066a1f9a00cc25300fe1e1c37c873f09c2006411584fd09fe11b41c8802306a20482011c2530df2138438586350dc618dc393827b05ee0e743d7829b03be01a40c380090c8900660fc8539030e09ec14d4017801e084c002873f0e720334011805a8027003c002821304121a5c2608005001e084c00986f9019a016c10186b3041e19e439c80170e7e05b421982d903fa1dec39380b104da0cd442788670b31004e0078213000a082434b84c1001e080c10980050d66004c39f820f0cf205b40fc822b08ee033402d84e10e1618d437187390c6600aa009c00f019a0014027805a800b003c1048621096e003c066820f0412197c00680c301a20014218816d09660fdc0fc828f08ca08ac22b8048800b12dc0078209019a083c32f80050d0a0034061877d081a004a00ac35501aa1f62008c16d0c6e07f41ae80db091d003e003800f002a006400880bb09820194014820500aa1d3400e84e1006a01bc1b48433009a1dc42fe8565007203b405087e50dd6059c0c84039822e049c123816b0b2500d601482050e72096401a80af00aa10b42708029040a1d3400e8095010a1dc403085f10f0e211427e839108ca218c37582f50fca1754020805f032900d627082050e721c2c31a86e308ae00ae024846b082e115c12c8771071a17dc28f85b707b212a41e683110136024c28a81190ac1)))) (q (q (ReplayFast.packedGroup 5 0x1a1406680678982130c003400d82ca00341ae806080a7019c01c4033865a018c26b85f50dd100860268021006600ec029401b8bc2165c00d40318062030400782e680b7003c014405380a602e402d407385ca1304034406f867a0e5c037406980f2000200ec3c9098e01a420a84d308b217842f185e90b7a16d42bb87f507b2121c09c814d003a09fc13e82950072058403940798426001a03bc0090d1501be26581c28037133400d400b8782002a035c1290015019e179800a80cb0bbc005406386be002e0058653002a05d200ec2b704c20074174400b802a1cc4262800a80af138c00c4035806a015a030c03504cd017e01a83b6805300d40334023804600a202ec8190051012e025802880b70afc0144057891e00a202ac4750051014e463802880a31444014404f811600a2024c16d005101162198028807b0fec014403b87c609ea01cc3e3088900de1f18278806b0004269874b0676186a014c029002e1a4a019c36304c900c61ac87be805f0104447400d82ca0032014c4c300121c5a013c25307c1008e026843303210086026834f01821af43e3836501d100762b5858680370e5c18f40178416000200ac4d30001004622c8032801f04a4005400d82a6063a003c00f0c9e001c0068015002e004400040178cda1c7438a87cd0bee1e1400b8001098a081410586a70d1602b438880190dda0da4220804d010203241be80370091006620d833d09ad005e38e8001098a1f342f88787108a0e442fc857708be1384269850b0e3210542ff8561038e121c1968022802b084400040078002003c0038011897a0b92007c001098a003a003c007001b0004262800b003a193a004c0170001001e000822f0456131410880070c9e19b438a86a70e3a201440c87110e2e0f2400984050e320054376833d04de070c26b84f9117a1782002c469004900060068001007200440068001041200143f98696800b00243a181790002082400286970996224c39f88c702da10b400c80c5039e03dc0c7401982f2231c0b6842d018a00a407b8072802300340088678801b12d40064011841e0002006c00104120004066800d096e0244347400d8002004400c80cd0019006625b868b00121a52008c0010032004426584b70d4a1a4c1a9807a8023004400040198eb600241254011800a092a000c045097e004400080190d2e052c39c4011808a12ec00c800102ee011425f8001009e004400c86970e8e1ce4013801b006a009c000865b009a006434b809f001601141af8637047a08ec093806700da03ac01080c1005e00c43a1401b80021d1c008804f00361ce201ac64503ae1f34000865b009e) (ReplayFast.packedGroup 4 0x10dc208400d802e0c5406a804b08220184006802f0b91006e00b80150d2e0ce400180bd01621a440168029008e00c40158049006a1a5401e884304da006a018c017072e005434b83390992000c058840109ae17842cb87870636129418384ff045600c2016c017072e1a4400a86970672132400180bd017202c4016840109ae17842cb87870636212c252867f060e08ec018c05d00de11a416a8684805b005c18a8011009a010406a86850b9201bc02a401182d2005c18a85510322064c09c81bd00c21a5400880508057011c34880150d2e005c19c84c900ee000c05c83150076101426b85e10bd216f42bb800f0d0a00ac0b0819303a2057c34a400f808e0d8c021829f0b92059403a400383f6005c001804909a205a403b800f0002005c001804909a205940b485c9005a0104053823d00b60392001c0030f8e20fc2e4400f814602340878029047e003c036402d802e19fc11f884b021600b403c804d0f55000e00180410456005c18a86a5007e01dc34b80a701ca017c085800f032600a4200823b006619fa00bc017000200c41a7800900e500c600b8813002e2004024806700e2038c01b8001098e00c2033c067002e0304075804d008e20040b480490052045401b887c80f7011c03580ea80cf201400bc0cd002e019c34640798416)) (q (ReplayFast.packedGroup 3 0x4400d8013014e028c2e4816506021a440018193001e06f40e886850d2a0cf400e88728033004400d8013014e028c2e48021017a05940018063001a1a4400b8315009e00d402886970d2a1194264841508b200942e785d10b6a1e1400c868500ca011401182a10272009a008c017001a1a4400d8021017a0c5400840218036000c031807b05ce03aa009c0130037000400b83150d4a0134342800d0d2212ec02b86988027000c031800d0d22005c18a810901da01ac008c0290d4a004400984bb0d31004e000817900ae1a14220804500261a52006c4bf00ed000e00b8315000602e405e80770036008406a804b001a) (q (ReplayFast.packedGroup 2 0x1626180688007005434b82130c7e005434b82050dfe19f400680cd000e00340018017062a004c053801b004202f406c80110032000400784d3003a1a4420283c90076018c00581d10d2a00e422c829904a60f642db85d10009002e03e801f00b2002c15383a6803b0194029400f801a005c18a80190076) (ReplayFast.packedGroup 0 0x7097e00040028002800f002400340038416000a003c0730001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331718 : (runProg 6 (evenMask 217) (s2331718,get4 s2331718 0) p2331718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h63 h64 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2331718 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 (R u28 Z1399 28) 32),Z2647,Z3881⟩,⟨(R u1 Z389 1),Z1824,(R Z2881 u64 64),Z4020⟩,⟨(R (R u14 Z678 14) u30 30),Z2117,(R (R u63 Z3235 63) u64 64),Z4117⟩,⟨(R u28 Z988 28),Z2341,Z3668,(R u28 Z988 28)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1498 u89 89) u125 125),Z2664,Z3916⟩,⟨Z469,Z1870,(R u57 Z2922 57),Z4038⟩,⟨(R u32 (R u14 Z774 14) 32),Z2205,Z3339,Z4141⟩,⟨(R u7 Z1135 7),Z2404,Z3724,(R u7 Z1135 7)⟩⟩,⟨⟨Z181,(R u32 (R u28 Z1611 28) 32),Z2692,Z3943⟩,⟨Z529,(R u37 Z1912 37),(R u122 (R u121 Z2981 121) 122),Z4057⟩,⟨Z873,Z2235,Z3503,Z4160⟩,⟨(R u32 Z1191 32),Z2483,Z3787,(R u32 Z1191 32)⟩⟩,⟨⟨(R u71 Z322 71),Z1734,Z2790,Z3982⟩,⟨Z581,Z2023,(R u63 (R u57 Z3106 57) 63),Z4094⟩,⟨Z917,Z2263,Z3615,Z917⟩,⟨Z1288,(R Z2567 u58 58),Z3858,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u28 Z1406 28) 32),Z2651,Z3885⟩,⟨(R u65 Z418 65),Z1841,Z2888,Z4024⟩,⟨(R u71 Z736 71),Z2132,Z3307,Z4125⟩,⟨Z1000,(R u14 Z2345 14),Z3696,Z1000⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1552 u78 78) u86 86) u96 96),Z2678,Z3923⟩,⟨Z482,(R u101 Z1892 101),(R u57 Z2926 57),Z4042⟩,⟨Z802,(R (R Z2220 u105 105) u123 123),Z3384,Z4145⟩,⟨(R u71 Z1158 71),Z2435,Z3759,(R u71 Z1158 71)⟩⟩,⟨⟨Z185,(R u37 (R u1 Z1666 1) 37),Z2722,Z3948⟩,⟨Z541,(R u101 Z1937 101),(R u57 Z3002 57),Z4061⟩,⟨(R u22 Z881 22),Z2239,Z3531,(R u22 Z881 22)⟩,⟨(R u32 Z1199 32),(R u57 Z2490 57),Z3801,(R u32 Z1199 32)⟩⟩,⟨⟨Z334,Z1754,(R u63 Z2811 63),Z3987⟩,⟨(R Z596 u92 92),Z2033,(R u63 (R u57 Z3118 57) 63),Z4100⟩,⟨Z948,Z2267,Z3632,Z948⟩,⟨(R (R Z1313 u30 30) u58 58),Z2615,Z3862,(R (R Z1313 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R u28 Z1412 28) 32),Z2656,Z3899⟩,⟨Z444,Z1854,Z2907,Z4028⟩,⟨(R u71 Z746 71),(R Z2142 u58 58),Z3318,Z4132⟩,⟨(R Z1020 u92 92),Z2382,Z3712,(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 (R u32 Z1562 32) 63),Z2682,Z3928⟩,⟨Z493,(R u101 Z1899 101),(R u122 (R u121 Z2973 121) 122),Z4046⟩,⟨(R u1 Z823 1),Z2225,Z3424,Z4150⟩,⟨(R u71 Z1167 71),(R Z2456 u64 64),Z3764,(R u71 Z1167 71)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u101 (R u65 Z1698 65) 101),Z2753,Z3952⟩,⟨(R u28 Z549 28),(R u37 (R u7 Z1973 7) 37),(R u57 Z3013 57),Z4084⟩,⟨Z892,Z2254,Z3569,Z892⟩,⟨Z1227,(R u57 Z2503 57),Z3828,Z1227⟩⟩,⟨⟨(R u71 Z365 71),Z1787,Z2839,Z3992⟩,⟨(R u14 Z600 14),Z2056,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4107⟩,⟨Z958,(R u37 Z2294 37),Z3652,Z958⟩,⟨Z1341,Z2620,Z3873,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1469 u30 30),Z2660,Z3905⟩,⟨Z456,Z1866,Z2911,Z4032⟩,⟨(R u32 (R u14 Z761 14) 32),Z2191,Z3327,Z4136⟩,⟨(R Z1049 u5 5),Z2389,Z3718,(R Z1049 u5 5)⟩⟩,⟨⟨Z141,(R u63 Z1572 63),Z2688,Z3935⟩,⟨Z522,(R u37 Z1907 37),(R u122 (R u121 Z2977 121) 122),Z4052⟩,⟨Z864,Z2229,Z3458,Z4155⟩,⟨(R u71 Z1174 71),(R Z2461 u64 64),Z3780,(R u71 Z1174 71)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z1726,(R u22 Z2766 22),Z3956⟩,⟨Z573,(R u101 (R u71 Z1999 71) 101),(R u122 Z3089 122),Z4088⟩,⟨Z905,Z2258,Z3586,Z905⟩,⟨(R u57 Z1244 57),(R Z2562 u58 58),Z3833,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z369 71),Z1814,Z2863,Z3996⟩,⟨Z637,(R u57 Z2070 57),(R u63 Z3231 63),Z4111⟩,⟨Z970,Z2330,Z3658,Z970⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2643 u113 113),Z3877,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 (R u28 Z1400 28) 32),Z2648,Z3882⟩,⟨(R u1 Z398 1),Z1830,(R Z2883 u64 64),Z4021⟩,⟨(R u7 Z722 7),Z2119,(R (R u63 Z3236 63) u64 64),Z4119⟩,⟨Z993,(R u14 Z2342 14),Z3670,Z993⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1499 u89 89) u125 125),Z2666,Z3920⟩,⟨Z470,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4039⟩,⟨(R u32 Z777 32),(R (R Z2217 u105 105) u123 123),Z3351,Z4142⟩,⟨(R u7 Z1139 7),Z2415,Z3756,(R u7 Z1139 7)⟩⟩,⟨⟨Z182,(R u32 (R u28 Z1612 28) 32),Z2693,Z3944⟩,⟨Z531,(R u37 Z1913 37),(R u122 (R u121 Z2982 121) 122),Z4058⟩,⟨(R u22 Z877 22),Z2236,Z3510,Z4162⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2484,Z3789,(R u32 (R u22 Z1193 22) 32)⟩⟩,⟨⟨(R u71 Z331 71),Z1735,(R Z2804 u86 86),Z3983⟩,⟨Z583,Z2028,(R u57 Z3112 57),Z4097⟩,⟨Z938,Z2264,Z3616,Z938⟩,⟨(R u28 Z1290 28),Z2594,Z3859,(R u28 Z1290 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 (R u28 Z1407 28) 32),Z2652,Z3886⟩,⟨(R u65 Z424 65),Z1842,Z2893,Z4025⟩,⟨(R u71 Z739 71),(R Z2138 u58 58),(R (R Z3312 u96 96) u127 127),Z4126⟩,⟨Z1002,Z2346,Z3707,Z1002⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1553,Z2679,Z3924⟩,⟨(R Z489 u78 78),(R u101 Z1895 101),(R u57 Z2927 57),Z4043⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z2222 u105 105) u123 123),Z3385,Z4147⟩,⟨(R u71 Z1161 71),Z2440,Z3760,(R u71 Z1161 71)⟩⟩,⟨⟨Z186,(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),Z3949⟩,⟨Z545,(R u101 Z1940 101),(R u63 (R u57 Z3010 57) 63),Z4062⟩,⟨(R u22 Z882 22),Z2241,Z3534,(R u22 Z882 22)⟩,⟨(R u32 Z1200 32),(R u57 Z2493 57),Z3823,(R u32 Z1200 32)⟩⟩,⟨⟨(R u7 Z341 7),Z1763,(R u63 Z2815 63),Z3989⟩,⟨(R Z597 u92 92),Z2034,Z3158,Z4104⟩,⟨Z950,Z2268,Z3635,Z950⟩,⟨Z1331,Z2616,Z3863,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 (R u28 Z1413 28) 32),Z2657,Z3900⟩,⟨(R u14 Z447 14),Z1861,Z2908,Z4029⟩,⟨(R u71 Z748 71),(R Z2143 u58 58),Z3319,Z4133⟩,⟨(R Z1021 u92 92),Z2383,Z3713,(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 (R u32 Z1563 32) 63),Z2683,Z3930⟩,⟨Z506,(R u101 Z1901 101),(R u122 (R u121 Z2974 121) 122),Z4047⟩,⟨(R u65 Z840 65),Z2226,Z3427,Z4151⟩,⟨(R u71 Z1169 71),(R Z2458 u64 64),Z3775,(R u71 Z1169 71)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1712,Z2758,Z3953⟩,⟨(R u28 Z558 28),(R u37 (R u7 Z1974 7) 37),Z3052,Z4085⟩,⟨Z894,Z2255,Z3570,Z894⟩,⟨(R (R Z1229 u86 86) u96 96),Z2541,Z3829,(R (R Z1229 u86 86) u96 96)⟩⟩,⟨⟨(R u71 Z366 71),Z1788,(R Z2856 u127 127),Z3993⟩,⟨(R u14 Z602 14),Z2057,(R (R Z3183 u30 30) u58 58),Z4108⟩,⟨Z961,(R u101 Z2311 101),Z3653,Z961⟩,⟨Z1367,Z2630,Z3874,Z1367⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1470 u30 30),Z2661,Z3906⟩,⟨(R u14 Z458 14),Z1867,(R u57 Z2919 57),Z4034⟩,⟨(R u32 Z768 32),Z2193,Z3328,Z4137⟩,⟨(R (R Z1072 u69 69) u86 86),(R u63 Z2392 63),Z3719,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨Z162,Z1590,Z2689,Z3936⟩,⟨Z523,(R u37 Z1908 37),(R u122 (R u121 Z2978 121) 122),Z4053⟩,⟨Z868,Z2230,Z3467,Z4156⟩,⟨(R u71 Z1175 71),Z2469,Z3782,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1728,(R u22 Z2768 22),Z3957⟩,⟨Z574,(R u101 (R u71 Z2000 71) 101),(R u122 Z3090 122),Z4089⟩,⟨Z906,Z2259,Z3589,Z906⟩,⟨(R u57 Z1245 57),(R Z2563 u58 58),Z3840,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z370 71),Z1817,Z2869,Z3997⟩,⟨(R (R Z647 u69 69) u78 78),(R u57 Z2074 57),(R (R u63 Z3232 63) u64 64),Z4112⟩,⟨(R u28 Z972 28),Z2332,Z3661,(R u28 Z972 28)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2644 u113 113) u123 123),Z3878,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 (R u28 Z1401 28) 32),Z2649,Z3883⟩,⟨(R u1 Z404 1),Z1839,(R Z2884 u64 64),Z4022⟩,⟨(R u7 Z723 7),Z2121,Z3301,Z4121⟩,⟨Z997,Z2343,Z3689,Z997⟩⟩,⟨⟨(R u65 Z70 65),Z1533,Z2667,Z3921⟩,⟨Z480,(R u101 Z1889 101),(R u57 Z2924 57),Z4040⟩,⟨(R u32 Z778 32),(R Z2218 u105 105),Z3353,Z4143⟩,⟨(R u7 Z1148 7),(R Z2432 u127 127),Z3757,(R u7 Z1148 7)⟩⟩,⟨⟨Z183,(R u32 (R u28 Z1623 28) 32),Z2694,Z3946⟩,⟨Z535,(R u101 Z1932 101),(R u63 (R u57 Z3000 57) 63),Z4059⟩,⟨Z879,Z2237,Z3515,Z4163⟩,⟨(R u32 (R u22 Z1196 22) 32),Z2485,Z3791,(R u32 (R u22 Z1196 22) 32)⟩⟩,⟨⟨(R u71 Z332 71),Z1752,Z2806,Z3985⟩,⟨(R Z593 u92 92),Z2029,(R u63 (R u57 Z3116 57) 63),Z4098⟩,⟨Z945,Z2265,Z3619,Z945⟩,⟨(R u28 Z1291 28),Z2595,Z3860,(R u28 Z1291 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 Z1408 28),Z2653,Z3895⟩,⟨(R (R Z436 u89 89) u105 105),Z1844,Z2905,Z4026⟩,⟨(R u71 Z742 71),(R Z2140 u58 58),(R (R Z3313 u96 96) u127 127),Z4127⟩,⟨(R Z1017 u92 92),(R u14 Z2348 14),Z3708,(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 (R u32 Z1557 32) 63),Z2680,Z3925⟩,⟨(R Z491 u78 78),(R u101 Z1896 101),(R u57 Z2928 57),Z4044⟩,⟨Z811,Z2223,Z3386,Z4148⟩,⟨(R u71 Z1163 71),Z2442,Z3762,(R u71 Z1163 71)⟩⟩,⟨⟨Z187,(R u37 (R u1 Z1677 1) 37),(R u101 Z2736 101),Z3950⟩,⟨Z546,(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3011 57) 63),Z4063⟩,⟨(R u22 Z883 22),Z2252,Z3563,(R u22 Z883 22)⟩,⟨(R u32 Z1202 32),(R u57 Z2497 57),Z3826,(R u32 Z1202 32)⟩⟩,⟨⟨(R u7 Z343 7),Z1765,(R u63 Z2817 63),Z3990⟩,⟨(R Z598 u92 92),Z2054,(R (R Z3179 u58 58) u64 64),Z4105⟩,⟨Z952,Z2269,Z3644,Z952⟩,⟨(R u122 Z1334 122),Z2618,Z3866,(R u122 Z1334 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1418 28),Z2658,Z3903⟩,⟨(R u14 Z452 14),Z1862,Z2909,Z4030⟩,⟨(R u71 Z751 71),Z2170,Z3321,Z4134⟩,⟨(R Z1022 u92 92),(R u63 Z2385 63),Z3715,(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 Z1566 63),Z2685,Z3933⟩,⟨Z514,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2975 121) 122),Z4048⟩,⟨(R u65 Z849 65),Z2227,Z3430,Z4153⟩,⟨(R u71 Z1171 71),(R Z2459 u64 64),Z3776,(R u71 Z1171 71)⟩⟩,⟨⟨(R u14 Z265 14),Z1723,(R u22 Z2760 22),Z3954⟩,⟨(R u28 Z560 28),(R u101 (R u71 Z1988 71) 101),(R u28 Z3072 28),Z4086⟩,⟨Z899,Z2256,Z3572,Z899⟩,⟨(R (R Z1232 u86 86) u96 96),Z2557,Z3830,(R (R Z1232 u86 86) u96 96)⟩⟩,⟨⟨(R u71 Z367 71),Z1799,(R Z2858 u127 127),Z3994⟩,⟨(R u14 Z606 14),Z2059,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4109⟩,⟨Z966,(R u101 Z2317 101),Z3654,Z966⟩,⟨Z1384,(R (R Z2641 u113 113) u123 123),Z3875,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1495 u89 89) u125 125),Z2662,Z3907⟩,⟨(R u14 Z459 14),Z1868,(R u57 Z2920 57),Z4036⟩,⟨(R u32 (R u14 Z772 14) 32),Z2194,Z3333,Z4138⟩,⟨(R (R u22 Z1098 22) u30 30),(R u63 Z2394 63),Z3721,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨Z179,Z1591,Z2690,Z3940⟩,⟨Z525,(R u37 Z1909 37),(R u122 (R u121 Z2979 121) 122),Z4054⟩,⟨(R u22 Z869 22),Z2231,Z3500,Z4158⟩,⟨Z1182,Z2481,Z3784,Z1182⟩⟩,⟨⟨(R u71 Z320 71),Z1729,Z2770,Z3958⟩,⟨Z576,Z2011,(R u122 Z3092 122),Z4090⟩,⟨Z910,Z2261,Z3596,Z910⟩,⟨(R u57 Z1248 57),(R Z2565 u58 58),Z3841,(R u57 Z1248 57)⟩⟩,⟨⟨Z386,Z1818,Z2875,Z4017⟩,⟨(R u14 Z659 14),(R u57 Z2076 57),(R (R u63 Z3233 63) u64 64),Z4114⟩,⟨Z973,(R u14 Z2333 14),Z3663,Z973⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2645 u123 123),Z3879,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 (R u28 Z1405 28) 32),Z2650,Z3884⟩,⟨(R u65 Z415 65),Z1840,(R Z2885 u64 64),Z4023⟩,⟨Z728,Z2126,Z3304,Z4123⟩,⟨Z999,(R u14 Z2344 14),Z3691,Z999⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1550 u78 78) u86 86) u96 96),Z2677,Z3922⟩,⟨Z481,(R u101 Z1891 101),(R u57 Z2925 57),Z4041⟩,⟨Z791,(R (R Z2219 u105 105) u123 123),Z3382,Z4144⟩,⟨(R u7 Z1149 7),(R Z2434 u127 127),Z3758,(R u7 Z1149 7)⟩⟩,⟨⟨Z184,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u37 Z2712 37),Z3947⟩,⟨Z538,(R u101 Z1934 101),(R u57 Z3001 57),Z4060⟩,⟨Z880,Z2238,Z3519,Z4165⟩,⟨(R u32 (R u22 Z1197 22) 32),Z2486,Z3792,(R u32 (R u22 Z1197 22) 32)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1753,(R u63 Z2808 63),Z3986⟩,⟨(R Z595 u92 92),Z2030,(R u63 (R u57 Z3117 57) 63),Z4099⟩,⟨Z947,Z2266,Z3620,Z947⟩,⟨(R u28 Z1302 28),Z2600,Z3861,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 (R u28 Z1411 28) 32),Z2655,Z3896⟩,⟨Z440,Z1853,Z2906,Z4027⟩,⟨(R u71 Z745 71),(R Z2141 u58 58),(R (R Z3314 u96 96) u127 127),Z4129⟩,⟨(R Z1018 u92 92),(R Z2380 u78 78),Z3710,(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 (R u32 Z1560 32) 63),Z2681,Z3926⟩,⟨(R Z492 u78 78),(R u101 Z1898 101),(R (R u57 Z2929 57) u58 58),Z4045⟩,⟨(R u1 Z814 1),Z2224,Z3390,Z4149⟩,⟨(R u71 Z1165 71),Z2444,Z3763,(R u71 Z1165 71)⟩⟩,⟨⟨Z189,(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3951⟩,⟨Z548,(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3012 57) 63),Z4080⟩,⟨Z884,Z2253,Z3566,Z884⟩,⟨Z1215,(R u57 Z2499 57),Z3827,Z1215⟩⟩,⟨⟨(R u7 Z344 7),Z1773,(R u63 Z2824 63),Z3991⟩,⟨Z599,Z2055,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4106⟩,⟨Z954,Z2270,Z3645,Z954⟩,⟨(R (R Z1335 u89 89) u92 92),Z2619,Z3868,(R (R Z1335 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z1447,Z2659,Z3904⟩,⟨(R u14 Z453 14),Z1865,Z2910,Z4031⟩,⟨Z758,Z2175,Z3322,Z4135⟩,⟨Z1023,(R u63 Z2388 63),Z3716,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u63 Z1571 63),Z2686,Z3934⟩,⟨Z520,(R u37 Z1906 37),(R u122 (R u121 Z2976 121) 122),Z4051⟩,⟨(R (R Z859 u89 89) u113 113),Z2228,Z3443,Z4154⟩,⟨(R u71 Z1172 71),(R Z2460 u64 64),Z3778,(R u71 Z1172 71)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z1724,Z2764,Z3955⟩,⟨(R u28 Z563 28),(R u101 (R u71 Z1997 71) 101),(R (R Z3073 u58 58) u64 64),Z4087⟩,⟨Z904,Z2257,Z3585,Z904⟩,⟨(R u57 Z1242 57),Z2560,Z3831,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z368 71),Z1813,Z2859,Z3995⟩,⟨(R Z625 u5 5),(R u57 Z2067 57),(R u63 Z3225 63),Z4110⟩,⟨Z969,Z2329,Z3656,Z969⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z2642 u113 113) u123 123),Z3876,(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1496 u89 89) u125 125),Z2663,Z3908⟩,⟨Z460,Z1869,(R u57 Z2921 57),Z4037⟩,⟨(R u14 Z773 14),Z2195,Z3337,Z4140⟩,⟨(R (R u22 Z1102 22) u30 30),(R u63 Z2401 63),Z3722,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨Z180,(R (R Z1603 u96 96) u127 127),Z2691,Z3942⟩,⟨Z526,(R u37 Z1911 37),(R u122 (R u121 Z2980 121) 122),Z4056⟩,⟨(R u22 Z871 22),Z2234,Z3501,Z4159⟩,⟨(R u32 (R u22 Z1184 22) 32),Z2482,Z3786,(R u32 (R u22 Z1184 22) 32)⟩⟩,⟨⟨(R u71 Z321 71),Z1732,(R u22 Z2771 22),Z3981⟩,⟨Z577,Z2022,(R (R Z3103 u92 92) u123 123),Z4092⟩,⟨(R Z915 u86 86),Z2262,Z3613,(R Z915 u86 86)⟩,⟨(R u57 Z1253 57),(R Z2566 u58 58),Z3854,(R u57 Z1253 57)⟩⟩,⟨⟨Z387,Z1819,(R Z2880 u64 64),Z4018⟩,⟨(R (R u14 Z675 14) u30 30),(R u57 Z2080 57),(R (R u63 Z3234 63) u64 64),Z4115⟩,⟨(R u28 Z984 28),Z2335,Z3665,(R u28 Z984 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z2646 u113 113) u123 123),Z3880,(R u32 (R u28 Z1395 28) 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331718 ok2331718)
